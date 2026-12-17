/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.StdinPure
public import VerifiedLibraries.RustStd.Proofs.Io.DefaultReadToEndV4
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# V4 WP Proofs for `std::io::default_read_to_end::<Stdin>` (`Io.DefaultReadToEndV4Wp`)

Proves `wpFnTerm` directly against the kernel-checked L2 IR (`default_read_to_end_l2`),
covering both the EOF path (`origStdin = []`) and the full non-empty probe + grow/read loop
by strong induction on `fuel + rem.length`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.DefaultReadToEndV4Wp

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Io.DefaultReadToEndV4

/-! ## 1. Reusable Erased-Step & Alloca Helpers -/

private def splitPureOps : List Op → List (CorePureOp × List VarId) × List Op
  | .pure op args :: rest =>
      let (ps, tail) := splitPureOps rest
      ((op, args) :: ps, tail)
  | ops => ([], ops)

private def evalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    List (CorePureOp × List VarId) → List Val → List Val
  | [], env => env
  | (op, args) :: ps, env =>
      evalPureOps symAddr ab tls ps (evalCorePureOp symAddr ab tls op (envGetList env args) :: env)

private theorem wpOps_skipPure_aux
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {pures : List (CorePureOp × List VarId)} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalPureOps envCtx.symAddr ab cfg.tlsBase pures env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing pures env with
  | nil =>
    cases hSplit; exact hCont
  | cons hd tl ih =>
    cases hd with
    | pure op args =>
      simp only [splitPureOps] at hSplit
      rcases hEq : splitPureOps tl with ⟨ps, r⟩
      rw [hEq] at hSplit
      injection hSplit with hp hr; subst hp hr
      exact ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := arm64V4Arch) rfl (ih hEq hCont)
    | _ =>
      cases hSplit; exact hCont

private theorem wpOps_skipPure_direct
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {pures : List (CorePureOp × List VarId)} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalPureOps envCtx.symAddr ab cfg.tlsBase pures env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  wpOps_skipPure_aux hSplit hCont

private theorem wpBlockTerm_step_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (blkId : BlockId) (args : List Val) (blk : V4Block)
    (hBlk : fn.blocks[blkId]? = some blk) (P : SepProp)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk hBody

private theorem wpOps_nil_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (h : P ⊢ k env) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env k :=
  ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) h

private theorem wpTerm_ret_erased
    (envCtx : Arm64EnvCtx) (bid : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (retVars : List VarId) (env : List Val) (P : SepProp)
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.ret retVars) env :=
  ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) h

private theorem wpTerm_br_erased
    (envCtx : Arm64EnvCtx) (bid : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (tgt : BlockId) (argVars : List VarId)
    (env : List Val) (P : SepProp)
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.br tgt argVars) env :=
  ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) h

private theorem wpTerm_condBr_erased
    (envCtx : Arm64EnvCtx) (bid : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (cVar : VarId)
    (tId : BlockId) (tArgs : List VarId) (fId : BlockId) (fArgs : List VarId)
    (env : List Val) (P : SepProp)
    (h : P ⊢ if (envGet env cVar).asBool then jump tId (envGetList env tArgs)
              else jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) h

private theorem wpOps_cons_load_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (F : SepProp) (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

private theorem wpOps_cons_store_uninit_erased_val
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (F : SepProp) (addr : BitVec 64) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE w (envGet env valVar) = bs)
    (hRest : (F ∗ ptsTo addr .full bs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch) hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hVal ▸ hRest))

private theorem wpOps_cons_store_full_erased_val
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (F : SepProp) (addr : BitVec 64) (oldBs newBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hOldLen : oldBs.length = w.bytes)
    (hVal : Val.encodeLE w (envGet env valVar) = newBs)
    (hRest : (F ∗ ptsTo addr .full newBs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_store_full_erased (A := arm64V4Arch) hAddr hOldLen
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hVal ▸ hRest))

private theorem wpOps_cons_call_erased_frame
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {P0 Frame : SepProp}
    (hArgs : envGetList env argVars = args)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P0 ⊢ spec.pre args ∗ Frame)
    (hRest : ∀ retVals : List Val,
      (Frame ∗ spec.post args retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    P0 ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (hArgs ▸ hPre) (fun retVals => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hArgs ▸ hRest retVals))

private theorem frame_pure_elim {F R G : SepProp} {p : Prop}
    (h : p → (F ∗ R) ⊢ G) : (F ∗ ⌜p⌝ ∗ R) ⊢ G :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem decode_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v :=
  Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

private theorem split_uninit48_eq (base : BitVec 64) :
    ptsToUninit base 48 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 8 ∗
       ptsToUninit (base + 24#64) 24) := by
  have h1 : ptsToUninit base (8 + 40) = ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 40 :=
    ptsToUninit_add (by decide)
  have h2 : ptsToUninit (base + 8#64) (8 + 32) =
      ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 8#64 + 8#64) 32 :=
    ptsToUninit_add (by decide)
  have h3 : ptsToUninit (base + 16#64) (8 + 24) =
      ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 16#64 + 8#64) 24 :=
    ptsToUninit_add (by decide)
  have ha16 : base + 8#64 + 8#64 = base + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : base + 16#64 + 8#64 = base + 24#64 := by rw [BitVec.add_assoc]; rfl
  change ptsToUninit base (8 + 40) = _
  rw [h1]
  change _ ∗ ptsToUninit (base + 8#64) (8 + 32) = _
  rw [h2, ha16]
  change _ ∗ _ ∗ ptsToUninit (base + 16#64) (8 + 24) = _
  rw [h3, ha24]

private theorem reunite_out24_bupd (outPtr v0 v1 v2 : BitVec 64) :
    (ptsToU64 outPtr .full v0 ∗ ptsToU64 (outPtr + 8#64) .full v1 ∗
      ptsToU64 (outPtr + 16#64) .full v2) ⊢ |==> ptsToUninit outPtr 24 := by
  dsimp only [ptsToU64]
  have h1 : ptsToUninit outPtr 24 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    have ha : ptsToUninit outPtr (8 + 16) = ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 :=
      ptsToUninit_add (by decide)
    have hb : ptsToUninit (outPtr + 8#64) (8 + 8) =
        ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 8#64 + 8#64) 8 :=
      ptsToUninit_add (by decide)
    have h16 : outPtr + 8#64 + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    change ptsToUninit outPtr (8 + 16) = _
    rw [ha]
    change _ ∗ ptsToUninit (outPtr + 8#64) (8 + 8) = _
    rw [hb, h16]
  rw [h1]
  have u0 : ptsTo outPtr .full (leBytes64 v0) ⊢ |==> ptsToUninit outPtr 8 := by
    have hl : (leBytes64 v0).length = 8 := by simp [leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  have u1 : ptsTo (outPtr + 8#64) .full (leBytes64 v1) ⊢ |==> ptsToUninit (outPtr + 8#64) 8 := by
    have hl : (leBytes64 v1).length = 8 := by simp [leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  have u2 : ptsTo (outPtr + 16#64) .full (leBytes64 v2) ⊢ |==> ptsToUninit (outPtr + 16#64) 8 := by
    have hl : (leBytes64 v2).length = 8 := by simp [leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono u0 (sepConj_mono u1 u2)) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)) (bupd_sepConj _ _)

private theorem reunite_scratch48_bupd (base : BitVec 64) (outRes : SepProp)
    (hOut : outRes ⊢ |==> ptsToUninit (base + 24#64) 24) :
    (ptsTo base .full (leBytes64 0#64) ∗
     ptsTo (base + 8#64) .full (leBytes64 0#64) ∗
     ptsTo (base + 16#64) .full (leBytes64 0#64) ∗
     outRes) ⊢ |==> ptsToUninit base 48 := by
  rw [split_uninit48_eq base]
  have u0 : ptsTo base .full (leBytes64 0#64) ⊢ |==> ptsToUninit base 8 := by
    have hl : (leBytes64 0#64).length = 8 := by simp [leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  have u8 : ptsTo (base + 8#64) .full (leBytes64 0#64) ⊢ |==> ptsToUninit (base + 8#64) 8 := by
    have hl : (leBytes64 0#64).length = 8 := by simp [leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  have u16 : ptsTo (base + 16#64) .full (leBytes64 0#64) ⊢ |==> ptsToUninit (base + 16#64) 8 := by
    have hl : (leBytes64 0#64).length = 8 := by simp [leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono u0 (sepConj_mono u8 (sepConj_mono u16 hOut))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_sepConj _ _))) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)) (bupd_sepConj _ _)

private theorem evalPureOps_append
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ops1 ops2 : List (CorePureOp × List VarId)) (env : List Val) :
    evalPureOps symAddr ab tls (ops1 ++ ops2) env =
      evalPureOps symAddr ab tls ops2 (evalPureOps symAddr ab tls ops1 env) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons hd tl ih => exact ih _

/-! ## 2. Pure BitVec Evaluation Lemmas for Long Pure Blocks (Block 13 & Block 18) -/

/-- Inductive invariant on `readMax`: either `cap ≤ 32 ∧ readMax = 8192#64` (initial probe)
    or `readMax = 0xffffffffffffffff#64` (after the first non-EOF read in the loop). -/
def ReadMaxInvV4 (cap : Nat) (readMax : BitVec 64) : Prop :=
  (cap ≤ 32 ∧ readMax = 8192#64) ∨ readMax = 0xffffffffffffffff#64

private theorem ReadMaxInvV4_spare_le {cap len : Nat} {readMax : BitVec 64}
    (hinv : ReadMaxInvV4 cap readMax) (hcap_max : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    cap - len ≤ readMax.toNat := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  rcases hinv with ⟨_h32, rfl⟩ | rfl
  · have : (8192#64 : BitVec 64).toNat = 8192 := by decide
    omega
  · have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega

private theorem ReadMaxInvV4_after_grow {cap : Nat} {readMax : BitVec 64}
    (hinv : ReadMaxInvV4 cap readMax)
    (hnew_max : Pure.defaultReadGrowCap cap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    ∀ len, Pure.defaultReadGrowCap cap - len ≤ readMax.toNat := by
  intro len
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  rcases hinv with ⟨h32, rfl⟩ | rfl
  · have h8192 : (8192#64 : BitVec 64).toNat = 8192 := by decide
    have hnew64 : Pure.defaultReadGrowCap cap ≤ 64 := by
      unfold Pure.defaultReadGrowCap
      exact Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
  · have hall : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega

private theorem sub_bv64_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have ha' : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have hb' : (BitVec.ofNat 64 b).toNat = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hab' : (BitVec.ofNat 64 (a - b)).toNat = a - b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha', hb']; exact hle), ha', hb', hab']

/-- Linear O(1) evaluation of Block 13's 27 pure ops before `call read`:
    proves the call arguments are `[0#64, ptr + len, cap - len]` and extracts the live slots
    forwarded to Block 14 without exponentially unfolding `evalPureOps`. -/
private theorem blk13_pure_summary
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (vecPtr ptr readMax : BitVec 64) (cap len : Nat)
    (hlen_lt : len < cap) (hcap_max : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hrmax : cap - len ≤ readMax.toNat) :
    let pures13 : List (CorePureOp × List VarId) :=
      [(.bin .sub .w64, [5, 0]), (.const .w64 0x7fffffffffffffff#64, []),
       (.const .w64 0#64, []), (.bin .or .w64, [0, 6]),
       (.bin .sub .w64, [7, 3]), (.const .w64 0#64, []),
       (.cmp .slt .w64, [1, 0]), (.cmp .eq .w64, [10, 6]),
       (.cmp .uge .w64, [11, 7]), (.ovf .subS .w64, [12, 8]),
       (.bin .add .w64, [14, 10]), (.const .w32 0#32, []),
       (.const .w32 0#32, []), (.const .w32 0#32, []),
       (.const .w64 0#64, []), (.cmp .ult .w64, [18, 14]),
       (.select (.int .w64), [0, 19, 15]), (.bin .sub .w64, [0, 15]),
       (.const .w64 0#64, []), (.cmp .slt .w64, [1, 0]),
       (.cmp .eq .w64, [3, 18]), (.cmp .uge .w64, [4, 19]),
       (.ovf .subS .w64, [5, 20]), (.cmp .ult .w64, [6, 21]),
       (.select (.int .w64), [0, 7, 22]), (.const .w64 0#64, []),
       (.bin .or .w64, [0, 1])]
    let env0 : List Val :=
      [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
       .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 len)].reverse
    let env1 := evalPureOps symAddr ab tls pures13 env0
    envGetList env1 [12, 16, 2] =
      [.int .w64 0#64, .int .w64 (ptr + BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 (cap - len))] ∧
    envGetList env1 [33, 23, 32, 29, 28, 27] =
      [.int .w64 vecPtr, .int .w64 readMax, .int .w64 (BitVec.ofNat 64 cap),
       .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 len)] := by
  intro pures13 env0 env1
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hsub : BitVec.ofNat 64 cap - BitVec.ofNat 64 len = BitVec.ofNat 64 (cap - len) :=
    sub_bv64_of_le (Nat.le_of_lt hlen_lt) (by omega)
  have hsp_toNat : (BitVec.ofNat 64 (cap - len)).toNat = cap - len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hult1 : readMax.ult (BitVec.ofNat 64 (cap - len)) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hsp_toNat]
    omega
  have hult2 : (BitVec.ofNat 64 (cap - len)).ult 0x7fffffffffffffff#64 = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_iff, hsp_toNat]
    have h7f : (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    omega
  -- Split the 27 ops into 4 small chunks so no sub-expression ever duplicates.
  have hsplit1 :
      pures13 =
        ([(.bin .sub .w64, [5, 0]), (.const .w64 0x7fffffffffffffff#64, []),
          (.const .w64 0#64, []), (.bin .or .w64, [0, 6])] ++
         [(.bin .sub .w64, [7, 3]), (.const .w64 0#64, []),
          (.cmp .slt .w64, [1, 0]), (.cmp .eq .w64, [10, 6]),
          (.cmp .uge .w64, [11, 7]), (.ovf .subS .w64, [12, 8]),
          (.bin .add .w64, [14, 10]), (.const .w32 0#32, []),
          (.const .w32 0#32, []), (.const .w32 0#32, []),
          (.const .w64 0#64, [])] ++
         [(.cmp .ult .w64, [18, 14]), (.select (.int .w64), [0, 19, 15])] ++
         [(.bin .sub .w64, [0, 15]), (.const .w64 0#64, []),
          (.cmp .slt .w64, [1, 0]), (.cmp .eq .w64, [3, 18]),
          (.cmp .uge .w64, [4, 19]), (.ovf .subS .w64, [5, 20]),
          (.cmp .ult .w64, [6, 21]), (.select (.int .w64), [0, 7, 22]),
          (.const .w64 0#64, []), (.bin .or .w64, [0, 1])]) := rfl
  have he1 :
      evalPureOps symAddr ab tls
        [(.bin .sub .w64, [5, 0]), (.const .w64 0x7fffffffffffffff#64, []),
         (.const .w64 0#64, []), (.bin .or .w64, [0, 6])] env0 =
      [.int .w64 readMax, .int .w64 0#64, .int .w64 0x7fffffffffffffff#64,
       .int .w64 (BitVec.ofNat 64 (cap - len)),
       .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64, .int .w64 0#64,
       .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] := by
    dsimp only [env0, evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte, BitVec.zero_or, hsub]
  -- Abstract the 5 unused flag values produced in chunk 2 so chunk 3/4 never inspect them.
  let e2 := evalPureOps symAddr ab tls
      [(.bin .sub .w64, [7, 3]), (.const .w64 0#64, []),
       (.cmp .slt .w64, [1, 0]), (.cmp .eq .w64, [10, 6]),
       (.cmp .uge .w64, [11, 7]), (.ovf .subS .w64, [12, 8]),
       (.bin .add .w64, [14, 10]), (.const .w32 0#32, []),
       (.const .w32 0#32, []), (.const .w32 0#32, []),
       (.const .w64 0#64, [])]
      [.int .w64 readMax, .int .w64 0#64, .int .w64 0x7fffffffffffffff#64,
       .int .w64 (BitVec.ofNat 64 (cap - len)),
       .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64, .int .w64 0#64,
       .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr]
  obtain ⟨f0, f1, f2, f3, f4, f5, he2⟩ :
      ∃ f0 f1 f2 f3 f4 f5 : Val,
        e2 = [.int .w64 0#64, .int .w32 0#32, .int .w32 0#32, .int .w32 0#32,
              .int .w64 (ptr + BitVec.ofNat 64 len), f5, f4, f3, f2, f1, f0,
              .int .w64 readMax, .int .w64 0#64, .int .w64 0x7fffffffffffffff#64,
              .int .w64 (BitVec.ofNat 64 (cap - len)),
              .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64, .int .w64 0#64,
              .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] := by
    dsimp only [e2, evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte]
    exact ⟨_, _, _, _, _, _, rfl⟩
  have he3 :
      evalPureOps symAddr ab tls
        [(.cmp .ult .w64, [18, 14]), (.select (.int .w64), [0, 19, 15])] e2 =
      [.int .w64 (BitVec.ofNat 64 (cap - len)), .bool false,
       .int .w64 0#64, .int .w32 0#32, .int .w32 0#32, .int .w32 0#32,
       .int .w64 (ptr + BitVec.ofNat 64 len), f5, f4, f3, f2, f1, f0,
       .int .w64 readMax, .int .w64 0#64, .int .w64 0x7fffffffffffffff#64,
       .int .w64 (BitVec.ofNat 64 (cap - len)),
       .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64, .int .w64 0#64,
       .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] := by
    rw [he2]
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte, hult1, Bool.false_eq_true, ↓reduceIte]
  have he4 :
      env1 =
        evalPureOps symAddr ab tls
          [(.bin .sub .w64, [0, 15]), (.const .w64 0#64, []),
           (.cmp .slt .w64, [1, 0]), (.cmp .eq .w64, [3, 18]),
           (.cmp .uge .w64, [4, 19]), (.ovf .subS .w64, [5, 20]),
           (.cmp .ult .w64, [6, 21]), (.select (.int .w64), [0, 7, 22]),
           (.const .w64 0#64, []), (.bin .or .w64, [0, 1])]
          [.int .w64 (BitVec.ofNat 64 (cap - len)), .bool false,
           .int .w64 0#64, .int .w32 0#32, .int .w32 0#32, .int .w32 0#32,
           .int .w64 (ptr + BitVec.ofNat 64 len), f5, f4, f3, f2, f1, f0,
           .int .w64 readMax, .int .w64 0#64, .int .w64 0x7fffffffffffffff#64,
           .int .w64 (BitVec.ofNat 64 (cap - len)),
           .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64, .int .w64 0#64,
           .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] := by
    dsimp only [env1]
    rw [hsplit1, evalPureOps_append, evalPureOps_append, evalPureOps_append, he1, he3]
  rw [he4]
  dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [↓reduceDIte, hult2, ↓reduceIte]
  exact ⟨trivial, trivial⟩

private theorem blk13_post_term
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (env1 : List Val) (gotLen : BitVec 64) (vecPtr readMax capBv lenBv : BitVec 64)
    (hNoErr : (gotLen + 1#64 == 0#64) = false)
    (hKeep : envGetList env1 [33, 23, 32, 29, 28, 27] =
      [.int .w64 vecPtr, .int .w64 readMax, .int .w64 capBv,
       .int .w64 0#64, .int .w64 0#64, .int .w64 lenBv]) :
    let ePost := evalPureOps symAddr ab tls
      [(.const .w64 1#64, []), (.bin .add .w64, [1, 0]),
       (.const .w64 0#64, []), (.cmp .eq .w64, [1, 0])]
      ([Val.int .w64 gotLen].reverse ++ env1)
    (envGet ePost 0).asBool = false ∧
    envGetList ePost [4, 38, 28, 37, 34, 33, 32] =
      [.int .w64 gotLen, .int .w64 vecPtr, .int .w64 readMax,
       .int .w64 capBv, .int .w64 0#64, .int .w64 0#64, .int .w64 lenBv] := by
  dsimp only [envGetList, List.map] at hKeep
  have h1 := List.cons.inj hKeep
  have h2 := List.cons.inj h1.2
  have h3 := List.cons.inj h2.2
  have h4 := List.cons.inj h3.2
  have h5 := List.cons.inj h4.2
  have h6 := List.cons.inj h5.2
  dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    envGetList, envGet, List.map, List.reverse, List.reverseAux, List.cons_append, List.nil_append,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [↓reduceDIte, hNoErr]
  dsimp only [envGet, List.getD] at h1 h2 h3 h4 h5 h6
  rw [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1]
  exact ⟨trivial, rfl⟩

/-- Linear O(1) evaluation of Block 18's 24 pure ops before `call finish_grow`:
    proves the call arguments are `[ab 0 + 24, cap, ptr, defaultReadGrowCap cap, 1, 1]`
    and extracts the live slots forwarded to Block 19. -/
private theorem blk18_pure_summary
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (vecPtr ptr readMax : BitVec 64) (cap len : Nat)
    (hcap_le : cap ≤ Pure.MAX_STDIN_LEN) :
    let pures18 : List (CorePureOp × List VarId) :=
      [(.const .w64 1#64, []), (.bin .shl .w64, [6, 0]),
       (.const .w64 32#64, []), (.bin .add .w64, [8, 0]),
       (.allocaAddr 0 24, []), (.const .w64 0#64, []),
       (.bin .or .w64, [0, 11]), (.const .w64 0#64, []),
       (.bin .or .w64, [0, 12]), (.const .w32 1#32, []),
       (.const .w64 1#64, []), (.bin .sub .w64, [7, 9]),
       (.const .w64 0#64, []), (.cmp .slt .w64, [1, 0]),
       (.cmp .eq .w64, [10, 12]), (.cmp .uge .w64, [11, 13]),
       (.ovf .subS .w64, [12, 14]), (.const .w32 1#32, []),
       (.const .w64 1#64, []), (.cmp .ne .w64, [15, 17]),
       (.cmp .ugt .w64, [16, 18]), (.select (.int .w64), [0, 17, 19]),
       (.const .w64 0#64, []), (.bin .or .w64, [0, 1])]
    let env0 : List Val :=
      [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
       .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 len)].reverse
    let env1 := evalPureOps symAddr ab tls pures18 env0
    let newCap := Pure.defaultReadGrowCap cap
    envGetList env1 [19, 17, 15, 2, 13, 5] =
      [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64] ∧
    envGetList env1 [30, 2, 27, 26, 25, 24] =
      [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 newCap), .int .w64 readMax,
       .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 len)] := by
  intro pures18 env0 env1 newCap
  have hnew_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
    Pure.defaultReadGrowCap_le_max_malloc_req hcap_le (Nat.le_refl _)
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hle_2c : 2 * cap ≤ newCap := Nat.le_max_right _ _
  have hle_c32 : cap + 32 ≤ newCap := Nat.le_max_left _ _
  have hcap_lt : cap < 2 ^ 64 := by omega
  have hshl : BitVec.ofNat 64 cap <<< ((1#64 : BitVec 64).toNat % W.w64.bits) = BitVec.ofNat 64 (2 * cap) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (1#64 : BitVec 64).toNat % W.w64.bits = 1 from rfl,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcap_lt, Nat.mod_eq_of_lt (by omega : 2 * cap < 2 ^ 64),
      Nat.shiftLeft_eq]
    have h2 : cap * 2 ^ 1 = 2 * cap := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega : 2 * cap < 2 ^ 64)]
  have hadd32 : BitVec.ofNat 64 cap + 32#64 = BitVec.ofNat 64 (cap + 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt,
      Nat.mod_eq_of_lt (by omega : cap + 32 < 2 ^ 64), show (32 : Nat) % 2 ^ 64 = 32 from rfl]
  have hsel :
      (if (BitVec.ofNat 64 (2 * cap)).ult (BitVec.ofNat 64 (cap + 32)) = true
       then BitVec.ofNat 64 (cap + 32)
       else BitVec.ofNat 64 (2 * cap)) = BitVec.ofNat 64 newCap := by
    rw [BitVec.ult_eq_decide]
    have h2c : (BitVec.ofNat 64 (2 * cap)).toNat = 2 * cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc32 : (BitVec.ofNat 64 (cap + 32)).toNat = cap + 32 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h2c, hc32]
    dsimp only [newCap, Pure.defaultReadGrowCap]
    by_cases hlt : 2 * cap < cap + 32
    · simp only [decide_eq_true hlt, ↓reduceIte, Nat.max_eq_left (by omega : 2 * cap ≤ cap + 32)]
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
        Nat.max_eq_right (by omega : cap + 32 ≤ 2 * cap)]
  have hsplit1 :
      pures18 =
        ([(.const .w64 1#64, []), (.bin .shl .w64, [6, 0]),
          (.const .w64 32#64, []), (.bin .add .w64, [8, 0]),
          (.allocaAddr 0 24, []), (.const .w64 0#64, []),
          (.bin .or .w64, [0, 11]), (.const .w64 0#64, []),
          (.bin .or .w64, [0, 12]), (.const .w32 1#32, []),
          (.const .w64 1#64, [])] ++
         [(.bin .sub .w64, [7, 9]), (.const .w64 0#64, []),
          (.cmp .slt .w64, [1, 0]), (.cmp .eq .w64, [10, 12]),
          (.cmp .uge .w64, [11, 13]), (.ovf .subS .w64, [12, 14]),
          (.const .w32 1#32, []), (.const .w64 1#64, []),
          (.cmp .ne .w64, [15, 17])] ++
         [(.cmp .ugt .w64, [16, 18]), (.select (.int .w64), [0, 17, 19]),
          (.const .w64 0#64, []), (.bin .or .w64, [0, 1])]) := rfl
  have he1 :
      evalPureOps symAddr ab tls
        [(.const .w64 1#64, []), (.bin .shl .w64, [6, 0]),
         (.const .w64 32#64, []), (.bin .add .w64, [8, 0]),
         (.allocaAddr 0 24, []), (.const .w64 0#64, []),
         (.bin .or .w64, [0, 11]), (.const .w64 0#64, []),
         (.bin .or .w64, [0, 12]), (.const .w32 1#32, []),
         (.const .w64 1#64, [])] env0 =
      [.int .w64 1#64, .int .w32 1#32, .int .w64 ptr, .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 cap), .int .w64 0#64,
       .int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 (cap + 32)),
       .int .w64 32#64, .int .w64 (BitVec.ofNat 64 (2 * cap)), .int .w64 1#64,
       .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64, .int .w64 0#64,
       .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] := by
    dsimp only [env0, evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte, BitVec.zero_or, hshl, hadd32, show BitVec.ofInt 64 24 = 24#64 from rfl]
  let e2 := evalPureOps symAddr ab tls
      [(.bin .sub .w64, [7, 9]), (.const .w64 0#64, []),
       (.cmp .slt .w64, [1, 0]), (.cmp .eq .w64, [10, 12]),
       (.cmp .uge .w64, [11, 13]), (.ovf .subS .w64, [12, 14]),
       (.const .w32 1#32, []), (.const .w64 1#64, []),
       (.cmp .ne .w64, [15, 17])]
      [.int .w64 1#64, .int .w32 1#32, .int .w64 ptr, .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 cap), .int .w64 0#64,
       .int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 (cap + 32)),
       .int .w64 32#64, .int .w64 (BitVec.ofNat 64 (2 * cap)), .int .w64 1#64,
       .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64, .int .w64 0#64,
       .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr]
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, he2⟩ :
      ∃ f0 f1 f2 f3 f4 f5 f6 : Val,
        e2 = [f6, .int .w64 1#64, .int .w32 1#32, f5, f4, f3, f2, f1, f0,
              .int .w64 1#64, .int .w32 1#32, .int .w64 ptr, .int .w64 0#64,
              .int .w64 (BitVec.ofNat 64 cap), .int .w64 0#64,
              .int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 (cap + 32)),
              .int .w64 32#64, .int .w64 (BitVec.ofNat 64 (2 * cap)), .int .w64 1#64,
              .int .w64 (BitVec.ofNat 64 len), .int .w64 0#64, .int .w64 0#64,
              .int .w64 readMax, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 vecPtr] := by
    dsimp only [e2, evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact ⟨_, _, _, _, _, _, _, rfl⟩
  have he3 :
      env1 =
        evalPureOps symAddr ab tls
          [(.cmp .ugt .w64, [16, 18]), (.select (.int .w64), [0, 17, 19]),
           (.const .w64 0#64, []), (.bin .or .w64, [0, 1])] e2 := by
    dsimp only [env1]
    rw [hsplit1, evalPureOps_append, evalPureOps_append, he1]
  rw [he3, he2]
  dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hselVal :
      (if (BitVec.ofNat 64 (2 * cap)).ult (BitVec.ofNat 64 (cap + 32)) = true
       then Val.int .w64 (BitVec.ofNat 64 (cap + 32))
       else Val.int .w64 (BitVec.ofNat 64 (2 * cap))) = Val.int .w64 (BitVec.ofNat 64 newCap) := by
    by_cases h : (BitVec.ofNat 64 (2 * cap)).ult (BitVec.ofNat 64 (cap + 32)) = true
    · simp only [h, ↓reduceIte] at hsel ⊢; rw [hsel]
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte] at hsel ⊢; rw [hsel]
  simp only [↓reduceDIte, hselVal]
  exact ⟨rfl, rfl⟩

private theorem blk18_post_term
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (env1 : List Val) (vecPtr newCapBv readMax lenBv : BitVec 64)
    (hKeep : envGetList env1 [30, 2, 27, 26, 25, 24] =
      [.int .w64 vecPtr, .int .w64 newCapBv, .int .w64 readMax,
       .int .w64 0#64, .int .w64 0#64, .int .w64 lenBv]) :
    let ePost := evalPureOps symAddr ab tls
      [(.const .w64 1#64, []), (.cmp .eq .w64, [1, 0])]
      (Val.decodeLE .w64 (leBytes64 0#64) ::
        evalPureOps symAddr ab tls [(.allocaAddr 0 24, [])]
          (([] : List Val).reverse ++ env1))
    (envGet ePost 0).asBool = false ∧
    envGetList ePost [34, 6, 31, 30, 29, 28] =
      [.int .w64 vecPtr, .int .w64 newCapBv, .int .w64 readMax,
       .int .w64 0#64, .int .w64 0#64, .int .w64 lenBv] := by
  dsimp only [envGetList, List.map] at hKeep
  have h1 := List.cons.inj hKeep
  have h2 := List.cons.inj h1.2
  have h3 := List.cons.inj h2.2
  have h4 := List.cons.inj h3.2
  have h5 := List.cons.inj h4.2
  have h6 := List.cons.inj h5.2
  dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
    envGetList, envGet, List.map, List.reverse, List.reverseAux, List.nil_append,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [decode_leBytes64, ↓reduceDIte]
  dsimp only [envGet, List.getD] at h1 h2 h3 h4 h5 h6
  rw [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1]
  exact ⟨by decide, rfl⟩

/-! ## 3. Shared Exit Block 20 -/

private theorem dr_blk20_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (retLen : BitVec 64) (P Q : SepProp)
    (hUpd : P ⊢ |==> (allocaRes default_read_to_end_l2.allocas ab ∗ Q)) :
    P ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg default_read_to_end_l2 ab
        (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 retLen]⌝ ∗ Q))
        (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 retLen]⌝ ∗ Q))
        (fun out _ => onExit out) 20 [.int .w64 0#64, .int .w64 retLen] := by
  refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 20
    [.int .w64 0#64, .int .w64 retLen] (default_read_to_end_l2.blocks[20]) rfl _ ?_
  refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_
  dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
    envGetList, envGet, List.map, List.reverse, List.reverseAux,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [↓reduceDIte, BitVec.zero_or]
  refine Entails.trans hUpd (bupd_mono ?_)
  have hPure : (emp : SepProp) ⊢ ⌜True⌝ := pure_intro trivial
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine Entails.trans (sepConj_mono_left _ hPure) ?_
  sep_perm

/-! ## 4. Loop Step & Strong-Induction Loop (`Block 11` / `12` / `13` / `18`) -/

/-- One clamped `read` step at Block 13 (`acc.length < cap`), either exiting cleanly on EOF
    (`rem = []`) or continuing to Block 11 with `readMax' = 0xffffffffffffffff#64` and
    `rem'.length < rem.length`. -/
private theorem dr_blk13_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (vecPtr ptr readMax : BitVec 64)
    (cap : Nat) (origStdin acc rem : List (BitVec 8))
    (outRes extraRes finalPost : SepProp)
    (readSpec : V4CallSpec SepProp)
    (hlen_lt : acc.length < cap)
    (hcap_ge8 : 8 ≤ cap)
    (hcap_max : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hrmax : cap - acc.length ≤ readMax.toNat)
    (hacc_rem : acc ++ rem = origStdin)
    (hOut : outRes ⊢ |==> ptsToUninit (ab 0 + 24#64) 24)
    (hCallRead : envCtx.calls 1 (ccId_gpr 3 1) readSpec)
    (hReadPre :
      (ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ stdinStream rem) ⊢
      readSpec.pre [.int .w64 0#64, .int .w64 (ptr + BitVec.ofNat 64 acc.length),
        .int .w64 (BitVec.ofNat 64 (cap - acc.length))])
    (hReadPost : ∀ rets,
      let nMax := min (cap - acc.length) MAX_RW_COUNT
      let got := rem.take nMax
      readSpec.post [.int .w64 0#64, .int .w64 (ptr + BitVec.ofNat 64 acc.length),
          .int .w64 (BitVec.ofNat 64 (cap - acc.length))] rets ⊢
        ⌜rets = [.int .w64 (BitVec.ofNat 64 got.length)]⌝ ∗
        ptsTo (ptr + BitVec.ofNat 64 acc.length) .full got ∗
        ptsToUninit ((ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 got.length)
          ((cap - acc.length) - got.length) ∗
        stdinStream (rem.drop nMax))
    (hDone :
      origStdin.length ≤ cap →
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (vecPtr + 8#64) .full ptr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
       ptsTo ptr .full origStdin ∗
       ptsToUninit (ptr + BitVec.ofNat 64 origStdin.length) (cap - origStdin.length) ∗
       stdinStream [] ∗ extraRes) ⊢ finalPost)
    (hCont :
      ∀ (acc' rem' : List (BitVec 8)),
        acc'.length ≤ cap →
        acc' ++ rem' = origStdin →
        rem'.length < rem.length →
        (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
         ptsTo (ab 0) .full (leBytes64 0#64) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 0#64) ∗
         ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗
         outRes ∗
         ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (vecPtr + 8#64) .full ptr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc'.length) ∗
         ptsTo ptr .full acc' ∗
         ptsToUninit (ptr + BitVec.ofNat 64 acc'.length) (cap - acc'.length) ∗
         stdinStream rem' ∗ extraRes) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg default_read_to_end_l2 ab
          (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
            ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ finalPost))
          (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
            ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ finalPost))
          (fun out _ => onExit out) 11
          [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 0xffffffffffffffff#64,
           .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc'.length)]) :
    (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
     ptsTo (ab 0) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗
     outRes ∗
     ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full ptr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
     ptsTo ptr .full acc ∗
     ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
     stdinStream rem ∗ extraRes) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg default_read_to_end_l2 ab
        (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ finalPost))
        (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ finalPost))
        (fun out _ => onExit out) 13
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
         .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] := by
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  let nMax : Nat := min (cap - acc.length) MAX_RW_COUNT
  let got : List (BitVec 8) := rem.take nMax
  have hgot_le : got.length ≤ cap - acc.length :=
    Nat.le_trans (List.length_take_le _ _) (Nat.min_le_left _ _)
  have hgot_lt64 : got.length < 2 ^ 64 := by omega
  have hacc_lt64 : acc.length < 2 ^ 64 := by omega
  have hcap_lt64 : cap < 2 ^ 64 := by omega
  have hsum_lt64 : acc.length + got.length < 2 ^ 64 := by omega
  have hno_err : (BitVec.ofNat 64 got.length + 1#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgot_lt64] at ht
    change (got.length + 1) % 2 ^ 64 = 0 at ht
    rw [Nat.mod_eq_of_lt (by omega : got.length + 1 < 2 ^ 64)] at ht
    omega
  have hadd_len :
      BitVec.ofNat 64 acc.length + BitVec.ofNat 64 got.length =
        BitVec.ofNat 64 (acc ++ got).length := by
    rw [List.length_append]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hacc_lt64, Nat.mod_eq_of_lt hgot_lt64, Nat.mod_eq_of_lt hsum_lt64]
  have hptr_add :
      (ptr + BitVec.ofNat 64 acc.length) + BitVec.ofNat 64 got.length =
        ptr + BitVec.ofNat 64 (acc ++ got).length := by
    rw [BitVec.add_assoc, hadd_len]
  have hsub_spare : (cap - acc.length) - got.length = cap - (acc ++ got).length := by
    rw [List.length_append]; omega
  have hpts_merge :
      ptsTo ptr .full (acc ++ got) =
        (ptsTo ptr .full acc ∗ ptsTo (ptr + BitVec.ofNat 64 acc.length) .full got) :=
    ptsTo_append (by omega)
  have hcap_ne0 : (BitVec.ofNat 64 cap != 0#64) = true := by
    rw [bne_iff_ne]
    intro h0
    have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64] at ht
    change cap = 0 at ht
    omega
  -- Step Block 13 using O(1) `blk13_pure_summary`
  refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 13
    [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
     .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
    (default_read_to_end_l2.blocks[13]) rfl _ ?_
  refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
  have ⟨hCallArgs13, hKeep13⟩ :=
    blk13_pure_summary envCtx.symAddr ab cfg.tlsBase vecPtr ptr readMax cap acc.length
      hlen_lt hcap_max hrmax
  refine wpOps_cons_call_erased_frame
    (args := [.int .w64 0#64, .int .w64 (ptr + BitVec.ofNat 64 acc.length),
      .int .w64 (BitVec.ofNat 64 (cap - acc.length))])
    (Frame := ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab 0) .full (leBytes64 0#64) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗
      outRes ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full ptr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
      ptsTo ptr .full acc ∗ extraRes)
    hCallArgs13 hCallRead
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hReadPre)) ?_
  intro readRets
  refine Entails.trans (sepConj_mono_right _ (hReadPost readRets)) ?_
  refine frame_pure_elim fun hReadRet => ?_
  subst hReadRet
  refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
  have hTerm13 := blk13_post_term envCtx.symAddr ab cfg.tlsBase _
    (BitVec.ofNat 64 got.length) vecPtr readMax (BitVec.ofNat 64 cap) (BitVec.ofNat 64 acc.length)
    hno_err hKeep13
  dsimp only at hTerm13
  rw [hTerm13.1, hTerm13.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 14: store `len' := len + got.length` at `vecPtr + 16#64`, branch on `got.length == 0`
  refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 14
    [.int .w64 (BitVec.ofNat 64 got.length), .int .w64 vecPtr, .int .w64 readMax,
     .int .w64 (BitVec.ofNat 64 cap), .int .w64 0#64, .int .w64 0#64,
     .int .w64 (BitVec.ofNat 64 acc.length)]
    (default_read_to_end_l2.blocks[14]) rfl _ ?_
  refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
  dsimp only [ptsToU64]
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_full_erased_val envCtx cfg ab (fun out _ => onExit out) .w64 0 2 _ _ _ _
      (vecPtr + 16#64) (leBytes64 (BitVec.ofNat 64 acc.length))
      (leBytes64 (BitVec.ofNat 64 (acc ++ got).length))
      ?_ (by simp [leBytes64]) ?_ ?_)
  · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte]
  · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.encodeLE]
    simp only [↓reduceDIte, BitVec.add_comm (BitVec.ofNat 64 got.length), hadd_len]
  refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    envGetList, envGet, List.map, List.reverse, List.reverseAux,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [↓reduceDIte, BitVec.add_comm (BitVec.ofNat 64 got.length), hadd_len]
  by_cases hrem_nil : rem = []
  · -- EOF: `rem = []`, `got = []`, `acc = origStdin`
    subst hrem_nil
    have hacc_eq : acc = origStdin := by simpa using hacc_rem
    subst hacc_eq
    have hgot_nil : got = [] := by dsimp only [got]; simp
    have hgot_len0 : got.length = 0 := by rw [hgot_nil]; rfl
    dsimp only [got, nMax] at hgot_nil hgot_len0 ⊢
    simp only [List.take_nil, List.length_nil, List.append_nil, List.drop_nil,
      BitVec.add_zero, Nat.sub_zero, ptsTo_nil, emp_sepConj, beq_self_eq_true, ↓reduceIte]
    -- Block 21: load start_len (`0#64`) from `ab 0`, compute `len - 0 = len`, br 20
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 21
      [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
      (default_read_to_end_l2.blocks[21]) rfl _ ?_
    refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
    refine Entails.trans (by sep_perm)
      (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 0 _ _ _ _
        (ab 0) .full (leBytes64 0#64) ?_ (by simp [leBytes64]) ?_)
    · dsimp only [evalPureOps, evalCorePureOp, Val.as64,
        envGetList, envGet, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [decode_leBytes64, ↓reduceDIte, BitVec.sub_zero]
    -- Block 20: reclaim 48 B alloca + apply `hDone`
    refine dr_blk20_wp onExit envCtx cfg ab (BitVec.ofNat 64 acc.length) _ _ ?_
    have hAllEq : allocaRes default_read_to_end_l2.allocas ab =
        (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48) := by
      dsimp only [default_read_to_end_l2, allocaRes, allocaResAux]
      rw [sepConj_emp]
    rw [hAllEq]
    have hDone' := hDone (Nat.le_of_lt hlen_lt)
    dsimp only [ptsToU64] at hDone'
    have hStep1 := sepConj_mono_left
      (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗ outRes)
      hDone'
    have hStep2 := sepConj_mono_left (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ finalPost)
      (reunite_scratch48_bupd (ab 0) outRes hOut)
    refine Entails.trans (by sep_perm) (Entails.trans hStep1 ?_)
    refine Entails.trans (by sep_perm) (Entails.trans hStep2 ?_)
    exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  · -- Non-EOF: `rem ≠ []`, `got.length ≥ 1`, `rem'.length < rem.length`
    have hmax_rw_pos : 0 < MAX_RW_COUNT := by decide
    have hnMax_pos : 1 ≤ nMax := Nat.le_min.mpr ⟨by omega, hmax_rw_pos⟩
    have hgot_pos : 1 ≤ got.length := by
      dsimp only [got]
      cases rem with
      | nil => exact absurd rfl hrem_nil
      | cons b bs =>
        cases hnm : nMax with
        | zero => omega
        | succ k => simp
    have hrem'_lt : (rem.drop nMax).length < rem.length := by
      cases rem with
      | nil => exact absurd rfl hrem_nil
      | cons b bs => simp only [List.length_drop, List.length_cons]; omega
    have hgot_ne0 : (BitVec.ofNat 64 got.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgot_lt64] at ht
      change got.length = 0 at ht
      omega
    simp only [hgot_ne0, Bool.false_eq_true, ↓reduceIte]
    -- Block 15: updates `readMax := 0xffffffffffffffff#64`, checks `len' == cap`
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 15
      [.int .w64 vecPtr, .int .w64 readMax, .int .w64 (BitVec.ofNat 64 cap),
       .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (acc ++ got).length)]
      (default_read_to_end_l2.blocks[15]) rfl _ ?_
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have hTst0 : ((BitVec.truncate 32 (0#64 : BitVec 64) &&& 1#32) != 0#32) = false := by decide
    simp only [↓reduceDIte, hTst0, Bool.false_eq_true, ↓reduceIte]
    have hContStep := hCont (acc ++ got) (rem.drop nMax)
      (by rw [List.length_append]; omega)
      (by rw [List.append_assoc, List.take_append_drop]; exact hacc_rem)
      hrem'_lt
    by_cases hEqCap : (BitVec.ofNat 64 (acc ++ got).length == BitVec.ofNat 64 cap) = true
    · simp only [hEqCap, ↓reduceIte]
      -- Block 9: checks `cap != 0` (`true`) → Block 11
      refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 9
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 0xffffffffffffffff#64,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (acc ++ got).length)]
        (default_read_to_end_l2.blocks[9]) rfl _ ?_
      refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
      dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [↓reduceDIte, hcap_ne0, ↓reduceIte]
      refine Entails.trans ?_ hContStep
      dsimp only [ptsToU64]
      rw [hptr_add, hsub_spare, hpts_merge]
      sep_perm
    · simp only [Bool.eq_false_iff.mpr hEqCap, Bool.false_eq_true, ↓reduceIte]
      -- Block 16 → Block 11
      refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 16
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 0xffffffffffffffff#64,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 (acc ++ got).length)]
        (default_read_to_end_l2.blocks[16]) rfl _ ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
      dsimp only [envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine Entails.trans ?_ hContStep
      dsimp only [ptsToU64]
      rw [hptr_add, hsub_spare, hpts_merge]
      sep_perm

/-- Strong-induction read/grow loop starting at Block 11 (`default_read_to_end_l2`). -/
private theorem dr_loop_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (mBlock : BitVec 64 → Nat → SepProp) (mHeap : Nat → Nat → SepProp)
    (vecPtr : BitVec 64) (physStart slotsStart physSlack slotsSlack : Nat)
    (origStdin : List (BitVec 8)) (finalPost : SepProp)
    (horig_max : origStdin.length ≤ Pure.MAX_STDIN_LEN)
    -- `read` (`sym 1`, `ccId_gpr 3 1`)
    (readSpec : BitVec 64 → Nat → List (BitVec 8) → V4CallSpec SepProp)
    (hCallRead : ∀ buf spare rem, envCtx.calls 1 (ccId_gpr 3 1) (readSpec buf spare rem))
    (hReadPre : ∀ buf spare rem,
      0 < spare → spare ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      (ptsToUninit buf spare ∗ stdinStream rem) ⊢
        (readSpec buf spare rem).pre [.int .w64 0#64, .int .w64 buf, .int .w64 (BitVec.ofNat 64 spare)])
    (hReadPost : ∀ buf spare rem rets,
      0 < spare → spare ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      let nMax := min spare MAX_RW_COUNT
      let got := rem.take nMax
      (readSpec buf spare rem).post
          [.int .w64 0#64, .int .w64 buf, .int .w64 (BitVec.ofNat 64 spare)] rets ⊢
        ⌜rets = [.int .w64 (BitVec.ofNat 64 got.length)]⌝ ∗
        ptsTo buf .full got ∗
        ptsToUninit (buf + BitVec.ofNat 64 got.length) (spare - got.length) ∗
        stdinStream (rem.drop nMax))
    -- `finish_grow` (`sym 2`, `ccId_gpr 6 0`)
    (fgSpec : BitVec 64 → List (BitVec 8) → Nat → Nat → Nat → V4CallSpec SepProp)
    (hCallFg : ∀ oldPtr bs cap pAvail sAvail,
      envCtx.calls 2 (ccId_gpr 6 0) (fgSpec oldPtr bs cap pAvail sAvail))
    (hFgPre : ∀ oldPtr bs cap pAvail sAvail,
      let newCap := Pure.defaultReadGrowCap cap
      bs.length = cap → 8 ≤ cap → cap ≤ Pure.MAX_STDIN_LEN →
      oldPtr ≠ 0#64 →
      Mallocng.Pure.reallocPhysCost newCap ≤ pAvail →
      Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail →
      ((|==> ptsToUninit (ab 0 + 24#64) 24) ∗
       ptsTo oldPtr .full bs ∗ mBlock oldPtr cap ∗ mHeap pAvail sAvail) ⊢
      (fgSpec oldPtr bs cap pAvail sAvail).pre
        [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 oldPtr,
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64])
    (hFgPost : ∀ oldPtr bs cap pAvail sAvail rets,
      let newCap := Pure.defaultReadGrowCap cap
      bs.length = cap → 8 ≤ cap → cap ≤ Pure.MAX_STDIN_LEN →
      oldPtr ≠ 0#64 →
      Mallocng.Pure.reallocPhysCost newCap ≤ pAvail →
      Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail →
      (fgSpec oldPtr bs cap pAvail sAvail).post
          [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 oldPtr,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64] rets ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [] ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 32#64) .full newPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
          mBlock newPtr newCap ∗
          mHeap (pAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
            (sAvail - Mallocng.Pure.reallocSlotsCost newCap))
    -- Postcondition packaging
    (hDone : ∀ (finalCap physFinal slotsFinal : Nat) (finalPtr : BitVec 64),
      8 ≤ finalCap → finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ → origStdin.length ≤ finalCap →
      finalPtr ≠ 0#64 → finalPtr.toNat % 16 = 0 →
      finalPtr.toNat + finalCap ≤ USER_VA_LIMIT → finalPtr.toNat + finalCap ≤ 2 ^ 64 →
      physSlack ≤ physFinal → physFinal ≤ physStart →
      slotsSlack ≤ slotsFinal → slotsFinal ≤ slotsStart →
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
       ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
       ptsTo finalPtr .full origStdin ∗
       ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
       mBlock finalPtr finalCap ∗ stdinStream [] ∗ mHeap physFinal slotsFinal) ⊢ finalPost)
    (measure : Nat) :
    ∀ (fuel cap physCur slotsCur : Nat) (ptr readMax : BitVec 64)
      (acc rem : List (BitVec 8)) (outRes : SepProp),
      fuel + rem.length ≤ measure →
      acc.length ≤ cap →
      8 ≤ cap →
      cap ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      ReadMaxInvV4 cap readMax →
      ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      ptr.toNat + cap ≤ USER_VA_LIMIT → ptr.toNat + cap ≤ 2 ^ 64 →
      acc ++ rem = origStdin →
      origStdin.length < cap * 2 ^ fuel →
      Pure.growLoopPhysNeed fuel cap origStdin.length + physSlack ≤ physCur →
      physCur ≤ physStart →
      Pure.growLoopSlotsNeed fuel cap origStdin.length + slotsSlack ≤ slotsCur →
      slotsCur ≤ slotsStart →
      (outRes ⊢ |==> ptsToUninit (ab 0 + 24#64) 24) →
      (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
       ptsTo (ab 0) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗
       outRes ∗
       ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (vecPtr + 8#64) .full ptr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
       ptsTo ptr .full acc ∗
       ptsToUninit (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
       mBlock ptr cap ∗
       stdinStream rem ∗
       mHeap physCur slotsCur) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg default_read_to_end_l2 ab
          (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
            ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ finalPost))
          (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
            ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ finalPost))
          (fun out _ => onExit out) 11
          [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 readMax,
           .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)] := by
  induction measure with
  | zero =>
    intro fuel cap physCur slotsCur ptr readMax acc rem outRes
      hmeas hle hcap_ge8 hcap_max hrmax_inv hptr_ne0 hptr_al hptr_va hptr_64
      hacc_rem hpow hphys hphys_le hslots hslots_le hOut
    have hfuel0 : fuel = 0 := by omega
    have hrem_nil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hfuel0 hrem_nil
    have hacc_eq : acc = origStdin := by simpa using hacc_rem
    subst hacc_eq
    have hlen_lt : acc.length < cap := by simpa using hpow
    have hne : (BitVec.ofNat 64 acc.length == BitVec.ofNat 64 cap) = false := by
      have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
      rw [beq_eq_false_iff_ne]
      intro hbv
      have ht := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht
      omega
    -- Block 11 → Block 12 → Block 13 (EOF)
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 11
      [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 readMax,
       .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
      (default_read_to_end_l2.blocks[11]) rfl _ ?_
    refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
    dsimp only [ptsToU64]
    refine Entails.trans (by sep_perm)
      (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 0 _ _ _ _
        (vecPtr + 8#64) .full (leBytes64 ptr) ?_ (by simp [leBytes64]) ?_)
    · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [↓reduceDIte]
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [decode_leBytes64, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]
    -- Block 12 → Block 13
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 12
      [.int .w64 vecPtr, .int .w64 ptr, .int .w64 readMax,
       .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
      (default_read_to_end_l2.blocks[12]) rfl _ ?_
    refine Entails.trans (by sep_perm)
      (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 5 _ _ _ _
        vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ?_ (by simp [leBytes64]) ?_)
    · dsimp only [Val.as64, envGet, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
    dsimp only [envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [decode_leBytes64]
    refine Entails.trans (by dsimp only [ptsToU64]; sep_perm)
      (dr_blk13_wp onExit envCtx cfg ab vecPtr ptr readMax cap acc acc []
        outRes (mBlock ptr cap ∗ mHeap physCur slotsCur) finalPost
        (readSpec (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) [])
        hlen_lt hcap_ge8 hcap_max (ReadMaxInvV4_spare_le hrmax_inv hcap_max)
        (List.append_nil acc) hOut
        (hCallRead _ _ _) (hReadPre _ _ _ (by omega) (by omega)) (fun r => hReadPost _ _ _ r (by omega) (by omega))
        (fun hle' => Entails.trans (by sep_perm)
          (hDone cap physCur slotsCur ptr hcap_ge8 hcap_max hle'
            hptr_ne0 hptr_al hptr_va hptr_64 (by omega) hphys_le (by omega) hslots_le))
        (fun _ _ _ _ hlt => by simp at hlt))
  | succ m ih =>
    intro fuel cap physCur slotsCur ptr readMax acc rem outRes
      hmeas hle hcap_ge8 hcap_max hrmax_inv hptr_ne0 hptr_al hptr_va hptr_64
      hacc_rem hpow hphys hphys_le hslots hslots_le hOut
    -- Block 11: load `ptr`, compare `acc.length == cap`
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 11
      [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 readMax,
       .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
      (default_read_to_end_l2.blocks[11]) rfl _ ?_
    refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
    dsimp only [ptsToU64]
    refine Entails.trans (by sep_perm)
      (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 0 _ _ _ _
        (vecPtr + 8#64) .full (leBytes64 ptr) ?_ (by simp [leBytes64]) ?_)
    · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [↓reduceDIte]
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [decode_leBytes64, ↓reduceDIte]
    by_cases hfull : acc.length = cap
    · -- Buffer full (`acc.length = cap`): grow via Block 18 → Block 19 → Block 13!
      have hcap_le_orig : cap ≤ origStdin.length := by
        have := congrArg List.length hacc_rem
        rw [List.length_append] at this
        omega
      cases fuel with
      | zero => simp at hpow; omega
      | succ fuel' =>
        simp only [hfull, beq_self_eq_true, ↓reduceIte]
        have hcap_le_max : cap ≤ Pure.MAX_STDIN_LEN := Nat.le_trans hcap_le_orig horig_max
        let newCap := Pure.defaultReadGrowCap cap
        have hnew_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
          Pure.defaultReadGrowCap_le_max_malloc_req hcap_le_orig horig_max
        have hnew_gt : cap < newCap := Pure.defaultReadGrowCap_gt cap
        have hnew_ge8 : 8 ≤ newCap := by omega
        have ⟨hphys_cost, hphys_next⟩ := Pure.growLoopPhysNeed_step_slack hcap_le_orig hphys
        have ⟨hslots_cost, hslots_next⟩ := Pure.growLoopSlotsNeed_step_slack hcap_le_orig hslots
        have hpow_next : origStdin.length < newCap * 2 ^ fuel' :=
          Pure.defaultReadGrowCap_fuel_step hpow
        -- Block 18: compute `newCap`, call `finish_grow`, load tag (`0#64`) → Block 19
        refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 18
          [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
           .int .w64 readMax, .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)]
          (default_read_to_end_l2.blocks[18]) rfl _ ?_
        refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
        have ⟨hFgArgs, hFgKeep⟩ :=
          blk18_pure_summary envCtx.symAddr ab cfg.tlsBase vecPtr ptr readMax cap cap hcap_le_max
        have hFgPre' :
            (outRes ∗ ptsTo ptr .full acc ∗ mBlock ptr cap ∗ mHeap physCur slotsCur) ⊢
            (fgSpec ptr acc cap physCur slotsCur).pre
              [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
               .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64] :=
          Entails.trans (sepConj_mono_left _ hOut)
            (hFgPre ptr acc cap physCur slotsCur hfull hcap_ge8 hcap_le_max hptr_ne0
              hphys_cost hslots_cost)
        rw [Nat.sub_self, ptsToUninit_zero]
        refine wpOps_cons_call_erased_frame
          (args := [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64])
          (Frame := ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
            ptsTo (ab 0) .full (leBytes64 0#64) ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 0#64) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗
            ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
            ptsTo (vecPtr + 8#64) .full (leBytes64 ptr) ∗
            ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
            stdinStream rem)
          hFgArgs (hCallFg ptr acc cap physCur slotsCur)
          (Entails.trans (by simp only [emp_sepConj]; sep_perm)
            (sepConj_mono_left _ hFgPre')) ?_
        intro fgRets
        refine Entails.trans (sepConj_mono_right _
          (hFgPost ptr acc cap physCur slotsCur fgRets hfull hcap_ge8 hcap_le_max hptr_ne0
            hphys_cost hslots_cost)) ?_
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
        refine sepExists_elim fun newPtr => ?_
        refine frame_pure_elim fun ⟨hFgRet, hnew_ne0, hnew_al, hnew_va, hnew_64⟩ => ?_
        subst hFgRet
        refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
        dsimp only [ptsToU64]
        refine Entails.trans (by sep_perm)
          (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 0 _ _ _ _
            (ab 0 + 24#64) .full (leBytes64 0#64) ?_ (by simp [leBytes64]) ?_)
        · dsimp only [evalPureOps, evalCorePureOp, Val.as64,
            envGetList, envGet, List.nil_append,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rfl
        refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
        have hTerm18 := blk18_post_term envCtx.symAddr ab cfg.tlsBase _
          vecPtr (BitVec.ofNat 64 newCap) readMax (BitVec.ofNat 64 cap) hFgKeep
        dsimp only at hTerm18
        rw [hTerm18.1, hTerm18.2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 19: load `newPtr` from `ab 0 + 32`, update `vec.cap := newCap` and `vec.ptr := newPtr`, br 13
        refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 19
          [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 newCap), .int .w64 readMax,
           .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 cap)]
          (default_read_to_end_l2.blocks[19]) rfl _ ?_
        refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
        refine Entails.trans (by sep_perm)
          (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 0 _ _ _ _
            (ab 0 + 32#64) .full (leBytes64 newPtr) ?_ (by simp [leBytes64]) ?_)
        · dsimp only [evalPureOps, evalCorePureOp, Val.as64,
            envGetList, envGet, List.reverse, List.reverseAux,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rfl
        refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
        refine Entails.trans (by sep_perm)
          (wpOps_cons_store_full_erased_val envCtx cfg ab (fun out _ => onExit out) .w64 9 8 _ _ _ _
            vecPtr (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 (BitVec.ofNat 64 newCap))
            ?_ (by simp [leBytes64]) ?_ ?_)
        · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
            envGetList, envGet, List.map, List.reverse, List.reverseAux,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
            envGetList, envGet, List.map, List.reverse, List.reverseAux,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.encodeLE]
        refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
        refine Entails.trans (by sep_perm)
          (wpOps_cons_store_full_erased_val envCtx cfg ab (fun out _ => onExit out) .w64 0 4 _ _ _ _
            (vecPtr + 8#64) (leBytes64 ptr) (leBytes64 newPtr)
            ?_ (by simp [leBytes64]) ?_ ?_)
        · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
            envGetList, envGet, List.map, List.reverse, List.reverseAux,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          simp only [↓reduceDIte]
        · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
            envGetList, envGet, List.map, List.reverse, List.reverseAux,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.encodeLE]
          simp only [decode_leBytes64]
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
        dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
          envGetList, envGet, List.map, List.reverse, List.reverseAux,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        simp only [decode_leBytes64, ↓reduceDIte, BitVec.zero_or]
        -- Now at Block 13 with `newCap > acc.length` and `fuel' < fuel`!
        let outRes' : SepProp :=
          ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 32#64) .full newPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 newCap)
        have hOut' : outRes' ⊢ |==> ptsToUninit (ab 0 + 24#64) 24 := by
          dsimp only [outRes']
          have h32 : (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
          have h40 : (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; rfl
          rw [← h32, ← h40]
          exact reunite_out24_bupd (ab 0 + 24#64) 0#64 newPtr (BitVec.ofNat 64 newCap)
        let physNext := physCur - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap
        let slotsNext := slotsCur - Mallocng.Pure.reallocSlotsCost newCap
        have hphysNext_le : physNext ≤ physStart := by
          have href : Mallocng.Pure.freePhysRefund cap ≤ Mallocng.Pure.reallocPhysCost newCap :=
            Mallocng.Pure.freePhysRefund_le_mallocPhysCost (Nat.le_of_lt hnew_gt)
          dsimp only [physNext, newCap] at href hphys_cost ⊢
          omega
        have hslotsNext_le : slotsNext ≤ slotsStart := by omega
        have hBlk13 :=
          dr_blk13_wp onExit envCtx cfg ab vecPtr newPtr readMax newCap origStdin acc rem
            outRes' (mBlock newPtr newCap ∗ mHeap physNext slotsNext) finalPost
            (readSpec (newPtr + BitVec.ofNat 64 acc.length) (newCap - acc.length) rem)
            (by omega) hnew_ge8 hnew_max (ReadMaxInvV4_after_grow hrmax_inv hnew_max acc.length)
            hacc_rem hOut'
            (hCallRead _ _ _) (hReadPre _ _ _ (by omega) (by omega)) (fun r => hReadPost _ _ _ r (by omega) (by omega))
            (fun hle' => Entails.trans (by sep_perm)
              (hDone newCap physNext slotsNext newPtr hnew_ge8 hnew_max hle'
                hnew_ne0 hnew_al hnew_va hnew_64
                (Nat.le_trans (Nat.le_add_left _ _) hphys_next) hphysNext_le
                (Nat.le_trans (Nat.le_add_left _ _) hslots_next) hslotsNext_le))
            (fun acc' rem' hle' hacc'_rem hrem'_lt =>
              Entails.trans (by sep_perm)
                (ih fuel' newCap physNext slotsNext newPtr 0xffffffffffffffff#64 acc' rem' outRes'
                  (by omega) hle' hnew_ge8 hnew_max (Or.inr rfl)
                  hnew_ne0 hnew_al hnew_va hnew_64 hacc'_rem hpow_next
                  hphys_next hphysNext_le hslots_next hslotsNext_le hOut'))
        have hlen_bv : BitVec.ofNat 64 cap = BitVec.ofNat 64 acc.length := by rw [hfull]
        rw [hlen_bv]
        refine Entails.trans ?_ hBlk13
        dsimp only [outRes', ptsToU64, newCap, physNext, slotsNext]
        sep_perm
    · -- Spare room (`acc.length < cap`): Block 12 → Block 13!
      have hlen_lt : acc.length < cap := by omega
      have hne : (BitVec.ofNat 64 acc.length == BitVec.ofNat 64 cap) = false := by
        have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
        rw [beq_eq_false_iff_ne]
        intro hbv
        have ht := congrArg BitVec.toNat hbv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht
        omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 12
        [.int .w64 vecPtr, .int .w64 ptr, .int .w64 readMax,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 acc.length)]
        (default_read_to_end_l2.blocks[12]) rfl _ ?_
      refine Entails.trans (by sep_perm)
        (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 5 _ _ _ _
          vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ?_ (by simp [leBytes64]) ?_)
      · dsimp only [Val.as64, envGet, List.reverse, List.reverseAux,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
      dsimp only [envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [decode_leBytes64]
      refine Entails.trans (by dsimp only [ptsToU64]; sep_perm)
        (dr_blk13_wp onExit envCtx cfg ab vecPtr ptr readMax cap origStdin acc rem
          outRes (mBlock ptr cap ∗ mHeap physCur slotsCur) finalPost
          (readSpec (ptr + BitVec.ofNat 64 acc.length) (cap - acc.length) rem)
          hlen_lt hcap_ge8 hcap_max (ReadMaxInvV4_spare_le hrmax_inv hcap_max)
          hacc_rem hOut
          (hCallRead _ _ _) (hReadPre _ _ _ (by omega) (by omega)) (fun r => hReadPost _ _ _ r (by omega) (by omega))
          (fun hle' => Entails.trans (by sep_perm)
            (hDone cap physCur slotsCur ptr hcap_ge8 hcap_max hle'
              hptr_ne0 hptr_al hptr_va hptr_64 (by omega) hphys_le (by omega) hslots_le))
          (fun acc' rem' hle' hacc'_rem hrem'_lt =>
            Entails.trans (by sep_perm)
              (ih fuel cap physCur slotsCur ptr 0xffffffffffffffff#64 acc' rem' outRes
                (by omega) hle' hcap_ge8 hcap_max (Or.inr rfl)
                hptr_ne0 hptr_al hptr_va hptr_64 hacc'_rem hpow
                hphys hphys_le hslots hslots_le hOut)))

/-! ## 5. Top-Level Entry `default_read_to_end_v4_wp` -/

/-- Reusable V4 WP proof for `std::io::default_read_to_end::<Stdin>` (`default_read_to_end_l2`),
    handling both EOF (`origStdin = []`) and non-empty `origStdin` (`≤ Pure.MAX_STDIN_LEN`). -/
theorem default_read_to_end_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (mBlock : BitVec 64 → Nat → SepProp) (mHeap : Nat → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (origStdin : List (BitVec 8))
    (physAvail slotsAvail : Nat) (finalPost : SepProp)
    (horig_max : origStdin.length ≤ Pure.MAX_STDIN_LEN)
    (hphys_bud : Pure.stdinReadPhysBudget origStdin.length ≤ physAvail)
    (hslots_bud : Pure.stdinReadSlotsBudget ≤ slotsAvail)
    -- `small_probe_read` (`sym 0`, `ccId_gpr 1 2`)
    (probeEofSpec probeNeSpec : V4CallSpec SepProp)
    (hCallProbeEof : origStdin = [] → envCtx.calls 0 (ccId_gpr 1 2) probeEofSpec)
    (hProbeEofPre : origStdin = [] →
      (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream []) ⊢
      probeEofSpec.pre [.int .w64 vecPtr])
    (hProbeEofPost : origStdin = [] → ∀ rets,
      probeEofSpec.post [.int .w64 vecPtr] rets ⊢
        ⌜rets = [.int .w64 0#64, .int .w64 0#64]⌝ ∗
        ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream [])
    (hDoneEof : origStdin = [] →
      (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream [] ∗ mHeap physAvail slotsAvail) ⊢
      finalPost)
    (hCallProbeNe : origStdin ≠ [] → envCtx.calls 0 (ccId_gpr 1 2) probeNeSpec)
    (hProbeNePre : origStdin ≠ [] →
      (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
       ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ stdinStream origStdin ∗ mHeap physAvail slotsAvail) ⊢
      probeNeSpec.pre [.int .w64 vecPtr])
    (hProbeNePost : origStdin ≠ [] → ∀ rets,
      let chunk := origStdin.take 32
      let n0 := chunk.length
      let cap0 := Pure.rawVecGrowCap 0 n0
      probeNeSpec.post [.int .w64 vecPtr] rets ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0)] ∧
            newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧ newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
          ptsTo newPtr .full chunk ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
          mBlock newPtr cap0 ∗
          stdinStream (origStdin.drop 32) ∗
          mHeap (physAvail - Mallocng.Pure.mallocPhysCost cap0)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0))
    -- `read` (`sym 1`, `ccId_gpr 3 1`)
    (readSpec : BitVec 64 → Nat → List (BitVec 8) → V4CallSpec SepProp)
    (hCallRead : ∀ buf spare rem, envCtx.calls 1 (ccId_gpr 3 1) (readSpec buf spare rem))
    (hReadPre : ∀ buf spare rem,
      0 < spare → spare ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      (ptsToUninit buf spare ∗ stdinStream rem) ⊢
        (readSpec buf spare rem).pre [.int .w64 0#64, .int .w64 buf, .int .w64 (BitVec.ofNat 64 spare)])
    (hReadPost : ∀ buf spare rem rets,
      0 < spare → spare ≤ Mallocng.Pure.MAX_MALLOC_REQ →
      let nMax := min spare MAX_RW_COUNT
      let got := rem.take nMax
      (readSpec buf spare rem).post
          [.int .w64 0#64, .int .w64 buf, .int .w64 (BitVec.ofNat 64 spare)] rets ⊢
        ⌜rets = [.int .w64 (BitVec.ofNat 64 got.length)]⌝ ∗
        ptsTo buf .full got ∗
        ptsToUninit (buf + BitVec.ofNat 64 got.length) (spare - got.length) ∗
        stdinStream (rem.drop nMax))
    -- `finish_grow` (`sym 2`, `ccId_gpr 6 0`)
    (fgSpec : BitVec 64 → List (BitVec 8) → Nat → Nat → Nat → V4CallSpec SepProp)
    (hCallFg : ∀ oldPtr bs cap pAvail sAvail,
      envCtx.calls 2 (ccId_gpr 6 0) (fgSpec oldPtr bs cap pAvail sAvail))
    (hFgPre : ∀ oldPtr bs cap pAvail sAvail,
      let newCap := Pure.defaultReadGrowCap cap
      bs.length = cap → 8 ≤ cap → cap ≤ Pure.MAX_STDIN_LEN →
      oldPtr ≠ 0#64 →
      Mallocng.Pure.reallocPhysCost newCap ≤ pAvail →
      Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail →
      ((|==> ptsToUninit (ab 0 + 24#64) 24) ∗
       ptsTo oldPtr .full bs ∗ mBlock oldPtr cap ∗ mHeap pAvail sAvail) ⊢
      (fgSpec oldPtr bs cap pAvail sAvail).pre
        [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 oldPtr,
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64])
    (hFgPost : ∀ oldPtr bs cap pAvail sAvail rets,
      let newCap := Pure.defaultReadGrowCap cap
      bs.length = cap → 8 ≤ cap → cap ≤ Pure.MAX_STDIN_LEN →
      oldPtr ≠ 0#64 →
      Mallocng.Pure.reallocPhysCost newCap ≤ pAvail →
      Mallocng.Pure.reallocSlotsCost newCap ≤ sAvail →
      (fgSpec oldPtr bs cap pAvail sAvail).post
          [.int .w64 (ab 0 + 24#64), .int .w64 (BitVec.ofNat 64 cap), .int .w64 oldPtr,
           .int .w64 (BitVec.ofNat 64 newCap), .int .w64 1#64, .int .w64 1#64] rets ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [] ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 32#64) .full newPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
          mBlock newPtr newCap ∗
          mHeap (pAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
            (sAvail - Mallocng.Pure.reallocSlotsCost newCap))
    -- Non-empty postcondition packaging
    (hDoneNe : ∀ (finalCap physFinal slotsFinal : Nat) (finalPtr : BitVec 64),
      8 ≤ finalCap → finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ → origStdin.length ≤ finalCap →
      finalPtr ≠ 0#64 → finalPtr.toNat % 16 = 0 →
      finalPtr.toNat + finalCap ≤ USER_VA_LIMIT → finalPtr.toNat + finalCap ≤ 2 ^ 64 →
      physAvail - Pure.stdinReadPhysBudget origStdin.length ≤ physFinal →
      physFinal ≤ physAvail →
      slotsAvail - Pure.stdinReadSlotsBudget ≤ slotsFinal →
      slotsFinal ≤ slotsAvail →
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
       ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
       ptsTo finalPtr .full origStdin ∗
       ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
       mBlock finalPtr finalCap ∗ stdinStream [] ∗ mHeap physFinal slotsFinal) ⊢ finalPost) :
    (ptsToU64 vecPtr .full 0#64 ∗
     ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
     stdinStream origStdin ∗
     mHeap physAvail slotsAvail ∗
     allocaRes default_read_to_end_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg default_read_to_end_l2 ab
        (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ finalPost))
        (fun rets => |==> (allocaRes default_read_to_end_l2.allocas ab ∗
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 origStdin.length)]⌝ ∗ finalPost))
        (fun out _ => onExit out) [.int .w64 vecPtr, .int .w64 0#64] := by
  dsimp only [wpFnTerm]
  -- Block 0: load `len=0`, `cap=0`, check `0 != 1` (true) → Block 2
  refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 0
    [.int .w64 vecPtr, .int .w64 0#64] (default_read_to_end_l2.blocks[0]) rfl _ ?_
  refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
  dsimp only [ptsToU64]
  refine Entails.trans (by sep_perm)
    (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 0 _ _ _ _
      (vecPtr + 16#64) .full (leBytes64 0#64) ?_ (by simp [leBytes64]) ?_)
  · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte]
  refine Entails.trans (by sep_perm)
    (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 4 _ _ _ _
      vecPtr .full (leBytes64 0#64) ?_ (by simp [leBytes64]) ?_)
  · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    envGetList, envGet, List.map, List.reverse, List.reverseAux,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [decode_leBytes64, ↓reduceDIte, BitVec.zero_or]
  -- Block 2: `0 - 0 >=u 32` is false → Block 3
  refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 2
    [.int .w64 vecPtr, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
    (default_read_to_end_l2.blocks[2]) rfl _ ?_
  refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
    envGetList, envGet, List.map, List.reverse, List.reverseAux,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [↓reduceDIte]
  -- Block 3: call `small_probe_read(vecPtr)`
  refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 3
    [.int .w64 vecPtr, .int .w64 8192#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
    (default_read_to_end_l2.blocks[3]) rfl _ ?_
  refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
  by_cases horig_nil : origStdin = []
  · -- EOF case: `origStdin = []`
    subst horig_nil
    have hPreEof' := hProbeEofPre rfl
    dsimp only [ptsToU64] at hPreEof'
    refine wpOps_cons_call_erased_frame
      (args := [.int .w64 vecPtr])
      (Frame := mHeap physAvail slotsAvail ∗ allocaRes default_read_to_end_l2.allocas ab)
      ?_ (hCallProbeEof rfl)
      (Entails.trans (by sep_perm) (sepConj_mono_left _ hPreEof')) ?_
    · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [↓reduceDIte, BitVec.zero_or]
    intro probeRets
    refine Entails.trans (sepConj_mono_right _ (hProbeEofPost rfl probeRets)) ?_
    refine frame_pure_elim fun hProbeRet => ?_
    subst hProbeRet
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.reverse, List.reverseAux, List.cons_append, List.nil_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte, BitVec.zero_or]
    -- Block 4: `0 == 0` is true → Block 7 → Block 20
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 4
      [.int .w64 vecPtr, .int .w64 0#64, .int .w64 8192#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
      (default_read_to_end_l2.blocks[4]) rfl _ ?_
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte]
    -- Block 7 → Block 20
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 7
      [.int .w64 0#64] (default_read_to_end_l2.blocks[7]) rfl _ ?_
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine dr_blk20_wp onExit envCtx cfg ab 0#64 _ _ ?_
    have hStep := sepConj_mono_left (allocaRes default_read_to_end_l2.allocas ab) (hDoneEof rfl)
    exact Entails.trans (by sep_perm) (Entails.trans hStep (Entails.trans (by sep_perm) (bupd_intro _)))
  · -- Non-empty case: `origStdin ≠ []`
    let chunk := origStdin.take 32
    let n0 := chunk.length
    let cap0 := Pure.rawVecGrowCap 0 n0
    have ⟨hn0_ge1, hn0_le32⟩ : 1 ≤ n0 ∧ n0 ≤ 32 := by
      dsimp only [n0, chunk]
      simp only [List.length_take]
      cases origStdin with
      | nil => exact absurd rfl horig_nil
      | cons _ tl => simp only [List.length_cons]; omega
    have hcap0_ge8 : 8 ≤ cap0 := Pure.rawVecGrowCap_ge_eight 0 n0
    have hcap0_le32 : cap0 ≤ 32 :=
      Pure.rawVecGrowCap_le_of_bounds hn0_le32 (by omega) (by omega)
    have hcap0_max : cap0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
      have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
    have ⟨hbud_phys, hbud_slots⟩ :=
      Pure.stdin_probe_and_loop_budget (L := origStdin.length) hn0_ge1 hn0_le32
    have hn0_ne0 : (BitVec.ofNat 64 n0 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n0 < 2 ^ 64)] at ht
      change n0 = 0 at ht
      omega
    have hcap0_ne0 : (BitVec.ofNat 64 cap0 != 0#64) = true := by
      rw [bne_iff_ne]
      intro h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap0 < 2 ^ 64)] at ht
      change cap0 = 0 at ht
      omega
    have hPreNe' := hProbeNePre horig_nil
    dsimp only [ptsToU64] at hPreNe'
    refine wpOps_cons_call_erased_frame
      (args := [.int .w64 vecPtr])
      (Frame := allocaRes default_read_to_end_l2.allocas ab)
      ?_ (hCallProbeNe horig_nil)
      (Entails.trans (by sep_perm) (sepConj_mono_left _ hPreNe')) ?_
    · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [↓reduceDIte, BitVec.zero_or]
    intro probeRets
    refine Entails.trans (sepConj_mono_right _ (hProbeNePost horig_nil probeRets)) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
    refine sepExists_elim fun newPtr => ?_
    refine frame_pure_elim fun ⟨hProbeRet, hnew_ne0, hnew_al, hnew_va, hnew_64⟩ => ?_
    subst hProbeRet
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.reverse, List.reverseAux, List.cons_append, List.nil_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte, BitVec.zero_or]
    -- Block 4: `n0 == 0` is false → Block 5
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 4
      [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 n0), .int .w64 8192#64,
       .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
      (default_read_to_end_l2.blocks[4]) rfl _ ?_
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [↓reduceDIte, hn0_ne0, Bool.false_eq_true, ↓reduceIte]
    -- Block 5: initialize scratch slots `[ab 0] = 0`, `[ab 0 + 8] = 0`, `[ab 0 + 16] = 0`,
    -- load `len = n0`, `cap = cap0`, branch to Block 9 or Block 6 → Block 11
    refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 5
      [.int .w64 vecPtr, .int .w64 8192#64, .int .w64 0#64, .int .w64 0#64, .int .w64 0#64]
      (default_read_to_end_l2.blocks[5]) rfl _ ?_
    have hAllEq : allocaRes default_read_to_end_l2.allocas ab =
        (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48) := by
      dsimp only [default_read_to_end_l2, allocaRes, allocaResAux]
      rw [sepConj_emp]
    refine Entails.trans (sepConj_mono_left _ (by rw [hAllEq, split_uninit48_eq (ab 0)]; exact Entails.refl _)) ?_
    refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
    refine Entails.trans (by sep_perm)
      (wpOps_cons_store_uninit_erased_val envCtx cfg ab (fun out _ => onExit out) .w64 0 1 _ _ _ _
        (ab 0) (leBytes64 0#64) ?_ ?_ ?_)
    · dsimp only [evalPureOps, evalCorePureOp, Val.as64,
        envGetList, envGet, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · dsimp only [evalPureOps, evalCorePureOp,
        envGetList, envGet, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.encodeLE]
    refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
    dsimp only [ptsToU64]
    refine Entails.trans (by sep_perm)
      (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 0 _ _ _ _
        (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 n0)) ?_ (by simp [leBytes64]) ?_)
    · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [↓reduceDIte]
    refine Entails.trans (by sep_perm)
      (wpOps_cons_load_erased envCtx cfg ab (fun out _ => onExit out) .w64 8 _ _ _ _
        vecPtr .full (leBytes64 (BitVec.ofNat 64 cap0)) ?_ (by simp [leBytes64]) ?_)
    · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
    refine Entails.trans (by sep_perm)
      (wpOps_cons_store_uninit_erased_val envCtx cfg ab (fun out _ => onExit out) .w64 0 7 _ _ _ _
        (ab 0 + 8#64) (leBytes64 0#64) ?_ ?_ ?_)
    · dsimp only [evalPureOps, evalCorePureOp, Val.as64,
        envGetList, envGet, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rfl
    · dsimp only [evalPureOps, evalCorePureOp,
        envGetList, envGet, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.encodeLE]
    refine wpOps_skipPure_direct (pures := _) (rest := _) rfl ?_
    refine Entails.trans (by sep_perm)
      (wpOps_cons_store_uninit_erased_val envCtx cfg ab (fun out _ => onExit out) .w64 0 10 _ _ _ _
        (ab 0 + 16#64) (leBytes64 0#64) ?_ ?_ ?_)
    · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [↓reduceDIte, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_assoc]
      rfl
    · dsimp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.encodeLE]
    refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
    dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt, Val.asBool,
      envGetList, envGet, List.map, List.reverse, List.reverseAux,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [decode_leBytes64, ↓reduceDIte]
    have hLoop :=
      dr_loop_v4_wp onExit envCtx cfg ab mBlock mHeap vecPtr
        physAvail slotsAvail
        (physAvail - Pure.stdinReadPhysBudget origStdin.length)
        (slotsAvail - Pure.stdinReadSlotsBudget)
        origStdin finalPost horig_max
        readSpec hCallRead hReadPre hReadPost
        fgSpec hCallFg hFgPre hFgPost hDoneNe
        (Pure.STDIN_GROW_FUEL + (origStdin.drop 32).length)
        Pure.STDIN_GROW_FUEL cap0
        (physAvail - Mallocng.Pure.mallocPhysCost cap0)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)
        newPtr 8192#64 chunk (origStdin.drop 32)
        (ptsToUninit (ab 0 + 24#64) 24)
        (Nat.le_refl _)
        (Pure.rawVecGrowCap_ge_req 0 n0) hcap0_ge8 hcap0_max
        (Or.inl ⟨hcap0_le32, rfl⟩)
        hnew_ne0 hnew_al hnew_va hnew_64
        (List.take_append_drop 32 origStdin)
        (Pure.stdin_grow_fuel_init hcap0_ge8 horig_max)
        (by
          dsimp only [cap0, n0, chunk] at hbud_phys ⊢
          change Pure.growLoopPhysNeed Pure.STDIN_GROW_FUEL
            (Pure.rawVecGrowCap 0 (origStdin.take 32).length) origStdin.length +
            (physAvail - Pure.stdinReadPhysBudget origStdin.length) ≤
            physAvail - Mallocng.Pure.mallocPhysCost
              (Pure.rawVecGrowCap 0 (origStdin.take 32).length)
          omega)
        (Nat.sub_le _ _)
        (by
          dsimp only [cap0, n0, chunk] at hbud_slots ⊢
          change Pure.growLoopSlotsNeed Pure.STDIN_GROW_FUEL
            (Pure.rawVecGrowCap 0 (origStdin.take 32).length) origStdin.length +
            (slotsAvail - Pure.stdinReadSlotsBudget) ≤
            slotsAvail - Mallocng.Pure.mallocSlotsCost
              (Pure.rawVecGrowCap 0 (origStdin.take 32).length)
          omega)
        (Nat.sub_le _ _)
        (bupd_intro _)
    by_cases hEq0 : (BitVec.ofNat 64 n0 == BitVec.ofNat 64 cap0) = true
    · simp only [hEq0, ↓reduceIte]
      refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 9
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 8192#64,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0)]
        (default_read_to_end_l2.blocks[9]) rfl _ ?_
      refine wpOps_skipPure_direct (pures := _) (rest := []) rfl ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_
      dsimp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
        envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [↓reduceDIte, hcap0_ne0, ↓reduceIte]
      refine Entails.trans ?_ hLoop
      dsimp only [ptsToU64]; sep_perm
    · simp only [Bool.eq_false_iff.mpr hEq0, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_erased envCtx cfg default_read_to_end_l2 ab _ _ _ 6
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 cap0), .int .w64 8192#64,
         .int .w64 0#64, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n0)]
        (default_read_to_end_l2.blocks[6]) rfl _ ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_
      dsimp only [envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine Entails.trans ?_ hLoop
      dsimp only [ptsToU64]; sep_perm

end VerifiedLibraries.RustStd.Io.DefaultReadToEndV4Wp
