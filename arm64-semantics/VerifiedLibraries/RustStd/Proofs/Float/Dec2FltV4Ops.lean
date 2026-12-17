/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import ProofLib.Arm64.V4.Arm64Raw
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.V4.Tactics hiding val_encodeLE_w8 val_encodeLE_w16 val_encodeLE_w32 val_encodeLE_w64

/-! ## Additional V4 `.erased` WP Combinators (`UMULH`, sliced loads) -/

theorem wpOps_umulh_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (aVar bVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (a b : BitVec 64)
    (hArgs : envGetList env [aVar, bVar] = [.int .w64 a, .int .w64 b])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 10 [aVar, bVar] :: rest) env k :=
  wpOps_cons_umulh_erased hArgs hRest

theorem wpOps_load_u16_at_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (idx : Nat) (v : BitVec 16)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hIdx : idx + 2 ≤ bs.length)
    (hSlice : (bs.drop idx).take 2 = Arm64.leBytes16 v)
    (hRest : (ptsTo base dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    (ptsTo base dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w16 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := arm64V4Arch) hAddr hIdx ?_
  change (ptsTo base dq bs ∗ P) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE .w16 ((bs.drop idx).take 2) :: env) k
  rw [hSlice, val_decodeLE_w16_leBytes16]
  exact hRest

theorem wpOps_load_u64_at_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (idx : Nat) (v : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hIdx : idx + 8 ≤ bs.length)
    (hSlice : (bs.drop idx).take 8 = Arm64.leBytes64 v)
    (hRest : (ptsTo base dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsTo base dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := arm64V4Arch) hAddr hIdx ?_
  change (ptsTo base dq bs ∗ P) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE .w64 ((bs.drop idx).take 8) :: env) k
  rw [hSlice, val_decodeLE_w64_leBytes64]
  exact hRest

theorem wpOps_load_u64_raw_at_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (idx : Nat)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hIdx : idx + 8 ≤ bs.length)
    (hRest : (ptsTo base dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (Arm64.word64OfBytesLE ((bs.drop idx).take 8) 0) :: env) k) :
    (ptsTo base dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := arm64V4Arch) hAddr hIdx ?_
  change (ptsTo base dq bs ∗ P) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE .w64 ((bs.drop idx).take 8) :: env) k
  rw [val_decodeLE_w64_word64OfBytesLE _ (by simp; omega)]
  exact hRest

theorem wpOps_store_u64_at_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (buf : List (BitVec 8)) (idx : Nat) (v : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hVal : envGet env valVar = .int .w64 v)
    (hIdx : idx + 8 ≤ buf.length)
    (hRest : (ptsTo base .full (buf.take idx ++ Arm64.leBytes64 v ++ buf.drop (idx + 8)) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full buf ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_slice_erased (A := arm64V4Arch) hAddr (by change idx + 8 ≤ buf.length; omega) ?_
  change (ptsTo base .full (buf.take idx ++ Val.encodeLE .w64 (envGet env valVar) ++ buf.drop (idx + 8)) ∗ P) ⊢ _
  rw [hVal, val_encodeLE_w64]
  exact hRest

/-! ## V4 Call Specs for `memset` & `memcpy` -/

open VerifiedLibraries.MuslRust AtomSep.ABI.V2

@[expose] def memsetUninitV4Spec : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
      ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [.int .w64 r0] =>
      ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜r0 = dst⌝
    | _, _ => ⌜False⌝

@[expose] def memsetV4Spec (oldBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
      ⌜oldBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full oldBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [.int .w64 r0] =>
      ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜r0 = dst⌝
    | _, _ => ⌜False⌝

@[expose] def memcpyUninitV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
      ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 r0] =>
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
    | _, _ => ⌜False⌝

theorem memsetUninit_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (hOk : AbiCallOk onExit entry ctx memsetUninitSpec .sysv) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) memsetUninitV4Spec) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
    (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

theorem memset_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (oldBs : List (BitVec 8))
    (hOk : AbiCallOk onExit entry ctx (memsetSpec oldBs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memsetV4Spec oldBs)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
    (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

theorem memcpyUninit_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hOk : AbiCallOk onExit entry ctx (memcpyUninitSpec dq srcBs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyUninitV4Spec dq srcBs)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
    (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

private theorem false_sep_elim {R Q : SepProp} : (⌜False⌝ ∗ R) ⊢ Q := by
  apply sepImp_elim; apply AtomSep.pure_elim; intro h; exact False.elim h

theorem wpOps_call_memset_uninit_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (F : SepProp) (dst c n : BitVec 64)
    (hCall : envCtx.calls sym 16 memsetUninitV4Spec)
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 c, .int .w64 n])
    (hVa : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hRest : (ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 dst :: env) k) :
    (ptsToUninit dst n.toNat ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym 16 argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (spec := memsetUninitV4Spec) (F := F) hCall ?_ ?_
  · change (ptsToUninit dst n.toNat ∗ F) ⊢ memsetUninitV4Spec.pre (envGetList env argVars) ∗ F
    rw [hArgs]; dsimp only [memsetUninitV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsToUninit dst n.toNat ∗ F))
      (Entails.trans (sepConj_mono (AtomSep.pure_intro hVa) (Entails.refl _)) (by sep_perm))
  · intro rets
    change (memsetUninitV4Spec.post (envGetList env argVars) rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k
    rw [hArgs]
    rcases rets with _ | ⟨r0, _ | _⟩
    · dsimp only [memsetUninitV4Spec]; exact false_sep_elim
    · cases r0 with
      | int w v =>
        cases w with
        | w64 =>
          dsimp only [memsetUninitV4Spec]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜v = dst⌝ ∗ _) ?_
          apply sepImp_elim; apply AtomSep.pure_elim; rintro rfl; apply sepImp_intro
          exact Entails.trans (by sep_perm) hRest
        | _ => dsimp only [memsetUninitV4Spec]; exact false_sep_elim
      | _ => dsimp only [memsetUninitV4Spec]; exact false_sep_elim
    · simp only [memsetUninitV4Spec]; exact false_sep_elim

theorem wpOps_call_memset_full_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (F : SepProp) (dst c n : BitVec 64) (oldBs : List (BitVec 8))
    (hCall : envCtx.calls sym 16 (memsetV4Spec oldBs))
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 c, .int .w64 n])
    (hLen : oldBs.length = n.toNat) (hVa : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hRest : (ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 dst :: env) k) :
    (ptsTo dst .full oldBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym 16 argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (spec := memsetV4Spec oldBs) (F := F) hCall ?_ ?_
  · change (ptsTo dst .full oldBs ∗ F) ⊢ (memsetV4Spec oldBs).pre (envGetList env argVars) ∗ F
    rw [hArgs]; dsimp only [memsetV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo dst .full oldBs ∗ F))
      (Entails.trans (sepConj_mono (AtomSep.pure_intro (And.intro hLen hVa)) (Entails.refl _)) (by sep_perm))
  · intro rets
    change ((memsetV4Spec oldBs).post (envGetList env argVars) rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k
    rw [hArgs]
    rcases rets with _ | ⟨r0, _ | _⟩
    · dsimp only [memsetV4Spec]; exact false_sep_elim
    · cases r0 with
      | int w v =>
        cases w with
        | w64 =>
          dsimp only [memsetV4Spec]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜v = dst⌝ ∗ _) ?_
          apply sepImp_elim; apply AtomSep.pure_elim; rintro rfl; apply sepImp_intro
          exact Entails.trans (by sep_perm) hRest
        | _ => dsimp only [memsetV4Spec]; exact false_sep_elim
      | _ => dsimp only [memsetV4Spec]; exact false_sep_elim
    · simp only [memsetV4Spec]; exact false_sep_elim

theorem wpOps_call_memcpy_uninit_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (F : SepProp) (dst src n : BitVec 64)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hCall : envCtx.calls sym 16 (memcpyUninitV4Spec dq srcBs))
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 n])
    (hLen : srcBs.length = n.toNat)
    (hDstVa : dst.toNat + n.toNat ≤ 2 ^ 64) (hSrcVa : src.toNat + n.toNat ≤ 2 ^ 64)
    (hRest : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 dst :: env) k) :
    (ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym 16 argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (spec := memcpyUninitV4Spec dq srcBs) (F := F) hCall ?_ ?_
  · change (ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs ∗ F) ⊢
      (memcpyUninitV4Spec dq srcBs).pre (envGetList env argVars) ∗ F
    rw [hArgs]; dsimp only [memcpyUninitV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs ∗ F))
      (Entails.trans (sepConj_mono (AtomSep.pure_intro (And.intro hLen (And.intro hDstVa hSrcVa))) (Entails.refl _)) (by sep_perm))
  · intro rets
    change ((memcpyUninitV4Spec dq srcBs).post (envGetList env argVars) rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k
    rw [hArgs]
    rcases rets with _ | ⟨r0, _ | _⟩
    · dsimp only [memcpyUninitV4Spec]; exact false_sep_elim
    · cases r0 with
      | int w v =>
        cases w with
        | w64 =>
          dsimp only [memcpyUninitV4Spec]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜v = dst⌝ ∗ _) ?_
          apply sepImp_elim; apply AtomSep.pure_elim; rintro rfl; apply sepImp_intro
          exact Entails.trans (by sep_perm) hRest
        | _ => dsimp only [memcpyUninitV4Spec]; exact false_sep_elim
      | _ => dsimp only [memcpyUninitV4Spec]; exact false_sep_elim
    · simp only [memcpyUninitV4Spec]; exact false_sep_elim

/-- `memcpy(dst, src, n)` where `src` holds initialized `prefixBs` followed by `padLen`
    uninitialized trailing padding bytes (materialized inside `Reaches` via `materialize_uninit`). -/
@[expose] def memcpyUninitTrailingPadSpec (prefixBs : List (BitVec 8)) (padLen : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜prefixBs.length + padLen = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 .full prefixBs ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 prefixBs.length) padLen
  post := fun rb rb' =>
    ∃ₛ pad : List (BitVec 8),
      ⌜pad.length = padLen ∧ rb'.x0 = rb.x0⌝ ∗
      ptsTo rb.x0 .full (prefixBs ++ pad) ∗
      ptsTo rb.x1 .full (prefixBs ++ pad)

@[expose] def memcpyUninitTrailingPadV4Spec (prefixBs : List (BitVec 8)) (padLen : Nat) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
      ⌜prefixBs.length + padLen = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧
        src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗
      ptsTo src .full prefixBs ∗
      ptsToUninit (src + BitVec.ofNat 64 prefixBs.length) padLen
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 r0] =>
      ∃ₛ pad : List (BitVec 8),
        ⌜pad.length = padLen ∧ r0 = dst⌝ ∗
        ptsTo dst .full (prefixBs ++ pad) ∗
        ptsTo src .full (prefixBs ++ pad)
    | _, _ => ⌜False⌝

theorem memcpyUninitTrailingPad_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    (prefixBs : List (BitVec 8)) (padLen : Nat)
    (hOk : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit entry ctx (memcpyUninitSpec .full srcBs) .sysv) :
    AbiCallOk onExit entry ctx (memcpyUninitTrailingPadSpec prefixBs padLen) .sysv := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [memcpyUninitTrailingPadSpec]
  refine Reaches.mono_pre
    (P' := ptsToUninit (rb.x1 + BitVec.ofNat 64 prefixBs.length) padLen ∗
      (⌜prefixBs.length + padLen = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
        rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
       ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 .full prefixBs))
    (by sep_perm) ?_
  apply Reaches.materialize_uninit
  intro pad hpad
  refine Reaches.mono_pre
    (P' := ⌜prefixBs.length + padLen = rb.x2.toNat ∧
            rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
            rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
           (ptsTo (rb.x1 + BitVec.ofNat 64 prefixBs.length) .full pad ∗
            ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 .full prefixBs))
    (by sep_perm) ?_
  apply Reaches.pure_left
  rintro ⟨hlen, hdst_va, hsrc_va⟩
  have hlen_app : (prefixBs ++ pad).length = rb.x2.toNat := by
    rw [List.length_append, hpad]; exact hlen
  have hle64 : prefixBs.length + pad.length ≤ 2 ^ 64 := by
    have := rb.x2.isLt; omega
  have hmerge : ptsTo rb.x1 .full prefixBs ∗
      ptsTo (rb.x1 + BitVec.ofNat 64 prefixBs.length) .full pad ⊢
      ptsTo rb.x1 .full (prefixBs ++ pad) := by
    rw [ptsTo_append hle64]; exact Entails.refl _
  have hcall := (AbiCallOk.def_iff.mp (hOk (prefixBs ++ pad))) rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [memcpyUninitSpec]
    refine Entails.trans (by sep_perm : _ ⊢
      emp ∗ (ptsTo rb.x1 .full prefixBs ∗ ptsTo (rb.x1 + BitVec.ofNat 64 prefixBs.length) .full pad) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit rb.x0 rb.x2.toNat)) ?_
    refine Entails.trans
      (sepConj_mono (AtomSep.pure_intro (And.intro hlen_app (And.intro hdst_va hsrc_va)))
        (sepConj_mono hmerge (Entails.refl _)))
      (by sep_perm)
  · intro pc'
    refine sepConj_mono (Entails.refl _) ?_
    apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
    dsimp only [memcpyUninitSpec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗
      (ptsTo rb.x0 .full (prefixBs ++ pad) ∗ ptsTo rb.x1 .full (prefixBs ++ pad))) ?_
    apply sepImp_elim; apply AtomSep.pure_elim; intro hret; apply sepImp_intro
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗
        (ptsTo rb.x0 .full (prefixBs ++ pad) ∗ ptsTo rb.x1 .full (prefixBs ++ pad)))
      (Entails.trans (sepConj_mono (AtomSep.pure_intro (And.intro hpad hret)) (Entails.refl _))
        (by sep_perm))

theorem memcpyUninitTrailingPad_fnSpecAt_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (prefixBs : List (BitVec 8)) (padLen : Nat)
    (hOk : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit entry ctx (memcpyUninitSpec .full srcBs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyUninitTrailingPadV4Spec prefixBs padLen)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
    (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (memcpyUninitTrailingPad_abiCallOk prefixBs padLen hOk)

theorem wpOps_call_memcpy_uninit_pad_erased
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (F : SepProp) (dst src n : BitVec 64)
    (prefixBs : List (BitVec 8)) (padLen : Nat)
    (hCall : envCtx.calls sym 16 (memcpyUninitTrailingPadV4Spec prefixBs padLen))
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 n])
    (hLen : prefixBs.length + padLen = n.toNat)
    (hDstVa : dst.toNat + n.toNat ≤ 2 ^ 64) (hSrcVa : src.toNat + n.toNat ≤ 2 ^ 64)
    (hRest : ∀ pad : List (BitVec 8), pad.length = padLen →
      (ptsTo dst .full (prefixBs ++ pad) ∗ ptsTo src .full (prefixBs ++ pad) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 dst :: env) k) :
    (ptsToUninit dst n.toNat ∗ ptsTo src .full prefixBs ∗
      ptsToUninit (src + BitVec.ofNat 64 prefixBs.length) padLen ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym 16 argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch)
    (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (spec := memcpyUninitTrailingPadV4Spec prefixBs padLen) (F := F) hCall ?_ ?_
  · change (ptsToUninit dst n.toNat ∗ ptsTo src .full prefixBs ∗
      ptsToUninit (src + BitVec.ofNat 64 prefixBs.length) padLen ∗ F) ⊢
      (memcpyUninitTrailingPadV4Spec prefixBs padLen).pre (envGetList env argVars) ∗ F
    rw [hArgs]; dsimp only [memcpyUninitTrailingPadV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsToUninit dst n.toNat ∗
      ptsTo src .full prefixBs ∗ ptsToUninit (src + BitVec.ofNat 64 prefixBs.length) padLen ∗ F))
      (Entails.trans (sepConj_mono (AtomSep.pure_intro (And.intro hLen (And.intro hDstVa hSrcVa)))
        (Entails.refl _)) (by sep_perm))
  · intro rets
    change ((memcpyUninitTrailingPadV4Spec prefixBs padLen).post (envGetList env argVars) rets ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k
    rw [hArgs]
    rcases rets with _ | ⟨r0, _ | _⟩
    · dsimp only [memcpyUninitTrailingPadV4Spec]; exact false_sep_elim
    · cases r0 with
      | int w v =>
        cases w with
        | w64 =>
          dsimp only [memcpyUninitTrailingPadV4Spec]
          apply sepImp_elim; apply sepExists_elim; intro pad; apply sepImp_intro
          refine Entails.trans (by sep_perm : _ ⊢ ⌜pad.length = padLen ∧ v = dst⌝ ∗ _) ?_
          apply sepImp_elim; apply AtomSep.pure_elim; rintro ⟨hpad, rfl⟩; apply sepImp_intro
          exact Entails.trans (by sep_perm) (hRest pad hpad)
        | _ => dsimp only [memcpyUninitTrailingPadV4Spec]; exact false_sep_elim
      | _ => dsimp only [memcpyUninitTrailingPadV4Spec]; exact false_sep_elim
    · simp only [memcpyUninitTrailingPadV4Spec]; exact false_sep_elim

end VerifiedLibraries.RustStd
