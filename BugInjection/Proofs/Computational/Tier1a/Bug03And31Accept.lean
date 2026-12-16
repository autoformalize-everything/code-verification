/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.AllocGrow
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import GeneratedLean.ProtocolAtoms
public import GeneratedLean.VDec.PqxdhAcceptDecomp
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.VDecPatch
import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase

/-!
# VDec 1-Byte-Patch Proofs for `Natural/Bug03` & `Natural/Bug31` (`Bug03And31Accept`)

Both `Natural/Bug03` and `Natural/Bug31` differ from clean
`<Pqxdh as Handshake>::accept` (`pqxdhAcceptAtom`, 1724 B) by a SINGLE byte:
- `Bug03`: byte `41` (`0x80 → 0x00` in `blk_0`: checks `is_canonical(theirIk)`
  instead of `theirEk`).
- `Bug31`: byte `709` (`0x82 → 0x02` in `blk_31`: computes DH4 with `theirIk`
  instead of `theirEk`).

Both atoms are certified against `VDec.Lift.checkFnDecompiled` in milliseconds
via `VDecPatch.checkFnDecompiled_patch_block`, and the terminating `AbiCallOk`
contract reuses `PqxdhAcceptTail` for `B6`, `B9..B30`, `B32`, `B37..B46`, and
`B57..B60` with zero `ProtocolPlacementCore` / `Protocol*Ctx` dependencies.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails SepPersistent SepProp emp ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToUninit ptsTo_append pure_sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.PqxdhAcceptDecomp (
  pqxdhAcceptHints pqxdhAcceptIR pqxdhAcceptMachCFG pqxdhAccept_all64
  pqxdhAccept_blk_0 pqxdhAccept_blk_31 pqxdhAccept_decompiled pqxdhAccept_ir_0
  pqxdhAccept_ir_31
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn VecAppendBudgetOk vecAppendCapAfter vecAppendElementsAtom
  vecAppendElementsSpec vecAppendPhysAfter vecAppendSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeyCalculateAgreementSpec privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractAtom hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt PrivateKeyAt
  PublicKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
  publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  RecipientParamsOwn pqxdhDeriveKeys publicKeyIsCanonicalSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (pqxdhAcceptAtom)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  forget_ptsTo forget_u64 pqxdhAcceptCallees uninit_merge uninit_merge_off
  uninit_split
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open VDec.IR (BasicBlock IRCallSpec IRFn IRReachesExit Val)
open VDec.Lift (FnMachBlock FnMachCFG abiCallSpecSret checkFnDecompiled)
open VerifiedLibraries.Common (edSmul fpInv recoverXEven)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  B31PreState PqxdhMutEnv PqxdhMutReaches forget_ff32 isTailBlock
  isTailBlock_closed merge_sec_32 open_curve_agree_err open_curve_agree_ok
  pack_ff32 pqxdhMutDp pqxdhMutEp pqxdhMutXp pqxdhNo31IR pqxdhPatchAcceptEval
  pqxdhPatchPreDecapsOk pqxdh_forget_dh_err_slots pqxdh_forget_dh_slot
  pqxdh_lift_accept_ok pqxdh_make_callees_ok pqxdh_mut_b15_dh_err
  pqxdh_mut_b32_dh4_err pqxdh_mut_b37_ct_stage pqxdh_mut_b41_to_ret
  pqxdh_mut_b6_not_canonical pqxdh_mut_b9_to_b31 pqxdh_repack_opt_some
  pqxdh_repack_params_outer pqxdh_repack_spk_ik tail_transfer_to_no31
)
open BugInjection.Proofs.Computational.Tier1a.VDecPatch (
  checkFnDecompiled_patch_block deadBlock irReachesExit_bind_map
  irReachesExit_map_fn termSuccs
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Canonical Patched `CodeAtom`s, CFGs, IRs & Certificates -/

/-- Canonical `Natural/Bug03` `Pqxdh::accept` `CodeAtom` (byte 41: `0x80→0x00`). -/
def bug03AcceptAtom : CodeAtom :=
  { id := ⟨"tier1a_canon", 3⟩
    bytes := pqxdhAcceptAtom.bytes.set 41 0x00#8
    relocs := pqxdhAcceptAtom.relocs
    align := pqxdhAcceptAtom.align }

/-- Canonical `Natural/Bug31` `Pqxdh::accept` `CodeAtom` (byte 709: `0x82→0x02`). -/
def bug31AcceptAtom : CodeAtom :=
  { id := ⟨"tier1a_canon", 31⟩
    bytes := pqxdhAcceptAtom.bytes.set 709 0x02#8
    relocs := pqxdhAcceptAtom.relocs
    align := pqxdhAcceptAtom.align }

/-- Patched `blk_0` for `Bug03`: `add x0, x0, #128` (`theirIk`) instead of `#160`. -/
def bug03_blk_0 : FnMachBlock :=
  { pqxdhAccept_blk_0 with
    insts := pqxdhAccept_blk_0.insts.set 10
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 128#12 false } }

/-- Patched `ir_0` for `Bug03`: `0x80#64` instead of `0xa0#64`. -/
def bug03_ir_0 : BasicBlock :=
  { pqxdhAccept_ir_0 with
    ops := pqxdhAccept_ir_0.ops.set 5 (.pure (.const64 0x80#64) []) }

def bug03MachCFG : FnMachCFG :=
  { pqxdhAcceptMachCFG with blocks := pqxdhAcceptMachCFG.blocks.set 0 bug03_blk_0 }

def bug03IR : IRFn :=
  { pqxdhAcceptIR with blocks := pqxdhAcceptIR.blocks.set 0 bug03_ir_0 }

/-- Patched `blk_31` for `Bug31`: `add x1, x20, #128` (`theirIk`) instead of `#160`. -/
def bug31_blk_31 : FnMachBlock :=
  { pqxdhAccept_blk_31 with
    insts := pqxdhAccept_blk_31.insts.set 2
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 128#12 false } }

/-- Patched `ir_31` for `Bug31`: `0x80#64` instead of `0xa0#64`. -/
def bug31_ir_31 : BasicBlock :=
  { pqxdhAccept_ir_31 with
    ops := pqxdhAccept_ir_31.ops.set 2 (.pure (.const64 0x80#64) []) }

def bug31MachCFG : FnMachCFG :=
  { pqxdhAcceptMachCFG with blocks := pqxdhAcceptMachCFG.blocks.set 31 bug31_blk_31 }

def bug31IR : IRFn :=
  { pqxdhAcceptIR with blocks := pqxdhAcceptIR.blocks.set 31 bug31_ir_31 }

/-- Variant selector for the two single-byte `Pqxdh::accept` patches. -/
inductive PatchKind where
  | bug03
  | bug31
  deriving DecidableEq

def PatchKind.checkIk : PatchKind → Bool | .bug03 => true | .bug31 => false
def PatchKind.dh4Ik : PatchKind → Bool | .bug03 => false | .bug31 => true

def PatchKind.atom : PatchKind → CodeAtom
  | .bug03 => bug03AcceptAtom
  | .bug31 => bug31AcceptAtom

def PatchKind.cfg : PatchKind → FnMachCFG
  | .bug03 => bug03MachCFG
  | .bug31 => bug31MachCFG

def PatchKind.ir : PatchKind → IRFn
  | .bug03 => bug03IR
  | .bug31 => bug31IR

private theorem set_getElem?_outside {α : Type} (xs : List α) (idx i : Nat)
    (v : α) (hne : i ≠ idx) : (xs.set idx v)[i]? = xs[i]? :=
  List.getElem?_set_ne (Ne.symm hne)

theorem bug03_decompiled :
    checkFnDecompiled bug03AcceptAtom bug03MachCFG pqxdhAcceptHints bug03IR = true := by
  refine checkFnDecompiled_patch_block 0 0 56 bug03_blk_0 bug03_ir_0
    pqxdhAccept_decompiled rfl (by simp [bug03AcceptAtom]) rfl
    (fun i hi => by
      dsimp only [bug03AcceptAtom]
      exact (set_getElem?_outside _ 41 i 0x00#8 (by omega)).symm)
    (fun mb hmb => by
      have : mb = pqxdhAccept_blk_0 := Option.some.inj (hmb.symm.trans rfl)
      subst this; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem bug31_decompiled :
    checkFnDecompiled bug31AcceptAtom bug31MachCFG pqxdhAcceptHints bug31IR = true := by
  refine checkFnDecompiled_patch_block 31 700 728 bug31_blk_31 bug31_ir_31
    pqxdhAccept_decompiled rfl (by simp [bug31AcceptAtom]) rfl
    (fun i hi => by
      dsimp only [bug31AcceptAtom]
      exact (set_getElem?_outside _ 709 i 0x02#8 (by omega)).symm)
    (fun mb hmb => by
      have : mb = pqxdhAccept_blk_31 := Option.some.inj (hmb.symm.trans rfl)
      subst this; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem PatchKind.decompiled : ∀ k : PatchKind,
    checkFnDecompiled k.atom k.cfg pqxdhAcceptHints k.ir = true
  | .bug03 => bug03_decompiled
  | .bug31 => bug31_decompiled

/-! ## 2. Block-Graph Transfers & Pure Eval Lemmas -/

private theorem no_jump_to_zero_check :
    pqxdhAcceptIR.blocks.zipIdx.all (fun p =>
      (termSuccs p.1.term).all (fun s => s != 0)) = true := by
  decide +kernel

private theorem tail_transfer_to_patch (k : PatchKind)
    {callees : VDec.IR.CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {exitHook : Nat → List Val → SepProp → Prop}
    {bid : Nat} {args : List Val} {P : SepProp}
    (hTail : isTailBlock bid = true)
    (h : IRReachesExit pqxdhAcceptIR callees ab post tailPost exitHook bid args P) :
    IRReachesExit k.ir callees ab post tailPost exitHook bid args P := by
  refine irReachesExit_map_fn (fun b => isTailBlock b = true)
    (by cases k <;> rfl) ?_ isTailBlock_closed hTail h
  intro b hb
  have hne0 : b ≠ 0 := by intro h0; subst h0; simp [isTailBlock] at hb
  have hne31 : b ≠ 31 := by intro h31; subst h31; simp [isTailBlock] at hb
  cases k with
  | bug03 => exact (List.getElem?_set_ne (Ne.symm hne0)).symm
  | bug31 => exact (List.getElem?_set_ne (Ne.symm hne31)).symm

private theorem no31_bind_to_patch (k : PatchKind)
    {callees : VDec.IR.CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {exitHook1 exitHook2 : Nat → List Val → SepProp → Prop}
    (hHook : ∀ bid args P, exitHook1 bid args P →
      IRReachesExit k.ir callees ab post tailPost exitHook2 bid args P)
    {bid : Nat} {args : List Val} {P : SepProp} (hne0 : bid ≠ 0)
    (h : IRReachesExit pqxdhNo31IR callees ab post tailPost exitHook1 bid args P) :
    IRReachesExit k.ir callees ab post tailPost exitHook2 bid args P := by
  have hclean_of : ∀ b blk, pqxdhNo31IR.blocks[b]? = some blk → blk ≠ deadBlock →
      b ≠ 31 ∧ pqxdhAcceptIR.blocks[b]? = some blk := by
    intro b blk hblk hnd
    have hne31 : b ≠ 31 := by
      intro h31; subst h31
      have h31get : pqxdhNo31IR.blocks[31]? = some deadBlock := by
        dsimp only [pqxdhNo31IR]
        rw [List.getElem?_set_self (by decide : 31 < pqxdhAcceptIR.blocks.length)]
      exact hnd (Option.some.inj (hblk.symm.trans h31get))
    exact ⟨hne31, by dsimp only [pqxdhNo31IR] at hblk; rwa [List.getElem?_set_ne (Ne.symm hne31)] at hblk⟩
  refine irReachesExit_bind_map (fun b => b ≠ 0) (by cases k <;> rfl) ?_ ?_ hHook hne0 h
  · intro b blk hb0 hblk hnd
    rcases hclean_of b blk hblk hnd with ⟨hne31, hclean⟩
    cases k with
    | bug03 => dsimp only [PatchKind.ir, bug03IR]; rw [List.getElem?_set_ne (Ne.symm hb0), hclean]
    | bug31 => dsimp only [PatchKind.ir, bug31IR]; rw [List.getElem?_set_ne (Ne.symm hne31), hclean]
  · intro b blk _ hblk hnd b' hsucc
    rcases hclean_of b blk hblk hnd with ⟨_, hclean⟩
    have hmem : (blk, b) ∈ pqxdhAcceptIR.blocks.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simpa using hclean
    have hnz := List.all_eq_true.mp (List.all_eq_true.mp no_jump_to_zero_check (blk, b) hmem) b' hsucc
    simpa [bne_iff_ne] using hnz

private theorem ct_eval_eq (k : PatchKind) {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkSec ctBs secPre : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then theirIk.publicKey else theirEk) = true)
    (hdh1f : ((x25519Ref ourSpkKp.privateKey.bytes
        theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2f : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh3f : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hsec : match ourOpkKp with
      | none =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
      | some opk =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ++
          (x25519Ref opk.privateKey.bytes
            (if k.dh4Ik then theirIk.publicKey else theirEk).bytes).toList ∧
        ((x25519Ref opk.privateKey.bytes
            (if k.dh4Ik then theirIk.publicKey else theirEk).bytes).toList ==
            List.replicate 32 0#8) = false) :
    pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
      theirIk theirEk kpkSec ctBs ourOpkKp =
      match ctBs with
      | [] => .error .noKeyTypeIdentifier
      | b0 :: ctRest =>
        if b0 != 8#8 then .error (.badKeyType b0)
        else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
        else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest)) := by
  unfold pqxdhPatchAcceptEval; dsimp only
  rw [hcan, hdh1f, hdh2f, hdh3f]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases ourOpkKp with
  | none => dsimp only at hsec ⊢; cases ctBs <;> simp [hsec, List.append_assoc]
  | some opk => dsimp only at hsec ⊢; rw [hsec.2]; cases ctBs <;> simp [hsec.1, List.append_assoc]

private theorem preDecapsOk_of_ct (k : PatchKind)
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {ctBs ctRest : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then theirIk.publicKey else theirEk) = true)
    (hdh1f : ((x25519Ref ourSpkKp.privateKey.bytes
        theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2f : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh3f : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh4 : match ourOpkKp with
      | none => True
      | some opk =>
        ((x25519Ref opk.privateKey.bytes
            (if k.dh4Ik then theirIk.publicKey else theirEk).bytes).toList ==
            List.replicate 32 0#8) = false)
    (hct : ctBs = 8#8 :: ctRest) (hct1568 : ctRest.length = 1568) :
    pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp theirIk
      theirEk ctBs ourOpkKp = true := by
  unfold pqxdhPatchPreDecapsOk
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨hcan, beq_eq_false_iff_ne.mp hdh1f⟩,
    beq_eq_false_iff_ne.mp hdh2f⟩, beq_eq_false_iff_ne.mp hdh3f⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ourOpkKp with
    | none => rfl
    | some opk => exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hdh4)
  · rw [hct]; rfl
  · rw [hct, List.length_cons, hct1568]

/-! ## 3. Shared `B1..B30`, Patched `B31..B36` (`DH4`) & `B0..B40` Assembly -/

section PatchPhases

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress}
  {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
  {m : MallocngIface onExit pl} {dp ep xp : IRCallSpec → Prop}
  {post tailPost : List Val → SepProp}
  {exitHook : Nat → List Val → SepProp → Prop}
  {acceptRes : Except SignalProtocolError
    (List (BitVec 8) × ChainKey × List (BitVec 8))}

private theorem ctErrOk_of_match
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    {secPre : List (BitVec 8)}
    (hctEq : acceptRes = match e.ctBs with
      | [] => .error .noKeyTypeIdentifier
      | b0 :: ctRest =>
        if b0 != 8#8 then .error (.badKeyType b0)
        else if e.ctBs.length != 1569 then .error (.badKeyLength e.ctBs.length)
        else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest))) :
    e.ctErrOk :=
  ⟨fun hn => hctEq.trans (by rw [hn]),
   fun b0 r hc hb => hctEq.trans (by rw [hc]; simp [hb]),
   fun r hc hl => hctEq.trans (by
     conv_lhs => rw [hc]
     simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
     rw [← hc]
     have : (e.ctBs.length != 1569) = true := by rw [hc, bne_iff_ne]; exact hl
     rw [this]; rfl)⟩

private abbrev B41Cont (k : PatchKind)
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook) : Prop :=
  ∀ (secBuf ctPtr : BitVec 64) (pa sa : Nat) (secPre ctRest : List (BitVec 8)),
    secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
    e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
    e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
    ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
    (secPre.length = 128 ∨ secPre.length = 160) →
    pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest)) →
    pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik e.ourIk e.ourIdSk e.ourSpkKp
      e.theirIk e.theirEk e.ctBs e.ourOpkKp = true →
    mallocPhysCost 32 ≤ pa → mallocSlotsCost 32 ≤ sa →
    e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32 →
    e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32 →
    PqxdhMutReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
      (e.b41State secBuf ctPtr secPre ctRest pa sa)

/-- Proves `B1..B30` ONCE over `pqxdhNo31IR` (`B1..B5` here, then `B9..B30`
delegated to `PqxdhAcceptTail.pqxdh_mut_b9_to_b31`). -/
private theorem pqxdh_mut_b1_to_b31 (k : PatchKind)
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (hcap : e.secCap = 192)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = true)
    (b31Hook : Nat → List Val → SepProp → Prop)
    (hb31_ok : ∀ opk secBuf pad6,
      e.ourOpkKp = some opk → e.paramsPtr.toNat + 304 ≤ 2 ^ 64 → pad6.length = 6 →
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      (e.dh1 == List.replicate 32 0#8) = false →
      (e.dh2 == List.replicate 32 0#8) = false →
      (e.dh3 == List.replicate 32 0#8) = false →
      b31Hook 31 [.i64 e.paramsPtr, .i64 e.sretPtr]
        (B31PreState e opk secBuf
          (((List.replicate 32 0xff#8 ++ e.dh1) ++ e.dh2) ++ e.dh3) pad6
          (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 -
            mallocPhysCost 32 - mallocPhysCost 32)
          (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 -
            mallocSlotsCost 32 - mallocSlotsCost 32)))
    (hb41 : B41Cont k (F := F) (kyberDecaps := kyberDecaps) e) :
    IRReachesExit pqxdhNo31IR (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost (fun b a P => b31Hook b a P ∨ exitHook b a P)
      1 [.i64 e.paramsPtr, .i64 e.sretPtr]
      (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
        e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap e.physAvail e.slotsAvail) := by
  let liftTail : ∀ {bid args P}, isTailBlock bid = true → PqxdhMutReaches e bid args P →
      IRReachesExit pqxdhNo31IR (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost (fun b a P => b31Hook b a P ∨ exitHook b a P) bid args P :=
    fun ht h => IRReachesExit.mono_exitHook (fun _ _ _ hx => Or.inr hx)
      (tail_transfer_to_no31 ht h)
  dsimp only [PqxdhMutEnv.paramsOwn, RecipientParamsOwn]
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  ir_enter; ir_call rustNoAllocShimSpec; ir_steps
  have h192_le : mallocPhysCost 192 ≤ e.physAvail ∧ mallocSlotsCost 192 ≤ e.slotsAvail := by
    have := e.hpa0; have := e.hsa0
    unfold pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed at *; omega
  ir_call (rdlAllocSpec m.Heap m.Block e.physAvail e.slotsAvail m.mallocStackNeed) with secBuf
  · ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩; ir_steps
    ir_branch hoom
    · exfalso; simp [hsecNe] at hoom
    · set pa1 := e.physAvail - mallocPhysCost 192
      set sa1 := e.slotsAvail - mallocSlotsCost 192
      have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by
        have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
      have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by
        have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
      ir_enter
      ir_sep_apply (uninit_split (e.ab 0) 24 4832 (by decide))
      ir_sep_apply (uninit_split (e.ab 0) 16 8 (by decide))
      ir_sep_apply (uninit_split (e.ab 0 + 24#64) 24 4808 (by decide))
      ir_sep_apply (uninit_split secBuf 32 160 (by decide))
      dsimp only [KeyPairAt, IdentityKeyAt]; ir_pure_left _
      simp only [BitVec.add_assoc]; ir_steps
      ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
        (e.ab 0 + 24#64) (e.paramsPtr + 0x60#64) (e.paramsPtr + 0x80#64)
        e.dqP e.dqP e.ourSpkKp.privateKey e.theirIk.publicKey pa1 sa1))
      · have hdh1_len : e.dh1.length = 32 := (x25519Ref _ _).toList_length
        by_cases hdh1z : (e.dh1 == List.replicate 32 0#8) = true
        · ir_sep_apply (open_curve_agree_err hdh1z)
          ir_exists pad15; ir_pure_left hpad15; ir_steps
          ir_branch heq1
          · ir_sep_apply (pqxdh_forget_dh_err_slots (e.ab 0) 32#64 pad15)
            ir_sep_apply (forget_ff32 secBuf)
            ir_sep_apply (uninit_merge secBuf 32 160 (by decide))
            ir_sep_apply (pqxdh_repack_spk_ik e.paramsPtr e.dqP e.ourSpkKp e.theirIk hpar304)
            ir_sep_apply (pqxdh_repack_params_outer m.Block e.paramsPtr e.ctBoxPtr e.dqP
              e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec
              pad6 e.ourOpkKp e.selfSess hpar304 hpad6)
            have heval : acceptRes = .error .invalidKeyAgreement :=
              hres.trans (by unfold pqxdhPatchAcceptEval; dsimp only; rw [hcan, hdh1z]; rfl)
            exact IRReachesExit.conseq
              (by rw [hcap]; simp only [show BitVec.zeroExtend 64 192#32 = 192#64 from rfl]
                  sep_frame)
              (liftTail (by decide) (pqxdh_mut_b15_dh_err e (by simp [hpad15]) hsecNe heval
                (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)))
          · exfalso; revert heq1; decide
        · have hdh1f : (e.dh1 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh1z
          ir_sep_apply (open_curve_agree_ok hdh1f)
          ir_exists dh1Buf; ir_pure_left ⟨hdh1Ne, hdh1Bnd⟩; ir_steps
          ir_branch heq1
          · exfalso; revert heq1; decide
          · ir_enter
            ir_branch hcs1
            · exfalso; revert hcs1; decide
            · ir_enter
              ir_branch hdh1z'
              · exfalso; simp at hdh1z'
              · ir_enter
                ir_sep_apply (uninit_split (secBuf + 32#64) 32 128 (by decide))
                simp only [BitVec.add_assoc]
                ir_call (memcpyUninitSpec .full e.dh1)
                · ir_pure_left _; ir_steps
                  ir_sep_apply (forget_ptsTo dh1Buf e.dh1 32 hdh1_len)
                  set pa2 := pa1 - mallocPhysCost 32
                  set sa2 := sa1 - mallocSlotsCost 32
                  ir_call (freeBlockNoRefundSpec m.Heap m.Block dh1Buf 32 pa2 sa2 m.freeStackNeed)
                  · ir_steps
                    ir_sep_apply (pack_ff32 secBuf)
                    ir_sep_apply (merge_sec_32 secBuf (List.replicate 32 0xff#8) e.dh1
                      (by decide) hdh1_len)
                    ir_sep_apply (pqxdh_forget_dh_slot (e.ab 0) dh1Buf)
                    dsimp only [IdentityKeyPairAt, IdentityKeyAt]; ir_pure_left _
                    set secInit := List.replicate 32 0xff#8 ++ e.dh1
                    have hinit64 : secInit.length = 64 := by simp [secInit, hdh1_len]
                    have hct_of : (e.dh2 == List.replicate 32 0#8) = false →
                        (e.dh3 == List.replicate 32 0#8) = false → e.ourOpkKp = none →
                        acceptRes = match e.ctBs with
                          | [] => .error .noKeyTypeIdentifier
                          | b0 :: ctRest =>
                            if b0 != 8#8 then .error (.badKeyType b0)
                            else if e.ctBs.length != 1569 then .error (.badKeyLength e.ctBs.length)
                            else .ok (pqxdhDeriveKeys F
                              (((secInit ++ e.dh2) ++ e.dh3) ++ kyberDecaps e.kpkSec ctRest)) :=
                      fun h2 h3 hopk => hres.trans (ct_eval_eq k hcan hdh1f h2 h3
                        (by rw [hopk]))
                    have hb9 := pqxdh_mut_b9_to_b31 e (secBuf := secBuf) (secInit := secInit)
                      (pad6 := pad6) (pa2 := pa2) (sa2 := sa2) hpar304 hpad6 hsecNe
                      (by rw [hcap]; simpa using hsecBnd) (by omega)
                      (Nat.le_refl _) (Nat.le_refl _)
                      (fun h2 => hres.trans (by
                        unfold pqxdhPatchAcceptEval; dsimp only; rw [hcan, hdh1f, h2]; rfl))
                      (fun h2 h3 => hres.trans (by
                        unfold pqxdhPatchAcceptEval; dsimp only; rw [hcan, hdh1f, h2, h3]; rfl))
                      (fun h2 h3 hopk => ctErrOk_of_match e (hct_of h2 h3 hopk))
                      b31Hook
                      (fun opk hopk h2 h3 =>
                        hb31_ok opk secBuf pad6 hopk hpar304 hpad6 hsecNe
                          (by simpa using hsecBnd) hdh1f h2 h3)
                      (fun h2 h3 hopk ctPtr ctRest hct hct1568 hctBox16 hctNe hctBnd => by
                        have hlen128 : ((secInit ++ e.dh2) ++ e.dh3).length = 128 := by
                          simp [hinit64, (x25519Ref _ _).toList_length]
                        exact hb41 secBuf ctPtr (pa2 - mallocPhysCost 32 - mallocPhysCost 32)
                          (sa2 - mallocSlotsCost 32 - mallocSlotsCost 32)
                          ((secInit ++ e.dh2) ++ e.dh3) ctRest hsecNe (by simpa using hsecBnd)
                          hct hct1568 hctBox16 hctNe hctBnd (Or.inl hlen128)
                          (by have hc := hres.symm.trans (hct_of h2 h3 hopk)
                              conv_rhs at hc => rw [hct]
                              simpa [hct1568] using hc)
                          (preDecapsOk_of_ct k hcan hdh1f h2 h3 (by rw [hopk]; trivial) hct hct1568)
                          (by have := e.hpa0; dsimp only [pa2, pa1]; unfold pqxdhAcceptPhysNeed at *; omega)
                          (by have := e.hsa0; dsimp only [sa2, sa1]; unfold pqxdhAcceptSlotsNeed at *; omega)
                          (by have := e.hpa0; dsimp only [pa2, pa1]; unfold pqxdhAcceptPhysNeed at *; omega)
                          (by have := e.hsa0; dsimp only [sa2, sa1]; unfold pqxdhAcceptSlotsNeed at *; omega))
                    rw [hcap, hinit64] at hb9
                    exact IRReachesExit.conseq
                      (by dsimp only [PqxdhMutEnv.unpackedParams]
                          simp only [show BitVec.zeroExtend 64 192#32 = 192#64 from rfl]
                          sep_frame)
                      hb9
                · exact ⟨by rw [hdh1_len]; rfl, by bv_omega, by simpa using hdh1Bnd⟩
      · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa1_32, hsa1_32⟩
  · exact ⟨by decide, by decide, by decide, by decide, h192_le.1, h192_le.2⟩

private theorem pqxdh_patch_b35_to_b41 (k : PatchKind)
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (hcap : e.secCap = 192)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (opk : KeyPair) (dh4Pk : PublicKey) (secBuf dh4Buf : BitVec 64)
    (sec128 : List (BitVec 8)) (pa4 sa4 : Nat)
    (hopk : e.ourOpkKp = some opk)
    (hdh4Pk : dh4Pk = if k.dh4Ik then e.theirIk.publicKey else e.theirEk)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hdh4Ne : dh4Buf ≠ 0#64) (hdh4Bnd : dh4Buf.toNat + 32 ≤ 2 ^ 64)
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = true)
    (hdh1f : (e.dh1 == List.replicate 32 0#8) = false)
    (hdh2f : (e.dh2 == List.replicate 32 0#8) = false)
    (hdh3f : (e.dh3 == List.replicate 32 0#8) = false)
    (hdh4f : ((x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList ==
      List.replicate 32 0#8) = false)
    (hsec128_eq : sec128 = List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3)
    (hsec128_len : sec128.length = 128)
    (hpa4_eq : pa4 = e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 -
      mallocPhysCost 32 - mallocPhysCost 32)
    (hsa4_eq : sa4 = e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 -
      mallocSlotsCost 32 - mallocSlotsCost 32)
    (hb41 : B41Cont k (F := F) (kyberDecaps := kyberDecaps) e) :
    let dh4 := (x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList
    IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost exitHook 35
      [.i64 dh4Buf, .i64 32#64, .i64 e.paramsPtr, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
        ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full 128#64 ∗
        ptsToU64 (e.ab 0 + 24#64) .full 0#64 ∗
        ptsToU64 (e.ab 0 + 32#64) .full dh4Buf ∗
        ptsToU64 (e.ab 0 + 40#64) .full 32#64 ∗
        ptsToUninit (e.ab 0 + 48#64) 4808 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
        ptsTo dh4Buf .full dh4 ∗ m.Block dh4Buf 32 ∗
        e.paramsOwn ∗ e.ctBoxOwn ∗
        m.Heap (pa4 - mallocPhysCost 32) (sa4 - mallocSlotsCost 32)) := by
  intro dh4
  set pa5 := pa4 - mallocPhysCost 32
  set sa5 := sa4 - mallocSlotsCost 32
  have hdh4_len : dh4.length = 32 := (x25519Ref _ _).toList_length
  refine no31_bind_to_patch k (fun _ _ _ hx => IRReachesExit.exit_hook hx) (by decide) ?_
  ir_enter
  have hpackVec :
      (ptsToU64 (e.ab 0) .full 192#64 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full 128#64 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192) ⊢
      RustVecU8CapOwn m.Block (e.ab 0) .full 192 sec128 := by
    dsimp only [RustVecU8CapOwn]
    refine Entails.trans ?_ (sepExists_intro _ secBuf)
    simp only [hsec128_len, show ¬(192 = 0) by decide, ↓reduceIte]
    exact pure_sepConj_intro_left
      ⟨by simpa using e.ab0_bnd 0 24 (by decide), by decide, by decide, hsecNe, hsecBnd⟩
      (by sep_frame)
  ir_sep_apply hpackVec
  ir_call (vecAppendElementsSpec m.Heap m.Block (e.ab 0) dh4Buf .full 192 sec128 dh4 pa5 sa5
    (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))
  · simp only [vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter,
      hsec128_len, hdh4_len, show 128 + 32 ≤ 192 by decide, ↓reduceIte]
    ir_steps
    ir_branch hdh4z'
    · exfalso; simp at hdh4z'
    · ir_enter; ir_sep_apply (forget_ptsTo dh4Buf dh4 32 hdh4_len)
      ir_call (freeBlockNoRefundSpec m.Heap m.Block dh4Buf 32 pa5 sa5 m.freeStackNeed)
      · ir_steps; dsimp only [RustVecU8CapOwn]
        ir_exists secBuf'; ir_pure_left ⟨_, _, _, hsecNe', hsecBnd'⟩
        simp only [show ¬(192 = 0) by decide, ↓reduceIte]
        ir_sep_apply (pqxdh_forget_dh_slot (e.ab 0) dh4Buf)
        ir_sep_apply (uninit_merge_off (e.ab 0) 24 24 4808 (by decide))
        have hsec160_len : (sec128 ++ dh4).length = 160 := by
          rw [List.length_append, hsec128_len, hdh4_len]
        have hctEq := ct_eval_eq k hcan hdh1f hdh2f hdh3f
          (F := F) (kyberDecaps := kyberDecaps) (ourOpkKp := e.ourOpkKp)
          (secPre := sec128 ++ dh4) (kpkSec := e.kpkSec) (ctBs := e.ctBs)
          (by rw [hopk]; exact ⟨by dsimp only [dh4]; rw [hsec128_eq, hdh4Pk],
            by rw [← hdh4Pk]; exact hdh4f⟩)
        exact IRReachesExit.conseq (by rw [hcap]; sep_frame)
          (tail_transfer_to_no31 (by decide)
            (pqxdh_mut_b37_ct_stage e hsecNe' (by omega)
              (ctErrOk_of_match e (hres.trans hctEq))
              (by have := e.hpa0; rw [show pa5 = pa4 - mallocPhysCost 32 from rfl, hpa4_eq]
                  unfold pqxdhAcceptPhysNeed at *; omega)
              (by have := e.hsa0; rw [show sa5 = sa4 - mallocSlotsCost 32 from rfl, hsa4_eq]
                  unfold pqxdhAcceptSlotsNeed at *; omega)
              fun ctPtr ctRest hct hct1568 hctBox16 hctNe hctBnd =>
                hb41 secBuf' ctPtr pa5 sa5 (sec128 ++ dh4) ctRest hsecNe' hsecBnd' hct
                  hct1568 hctBox16 hctNe hctBnd (Or.inr hsec160_len)
                  (by rw [hctEq, hct]; simp [hct1568])
                  (preDecapsOk_of_ct k hcan hdh1f hdh2f hdh3f
                    (by rw [hopk, ← hdh4Pk]; exact hdh4f) hct hct1568)
                  (by have := e.hpa0; rw [show pa5 = pa4 - mallocPhysCost 32 from rfl, hpa4_eq]
                      unfold pqxdhAcceptPhysNeed at *; omega)
                  (by have := e.hsa0; rw [show sa5 = sa4 - mallocSlotsCost 32 from rfl, hsa4_eq]
                      unfold pqxdhAcceptSlotsNeed at *; omega)
                  (by have := e.hpa0; rw [show pa5 = pa4 - mallocPhysCost 32 from rfl, hpa4_eq]
                      unfold pqxdhAcceptPhysNeed at *; omega)
                  (by have := e.hsa0; rw [show sa5 = sa4 - mallocSlotsCost 32 from rfl, hsa4_eq]
                      unfold pqxdhAcceptSlotsNeed at *; omega)))
  · exact ⟨rfl, rfl, by simp [hdh4_len], by simp [hdh4_len], by omega,
      by dsimp only [VecAppendBudgetOk]; simp [hsec128_len, hdh4_len]⟩

private theorem split_u64_const_u32 (addr : BitVec 64) (w : BitVec 32)
    (h : leBytes64 (BitVec.zeroExtend 64 w) = leBytes32 w ++ leBytes32 0#32) :
    ptsToU64 addr .full (BitVec.zeroExtend 64 w) =
      (ptsToU32 addr .full w ∗ ptsToU32 (addr + 4#64) .full 0#32) := by
  unfold ptsToU64 ptsToU32
  rw [h, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
      AtomSep.Pure.leBytes32_length]

/-- Steps `B31..B36` on `k.ir` (`Bug03` uses `theirEk`, `Bug31` uses `theirIk`),
dispatching DH4 zero errors to `B32` and DH4 ok to `B35..B40 → hb41`. -/
private theorem pqxdh_patch_b31_to_b41 (k : PatchKind)
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (hcap : e.secCap = 192)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (opk : KeyPair) (secBuf : BitVec 64) (sec128 pad6 : List (BitVec 8))
    (pa4 sa4 : Nat)
    (hopk : e.ourOpkKp = some opk)
    (hpar304 : e.paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hcan : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = true)
    (hdh1f : (e.dh1 == List.replicate 32 0#8) = false)
    (hdh2f : (e.dh2 == List.replicate 32 0#8) = false)
    (hdh3f : (e.dh3 == List.replicate 32 0#8) = false)
    (hsec128_eq : sec128 = List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3)
    (hsec128_len : sec128.length = 128)
    (hpa4_eq : pa4 = e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 -
      mallocPhysCost 32 - mallocPhysCost 32)
    (hsa4_eq : sa4 = e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 -
      mallocSlotsCost 32 - mallocSlotsCost 32)
    (hb41 : B41Cont k (F := F) (kyberDecaps := kyberDecaps) e) :
    IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost exitHook 31 [.i64 e.paramsPtr, .i64 e.sretPtr]
      (B31PreState e opk secBuf sec128 pad6 pa4 sa4) := by
  have hpa4_32 : mallocPhysCost 32 ≤ pa4 := by
    have := e.hpa0; rw [hpa4_eq]; unfold pqxdhAcceptPhysNeed at *; omega
  have hsa4_32 : mallocSlotsCost 32 ≤ sa4 := by
    have := e.hsa0; rw [hsa4_eq]; unfold pqxdhAcceptSlotsNeed at *; omega
  have hrepackAll :
      (PublicKeyAt e.paramsPtr e.dqP e.ourIk.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk ∗
        PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 1#8 ∗
        PublicKeyAt (e.paramsPtr + 0xe9#64) e.dqP opk.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 0x109#64) e.dqP opk.privateKey ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢ e.paramsOwn := by
    have hopt := pqxdh_repack_opt_some e.paramsPtr e.dqP opk hpar304
    rw [← hopk] at hopt
    sep_rw [hopt]; exact Entails.trans (by sep_perm) (e.repack_unpacked hpar304 hpad6)
  have hB32_err : ∀ (dh4Pk : PublicKey) (pad15 : List (BitVec 8)),
      dh4Pk = (if k.dh4Ik then e.theirIk.publicKey else e.theirEk) →
      pad15.length = 15 →
      ((x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList ==
        List.replicate 32 0#8) = true →
      IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost exitHook 32
        [.i64 (word64OfBytesLE (3#8 :: pad15.take 7) 0),
         .i64 (word64OfBytesLE (pad15.drop 7) 0), .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToUninit (e.ab 0 + 16#64) 4840 ∗
          ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf 192 ∗
          m.Block secBuf 192 ∗ e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap pa4 sa4) := by
    intro dh4Pk pad15 hdh4Pk hpad15 hdh4z
    have heval : acceptRes = .error .invalidKeyAgreement := hres.trans (by
      unfold pqxdhPatchAcceptEval; dsimp only; rw [hcan, hdh1f, hdh2f, hdh3f, hopk]
      dsimp only; rw [← hdh4Pk, hdh4z]; rfl)
    exact IRReachesExit.conseq (by rw [hcap]; exact Entails.rfl)
      (tail_transfer_to_patch k (by decide)
        (pqxdh_mut_b32_dh4_err e (w2 := word64OfBytesLE (pad15.drop 7) 0)
          (pa := pa4) (sa := sa4) (p7 := pad15.take 7) (by simp [hpad15]) hsecNe heval
          (by have := e.hpa0; rw [hpa4_eq]; unfold pqxdhAcceptPhysNeed at *; omega)
          (by have := e.hsa0; rw [hsa4_eq]; unfold pqxdhAcceptSlotsNeed at *; omega)))
  have hsp1 : ptsToU64 (e.ab 0 + 24#64) .full 1#64 =
      (ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗ ptsToU32 (e.ab 0 + 28#64) .full 0#32) := by
    simpa only [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] using
      split_u64_const_u32 (e.ab 0 + 24#64) 1#32 (by decide)
  have hsp0 : ptsToU64 (e.ab 0 + 24#64) .full 0#64 =
      (ptsToU32 (e.ab 0 + 24#64) .full 0#32 ∗ ptsToU32 (e.ab 0 + 28#64) .full 0#32) := by
    simpa only [show BitVec.zeroExtend 64 0#32 = 0#64 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] using
      split_u64_const_u32 (e.ab 0 + 24#64) 0#32 (by decide)
  dsimp only [B31PreState]
  rw [hcap, hsec128_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  set dh4Pk : PublicKey := if k.dh4Ik then e.theirIk.publicKey else e.theirEk with hdh4Pk_def
  cases k
  on_goal 1 =>
    simp only [PatchKind.dh4Ik, Bool.false_eq_true, ↓reduceIte] at hdh4Pk_def
    ir_enter
    ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
      (e.ab 0 + 24#64) (e.paramsPtr + 0x109#64) (e.paramsPtr + 0xa0#64)
      e.dqP e.dqP opk.privateKey e.theirEk pa4 sa4))
    swap; · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa4_32, hsa4_32⟩
  on_goal 2 =>
    simp only [PatchKind.dh4Ik, ↓reduceIte] at hdh4Pk_def
    ir_enter
    ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
      (e.ab 0 + 24#64) (e.paramsPtr + 0x109#64) (e.paramsPtr + 0x80#64)
      e.dqP e.dqP opk.privateKey e.theirIk.publicKey pa4 sa4))
    swap; · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa4_32, hsa4_32⟩
  all_goals
    rw [← hdh4Pk_def]
    by_cases hdh4z : ((x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList ==
        List.replicate 32 0#8) = true
    · ir_sep_apply (open_curve_agree_err hdh4z)
      ir_exists pad15; ir_pure_left hpad15
      ir_sep_rw [hsp1]; ir_steps
      ir_branch hbz4
      · exfalso; revert hbz4; decide
      · ir_sep_rw [← hsp1]
        ir_sep_apply (pqxdh_forget_dh_err_slots (e.ab 0) 128#64 pad15)
        ir_sep_apply (forget_ptsTo secBuf sec128 128 hsec128_len)
        ir_sep_apply (uninit_merge secBuf 128 64 (by decide))
        rw [hdh4Pk_def]; ir_sep_apply hrepackAll
        exact IRReachesExit.conseq (by sep_frame) (hB32_err dh4Pk pad15 hdh4Pk_def hpad15 hdh4z)
    · have hdh4f : ((x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList ==
          List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh4z
      ir_sep_apply (open_curve_agree_ok hdh4f)
      ir_exists dh4Buf; ir_pure_left ⟨hdh4Ne, hdh4Bnd⟩
      ir_sep_rw [hsp0]; ir_steps
      ir_branch hbz4
      · ir_sep_rw [← hsp0]; rw [hdh4Pk_def]; ir_sep_apply hrepackAll
        exact IRReachesExit.conseq (by sep_frame)
          (pqxdh_patch_b35_to_b41 _ e hcap hres opk dh4Pk secBuf dh4Buf sec128 pa4 sa4
            hopk hdh4Pk_def hsecNe hsecBnd hdh4Ne hdh4Bnd hcan hdh1f hdh2f hdh3f hdh4f
            hsec128_eq hsec128_len hpa4_eq hsa4_eq hb41)
      · exfalso; revert hbz4; decide

/-- Complete `B0..B40` IR proof for both `Bug03` and `Bug31`, handing off to
`hb41` at `B41` on `pqxdhAcceptIR`. -/
private theorem pqxdh_patch_b0_to_b41 (k : PatchKind)
    (e : PqxdhMutEnv ctx m acceptRes dp ep xp post tailPost exitHook)
    (hcap : e.secCap = 192)
    (hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl)
    (hres : acceptRes = pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps
      e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp)
    (hb41 : B41Cont k (F := F) (kyberDecaps := kyberDecaps) e) :
    IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
      post tailPost exitHook 0 [.i64 e.sretPtr, .i64 e.paramsPtr]
      (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
        e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap e.physAvail e.slotsAvail) := by
  have hB1 : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = true →
      IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost exitHook 1 [.i64 e.paramsPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
          e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap e.physAvail e.slotsAvail) := fun hcan => by
    let b31Hook : Nat → List Val → SepProp → Prop := fun bid args P =>
      bid = 31 ∧ args = [.i64 e.paramsPtr, .i64 e.sretPtr] ∧
      ∃ opk secBuf pad6,
        e.ourOpkKp = some opk ∧ e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6 ∧
        secBuf ≠ 0#64 ∧ secBuf.toNat + 192 ≤ 2 ^ 64 ∧
        (e.dh1 == List.replicate 32 0#8) = false ∧
        (e.dh2 == List.replicate 32 0#8) = false ∧
        (e.dh3 == List.replicate 32 0#8) = false ∧
        P = B31PreState e opk secBuf
          (((List.replicate 32 0xff#8 ++ e.dh1) ++ e.dh2) ++ e.dh3) pad6
          (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32 -
            mallocPhysCost 32 - mallocPhysCost 32)
          (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 -
            mallocSlotsCost 32 - mallocSlotsCost 32)
    refine no31_bind_to_patch k ?_ (by decide)
      (pqxdh_mut_b1_to_b31 k e hcap hres hcan b31Hook
        (fun opk secBuf pad6 h1 h2 h3 h4 h5 h6 h7 h8 =>
          ⟨rfl, rfl, opk, secBuf, pad6, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩)
        hb41)
    intro bid args P hx
    rcases hx with ⟨rfl, rfl, opk, secBuf, pad6, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩ | hex
    · exact pqxdh_patch_b31_to_b41 k e hcap hres opk secBuf _ pad6 _ _
        h1 h2 h3 h4 h5 hcan h6 h7 h8 (by simp [List.append_assoc])
        (by simp [(x25519Ref _ _).toList_length]) rfl rfl hb41
    · exact IRReachesExit.exit_hook hex
  have hB6 : publicKeyIsCanonicalPure
      (if k.checkIk then e.theirIk.publicKey else e.theirEk) = false →
      IRReachesExit k.ir (pqxdhAcceptCallees pl m dp ep xp) e.ab
        post tailPost exitHook 6 [.i64 e.sretPtr]
        (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
          e.paramsOwn ∗ e.ctBoxOwn ∗ m.Heap e.physAvail e.slotsAvail) := fun hcanF =>
    tail_transfer_to_patch k (by decide)
      (pqxdh_mut_b6_not_canonical e hro400 hro4d0
        (hres.trans (by unfold pqxdhPatchAcceptEval; simp [hcanF])))
  set canPk : PublicKey := if k.checkIk then e.theirIk.publicKey else e.theirEk with hcanPk_def
  cases k
  on_goal 1 =>
    simp only [PatchKind.checkIk, ↓reduceIte] at hcanPk_def
    ir_enter
    ir_sep_apply (uninit_split (e.ab 0) 760 4096 (by decide))
    ir_sep_apply (uninit_split (e.ab 0 + 760#64) 8 4088 (by decide))
    simp only [BitVec.add_assoc]; ir_steps
    ir_sep_apply (forget_u64 (e.ab 0 + 760#64) 0#64)
    ir_sep_apply (uninit_merge_off (e.ab 0) 760 8 4088 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 760 4096 (by decide))
    dsimp only [PqxdhMutEnv.paramsOwn, RecipientParamsOwn, IdentityKeyAt]
    ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
    ir_call (publicKeyIsCanonicalSpec (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey)
      with canRet
    swap; · exact ⟨rfl, by bv_omega⟩
  on_goal 2 =>
    simp only [PatchKind.checkIk, Bool.false_eq_true, ↓reduceIte] at hcanPk_def
    ir_enter
    ir_sep_apply (uninit_split (e.ab 0) 760 4096 (by decide))
    ir_sep_apply (uninit_split (e.ab 0 + 760#64) 8 4088 (by decide))
    simp only [BitVec.add_assoc]; ir_steps
    ir_sep_apply (forget_u64 (e.ab 0 + 760#64) 0#64)
    ir_sep_apply (uninit_merge_off (e.ab 0) 760 8 4088 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 760 4096 (by decide))
    dsimp only [PqxdhMutEnv.paramsOwn, RecipientParamsOwn, IdentityKeyAt]
    ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
    ir_call (publicKeyIsCanonicalSpec (e.paramsPtr + 0xa0#64) e.dqP e.theirEk)
      with canRet
    swap; · exact ⟨rfl, by bv_omega⟩
  all_goals
    ir_pure_left hcanRet; rw [← hcanPk_def] at hcanRet; ir_steps
    have hrepack := pqxdh_repack_params_outer m.Block e.paramsPtr e.ctBoxPtr e.dqP
      e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec pad6
      e.ourOpkKp e.selfSess hpar304 hpad6
    dsimp only [IdentityKeyAt] at hrepack
    by_cases hcan : publicKeyIsCanonicalPure canPk = true
    · simp only [hcan, ↓reduceIte] at hcanRet
      ir_branch hbz
      · exfalso
        have h0 := congrArg (·.getLsbD 0) hcanRet
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
        rw [show canRet.getLsbD 0 = true by simpa using h0] at hbz; cases hbz
      · ir_sep_apply hrepack; exact IRReachesExit.conseq (by sep_frame) (hB1 hcan)
    · have hcanF : publicKeyIsCanonicalPure canPk = false := Bool.eq_false_iff.mpr hcan
      simp only [hcanF] at hcanRet
      ir_branch hbz
      · ir_sep_apply hrepack; exact IRReachesExit.conseq (by sep_frame) (hB6 hcanF)
      · exfalso
        have h0 := congrArg (·.getLsbD 0) hcanRet
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
        rw [show canRet.getLsbD 0 = false by simpa using h0] at hbz; cases hbz

end PatchPhases

/-! ## 4. Top-Level Terminating Contract (`Bug03` & `Bug31`) -/

/-- Unified context-minimal terminating `AbiCallOk` contract for `Bug03` and
`Bug31` (zero `ProtocolPlacementCore` / `Protocol*Ctx` deps). -/
theorem pqxdh_patch_accept_ok (k : PatchKind)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
    (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
    (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded k.atom pl)
    (hnoVenAll : ∀ off, pl.veneerAt k.atom.id off = none)
    (hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (hnoAlloc :
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hagree : ∀ sretP skP pkP dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretP skP pkP dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexpand : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hextract : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (happend : ∀ selfP otherP dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfP otherP dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))) :
    AbiCallOk onExit (pl.atomAddr k.atom.id) ctx
      (pqxdhAcceptSpecOf
        (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
          theirIk theirEk ctBs ourOpkKp)
        (pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk ourSpkKp
          theirIk theirEk kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp
        selfSess physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let preOk := pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik ourIk ourIdSk ourSpkKp
    theirIk theirEk ctBs ourOpkKp
  let accRes := pqxdhPatchAcceptEval k.checkIk k.dh4Ik F kyberDecaps ourIdSk
    ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp
  refine AbiCallOk.conseq
    (spec := pqxdhAcceptSpecOf preOk accRes m.Heap m.Block sretPtr paramsPtr
      ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec
      ctBs ourOpkKp selfSess physAvail slotsAvail pqxdhAcceptPhysNeed
      pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m))
    hstack
    (fun _ => by
      dsimp only [pqxdhAcceptSpecOf]
      refine pure_sepConj_elim_left fun ⟨h8, h0, hal, h104, hterm, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h8, h0, hal, h104, hterm, Nat.le_trans hpNeed hpa,
         Nat.le_trans hsNeed hsa⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pqxdhAcceptSpecOf]
      refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
      refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    ?_
  have hsymSigs : k.cfg.symSigs = pqxdhAcceptMachCFG.symSigs := by cases k <;> rfl
  have hsretSyms : k.cfg.sretSyms = pqxdhAcceptMachCFG.sretSyms := by cases k <;> rfl
  have hsymSimd : k.cfg.symSimdSigs = [] := by cases k <;> rfl
  have hcallees := pqxdh_make_callees_ok k.atom m F kyberDecaps hnoVenAll
    halloc hdealloc hnoAlloc hcanon hagree hdecaps hmemcpy hexpand hextract happend
  rw [← hsymSigs, ← hsretSyms, ← hsymSimd] at hcallees
  refine pqxdh_lift_accept_ok k.atom k.cfg pqxdhAcceptHints k.ir
    (pqxdhAcceptCallees pl m (pqxdhMutDp kyberDecaps) (pqxdhMutEp F m)
      (pqxdhMutXp F m))
    F kyberDecaps preOk sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp
    theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail 192
    (Or.inl rfl) hcode hro362 k.decompiled pqxdhAccept_all64
    (by cases k <;> rfl) (by cases k <;> rfl) (by cases k <;> rfl)
    (by cases k <;> rfl) hcallees ?_
  intro ab hab_bnd hab_mod16 hsretAl hsret104 hterm_imp hpa0 hsa0 ps pTail pPost hret_any env
  exact pqxdh_patch_b0_to_b41 k env rfl hro400 hro4d0 rfl
    fun secBuf ctPtr pa sa secPre ctRest hsecNe hsecBnd hct hct1568 hctBox16
        hctNe hctBnd hsecLen hevalOk hpreOk hp32 hs32 hpa hsa =>
      pqxdh_mut_b41_to_ret env hdecapsLen hsecNe hsecBnd hct hct1568 hctBox16
        hctNe hctBnd hsecLen hevalOk (hterm_imp hpreOk) hp32 hs32
        (hret_any _ _ hpa hsa)

end BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
