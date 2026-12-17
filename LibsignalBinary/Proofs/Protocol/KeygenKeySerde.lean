/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a

/-!
# `KeySerde::serialize` (`Xs1`, `Xs2`, `Xs3`, ICF `Xs4`) & Pooled Curve Serializers (`Protocol.KeygenKeySerde`)

Proves pooled `DeserHeap0` contracts for `curve::PublicKey::serialize`,
`curve::PrivateKey::serialize`, `<curve::PublicKey as KeySerde>::serialize` (`Xs1`),
`<curve::PrivateKey as KeySerde>::serialize` (`Xs2`), `<kem::Key<Public> as KeySerde>::serialize`
(`Xs3`), and ICF-aliased `<kem::Key<Secret> as KeySerde>::serialize` (`Xs4`, `0-sorry` alias
directly from `Xs3`), plus `0-sorry` assembly `protocol_keygen_contracts_of_parts` (`C06`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenKeySerde

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepExists_mono sepConj_mono sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro
  step_atom_tail_jump26_conseq
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngBlock mkMallocngIfaceGib2 freeBlockBudgetSpec
)
open VerifiedLibraries.RustStd (
  rustDeallocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.LibsignalSession (PublicKey PrivateKey IdentityKey KeyPair djbType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustBoxSliceOwn PublicKeyAt PrivateKeyAt
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSym privateKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserHeap0 mkDeserPoolIface mkDeserPoolIface_ctx deserPoolHeap_absorb
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30 rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  identityKeyPairSerializeSym preKeyRecordSerializeSym preKeyRecordNewSym preKeyRecordPublicKeySym
  curvePubKeySerdeSym curvePrivKeySerdeSym kemPubKeySerdeSym kemSecretKeySerdeSym
  curvePubKeySerdeAtom curvePrivKeySerdeAtom kemPubKeySerdeAtom
  ProtocolKeygenPlacement ProtocolKeygenLoadedCtx
  identityKeyPairSerializeDeserSpec preKeyRecordSerializeDeserSpec
  preKeyRecordNewDeserSpec preKeyRecordPublicKeySpec
  publicKeySerializeDeserSpec publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec kemKeySerdeDeserSpec
  ProtocolKeygenContracts
)
open LibsignalBinary.Generated.Protocol (
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom
  rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30

/-! ## 1. Private Byte, Demotion & Zero-Loss `DeserHeap0` Dealloc Helpers -/

private theorem len_leBytes64 (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

private theorem leBytes128_lo32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp

private theorem leBytes128_hi32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]

private theorem leBytes128_pair32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [leBytes128_lo32 h, leBytes128_hi32 h, List.take_append_drop]

private theorem exists_eq_of_ne {x : BitVec 64} (_ : x ≠ 0#64) : ∃ p : BitVec 64, x = p := ⟨x, rfl⟩

private theorem reaches_demote_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) :
    Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hperm
    (Reaches.bupd_left (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl)
      (AtomSep.bupd_frame_r _ R)) hk)

private def rustDeallocDeserSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1680
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private #derive_abi_frames rustDeallocDeserSpec

private theorem rust_dealloc_deserHeap0_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let mPool := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400
  have hmPool : ctx ⊢ mPool.Ctx := by
    dsimp only [mPool]; rw [mkDeserPoolIface_ctx]; exact hm
  have hraw := rust_dealloc_block_in_runtime_ctx mPool ptr req 0 0 hplR hrt hmPool
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec mPool.Heap mPool.Block ptr req 0 0 mPool.freeStackNeed)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [freeBlockBudgetSpec, rustDeallocDeserSpec, mPool, mkDeserPoolIface, DeserHeap0]
      exact Entails.rfl)
    (fun _ _ => ?_) hraw
  dsimp only [freeBlockBudgetSpec, rustDeallocDeserSpec, mPool, mkDeserPoolIface]
  exact deserPoolHeap_absorb γ pl (Nat.zero_le _) (Nat.zero_le _)

private theorem reaches_finish_tail_dealloc_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R Q : SepProp} [SepPersistent ctx] {γ : GName}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (rb0 rb1 : AtomSep.MachineRegs) (ptr : BitVec 64)
    (req gid0 ma0 m0 paF saF rp rs stackCap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 1680 ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1)
    (hpre : rb1.x0 = ptr ∧ ptr ≠ 0#64)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
        DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs) ∗ R))
    (hpost : R ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ⊢ Q) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ Q) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hdealloc := rust_dealloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hrt hm ptr req gid0 ma0 m0 paF saF rp rs
  have hcall := (hdealloc.frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AbiSpec.frame, rustDeallocDeserSpec] at hcall
  have hpure : (⌜rb1.x0 = ptr ∧ ptr ≠ 0#64⌝ : SepProp) = emp := by simp [hpre]
  rw [hsp1, hx30, hpure] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12)
      (Entails.trans (by sep_perm :
        (regsOwn rb2 ∗ StackBelow rb0.sp stackCap ∗
          (DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ R)) ⊢
        (regsOwn rb2 ∗ StackBelow rb0.sp stackCap ∗
          (R ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs)))
        (sepConj_mono_right _ (sepConj_mono_right _ hpost)))

private theorem memcpy_in_rt_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
  AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq bs hplR.sym_memcpy)

private theorem bv_ofNat_add_one (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (1 + n) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]

private theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hn]

local macro "prove_cs" : tactic => `(tactic|
  (repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_,
            x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_,
            d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))
   | simp))

/-! ## 2. Pooled `curve::PublicKey::serialize` & `curve::PrivateKey::serialize` -/

/-- Pooled `curve::PublicKey::serialize` atom contract on `DeserHeap0` (`C06`). -/
theorem public_key_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id)
      ctx (publicKeySerializeDeserSpec γ pl pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v10 := hplP.no_veneers rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id 0x10
  have v1c := hplP.no_veneers rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id 0x1c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [publicKeySerializeDeserSpec, PublicKeyAt]
  sym_open_inv as ⟨hx0, hphys, hslots, hpk32⟩; subst hx0
  sym_stack_alloc 32; stack_frame split (rb.sp - 32#64) [16, 8, 8]
  sym_steps; sym_call hshim; sym_steps
  have hpure_alloc :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 33#64)).toNat = 33 ∧
      1 ≤ 33 ∧ 33 ≤ 2 ^ 30 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 33 ∧
      poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400 :=
    ⟨by decide, by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; sym_branch hoom
  · exfalso; simp [hbuf_ne] at hoom
  · have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    have huninit33 : ∀ p : BitVec 64,
        ptsToUninit p 33 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 16) := fun p => by
      rw [ptsToUninit_add (addr := p) (m := 1) (n := 32) (by decide),
          ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc]; rfl
    rw [huninit33]; sym_steps
    have h5b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 5#64)) = 5#8 := rfl
    rw [leBytes128_lo32 hpk_len, leBytes128_hi32 hpk_len, h5b]
    have hjoin_ser : ∀ p : BitVec 64, p.toNat + 33 ≤ 2 ^ 64 →
        (ptsTo p .full [5#8] ∗ ptsTo (p + 1#64) .full (pk.bytes.toList.take 16) ∗
          ptsTo (p + 17#64) .full (pk.bytes.toList.drop 16)) = ptsTo p .full pk.serialize := by
      intro p hp
      have l1 : (pk.bytes.toList.take 16).length = 16 := by simp [hpk_len]
      have hser : pk.serialize = [5#8] ++ (pk.bytes.toList.take 16 ++ pk.bytes.toList.drop 16) := by
        simp [PublicKey.serialize, djbType, List.take_append_drop]
      rw [hser, ptsTo_append (by simp [hpk_len] at hp ⊢), List.length_singleton,
          ptsTo_append (by simp [hpk_len] at hp ⊢), l1]
      simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq (hjoin_ser rb_ret.x0 (by omega))]
    stack_frame join (rb.sp - 32#64); sym_stack_free
    dsimp only [BoxSliceRegsOwn]
    have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, hpk_len]
    simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
    sym_ret

/-- Symbol-addressed pooled `curve::PublicKey::serialize` contract (`0-sorry` wrapper). -/
theorem public_key_serialize_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeDeserSpec γ pl pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr publicKeySerializeSym = _ from hplP.sym_25]
  exact public_key_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hcore hrt hm pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `curve::PrivateKey::serialize` atom contract on `DeserHeap0` (`C06`). -/
theorem private_key_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id)
      ctx (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v14 := hplP.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id 0x14
  have v20 := hplP.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id 0x20
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [privateKeySerializeDeserSpec, PrivateKeyAt]
  sym_open_inv as ⟨hx8, hx0, hsret24, hphys, hslots, hsk32⟩; subst hx8 hx0
  sym_stack_alloc 32; stack_frame split (rb.sp - 32#64) [16, 16]
  sym_steps; sym_call hshim; sym_steps
  have hpure_alloc :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 ∧
      1 ≤ 32 ∧ 32 ≤ 2 ^ 30 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 32 ∧
      poolAllocPhys 32 ≤ remPhys ∧ poolAllocSlots6400 32 ≤ remSlots6400 :=
    ⟨by decide, by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; sym_branch hoom
  · exfalso; simp [hbuf_ne] at hoom
  · have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
    rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 8) (by decide)]
    sym_steps
    have h32w : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
    rw [leBytes128_pair32 hsk_len, h32w]
    have hsret_split : ∀ b : BitVec 64,
        ptsTo rb.x8 .full (leBytes64 32#64 ++ leBytes64 b) =
          (ptsToU64 rb.x8 .full 32#64 ∗ ptsToU64 (rb.x8 + 8#64) .full b) := fun b => by
      rw [ptsTo_append (by simp)]; simp only [len_leBytes64]; rfl
    rw [hsret_split]; stack_frame join (rb.sp - 32#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (bupd_intro _); dsimp only [RustVecU8Own, ptsToU64]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ 32)
    refine Entails.trans ?_ (sepExists_intro _ rb_ret.x0)
    simp only [hsk_len, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    sep_cancel
    all_goals (try repeat' apply And.intro)
    all_goals first | assumption | rfl | omega

/-- Symbol-addressed pooled `curve::PrivateKey::serialize` contract (`0-sorry` wrapper). -/
theorem private_key_serialize_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr privateKeySerializeSym = _ from hplP.sym_37]
  exact private_key_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hcore hrt hm sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-! ## 3. `KeySerde::serialize` (`Xs1`, `Xs2`, `Xs3`/`Xs4`) & Assembly -/

/-- Pooled `<curve::PublicKey as KeySerde>::serialize` (`Xs1`) atom contract on `DeserHeap0`. -/
theorem curve_pub_key_serde_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr curvePubKeySerdeAtom.id) ctx
      (curvePubKeySerdeDeserSpec γ pl sretPtr pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded curvePubKeySerdeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have v14 := hplK.no_veneers curvePubKeySerdeAtom.id 0x14
  have v38 := hplK.no_veneers curvePubKeySerdeAtom.id 0x38
  have v48 := hplK.no_veneers curvePubKeySerdeAtom.id 0x48
  have v5c := hplK.no_veneers curvePubKeySerdeAtom.id 0x5c
  have v7c := hplK.no_veneers curvePubKeySerdeAtom.id 0x7c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have hser_len : pk.serialize.length = 33 := by
    simp [PublicKey.serialize, pk.bytes.toList_length]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [curvePubKeySerdeDeserSpec]
  sym_open_inv as ⟨hx8, hx0, hsret24, hphys, hslots⟩; subst hx8 hx0
  sym_stack_alloc 48; stack_frame split (rb.sp - 48#64) [16, 16, 16]
  sym_steps
  have hpkSer := public_key_serialize_deser_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hcore hrt hm rb.x0 dqPk pk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  have hp1 : rb.x0 = rb.x0 ∧ poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400 :=
    ⟨rfl, by omega, by omega⟩
  sym_call hpkSer
  dsimp only [BoxSliceRegsOwn]
  simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, hpub1_ne, hpub1_bnd, hpub1_len⟩
  rw [hpub1_len]
  obtain ⟨pub1Ptr, hpub1_eq⟩ := exists_eq_of_ne hpub1_ne
  rw [hpub1_eq] at hpub1_ne hpub1_bnd ⊢
  sym_steps; sym_call hshim; sym_steps
  have halloc2 := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33
    (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)
  have hp2 :
      (33#64 : BitVec 64).toNat = 33 ∧ 1 ≤ 33 ∧ 33 ≤ 2 ^ 30 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 33 ∧
      poolAllocPhys 33 ≤ remPhys - poolAllocPhys 33 ∧
      poolAllocSlots6400 33 ≤ remSlots6400 - poolAllocSlots6400 33 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by omega, by omega⟩
  sym_call halloc2
  sym_open_inv as ⟨hbuf2_ne, _, _, hbuf2_bnd⟩
  obtain ⟨buf2Ptr, hbuf2_eq⟩ := exists_eq_of_ne hbuf2_ne
  rw [hbuf2_eq] at hbuf2_ne hbuf2_bnd ⊢
  have hbuf2_bnd : buf2Ptr.toNat + 33 ≤ 2 ^ 64 := by omega
  sym_branch hoom2
  · exfalso; simp [hbuf2_ne] at hoom2
  · rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 8) (by decide)]
    sym_steps
    have hmc := memcpy_in_rt_ctx (onExit := onExit) .full pk.serialize hplR hrt
    have hmc_pure :
        pk.serialize.length = (33#64 : BitVec 64).toNat ∧
        buf2Ptr.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        pub1Ptr.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
      ⟨by simp [hser_len], by simpa using hbuf2_bnd, by simpa using hpub1_bnd⟩
    sym_call hmc
    sym_open_inv
    sym_steps
    stack_frame join (rb.sp - 48#64); sym_stack_free
    refine reaches_demote_at pub1Ptr 33 (by sep_perm) hser_len ?_
    have hsret_split :
        ptsTo rb.x8 .full (leBytes64 33#64 ++ leBytes64 buf2Ptr) =
          (ptsToU64 rb.x8 .full 33#64 ∗ ptsToU64 (rb.x8 + 8#64) .full buf2Ptr) := by
      rw [ptsTo_append (by simp)]; simp only [len_leBytes64]; rfl
    sep_rw [Entails.of_eq hsret_split]
    have hvec_pack :
        (ptsToU64 rb.x8 .full 33#64 ∗
         ptsToU64 (rb.x8 + 8#64) .full buf2Ptr ∗
         ptsTo (rb.x8 + 16#64) .full (leBytes64 33#64) ∗
         ptsTo buf2Ptr .full pk.serialize ∗
         MallocngBlock γ buf2Ptr 33) ⊢
        RustVecU8Own (MallocngBlock γ) rb.x8 .full pk.serialize := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 33)
      refine Entails.trans ?_ (sepExists_intro _ buf2Ptr)
      simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
      refine pure_sepConj_intro_left ⟨hsret24, by decide, by decide, hbuf2_ne, hbuf2_bnd⟩ ?_
      dsimp only [ptsToU64]; sep_perm
    sep_rw [hvec_pack]
    rw [show remPhys - poolAllocPhys 33 - poolAllocPhys 33 = remPhys - 2 * poolAllocPhys 33 by omega,
        show remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 33 =
          remSlots6400 - 2 * poolAllocSlots6400 33 by omega]
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc_deser
      (R := PublicKeyAt rb.x0 dqPk pk ∗ RustVecU8Own (MallocngBlock γ) rb.x8 .full pk.serialize)
      hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      hplR hrt hm rb rbTail pub1Ptr 33 gid0 ma0 m0 paFloor saFloor
      (remPhys - 2 * poolAllocPhys 33) (remSlots6400 - 2 * poolAllocSlots6400 33)
      (48 + 32 + 4880) hsp (by decide) rfl (by dsimp only [rbTail]; prove_cs)
      ⟨rfl, hpub1_ne⟩ (by sep_perm) (by sep_perm)

/-- Symbol-addressed `<curve::PublicKey as KeySerde>::serialize` (`Xs1`, `0-sorry` wrapper). -/
theorem curve_pub_key_serde_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr curvePubKeySerdeSym) ctx
      (curvePubKeySerdeDeserSpec γ pl sretPtr pkPtr dqPk pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_curve_pub_serde]
  exact curve_pub_key_serde_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hplK hcore hctxK hrt hm sretPtr pkPtr dqPk pk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `<curve::PrivateKey as KeySerde>::serialize` (`Xs2`, 1-insn tail jump) atom contract. -/
theorem curve_priv_key_serde_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr curvePrivKeySerdeAtom.id) ctx
      (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let spec := privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  have hcode : ctx ⊢ CodeAtomLoaded curvePrivKeySerdeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have hok := private_key_serialize_deser_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hcore hrt hm sretPtr skPtr dqSk sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  rw [show pl.atomAddr curvePrivKeySerdeAtom.id =
      pl.atomAddr curvePrivKeySerdeAtom.id + BitVec.ofNat 64 0 by simp]
  have hcs0 : CalleeSavedPreserved rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0 ∗ emp) by sep_frame) ?_
  refine step_atom_tail_jump26_conseq (atom := curvePrivKeySerdeAtom) (pl := pl) (off := 0x0)
    (rb0 := rb0) (rb := rb0) (cap := spec.stackNeed) (spec := spec) (R := emp)
    hcode rfl rfl rfl rfl (by decide) (by decide) rfl hcs0 hsp0 (Nat.le_refl _)
    (by
      simp only [LinkPlacement.callTarget, hplK.no_veneers, LinkPlacement.targetBase]
      exact hok)
    fun rb' _hcs' => by sep_frame

/-- Symbol-addressed `<curve::PrivateKey as KeySerde>::serialize` (`Xs2`, `0-sorry` wrapper). -/
theorem curve_priv_key_serde_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr curvePrivKeySerdeSym) ctx
      (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_curve_priv_serde]
  exact curve_priv_key_serde_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hplK hcore hctxK hrt hm sretPtr skPtr dqSk sk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private theorem kem_key_serde_tail_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx keyOwn : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (rb rbMid : AtomSep.MachineRegs) (buf1Ptr : BitVec 64) (keyBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : 64 ≤ rb.sp.toNat)
    (hsret24 : rb.x8.toNat + 24 ≤ 2 ^ 64) (hout_le : 1 + keyBytes.length ≤ 2 ^ 30)
    (hphys : 2 * poolAllocPhys (1 + keyBytes.length) ≤ remPhys)
    (hslots : 2 * poolAllocSlots6400 (1 + keyBytes.length) ≤ remSlots6400)
    (hbuf1_ne : buf1Ptr ≠ 0#64) (hbuf1_bnd : buf1Ptr.toNat + (1 + keyBytes.length) ≤ 2 ^ 64)
    (hmid_sp : rbMid.sp = rb.sp - 64#64) (hmid_x19 : rbMid.x19 = BitVec.ofNat 64 (1 + keyBytes.length))
    (hmid_x20 : rbMid.x20 = rb.x8) (hmid_x21 : rbMid.x21 = buf1Ptr)
    (hmid_x25 : rbMid.x25 = rb.x25) (hmid_x26 : rbMid.x26 = rb.x26)
    (hmid_x27 : rbMid.x27 = rb.x27) (hmid_x28 : rbMid.x28 = rb.x28)
    (hmid_d8 : rbMid.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hmid_d9 : rbMid.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hmid_d10 : rbMid.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hmid_d11 : rbMid.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hmid_d12 : rbMid.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hmid_d13 : rbMid.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hmid_d14 : rbMid.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hmid_d15 : rbMid.simd.v15.truncate 64 = rb.simd.v15.truncate 64) :
    let outLen := 1 + keyBytes.length
    Reaches onExit (pl.atomAddr kemPubKeySerdeAtom.id + 0x74#64)
      (ctx ∗ regsOwn rbMid ∗ StackBelow (rb.sp - 64#64) 4880 ∗
        ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 64#64 + 16#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit rb.x8 24 ∗
        ptsTo buf1Ptr .full (8#8 :: keyBytes) ∗ MallocngBlock γ buf1Ptr outLen ∗
        keyOwn ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys outLen) (remSlots6400 - poolAllocSlots6400 outLen))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (64 + 4880) ∗
        (keyOwn ∗ RustVecU8Own (MallocngBlock γ) rb.x8 .full (8#8 :: keyBytes) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - 2 * poolAllocPhys outLen) (remSlots6400 - 2 * poolAllocSlots6400 outLen))) := by
  dsimp only []
  have hcode : ctx ⊢ CodeAtomLoaded kemPubKeySerdeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have v74 := hplK.no_veneers kemPubKeySerdeAtom.id 0x74
  have v80 := hplK.no_veneers kemPubKeySerdeAtom.id 0x80
  have v94 := hplK.no_veneers kemPubKeySerdeAtom.id 0x94
  have vb8 := hplK.no_veneers kemPubKeySerdeAtom.id 0xb8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  set outLen := 1 + keyBytes.length
  have hout_len : (8#8 :: keyBytes).length = outLen := by simp [outLen]; omega
  have hout_toNat : (BitVec.ofNat 64 outLen).toNat = outLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrbMid_eq : rbMid = { rbMid with
      sp := rb.sp - 64#64, x19 := BitVec.ofNat 64 outLen, x20 := rb.x8, x21 := buf1Ptr,
      x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28 } := by
    cases rbMid; simp_all [outLen]
  conv in (regsOwn rbMid) => rw [hrbMid_eq]
  have hsp_sub16 : (rb.sp - 64#64).toNat % 16 = 0 := by bv_omega
  sym_call hshim
  sym_steps
  have halloc2 := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor outLen
    (remPhys - poolAllocPhys outLen) (remSlots6400 - poolAllocSlots6400 outLen)
  have h1_toNat : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
  have hp2 :
      (BitVec.ofNat 64 outLen).toNat = outLen ∧ 1 ≤ outLen ∧ outLen ≤ 2 ^ 30 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ outLen ∧
      poolAllocPhys outLen ≤ remPhys - poolAllocPhys outLen ∧
      poolAllocSlots6400 outLen ≤ remSlots6400 - poolAllocSlots6400 outLen :=
    ⟨hout_toNat, by omega, hout_le, by decide, by rw [h1_toNat]; omega, by omega, by omega⟩
  sym_call halloc2
  sym_open_inv as ⟨hbuf2_ne, _, _, hbuf2_bnd⟩
  obtain ⟨buf2Ptr, hbuf2_eq⟩ := exists_eq_of_ne hbuf2_ne
  rw [hbuf2_eq] at hbuf2_ne hbuf2_bnd ⊢
  have hbuf2_bnd : buf2Ptr.toNat + outLen ≤ 2 ^ 64 := by omega
  sym_branch hoom2
  · exfalso; simp [hbuf2_ne] at hoom2
  · rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 8) (by decide)]
    sym_steps
    have hmc := memcpy_in_rt_ctx (onExit := onExit) .full (8#8 :: keyBytes) hplR hrt
    have hmc_pure :
        (8#8 :: keyBytes).length = (BitVec.ofNat 64 outLen).toNat ∧
        buf2Ptr.toNat + (BitVec.ofNat 64 outLen).toNat ≤ 2 ^ 64 ∧
        buf1Ptr.toNat + (BitVec.ofNat 64 outLen).toNat ≤ 2 ^ 64 :=
      ⟨by omega, by omega, by omega⟩
    sym_call hmc
    sym_open_inv
    sym_steps
    have hlen16a : (leBytes64 rb.x29 ++ leBytes64 rb.x30).length = 16 := by simp
    have hlen16b : (leBytes64 rb.x24 ++ leBytes64 rb.x23).length = 16 := by simp
    have hlen16c : (leBytes64 rb.x22 ++ leBytes64 rb.x21).length = 16 := by simp
    have hlen16d : (leBytes64 rb.x20 ++ leBytes64 rb.x19).length = 16 := by simp
    refine reaches_demote_at (rb.sp - 64#64) 16 (by sep_perm) hlen16a ?_
    refine reaches_demote_at (rb.sp - 64#64 + 16#64) 16 (by sep_perm) hlen16b ?_
    refine reaches_demote_at (rb.sp - 64#64 + 32#64) 16 (by sep_perm) hlen16c ?_
    refine reaches_demote_at (rb.sp - 64#64 + 48#64) 16 (by sep_perm) hlen16d ?_
    have hun64 :
        (ptsToUninit (rb.sp - 64#64) 16 ∗ ptsToUninit (rb.sp - 64#64 + 16#64) 16 ∗
         ptsToUninit (rb.sp - 64#64 + 32#64) 16 ∗ ptsToUninit (rb.sp - 64#64 + 48#64) 16) =
          ptsToUninit (rb.sp - 64#64) 64 := by
      rw [ptsToUninit_add (addr := rb.sp - 64#64) (m := 16) (n := 48) (by decide),
          ptsToUninit_add (addr := rb.sp - 64#64 + 16#64) (m := 16) (n := 32) (by decide),
          ptsToUninit_add (addr := rb.sp - 64#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hun64]
    sym_stack_free
    refine reaches_demote_at buf1Ptr outLen (by sep_perm) hout_len ?_
    have hsret_split :
        ptsTo rb.x8 .full (leBytes64 (BitVec.ofNat 64 outLen) ++ leBytes64 buf2Ptr) =
          (ptsToU64 rb.x8 .full (BitVec.ofNat 64 outLen) ∗ ptsToU64 (rb.x8 + 8#64) .full buf2Ptr) := by
      rw [ptsTo_append (by simp)]; simp only [len_leBytes64]; rfl
    sep_rw [Entails.of_eq hsret_split]
    have hvec_pack :
        (ptsToU64 rb.x8 .full (BitVec.ofNat 64 outLen) ∗
         ptsToU64 (rb.x8 + 8#64) .full buf2Ptr ∗
         ptsTo (rb.x8 + 16#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
         ptsTo buf2Ptr .full (8#8 :: keyBytes) ∗
         MallocngBlock γ buf2Ptr outLen) ⊢
        RustVecU8Own (MallocngBlock γ) rb.x8 .full (8#8 :: keyBytes) := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ outLen)
      refine Entails.trans ?_ (sepExists_intro _ buf2Ptr)
      simp only [hout_len, show ¬(outLen = 0) by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
      refine pure_sepConj_intro_left ⟨hsret24, Nat.le_refl _, by omega, hbuf2_ne, hbuf2_bnd⟩ ?_
      dsimp only [ptsToU64]; sep_perm
    sep_rw [hvec_pack]
    rw [show remPhys - poolAllocPhys outLen - poolAllocPhys outLen =
          remPhys - 2 * poolAllocPhys outLen by omega,
        show remSlots6400 - poolAllocSlots6400 outLen - poolAllocSlots6400 outLen =
          remSlots6400 - 2 * poolAllocSlots6400 outLen by omega]
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc_deser
      (R := keyOwn ∗ RustVecU8Own (MallocngBlock γ) rb.x8 .full (8#8 :: keyBytes))
      hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      hplR hrt hm rb rbTail buf1Ptr outLen gid0 ma0 m0 paFloor saFloor
      (remPhys - 2 * poolAllocPhys outLen) (remSlots6400 - 2 * poolAllocSlots6400 outLen)
      (64 + 4880) hsp (by decide) rfl (by dsimp only [rbTail]; prove_cs)
      ⟨rfl, hbuf1_ne⟩ (by sep_perm) (by sep_perm)

/-- Pooled `<kem::Key<Public/Secret> as KeySerde>::serialize` (`Xs3`/`Xs4`) atom contract. -/
theorem kem_pub_key_serde_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr kemPubKeySerdeAtom.id) ctx
      (kemKeySerdeDeserSpec γ pl sretPtr keyPtr dqKey keyBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded kemPubKeySerdeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have v3c := hplK.no_veneers kemPubKeySerdeAtom.id 0x3c
  have v4c := hplK.no_veneers kemPubKeySerdeAtom.id 0x4c
  have v70 := hplK.no_veneers kemPubKeySerdeAtom.id 0x70
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  set outLen := 1 + keyBytes.length
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [kemKeySerdeDeserSpec]
  sym_open_inv RustBoxSliceOwn as ⟨keyBufPtr, hx8, hx0, hsret24, hout_le, hphys, hslots,
    hkey16, hkey63, hkey_ne, hkey_bnd⟩
  subst hx8 hx0
  have hkey_toNat : (BitVec.ofNat 64 keyBytes.length).toNat = keyBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hout_toNat : (BitVec.ofNat 64 outLen).toNat = outLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 64; stack_frame split (rb.sp - 64#64) [16, 16, 16, 16]
  sym_steps
  sym_branch hovf
  · exfalso; simp [hkey_toNat] at hovf; omega
  · rw [bv_ofNat_add_one keyBytes.length]
    sym_branch h63
    · sym_steps; sym_call hshim; sym_steps
      have halloc1 := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs
        randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor outLen
        remPhys remSlots6400
      have h1_toNat : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      have hp1 :
          (BitVec.ofNat 64 outLen).toNat = outLen ∧ 1 ≤ outLen ∧ outLen ≤ 2 ^ 30 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ outLen ∧
          poolAllocPhys outLen ≤ remPhys ∧ poolAllocSlots6400 outLen ≤ remSlots6400 :=
        ⟨hout_toNat, by omega, hout_le, by decide, by rw [h1_toNat]; omega,
          by dsimp only [outLen]; omega, by dsimp only [outLen]; omega⟩
      sym_call halloc1
      sym_open_inv as ⟨hbuf1_ne, _, _, hbuf1_bnd⟩
      obtain ⟨buf1Ptr, hbuf1_eq⟩ := exists_eq_of_ne hbuf1_ne
      rw [hbuf1_eq] at hbuf1_ne hbuf1_bnd ⊢
      have hbuf1_bnd : buf1Ptr.toNat + outLen ≤ 2 ^ 64 := by omega
      sym_branch hoom1
      · exfalso; simp [hbuf1_ne] at hoom1
      · rw [show outLen = 1 + keyBytes.length from rfl,
            ptsToUninit_add (addr := buf1Ptr) (m := 1) (n := keyBytes.length) (by omega)]
        sym_steps
        have h8b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 := rfl
        rw [h8b]
        sym_branch hcbz
        · have hlen0 : keyBytes.length = 0 := by
            have heq := beq_iff_eq.mp hcbz
            have ht := congrArg BitVec.toNat heq
            rw [hkey_toNat] at ht; exact ht
          have hnil : keyBytes = [] := List.eq_nil_of_length_eq_zero hlen0
          have hun0 : ptsToUninit (buf1Ptr + 1#64) keyBytes.length = emp := by
            rw [hlen0, ptsToUninit_zero]
          sep_rw [Entails.of_eq hun0]
          have h8eq : ptsTo buf1Ptr .full [8#8] = ptsTo buf1Ptr .full (8#8 :: keyBytes) := by
            rw [hnil]
          sep_rw [Entails.of_eq h8eq]
          have hkey_repack :
              (ptsToU64 rb.x0 dqKey keyBufPtr ∗
               ptsToU64 (rb.x0 + 8#64) dqKey (BitVec.ofNat 64 keyBytes.length) ∗
               (if keyBytes.length = 0 then emp
                else ptsTo keyBufPtr dqKey keyBytes ∗
                  (if dqKey = .full then MallocngBlock γ keyBufPtr keyBytes.length else emp))) ⊢
              RustBoxSliceOwn (MallocngBlock γ) rb.x0 dqKey keyBytes := by
            unfold RustBoxSliceOwn
            refine Entails.trans ?_ (sepExists_intro _ keyBufPtr)
            exact pure_sepConj_intro_left ⟨hkey16, hkey63, hkey_ne, hkey_bnd⟩ Entails.rfl
          sep_rw [hkey_repack]
          sym_bind_regs rbMid
          have hcs_mid :
              rbMid.x25 = rb.x25 ∧ rbMid.x26 = rb.x26 ∧ rbMid.x27 = rb.x27 ∧ rbMid.x28 = rb.x28 ∧
              rbMid.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
              rbMid.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
              rbMid.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
              rbMid.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
              rbMid.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
              rbMid.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
              rbMid.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
              rbMid.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by
            dsimp only [rbMid]
            repeat cases ‹CalleeSavedPreserved _ _›
            try dsimp only at *
            refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              exact Eq.trans ‹_› ‹_›
          refine Reaches.mono_pre (by sep_perm)
            (kem_key_serde_tail_ok (keyOwn := RustBoxSliceOwn (MallocngBlock γ) rb.x0 dqKey keyBytes)
              hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hplK hctxK hrt hm
              rb rbMid buf1Ptr keyBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
              hsp hsp_bound hsret24 hout_le hphys hslots hbuf1_ne hbuf1_bnd
              rfl rfl rfl rfl hcs_mid.1 hcs_mid.2.1 hcs_mid.2.2.1 hcs_mid.2.2.2.1
              hcs_mid.2.2.2.2.1 hcs_mid.2.2.2.2.2.1 hcs_mid.2.2.2.2.2.2.1 hcs_mid.2.2.2.2.2.2.2.1
              hcs_mid.2.2.2.2.2.2.2.2.1 hcs_mid.2.2.2.2.2.2.2.2.2.1
              hcs_mid.2.2.2.2.2.2.2.2.2.2.1 hcs_mid.2.2.2.2.2.2.2.2.2.2.2)
        · have hne0 : keyBytes.length ≠ 0 := by intro h; simp [h] at hcbz
          simp only [hne0, ↓reduceIte]
          sym_steps
          have hmc1 := memcpy_in_rt_ctx (onExit := onExit) dqKey keyBytes hplR hrt
          have hmc1_pure :
              keyBytes.length = (BitVec.ofNat 64 keyBytes.length).toNat ∧
              (buf1Ptr + 1#64).toNat + (BitVec.ofNat 64 keyBytes.length).toNat ≤ 2 ^ 64 ∧
              keyBufPtr.toNat + (BitVec.ofNat 64 keyBytes.length).toNat ≤ 2 ^ 64 :=
            ⟨hkey_toNat.symm, by rw [hkey_toNat]; have : buf1Ptr.toNat + (1 + keyBytes.length) ≤ 2 ^ 64 := hbuf1_bnd; bv_omega, by omega⟩
          sym_call hmc1
          sym_open_inv
          have hjoin8 :
              (ptsTo buf1Ptr .full [8#8] ∗ ptsTo (buf1Ptr + 1#64) .full keyBytes) =
                ptsTo buf1Ptr .full (8#8 :: keyBytes) := by
            have h := ptsTo_append (addr := buf1Ptr) (dq := .full) (bs1 := [8#8]) (bs2 := keyBytes)
              (by simp [outLen] at hbuf1_bnd ⊢; omega)
            simpa using h.symm
          sep_rw [Entails.of_eq hjoin8]
          have hkey_repack :
              (ptsToU64 rb.x0 dqKey keyBufPtr ∗
               ptsToU64 (rb.x0 + 8#64) dqKey (BitVec.ofNat 64 keyBytes.length) ∗
               ptsTo keyBufPtr dqKey keyBytes ∗
               (if dqKey = .full then MallocngBlock γ keyBufPtr keyBytes.length else emp)) ⊢
              RustBoxSliceOwn (MallocngBlock γ) rb.x0 dqKey keyBytes := by
            unfold RustBoxSliceOwn
            refine Entails.trans ?_ (sepExists_intro _ keyBufPtr)
            simp only [hne0, ↓reduceIte]
            refine pure_sepConj_intro_left ⟨hkey16, hkey63, hkey_ne, hkey_bnd⟩ ?_
            sep_perm
          sep_rw [hkey_repack]
          sym_bind_regs rbMid
          have hcs_mid :
              rbMid.x25 = rb.x25 ∧ rbMid.x26 = rb.x26 ∧ rbMid.x27 = rb.x27 ∧ rbMid.x28 = rb.x28 ∧
              rbMid.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
              rbMid.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
              rbMid.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
              rbMid.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
              rbMid.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
              rbMid.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
              rbMid.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
              rbMid.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by
            dsimp only [rbMid]
            repeat cases ‹CalleeSavedPreserved _ _›
            try dsimp only at *
            refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
          refine Reaches.mono_pre (by sep_perm)
            (kem_key_serde_tail_ok (keyOwn := RustBoxSliceOwn (MallocngBlock γ) rb.x0 dqKey keyBytes)
              hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hplK hctxK hrt hm
              rb rbMid buf1Ptr keyBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
              hsp hsp_bound hsret24 hout_le hphys hslots hbuf1_ne hbuf1_bnd
              rfl rfl rfl rfl hcs_mid.1 hcs_mid.2.1 hcs_mid.2.2.1 hcs_mid.2.2.2.1
              hcs_mid.2.2.2.2.1 hcs_mid.2.2.2.2.2.1 hcs_mid.2.2.2.2.2.2.1 hcs_mid.2.2.2.2.2.2.2.1
              hcs_mid.2.2.2.2.2.2.2.2.1 hcs_mid.2.2.2.2.2.2.2.2.2.1
              hcs_mid.2.2.2.2.2.2.2.2.2.2.1 hcs_mid.2.2.2.2.2.2.2.2.2.2.2)
    · exfalso; rw [getLsbD_63_false_of_lt (by omega)] at h63; simp at h63

/-- Symbol-addressed `<kem::Key<Public> as KeySerde>::serialize` (`Xs3`, `0-sorry` wrapper). -/
theorem kem_pub_key_serde_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr kemPubKeySerdeSym) ctx
      (kemKeySerdeDeserSpec γ pl sretPtr keyPtr dqKey keyBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_kem_pub_serde]
  exact kem_pub_key_serde_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplK hctxK hrt hm sretPtr keyPtr dqKey keyBytes
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `<kem::Key<Secret> as KeySerde>::serialize` (`Xs4`, `0-sorry` via verified
ICF alias to `Xs3`!). -/
theorem kem_secret_key_serde_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr kemSecretKeySerdeSym) ctx
      (kemKeySerdeDeserSpec γ pl sretPtr keyPtr dqKey keyBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_kem_secret_serde]
  exact kem_pub_key_serde_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplK hctxK hrt hm sretPtr keyPtr dqKey keyBytes
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- `0-sorry` assembly of `ProtocolKeygenContracts` from `C03`–`C06`. -/
theorem protocol_keygen_contracts_of_parts
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hidSer : ∀ selfPtr dqSelf ik sk gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr identityKeyPairSerializeSym) ctx
        (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paF saF rp rs))
    (hpkSer : ∀ sretPtr selfPtr dqSelf pubB privB id gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr preKeyRecordSerializeSym) ctx
        (preKeyRecordSerializeDeserSpec γ pl sretPtr selfPtr dqSelf pubB privB id
          gid0 ma0 m0 paF saF rp rs))
    (hpkNew : ∀ sretPtr kpPtr dqKp id kp gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr preKeyRecordNewSym) ctx
        (preKeyRecordNewDeserSpec γ pl sretPtr kpPtr dqKp id kp gid0 ma0 m0 paF saF rp rs))
    (hpkPub : ∀ sretPtr selfPtr dqSelf pubB privB id,
      AbiCallOk onExit (pl.symAddr preKeyRecordPublicKeySym) ctx
        (preKeyRecordPublicKeySpec (MallocngBlock γ) sretPtr selfPtr dqSelf pubB privB id)) :
    ProtocolKeygenContracts onExit pl ctx γ where
  identity_key_pair_serialize_ok := hidSer
  pre_key_record_serialize_ok := hpkSer
  pre_key_record_new_ok := hpkNew
  pre_key_record_public_key_ok := hpkPub
  public_key_serialize_ok := public_key_serialize_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hcore hrt hm
  private_key_serialize_ok := private_key_serialize_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hcore hrt hm
  curve_pub_key_serde_ok := curve_pub_key_serde_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hplK hcore hctxK hrt hm
  curve_priv_key_serde_ok := curve_priv_key_serde_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplP hplK hcore hctxK hrt hm
  kem_pub_key_serde_ok := kem_pub_key_serde_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplK hctxK hrt hm
  kem_secret_key_serde_ok := kem_secret_key_serde_deser_sym_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplR hplK hctxK hrt hm

end LibsignalBinary.Proofs.Protocol.KeygenKeySerde
