/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AtomSepHoareBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import ProofLib.ABI.FrameAuto

/-!
# Shared Image-Free Spatial Lenses & Callee Wrappers for Mutant `initiate` (`NatTail.InitiateHelpers`)

Provides `CliHrmLoadedCtx`-free callee wrappers (`coins_fill_uninit_drop_ok`, `coins4_step_ok`,
`memcpy_uninit_ctx_ok`, `vt_slot_*_ok`, `cst8_off48_u64_of_ro`, `kem_ct_serialize_borrowed_ok`),
parameterized `InitiateWakerSlotsAt`, and reusable happy-path stack/bundle/session spatial lenses
shared by the `Natural/Bug06` and `Natural/Bug34` `initiate` proofs.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.InitiateHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded Reaches emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left sepImp sepImp_intro
  ptsTo_append ptsToUninit_add ptsTo_halve ptsTo_agree
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  listNatSum UninitSegments ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ChainKeyAt
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsPlacement CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length coinsFillSym
  coinsFillUninitSpec coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  kemCiphertextSerializeSym BoxSliceRegsOwn CurveAgreementResultOwn SpqrParamsOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom
  kyberPreKeyStoreVtAtom loadSessionSym storeSessionSym getIdentityKeyPairSym
  getLocalRegistrationIdSym saveIdentitySym isTrustedIdentitySym getIdentitySym
  getSignedPreKeySym getPreKeySym removePreKeySym getKyberPreKeySym markKyberPreKeyUsedSym
  StoresTraitVtablesLoaded
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initSpqrParams coinsFillUninitDropSpec clampScalar_toList_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  sepImp_mp_swap split_ptsTo_word64_dq split_ptsTo_word128_dq
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  drop_min_length_eq InitiateParams75c
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (mk_lens)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4 (InitiateParams45a)

/-! ## 1. `CliHrmLoadedCtx`-Free Callee & Vtable Wrappers -/

/-- Parameterized `24`-byte `Waker` / `Context` block at `base` (using mutant waker vtable addr). -/
@[expose] def InitiateWakerSlotsAt (wvt base : BitVec 64) : SepProp :=
  ptsToU64 base .full wvt ∗
  ptsToU64 (base + 8#64) .full wvt ∗
  ptsToU64 (base + 16#64) .full 0#64

theorem reaches_forget_1600 {onExit : ProcessOutcome → Prop} {pc p : BitVec 64}
    {w0 w1 w2 : BitVec 64} {P F : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ F)
    (hcont : Reaches onExit pc (ptsToUninit p 24 ∗ F) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_u64 p w0 (Entails.trans h (by sep_perm)) ?_
  refine reaches_forget_u64 (p + 8#64) w1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 16#64) w2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) hcont

theorem reaches_forget_wakerSlotsAt {onExit : ProcessOutcome → Prop}
    {pc wvt base : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ InitiateWakerSlotsAt wvt base ∗ R)
    (hk : Reaches onExit pc (ptsToUninit base 24 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_1600 (p := base) (w0 := wvt) (w1 := wvt) (w2 := 0#64)
    (Entails.trans hperm (by dsimp only [InitiateWakerSlotsAt]; sep_perm)) hk

theorem memcpy_uninit_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqSrc : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmem : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) :=
  AbiCallOk.mono_ctx hmem (memcpy_uninit_sym_ok (onExit := onExit) (pl := pl) dqSrc bs hsym)

theorem coins_fill_uninit_drop_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CoinsPlacement pl) (hcoins : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillUninitDropSpec pl dqTape dstPtr nextPtr len tape) := by
  have hraw := AbiCallOk.mono_ctx hcoins
    (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape hpl Entails.rfl)
  intro rb cap hsp hcap
  exact Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [coinsFillUninitSpec, coinsFillUninitDropSpec]; sep_cancel)))))
    (hraw rb cap hsp hcap)

theorem cst8_off48_u64_of_ro {pl : LinkPlacement} {ctx : SepProp}
    {a : ObjDataAtom}
    (hro : ctx ⊢ RODataAtomLoaded a pl)
    (hnorel : a.relocs = [])
    (hbytes : a.bytes = leBytes64 0x0000000100000000#64)
    (hsz : a.size = 8) :
    ctx ⊢ ptsToU64 (pl.atomAddr a.id) .discarded 0x0000000100000000#64 := by
  have hb : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded a.bytes :=
    roDataAtomLoaded_noRelocs hnorel (by rw [hbytes, hsz]; rfl)
  dsimp only [ptsToU64]; rw [← hbytes]
  exact Entails.trans hro hb

local macro "vt_slot_from_stores" hst:ident : tactic =>
  `(tactic| exact Entails.trans $hst (by
    dsimp only [StoresTraitVtablesLoaded]
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left (by simp only [h, and_self]) (by sep_cancel)))

theorem vt_slot_load_session_ok {pl : LinkPlacement} {ctx : SepProp}
    (hst : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded
        (pl.symAddr loadSessionSym) := by vt_slot_from_stores hst

theorem vt_slot_store_session_ok {pl : LinkPlacement} {ctx : SepProp}
    (hst : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded
        (pl.symAddr storeSessionSym) := by vt_slot_from_stores hst

theorem vt_slot_get_id_kp_ok {pl : LinkPlacement} {ctx : SepProp}
    (hst : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded
        (pl.symAddr getIdentityKeyPairSym) := by vt_slot_from_stores hst

theorem vt_slot_get_local_reg_ok {pl : LinkPlacement} {ctx : SepProp}
    (hst : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded
        (pl.symAddr getLocalRegistrationIdSym) := by vt_slot_from_stores hst

theorem vt_slot_save_identity_ok {pl : LinkPlacement} {ctx : SepProp}
    (hst : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded
        (pl.symAddr saveIdentitySym) := by vt_slot_from_stores hst

theorem vt_slot_is_trusted_id_ok {pl : LinkPlacement} {ctx : SepProp}
    (hst : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded
        (pl.symAddr isTrustedIdentitySym) := by vt_slot_from_stores hst

/-! ## 2. 4-Byte `coins_fill` Step & `initKemCoins` Packing -/

@[expose] def drawWord (tape1 : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  word32OfBytesLE (coinsDraw (tape1.drop (4 * k)) 4).1 0

@[expose] def npAfter (np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : BitVec 64 :=
  np1 + BitVec.ofNat 64 (min tape1.length (4 * k))

@[expose] def coins4StepSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1 = 4#64 ∧ dstPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 dstPtr .full 0#32 ∗
    CoinsState pl dqTape (npAfter np1 tape1 k) (tape1.drop (4 * k))
  post := fun _ _ =>
    ptsToU32 dstPtr .full (drawWord tape1 k) ∗
    CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1)))

#derive_abi_frames coins4StepSpec

theorem coins4_step_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat)
    (hpl : CoinsPlacement pl) (hcoins : ctx ⊢ CoinsCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coins4StepSpec pl dqTape dstPtr np1 tape1 k) := by
  have hraw := coins_fill_uninit_drop_ctx_ok (onExit := onExit) dqTape dstPtr
    (npAfter np1 tape1 k) 4 (tape1.drop (4 * k)) hpl hcoins
  intro rb cap hsp hcap; dsimp only [coins4StepSpec]; sym_open_inv as ⟨h0, h1, hb⟩
  refine reaches_forget_ptsTo_len (bs := leBytes32 0#32) dstPtr 4 rfl
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  have h1' : rb.x1.toNat = 4 := by rw [h1]; rfl
  have hp : ptsTo dstPtr .full (coinsDraw (tape1.drop (4 * k)) 4).1 =
      ptsToU32 dstPtr .full (drawWord tape1 k) := by
    dsimp only [ptsToU32, drawWord]
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := (coinsDraw (tape1.drop (4 * k)) 4).1)
        (off := 0) (by simp [coinsDraw_fst_length]),
      List.drop_zero, List.take_of_length_le (by simp [coinsDraw_fst_length])]
  have hc : CoinsState pl dqTape
        (npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4))
        ((tape1.drop (4 * k)).drop (min (tape1.drop (4 * k)).length 4)) =
      CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1))) := by
    rw [drop_min_length_eq, List.drop_drop, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hmin : min tape1.length (4 * k) + min (tape1.drop (4 * k)).length 4 =
        min tape1.length (4 * (k + 1)) := by simp [List.length_drop]; omega
    have hnp : npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4) =
        npAfter np1 tape1 (k + 1) := by dsimp only [npAfter]; rw [← hmin]; bv_omega
    rw [hnp]
  refine Reaches.mono_pre
    (by dsimp only [coinsFillUninitDropSpec]
        rw [pure_eq_emp ⟨h0, h1', hb⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [coinsFillUninitDropSpec]; rw [hp, hc]; exact Entails.rfl)))))
      (hraw rb cap hsp hcap))

theorem drawWord_trunc8 (tape1 : List (BitVec 8)) (i : Nat) :
    (drawWord tape1 i).truncate 8 = (coinsDraw (tape1.drop (4 * i)) 4).1.getD 0 0#8 := by
  dsimp only [drawWord]
  have hd : (coinsDraw (tape1.drop (4 * i)) 4).1.length = 4 := coinsDraw_fst_length _ 4
  rcases hcs : (coinsDraw (tape1.drop (4 * i)) 4).1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    <;> try (exfalso; rw [hcs] at hd; simp at hd; done)
  have hle := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  rw [List.drop_zero] at hle
  have hhead := congrArg List.head? hle
  unfold leBytes32 at hhead
  simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
  simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)

private def sepChunks (p : BitVec 64) : List (List (BitVec 8)) → SepProp
  | [] => emp
  | [bs] => ptsTo p .full bs
  | bs :: rest => ptsTo p .full bs ∗ sepChunks (p + BitVec.ofNat 64 bs.length) rest

private theorem ptsTo_flatten_eq_sepChunks :
    ∀ (xs : List (List (BitVec 8))) (p : BitVec 64),
      xs.flatten.length ≤ 2 ^ 64 → xs ≠ [] → ptsTo p .full xs.flatten = sepChunks p xs
  | [], _, _, hne => absurd rfl hne
  | [bs], _, _, _ => by simp [sepChunks]
  | bs :: bs2 :: rest, p, hle, _ => by
    have hl : bs.length + (bs2 :: rest).flatten.length ≤ 2 ^ 64 := by simpa using hle
    rw [List.flatten_cons, ptsTo_append (addr := p) (dq := .full) hl,
      ptsTo_flatten_eq_sepChunks (bs2 :: rest) (p + BitVec.ofNat 64 bs.length) (by omega) (by simp)]
    rfl

private def byteChain (p : BitVec 64) : List (BitVec 8) → SepProp
  | [] => emp
  | [b] => ptsToU8 p .full b
  | b :: rest => ptsToU8 p .full b ∗ byteChain (p + 1#64) rest

private theorem byteChain_eq_ptsTo :
    ∀ (bs : List (BitVec 8)) (p : BitVec 64), bs.length ≤ 2 ^ 64 → bs ≠ [] →
      byteChain p bs = ptsTo p .full bs
  | [], _, _, hne => absurd rfl hne
  | [_], _, _, _ => rfl
  | b :: b2 :: rest, p, hle, _ => by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [b]) (bs2 := b2 :: rest)
      (by simp only [List.length_cons, List.length_nil] at hle ⊢; omega)
    dsimp only [byteChain]
    rw [byteChain_eq_ptsTo (b2 :: rest) (p + 1#64)
      (by simp only [List.length_cons] at hle ⊢; omega) (List.cons_ne_nil _ _)]
    simpa [ptsToU8] using h.symm

theorem join_kem_coins_32 (p : BitVec 64) (tape1 : List (BitVec 8)) :
    (ptsToU8 p .full ((drawWord tape1 0).truncate 8) ∗
      ptsToU8 (p + 1#64) .full ((drawWord tape1 1).truncate 8) ∗
      ptsToU8 (p + 2#64) .full ((drawWord tape1 2).truncate 8) ∗
      ptsToU8 (p + 3#64) .full ((drawWord tape1 3).truncate 8) ∗
      ptsToU8 (p + 4#64) .full ((drawWord tape1 4).truncate 8) ∗
      ptsToU8 (p + 5#64) .full ((drawWord tape1 5).truncate 8) ∗
      ptsToU8 (p + 6#64) .full ((drawWord tape1 6).truncate 8) ∗
      ptsToU8 (p + 7#64) .full ((drawWord tape1 7).truncate 8) ∗
      ptsToU8 (p + 8#64) .full ((drawWord tape1 8).truncate 8) ∗
      ptsToU8 (p + 9#64) .full ((drawWord tape1 9).truncate 8) ∗
      ptsToU8 (p + 10#64) .full ((drawWord tape1 10).truncate 8) ∗
      ptsToU8 (p + 11#64) .full ((drawWord tape1 11).truncate 8) ∗
      ptsToU8 (p + 12#64) .full ((drawWord tape1 12).truncate 8) ∗
      ptsToU8 (p + 13#64) .full ((drawWord tape1 13).truncate 8) ∗
      ptsToU8 (p + 14#64) .full ((drawWord tape1 14).truncate 8) ∗
      ptsToU8 (p + 15#64) .full ((drawWord tape1 15).truncate 8) ∗
      ptsToU8 (p + 16#64) .full ((drawWord tape1 16).truncate 8) ∗
      ptsToU8 (p + 17#64) .full ((drawWord tape1 17).truncate 8) ∗
      ptsToU8 (p + 18#64) .full ((drawWord tape1 18).truncate 8) ∗
      ptsToU8 (p + 19#64) .full ((drawWord tape1 19).truncate 8) ∗
      ptsToU8 (p + 20#64) .full ((drawWord tape1 20).truncate 8) ∗
      ptsToU8 (p + 21#64) .full ((drawWord tape1 21).truncate 8) ∗
      ptsToU8 (p + 22#64) .full ((drawWord tape1 22).truncate 8) ∗
      ptsToU8 (p + 23#64) .full ((drawWord tape1 23).truncate 8) ∗
      ptsToU8 (p + 24#64) .full ((drawWord tape1 24).truncate 8) ∗
      ptsToU8 (p + 25#64) .full ((drawWord tape1 25).truncate 8) ∗
      ptsToU8 (p + 26#64) .full ((drawWord tape1 26).truncate 8) ∗
      ptsToU8 (p + 27#64) .full ((drawWord tape1 27).truncate 8) ∗
      ptsToU8 (p + 28#64) .full ((drawWord tape1 28).truncate 8) ∗
      ptsToU8 (p + 29#64) .full ((drawWord tape1 29).truncate 8) ∗
      ptsToU8 (p + 30#64) .full ((drawWord tape1 30).truncate 8) ∗
      ptsToU8 (p + 31#64) .full ((drawWord tape1 31).truncate 8)) ⊢
    ptsTo p .full (initKemCoins tape1) := by
  have h := byteChain_eq_ptsTo ((List.range 32).map fun i => (drawWord tape1 i).truncate 8) p
    (by simp) (by simp)
  have hkc : ((List.range 32).map fun i => (drawWord tape1 i).truncate 8) = initKemCoins tape1 := by
    unfold initKemCoins; exact List.map_congr_left fun i _ => drawWord_trunc8 tape1 i
  rw [← hkc, ← h]
  rw [show List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] by decide]
  simp only [List.map_cons, List.map_nil, byteChain, BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

/-! ## 3. Shared Pure & Spatial Splitters, Lenses, & Borrowed KEM Serialize -/

theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns :=
  hsum ▸ ptsToUninit_eq_segments ns a hb

theorem getD_of_drop_cons {bs rest : List (BitVec 8)} {k : Nat} {b d : BitVec 8}
    (h : bs.drop k = b :: rest) : bs.getD k d = b := by
  rw [List.getD_eq_getElem?_getD, show bs[k]? = (bs.drop k)[0]? by simp [List.getElem?_drop], h]
  rfl

theorem obtain_bytes7 {bs : List (BitVec 8)} (h : bs.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

theorem split32_qpair (p : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p d bs =
      (ptsToU128 p d (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) d (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128_dq p d (n := 16) h, split_ptsTo_word128_dq (p + 16#64) d (n := 0) (by simp [h]),
    List.eq_nil_of_length_eq_zero (by simp [h] : ((bs.drop 16).drop 16).length = 0),
    AtomSep.ptsTo_nil, sepConj_emp]

theorem split32_8_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU128 (p + 8#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word64 p (n := 24) hl, split_ptsTo_word128 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 16).drop 8).length = 0),
    AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_u64_split44 (p w : BitVec 64) (v : BitVec 32)
    (hle : leBytes64 w = leBytes32 v ++ leBytes32 0#32) :
    ptsToU64 p .full w =
      (ptsTo p .full (leBytes32 v) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  dsimp only [ptsToU64]
  have hs := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 v) (bs2 := leBytes32 0#32) (by simp)
  rw [hle, hs, show BitVec.ofNat 64 (leBytes32 v).length = 4#64 from rfl]

theorem ptsTo_append_len (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (h1 : bs1.length = n) (hsum : n + bs2.length ≤ 2 ^ 64) :
    (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n) .full bs2) =
      ptsTo p .full (bs1 ++ bs2) := by
  have j := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rw [h1] at j; exact j

theorem ptsToU32_pair_eq (addr : BitVec 64) (w0 w1 : BitVec 32) :
    (ptsToU32 addr .full w0 ∗ ptsToU32 (addr + 4#64) .full w1) =
      ptsTo addr .full (leBytes32 w0 ++ leBytes32 w1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1)
    (by simp [leBytes32])).symm

theorem pack64_lo32 (a b : BitVec 32) :
    (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)).truncate 32 = a := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

theorem pack64_hi32 (a b : BitVec 32) :
    ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = b := by
  ext i hi
  simp [BitVec.truncate_eq_setWidth, show 32 + i < 64 by omega]
  simp [BitVec.getLsbD, BitVec.getElem_eq_testBit_toNat]

private theorem leBytes64_pack32 (a b : BitVec 32) :
    leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = leBytes32 a ++ leBytes32 b := by
  have hb : ∀ (k : Nat), k < 4 →
      ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (8 * k)).truncate 8 =
        (a >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi
    simp [BitVec.truncate_eq_setWidth, show 8 * k + i < 64 by omega, show 8 * k + i < 32 by omega]
  have hc : ∀ (k : Nat), k < 4 →
      ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (32 + 8 * k)).truncate 8 =
        (b >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi
    have ha0 : a.getLsbD (32 + 8 * k + i) = false := by
      have hlt : a.toNat < 2 ^ (32 + 8 * k + i) :=
        Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    simp [BitVec.truncate_eq_setWidth, show 32 + 8 * k + i < 64 by omega,
      show ¬(32 + 8 * k + i < 32) by omega, ha0, show 32 + 8 * k + i - 32 = 8 * k + i by omega]
  unfold leBytes64 leBytes32
  have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
  have h4 := hc 0 (by decide); have h5 := hc 1 (by decide)
  have h6 := hc 2 (by decide); have h7 := hc 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.ushiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2 (congrArg₂ List.cons h3
    (congrArg₂ List.cons h4 (congrArg₂ List.cons h5 (congrArg₂ List.cons h6 (congrArg₂ List.cons h7 rfl)))))))

theorem fold_initKeyPairFromRaw32 (p : BitVec 64) {raw : List (BitVec 8)}
    (h32 : raw.length = 32) (hp : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes raw)) ∗
      ptsTo (p + 32#64) .full (clampScalarBytes raw)) ⊢
    KeyPairAt p .full (initKeyPairFromRaw32 raw h32) := by
  have hc := clampScalar_toList_eq h32
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, initKeyPairFromRaw32]
  rw [pure_eq_emp hp, pure_eq_emp (by omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, hc]; exact Entails.rfl

private theorem ptsTo_u32_tail_eq_u64 (p : BitVec 64) (d : Dfrac) (w : BitVec 32)
    {t4 : List (BitVec 8)} (hl4 : t4.length = 4) :
    (ptsToU32 p d w ∗ ptsTo (p + 4#64) d t4) =
      ptsToU64 p d (word64OfBytesLE (leBytes32 w ++ t4) 0) := by
  have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 w) (bs2 := t4) (by simp [hl4])).symm
  rw [show BitVec.ofNat 64 (leBytes32 w).length = 4#64 from rfl] at ha
  dsimp only [ptsToU32]
  rw [ha, split_ptsTo_word64_dq p d (n := 0) (by simp [hl4]),
    List.eq_nil_of_length_eq_zero (by simp [hl4] : ((leBytes32 w ++ t4).drop 8).length = 0),
    AtomSep.ptsTo_nil, sepConj_emp]

theorem optPreKeyIdAt_reloc_u64 (src dst : BitVec 64) (dq : Dfrac)
    (opt : Option (BitVec 32)) (hdst : dst.toNat + 8 ≤ 2 ^ 64) :
    OptPreKeyIdAt src dq opt ⊢ ∃ₛ w : BitVec 64,
      ptsToU64 src dq w ∗
      (ptsToU64 src dq w -∗ OptPreKeyIdAt src dq opt) ∗
      (ptsToU64 dst .full w -∗ OptPreKeyIdAt dst .full opt) := by
  have hmk : ∀ (w : BitVec 64) (Q1 Q2 : SepProp),
      (ptsToU64 src dq w ⊢ Q1) → (ptsToU64 dst .full w ⊢ Q2) →
      ptsToU64 src dq w ⊢ ∃ₛ w' : BitVec 64,
        ptsToU64 src dq w' ∗ (ptsToU64 src dq w' -∗ Q1) ∗ (ptsToU64 dst .full w' -∗ Q2) := fun w Q1 Q2 h1 h2 => by
    refine Entails.trans ?_ (sepExists_intro _ w)
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq w), ← sepConj_emp (ptsToU64 src dq w ∗ emp)]
    rw [sepConj_assoc]
    exact sepConj_mono_right _ (sepConj_mono (sepImp_intro (by rw [emp_sepConj]; exact h1))
      (sepImp_intro (by rw [emp_sepConj]; exact h2)))
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]
    refine sepExists_elim fun t4 => pure_sepConj_elim_left fun ⟨hs, hl4⟩ => ?_
    rw [ptsTo_u32_tail_eq_u64 src dq 0#32 hl4]
    exact hmk _ _ _
      (Entails.trans (by rw [← ptsTo_u32_tail_eq_u64 src dq 0#32 hl4, pure_eq_emp ⟨hs, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4))
      (Entails.trans (by rw [← ptsTo_u32_tail_eq_u64 dst .full 0#32 hl4, pure_eq_emp ⟨hdst, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4))
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hs => ?_
    have hl : (leBytes32 id).length = 4 := rfl
    change ptsToU32 src dq 1#32 ∗ ptsTo (src + 4#64) dq (leBytes32 id) ⊢ _
    rw [ptsTo_u32_tail_eq_u64 src dq 1#32 hl]
    exact hmk _ _ _
      (by
        change _ ⊢ ⌜src.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 src dq 1#32 ∗ ptsTo (src + 4#64) dq (leBytes32 id)
        rw [ptsTo_u32_tail_eq_u64 src dq 1#32 hl, pure_eq_emp hs, emp_sepConj]; exact Entails.rfl)
      (by
        change _ ⊢ ⌜dst.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 dst .full 1#32 ∗ ptsTo (dst + 4#64) .full (leBytes32 id)
        rw [ptsTo_u32_tail_eq_u64 dst .full 1#32 hl, pure_eq_emp hdst, emp_sepConj]; exact Entails.rfl)

local macro "preKeyBundle_lens_tac" : tactic =>
  `(tactic| (
    unfold PreKeyBundleOwn
    refine sepExists_elim fun p1 => sepExists_elim fun p2 =>
      sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ p1)
    refine Entails.trans ?_ (sepExists_intro _ p2)
    refine Entails.trans ?_ (sepExists_intro _ p3)
    rw [pure_eq_emp hp, emp_sepConj]; sep_perm))

theorem preKeyBundle_spk_preKeyId (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗
        OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) ∗
      ((PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗
          OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) -∗
        PreKeyBundleOwn block ptr dq b) := by preKeyBundle_lens_tac

theorem preKeyBundle_ik_kpk (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) ∗
      ((RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
          IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) -∗
        PreKeyBundleOwn block ptr dq b) := by preKeyBundle_lens_tac

theorem preKeyBundle_opk (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic ∗
      (OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic -∗ PreKeyBundleOwn block ptr dq b) := by
  preKeyBundle_lens_tac

theorem rustBoxSlice_1568_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hlen : bs.length = 1568) :
    RustBoxSliceOwn block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64,
      ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗
      ((ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs) -∗
        RustBoxSliceOwn block ptr dq bs) := by
  unfold RustBoxSliceOwn
  refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hp16, _, hne, hbnd⟩ => ?_
  simp only [hlen, show (1568 = 0) = False by decide, ↓reduceIte] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]
  let Extra := if dq = .full then block bufPtr 1568 else emp
  refine Entails.trans
    (by dsimp only [Extra]; sep_perm :
      _ ⊢ ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗ Extra)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hp16, by decide, hne, hbnd⟩, emp_sepConj]; dsimp only [Extra]; sep_perm

theorem repack_48_32_16 {bs32 bs16 : List (BitVec 8)}
    (h32 : bs32.length = 32) (h16 : bs16.length = 16) :
    let bs48 := bs32 ++ bs16
    (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
        leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32 ∧
    leBytes64 (word64OfBytesLE (bs48.drop 32) 0) ++
      leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16 := by
  intro bs48
  have hw : ∀ k, k + 8 ≤ 32 → leBytes64 (word64OfBytesLE (bs48.drop k) 0) = (bs32.drop k).take 8 := fun k hk => by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]; omega), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32]; omega)]
  have hdrop32 : bs48.drop 32 = bs16 := by simp [bs48, h32]
  have hw2 : ∀ k, k + 8 ≤ 16 → leBytes64 (word64OfBytesLE (bs48.drop (32 + k)) 0) = (bs16.drop k).take 8 := fun k hk => by
    rw [← List.drop_drop, hdrop32, AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [h16]; omega), List.drop_zero]
  refine ⟨?_, ?_⟩
  · have w0 := hw 0 (by decide); have w1 := hw 8 (by decide); have w2 := hw 16 (by decide); have w3 := hw 24 (by decide)
    simp only [List.drop_zero] at w0; rw [List.take_of_length_le (by simp [h32])] at w3
    rw [w0, w1, w2, w3, List.append_assoc,
      show (bs32.drop 16).take 8 ++ bs32.drop 24 = bs32.drop 16 by simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 16),
      show (bs32.drop 8).take 8 ++ bs32.drop 16 = bs32.drop 8 by simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 8),
      List.take_append_drop 8 bs32]
  · have w4 := hw2 0 (by decide); have w5 := hw2 8 (by decide)
    simp only [List.drop_zero] at w4; rw [List.take_of_length_le (by simp [h16])] at w5
    rw [w4, w5, List.take_append_drop]

theorem split_idKp_poll_some (sret dst : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hdst : dst.toNat + 64 ≤ 2 ^ 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ ikTail25 skHead7 mid16 : List (BitVec 8),
      ∃ w55 : BitVec 64, ∃ a63 : BitVec 8,
      ikTail25.length = 25 ∧ skHead7.length = 7 ∧ mid16.length = 16 ∧
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗
        ptsTo (sret + 8#64) .full ((ikTail25 ++ skHead7) ++ mid16) ∗
        ptsToU64 (sret + 0x38#64) .full w55 ∗ ptsToU8 (sret + 0x40#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗
          ptsTo (dst + 7#64) .full (ikTail25 ++ skHead7)) ⊢
        PublicKeyAt dst .full ourIk.publicKey ∗ ptsTo (dst + 32#64) .full skHead7) ∧
      ((ptsTo (dst + 32#64) .full skHead7 ∗ ptsTo (dst + 39#64) .full mid16 ∗
          ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢
        PrivateKeyAt (dst + 32#64) .full ourIdSk) := by
  have hik32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  rcases h_ik : ourIk.publicKey.bytes.toList with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, ikTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_ik] at hik32; simp at hik32; done)
  have hl25 : ikTail25.length = 25 := by rw [h_ik] at hik32; simp at hik32; omega
  let skBs := ourIdSk.bytes.toList
  let skHead7 := skBs.take 7; let mid16 := (skBs.drop 7).take 16
  let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩
    · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [getD_of_drop_cons h31, hr0]
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by
      simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by
      simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16, ?_, ?_, ?_⟩
  · dsimp only [IdentityKeyPairAt, IdentityKeyAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU64, ptsToU8]
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
          (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
            (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗
              ptsTo ((sret + 1#64) + 32#64) .full skBs))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_)
    have hL := ptsTo_flatten_eq_sepChunks [[0#8], ourIk.publicKey.bytes.toList, skBs] sret
      (by simp [skBs, hsk32]) (by simp)
    have hR := ptsTo_flatten_eq_sepChunks
      [[0#8, a0, a1, a2, a3, a4, a5, a6], (ikTail25 ++ skHead7) ++ mid16, leBytes64 w55, [a63]] sret
      (by simp [hl25, hl7, hl16, show (leBytes64 w55).length = 8 from rfl]) (by simp)
    have hfl : [[0#8], ourIk.publicKey.bytes.toList, skBs].flatten =
        [[0#8, a0, a1, a2, a3, a4, a5, a6], (ikTail25 ++ skHead7) ++ mid16, leBytes64 w55, [a63]].flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, h_ik, ← hsk_eq,
        List.cons_append, List.nil_append, List.append_assoc]
    rw [hfl] at hL; have heq := hL.symm.trans hR
    simp only [sepChunks, hik32, hl25, hl7, hl16, List.length_cons, List.length_nil,
      List.length_append, show (leBytes64 w55).length = 8 from rfl, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at heq
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [heq]; exact Entails.rfl
  · dsimp only [PublicKeyAt]; rw [pure_eq_emp (by omega : dst.toNat + 32 ≤ 2 ^ 64), emp_sepConj, h_ik]
    have hL := ptsTo_flatten_eq_sepChunks [[a0, a1, a2, a3, a4, a5, a6], ikTail25 ++ skHead7] dst
      (by simp [hl25, hl7]) (by simp)
    have hR := ptsTo_flatten_eq_sepChunks [a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: ikTail25, skHead7] dst
      (by simp [hl25, hl7]) (by simp)
    have heq := hL.symm.trans (by simpa [List.append_assoc] using hR)
    simp only [sepChunks, hl25, List.length_cons, List.length_nil, Nat.reduceAdd] at heq
    rw [heq]; exact Entails.rfl
  · dsimp only [PrivateKeyAt, ptsToU64, ptsToU8]
    rw [pure_eq_emp (by bv_omega : (dst + 32#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj]
    change _ ⊢ ptsTo (dst + 32#64) .full skBs
    have hR := ptsTo_flatten_eq_sepChunks [skHead7, mid16, leBytes64 w55, [a63]] (dst + 32#64)
      (by simp [hl7, hl16]) (by simp)
    simp only [sepChunks, hl7, hl16, show (leBytes64 w55).length = 8 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd, List.flatten_cons, List.flatten_nil, List.append_nil] at hR
    rw [← hsk_eq]; simp only [List.append_assoc] at hR ⊢; rw [hR]; sep_perm

theorem curveAgr_ok_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (sret : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (hok : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false) :
    CurveAgreementResultOwn heap block pa sa sret sk pk ⊢ ∃ₛ dhPtr : BitVec 64,
      ⌜dhPtr ≠ 0#64 ∧ dhPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sret .full 0#64 ∗ ptsToU64 (sret + 8#64) .full dhPtr ∗
      ptsToU64 (sret + 16#64) .full 32#64 ∗
      ptsTo dhPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ block dhPtr 32 ∗
      heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  dsimp only [CurveAgreementResultOwn]; rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine pure_sepConj_elim_left fun _ => ?_; unfold RustBoxSliceOwn
  rw [← sepConj_assoc, sepConj_comm (ptsToU64 sret .full 0#64), sepConj_assoc, sepExists_sepConj_left]
  refine sepExists_elim fun dhPtr => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hne, hbnd⟩ => ?_
  have hl32 : (x25519Ref sk.bytes pk.bytes).toList.length = 32 := (x25519Ref sk.bytes pk.bytes).2
  simp only [hl32, show (32 = 0) = False by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ dhPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]; sep_perm

theorem reaches_forget_privKey {onExit : ProcessOutcome → Prop} {pc p : BitVec 64}
    {sk : PrivateKey} {P F : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ PrivateKeyAt p .full sk ∗ F)
    (hcont : Reaches onExit pc (ptsToUninit p 32 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre h ?_
  dsimp only [PrivateKeyAt]; simp only [sepConj_assoc]
  exact Reaches.pure_left fun _ =>
    reaches_forget_ptsTo_len p 32 (bs := sk.bytes.toList) (List.Vector.toList_length _)
      (by sep_frame) hcont

theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (p : BitVec 64) (v : BitVec 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU32 p .full v ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 4 ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo_len (bs := leBytes32 v) p 4 rfl hperm hk

theorem reaches_forget_chainKey {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (ck : ChainKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ChainKeyAt p .full ck ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ChainKeyAt]; simp only [sepConj_assoc]
  refine Reaches.pure_left fun _ => ?_
  have hk32 : (keyToBytes32 ck.key).length = 32 := by rw [CryptoGames.HMAC.keyToBytes32.eq_1]; simp
  refine reaches_forget_ptsTo_len p 32 hk32 (by sep_frame; exact Entails.rfl)
    (reaches_forget_u32 (p + 0x20#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit p 32 4 (by decide) (by sep_frame) hk))

@[expose] def kemCtSerializeBorrowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr bufPtr : BitVec 64) (ct : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64 ∧
      mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗
    ptsTo bufPtr .full ct ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗
    ptsTo bufPtr .full ct ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗
    m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)

#derive_abi_frames kemCtSerializeBorrowSpec

theorem kem_ct_serialize_borrowed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortP : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (selfPtr bufPtr : BitVec 64) {ct : List (BitVec 8)} (hlen : ct.length = 1568) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx
      (kemCtSerializeBorrowSpec m selfPtr bufPtr ct pa sa) := by
  let qh : Qp := Qp.full.div2
  have hnot_full : ¬ (Dfrac.own qh = Dfrac.full) := fun h => by
    have hv := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
    dsimp only [qh, Dfrac.full, Qp.div2, Qp.full] at hv; grind
  let Rhalf : SepProp :=
    ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗
    ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗
    ptsTo bufPtr (.own qh) ct
  refine AbiCallOk.conseq
    (spec := (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemCiphertextSerializeSpec m selfPtr (.own qh) ct pa sa).frame Rhalf)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame Rhalf (hproto.kem_ct_serialize_ok selfPtr (.own qh) ct pa sa))
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemCiphertextSerializeSpec, Rhalf, ptsToU64]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hs16, hne, hbnd, hpa, hsa⟩ => ?_
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 bufPtr),
      ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve bufPtr Qp.full ct]
    have hbox : (ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗
        ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗ ptsTo bufPtr (.own qh) ct) ⊢
        RustBoxSliceOwn m.Block selfPtr (.own qh) ct := by
      dsimp only [RustBoxSliceOwn, ptsToU64]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hs16, by omega, hne, by omega⟩, emp_sepConj]
      simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]
      sep_perm
    rw [pure_eq_emp ⟨hx0, hlen, hpa, hsa⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hbox)); sep_perm
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemCiphertextSerializeSpec,
      RustBoxSliceOwn, Rhalf, ptsToU64]
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun b' => ?_
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]
    refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ (ptsTo selfPtr (.own qh) (leBytes64 b') ∗ ptsTo selfPtr (.own qh) (leBytes64 bufPtr)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (AtomSep.extract_pers (ptsTo_agree rfl))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hle_eq => ?_
    have hb_eq : b' = bufPtr := by simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle_eq
    subst hb_eq
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 b'),
      ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve b' Qp.full ct]
    sep_perm

theorem split_createChain_ok (sret dstRk dstCk : BitVec 64) {sendRk : List (BitVec 8)}
    (sendCk : ChainKey) (hrk32 : sendRk.length = 32) (hdstCk : dstCk.toNat + 36 ≤ 2 ^ 64) :
    ∃ (w0 w28 ck0 : BitVec 32) (x20 : BitVec 64) (q4 ck4 qTail : BitVec 128),
      ((ptsTo (sret + 4#64) .full sendRk ∗ ChainKeyAt (sret + 0x24#64) .full sendCk) ⊢
        ptsToU32 (sret + 4#64) .full w0 ∗ ptsToU128 (sret + 8#64) .full q4 ∗
        ptsToU64 (sret + 0x18#64) .full x20 ∗
        ptsToU64 (sret + 0x20#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) ∗
        ptsToU128 (sret + 0x28#64) .full ck4 ∗ ptsToU128 (sret + 0x38#64) .full qTail) ∧
      ((ptsTo dstRk .full (leBytes32 w0) ∗ ptsTo (dstRk + 4#64) .full (leBytes128 q4) ∗
          ptsTo (dstRk + 0x14#64) .full (leBytes64 x20) ∗
          ptsTo (dstRk + 0x1c#64) .full (leBytes32 w28)) ⊢
        ptsTo dstRk .full sendRk) ∧
      ((ptsTo dstCk .full (leBytes32 ck0) ∗ ptsTo (dstCk + 4#64) .full (leBytes128 ck4) ∗
          ptsTo (dstCk + 0x14#64) .full (leBytes128 qTail)) ⊢ ChainKeyAt dstCk .full sendCk) := by
  let ckBs := keyToBytes32 sendCk.key
  have hck32 : ckBs.length = 32 := by simp [ckBs, keyToBytes32]
  let w0 := word32OfBytesLE sendRk 0; let q4 := word128OfBytesLE (sendRk.drop 4) 0
  let x20 := word64OfBytesLE (sendRk.drop 20) 0; let w28 := word32OfBytesLE (sendRk.drop 28) 0
  let ck0 := word32OfBytesLE ckBs 0; let ck4 := word128OfBytesLE (ckBs.drop 4) 0
  let qTail := word128OfBytesLE (ckBs.drop 20 ++ leBytes32 sendCk.index) 0
  have ew0 : leBytes32 w0 = sendRk.take 4 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk) (off := 0) (by omega)
  have eq4 : leBytes128 q4 = (sendRk.drop 4).take 16 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sendRk.drop 4) (off := 0) (by simp [hrk32])
  have ex20 : leBytes64 x20 = (sendRk.drop 20).take 8 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := sendRk.drop 20) (off := 0) (by simp [hrk32])
  have ew28 : leBytes32 w28 = sendRk.drop 28 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk.drop 28) (off := 0) (by simp [hrk32]),
      List.drop_zero, List.take_of_length_le (by simp [hrk32])]
  have hrk_eq : leBytes32 w0 ++ (leBytes128 q4 ++ (leBytes64 x20 ++ leBytes32 w28)) = sendRk := by
    rw [ew0, eq4, ex20, ew28,
      show (sendRk.drop 20).take 8 ++ sendRk.drop 28 = sendRk.drop 20 by
        simpa [List.drop_drop] using List.take_append_drop 8 (sendRk.drop 20),
      show (sendRk.drop 4).take 16 ++ sendRk.drop 20 = sendRk.drop 4 by
        simpa [List.drop_drop] using List.take_append_drop 16 (sendRk.drop 4),
      List.take_append_drop]
  have eck0 : leBytes32 ck0 = ckBs.take 4 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := ckBs) (off := 0) (by omega)
  have eck4 : leBytes128 ck4 = (ckBs.drop 4).take 16 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 4) (off := 0) (by simp [hck32])
  have eqTail : leBytes128 qTail = ckBs.drop 20 ++ leBytes32 sendCk.index := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 20 ++ leBytes32 sendCk.index)
        (off := 0) (by simp [hck32]),
      List.drop_zero, List.take_of_length_le (by simp [hck32])]
  have hck_eq : leBytes32 ck0 ++ (leBytes128 ck4 ++ ckBs.drop 20) = ckBs := by
    rw [eck0, eck4,
      show (ckBs.drop 4).take 16 ++ ckBs.drop 20 = ckBs.drop 4 by
        simpa [List.drop_drop] using List.take_append_drop 16 (ckBs.drop 4),
      List.take_append_drop]
  have hrk_pts : ∀ p : BitVec 64, ptsTo p .full sendRk =
      (ptsTo p .full (leBytes32 w0) ∗ ptsTo (p + 4#64) .full (leBytes128 q4) ∗
        ptsTo (p + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (p + 0x1c#64) .full (leBytes32 w28)) := fun p => by
    have h := ptsTo_flatten_eq_sepChunks [leBytes32 w0, leBytes128 q4, leBytes64 x20, leBytes32 w28] p
      (by simp [show (leBytes32 w0).length = 4 from rfl, show (leBytes128 q4).length = 16 from rfl,
        show (leBytes64 x20).length = 8 from rfl, show (leBytes32 w28).length = 4 from rfl]) (by simp)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hrk_eq, sepChunks,
      show (leBytes32 w0).length = 4 from rfl, show (leBytes128 q4).length = 16 from rfl,
      show (leBytes64 x20).length = 8 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  have hck_pts : ∀ p : BitVec 64, (ptsTo p .full ckBs ∗ ptsToU32 (p + 0x20#64) .full sendCk.index) =
      (ptsTo p .full (leBytes32 ck0) ∗ ptsTo (p + 4#64) .full (leBytes128 ck4) ∗
        ptsTo (p + 0x14#64) .full (leBytes128 qTail)) := fun p => by
    have h1 := ptsTo_flatten_eq_sepChunks [ckBs, leBytes32 sendCk.index] p (by simp [hck32]) (by simp)
    have h2 := ptsTo_flatten_eq_sepChunks [leBytes32 ck0, leBytes128 ck4, leBytes128 qTail] p
      (by simp [show (leBytes32 ck0).length = 4 from rfl, show (leBytes128 ck4).length = 16 from rfl,
        show (leBytes128 qTail).length = 16 from rfl]) (by simp)
    have hfl : [ckBs, leBytes32 sendCk.index].flatten =
        [leBytes32 ck0, leBytes128 ck4, leBytes128 qTail].flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, eqTail]
      conv_lhs => rw [← hck_eq]
      simp only [List.append_assoc]
    rw [hfl] at h1; have heq := h1.symm.trans h2
    simp only [sepChunks, hck32, show (leBytes32 ck0).length = 4 from rfl,
      show (leBytes128 ck4).length = 16 from rfl, BitVec.add_assoc, BitVec.reduceAdd] at heq
    exact heq
  refine ⟨w0, w28, ck0, x20, q4, ck4, qTail, ?_,
    by rw [hrk_pts dstRk]; sep_perm,
    by dsimp only [ChainKeyAt]; rw [pure_eq_emp hdstCk, emp_sepConj, hck_pts dstCk]; sep_perm⟩
  dsimp only [ChainKeyAt]
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(sret + 0x24#64).toNat + 36 ≤ 2 ^ 64⌝ ∗
        (ptsTo (sret + 4#64) .full sendRk ∗
          (ptsTo (sret + 0x24#64) .full ckBs ∗ ptsToU32 ((sret + 0x24#64) + 0x20#64) .full sendCk.index))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [hrk_pts (sret + 4#64), hck_pts (sret + 0x24#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hstrad : (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) =
      ptsTo (sret + 0x20#64) .full (leBytes64 (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32))) := by
    rw [leBytes64_pack32, ptsTo_append (addr := sret + 0x20#64) (bs1 := leBytes32 w28) (bs2 := leBytes32 ck0) (by simp),
      show BitVec.ofNat 64 (leBytes32 w28).length = 4#64 from rfl,
      show (sret + 0x20#64) + 4#64 = sret + 0x24#64 by bv_omega]
  dsimp only [ptsToU32, ptsToU64, ptsToU128]
  refine Entails.trans (by sep_frame; exact Entails.rfl :
    _ ⊢ (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) ∗ _) ?_
  rw [hstrad]; sep_perm

theorem fold_spqrParamsOwn (p authPtr : BitVec 64) {pqrKey pad4 : List (BitVec 8)} (selfS : Bool)
    (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad4.length = 4) (hauth_ne : authPtr ≠ 0#64)
    (hpqr32 : pqrKey.length = 32) (hauth_bnd : authPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 authPtr) ∗ ptsTo (p + 8#64) .full (leBytes64 32#64) ∗
      ptsTo (p + 0x10#64) .full (leBytes32 (if selfS then 0xffffffff#32 else 25000#32)) ∗
      ptsTo (p + 0x14#64) .full (leBytes32 2000#32) ∗
      ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) ∗
      ptsTo (p + 0x20#64) .full (leBytes32 1#32) ∗ ptsTo (p + 0x24#64) .full pad4 ∗
      ptsTo authPtr .full pqrKey) ⊢
      SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) := by
  have hd0 : ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) =
      (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsToU32 (p + 0x1c#64) .full 1#32) := by
    dsimp only [ptsToU32]
    have ha := ptsTo_append (addr := p + 0x18#64) (dq := .full)
      (bs1 := leBytes32 0#32) (bs2 := leBytes32 1#32) (by decide)
    rw [show leBytes32 0#32 ++ leBytes32 1#32 = leBytes64 0x0000000100000000#64 from rfl,
      show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl,
      show (p + 0x18#64) + 4#64 = p + 0x1c#64 by bv_omega] at ha
    exact ha
  rw [hd0]; unfold SpqrParamsOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
  dsimp only [initSpqrParams]
  rw [pure_eq_emp ⟨hp, hpad, hauth_ne, by omega, by omega⟩, emp_sepConj,
    show BitVec.ofNat 64 pqrKey.length = 32#64 by simp [hpqr32]]
  dsimp only [ptsToU64, ptsToU32, CryptoVerification.LibsignalSpqrV1.Direction.toI32,
    CryptoVerification.LibsignalSpqrV1.Version.toI32]
  sep_perm

theorem reaches_forget_spqrParams {onExit : ProcessOutcome → Prop} {pc p authPtr : BitVec 64}
    {P R : SepProp} {pqrKey : List (BitVec 8)} (selfS : Bool) (hpqr32 : pqrKey.length = 32)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x28 ∗ ptsToUninit authPtr 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrParamsOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad => ?_; simp only [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, hl4, _, _, _⟩ => ?_
  refine reaches_forget_u64 p _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (p + 8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u32 (p + 0x10#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u32 (p + 0x14#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u32 (p + 0x18#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_u32 (p + 0x1c#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u32 (p + 0x20#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (p + 0x24#64) 4 hl4 (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len authPtr 32 hpqr32
                    (by dsimp only [initSpqrParams]; sep_frame; exact Entails.rfl) ?_))))))))
  have hm := uninit_seg p [8, 8, 4, 4, 4, 4, 4, 4] (N := 0x28)
  exact Reaches.mono_pre (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

/-! ## 4. `InitiateParams75c` / `InitiateParams45a` / `SessionStructure` Lenses -/

private theorem pull_pure_mid {A : SepProp} {P : Prop} {B Q : SepProp}
    (h : P → A ∗ B ⊢ Q) : A ∗ ⌜P⌝ ∗ B ⊢ Q := by
  rw [← sepConj_assoc, sepConj_comm A, sepConj_assoc]; exact pure_sepConj_elim_left h

theorem params75c_dh_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
        PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
        PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
        OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) ∗
      ((PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
          PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
          OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold InitiateParams75c IdentityKeyPairAt KeyPairAt IdentityKeyAt
  conv_lhs => simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun h0 => ?_; rw [pure_eq_emp h0]; simp only [emp_sepConj]
  refine pure_sepConj_elim_left fun h1 => ?_; rw [pure_eq_emp h1]; simp only [emp_sepConj]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine pull_pure_mid fun h2 => ?_; rw [pure_eq_emp h2]; simp only [emp_sepConj]
  conv_lhs => simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine pull_pure_mid fun h3 => ?_; rw [pure_eq_emp h3]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

theorem params75c_kpk_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) ∗
      ((ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
          ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c]; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

theorem params75c_spk408_selfS_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) ∗
      ((PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗
          ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold InitiateParams75c; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

theorem initiateParams75c_to_45a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS =
      (InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x460#64) 0x178) := by
  dsimp only [InitiateParams75c, InitiateParams45a]
  rw [ptsToUninit_add (addr := spF + 0x45a#64) (m := 6) (n := 0x178) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem merge_460_slots (spF : BitVec 64) :
    ptsToUninit (spF + 0x460#64) 0x178 =
      (ptsToUninit (spF + 0x460#64) 344 ∗ ptsToUninit (spF + 0x5b8#64) 1 ∗
        ptsToUninit (spF + 0x5b9#64) 1 ∗ ptsToUninit (spF + 0x5ba#64) 6 ∗
        ptsToUninit (spF + 0x5c0#64) 24) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spF + 0x460#64) [344, 1, 1, 6, 24]

theorem params75c_build_keys_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (IdentityKeyAt (spF + 0x348#64) .full ourIk ∗
        PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
        IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
        PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic) ∗
      ((IdentityKeyAt (spF + 0x348#64) .full ourIk ∗
          PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
          IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
          PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold InitiateParams75c IdentityKeyPairAt KeyPairAt
  refine Entails.trans ?_ (sepConj_mono_right _ (sepImp_intro (P :=
    ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
    ⌜(spF + 0x298#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
    PublicKeyAt (spF + 0x298#64) .full baseKp.publicKey ∗
    PrivateKeyAt ((spF + 0x298#64) + 32#64) .full baseKp.privateKey ∗
    ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
    ptsToUninit (spF + 0x308#64) 0x40 ∗ ⌜(spF + 0x348#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
    PrivateKeyAt ((spF + 0x348#64) + 32#64) .full ourIdSk ∗ ⌜(spF + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
    PrivateKeyAt ((spF + 0x388#64) + 32#64) .full baseKp.privateKey ∗
    PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
    ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
    OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
    ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
    ptsToUninit (spF + 0x45a#64) 0x17e ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗
    m.Block kpkClonePtr 1568) (by sep_perm)))
  sep_perm

theorem params45a_unack_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        PublicKeyAt (spF + 0x298#64) .full baseKp.publicKey) ∗
      ((OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          PublicKeyAt (spF + 0x298#64) .full baseKp.publicKey) -∗
        InitiateParams45a m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams45a]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepImp_intro (P :=
    ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
    ⌜(spF + 0x298#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PrivateKeyAt ((spF + 0x298#64) + 32#64) .full baseKp.privateKey ∗
    ptsToUninit (spF + 0x2d8#64) 0x28 ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
    IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
    IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗
    PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
    PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
    ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
    ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 6 ∗
    ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568)
    (by dsimp only [KeyPairAt]; sep_perm)))
  dsimp only [KeyPairAt]; sep_perm

theorem optPreKeyIdAt_as_u32_pair (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt ptr dq opt ⊢ ∃ₛ wNone : BitVec 32,
      ptsToU32 ptr dq (match opt with | none => 0#32 | some _ => 1#32) ∗
      ptsToU32 (ptr + 4#64) dq (match opt with | none => wNone | some id => id) ∗
      ((ptsToU32 ptr dq (match opt with | none => 0#32 | some _ => 1#32) ∗
          ptsToU32 (ptr + 4#64) dq (match opt with | none => wNone | some id => id)) -∗
        OptPreKeyIdAt ptr dq opt) := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]
    refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨hbnd, hl4⟩ => ?_
    have hw4 : leBytes32 (word32OfBytesLE tail4 0) = tail4 := by
      simpa only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl4)] using
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := tail4) (off := 0) (by omega)
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE tail4 0))
    dsimp only [ptsToU32]; rw [hw4, ← sepConj_assoc]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj]; refine Entails.trans ?_ (sepExists_intro _ tail4)
    rw [pure_eq_emp ⟨hbnd, hl4⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hbnd => ?_
    refine Entails.trans ?_ (sepExists_intro _ 0#32); rw [← sepConj_assoc]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj, pure_eq_emp hbnd, emp_sepConj]; exact Entails.rfl

theorem preKeyBundleOwn_ids_reg_ik_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      ⌜ptr.toNat + 192 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) ∗
      ((ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗ ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
          IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId) -∗
        PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 =>
    sepExists_elim fun p3 => pure_sepConj_elim_left fun ⟨hbnd, hl1, hl2, hl3⟩ => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Borrow := ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗
    ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
    IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗ ptsToU32 (ptr + 0x98#64) dq b.registrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1)
  refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp ⟨hbnd, hl1, hl2, hl3⟩, emp_sepConj]; sep_perm

theorem sessionStructure_set_regs_lens (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block base .full sd ⊢
      ⌜base.toNat + 344 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (base + 0x150#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (base + 0x154#64) .full sd.localRegistrationId) ∗
      ((ptsToU32 (base + 0x150#64) .full remReg ∗ ptsToU32 (base + 0x154#64) .full locReg) -∗
        SessionStructureOwn block base .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  dsimp only [SessionStructureOwn]; refine pure_sepConj_elim_left fun hbnd => ?_
  rw [pure_eq_emp hbnd, emp_sepConj]
  let Borrow := ptsToU32 (base + 0x150#64) .full sd.remoteRegistrationId ∗
    ptsToU32 (base + 0x154#64) .full sd.localRegistrationId
  refine Entails.trans (by dsimp only [Borrow]; sep_frame; exact Entails.rfl : _ ⊢ Borrow ∗ _)
    (sepConj_mono_right Borrow (sepImp_intro ?_))
  rw [emp_sepConj]; sep_perm

theorem save_id_slots_eq (pl : LinkPlacement) (spF remotePtr localPtr idPtr bundlePtr : BitVec 64) :
    (ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
      ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
      ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x118#64) .full (leBytes64 (spF + 0x1c7f#64) ++ leBytes64 (bundlePtr + 0x78#64))) =
    (ptsToU64 (spF + 0xd0#64) .full remotePtr ∗ ptsToU64 (spF + 0xd8#64) .full localPtr ∗
      ptsToU64 (spF + 0xf0#64) .full idPtr ∗
      ptsTo (spF + 0xf8#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 bundlePtr) ∗
      ptsToU64 (spF + 0x108#64) .full 0#64 ∗ ptsToU64 (spF + 0x118#64) .full (spF + 0x1c7f#64) ∗
      ptsToU64 (spF + 0x120#64) .full (bundlePtr + 0x78#64)) := by
  rw [← ptsToU64_pair_eq (spF + 0xd0#64), ← ptsToU64_pair_eq (spF + 0xf0#64),
    ← ptsToU64_pair_eq (spF + 0x100#64), ← ptsToU64_pair_eq (spF + 0x118#64),
    ← ptsToU64_pair_eq (spF + 0xf8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem rodata_reloc_sym64' (pl : LinkPlacement) (vtAtom : AtomSep.ObjLink.ObjDataAtom)
    (off : Nat) (sym : String)
    (hok : AtomSep.ObjLink.checkRODataRelocs vtAtom = true := by decide)
    (hrel : AtomSep.ObjLink.relocSiteAt vtAtom.relocs off =
      some { offset := off, kind := .abs64, target := .sym sym false, addend := 0 } := by rfl) :
    RODataAtomLoaded vtAtom pl ⊢
      ptsToU64 (pl.atomAddr vtAtom.id + BitVec.ofNat 64 off) .discarded (pl.symAddr sym) := by
  simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
    AtomSep.ObjLink.roDataAtomLoaded_extract_abs64 vtAtom pl off (.sym sym false) 0 hok hrel

private theorem dupE {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono hA hB)

/-- Derive `StoresTraitVtablesLoaded pl` from the 5 loaded store vtable `.rodata` atoms. -/
theorem storesTraitVtablesLoaded_of_ctx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h34 : ctx ⊢ RODataAtomLoaded sessionStoreVtAtom pl)
    (h35 : ctx ⊢ RODataAtomLoaded identityStoreVtAtom pl)
    (h36 : ctx ⊢ RODataAtomLoaded preKeyStoreVtAtom pl)
    (h37 : ctx ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom pl)
    (h38 : ctx ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom pl)
    (hb :
      (pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48 ∧
      (pl.atomAddr preKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr preKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48 ∧
      (pl.atomAddr signedPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr signedPreKeyStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48 ∧
      (pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr kyberPreKeyStoreVtAtom.id).toNat + 48 ≤ 2 ^ 48 := by decide) :
    ctx ⊢ StoresTraitVtablesLoaded pl := by
  unfold StoresTraitVtablesLoaded; dsimp only
  refine dupE (AtomSep.pure_intro hb) ?_
  refine dupE (Entails.trans h34 (rodata_reloc_sym64' pl sessionStoreVtAtom 0x18 loadSessionSym)) ?_
  refine dupE (Entails.trans h34 (rodata_reloc_sym64' pl sessionStoreVtAtom 0x20 storeSessionSym)) ?_
  refine dupE (Entails.trans h35 (rodata_reloc_sym64' pl identityStoreVtAtom 0x18 getIdentityKeyPairSym)) ?_
  refine dupE (Entails.trans h35 (rodata_reloc_sym64' pl identityStoreVtAtom 0x20 getLocalRegistrationIdSym)) ?_
  refine dupE (Entails.trans h35 (rodata_reloc_sym64' pl identityStoreVtAtom 0x28 saveIdentitySym)) ?_
  refine dupE (Entails.trans h35 (rodata_reloc_sym64' pl identityStoreVtAtom 0x30 isTrustedIdentitySym)) ?_
  refine dupE (Entails.trans h35 (rodata_reloc_sym64' pl identityStoreVtAtom 0x38 getIdentitySym)) ?_
  refine dupE (Entails.trans h36 (rodata_reloc_sym64' pl preKeyStoreVtAtom 0x18 getPreKeySym)) ?_
  refine dupE (Entails.trans h36 (rodata_reloc_sym64' pl preKeyStoreVtAtom 0x28 removePreKeySym)) ?_
  refine dupE (Entails.trans h37 (rodata_reloc_sym64' pl signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym)) ?_
  refine dupE (Entails.trans h38 (rodata_reloc_sym64' pl kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym)) ?_
  exact Entails.trans h38 (rodata_reloc_sym64' pl kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)

end BugInjection.Proofs.Computational.NatTail.InitiateHelpers
