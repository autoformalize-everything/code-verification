/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.AllocGrow
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
public import GeneratedLean.ProtocolAtoms
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp
import BugInjection.Proofs.Computational.Tier1a.VDecPatch
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.VDec.PqxdhAcceptDecomp

/-!
# VDec Proof for `Natural/Bug02` `<Pqxdh as Handshake>::accept`

Proves `bug02_accept_ok` over the canonical mutant `CodeAtom`
`bug02AcceptAtom` (`Bug02AcceptDecomp`), which omits the 32-byte `0xFF` domain
separation prefix (`secCap = 160`, `secPre = dh1 ++ dh2 ++ dh3`).

All blocks reachable from `B9` avoiding `B31` (`B9..B30`, `B37..B60`,
`B62..B64`, `B67`) are bit-for-bit identical to `pqxdhNo31IR`, so the entire
`DH2`/`DH3`/ciphertext-check/ML-KEM/HKDF tail is transferred directly from
`PqxdhAcceptTail.pqxdh_mut_b9_to_b31` via `VDecPatch.irReachesExit_bind_map`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug02Accept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac SepPersistent SepProp)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.PqxdhAcceptDecomp (pqxdhAcceptIR pqxdhAcceptMachCFG)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecAppendElementsAtom vecAppendElementsSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeyCalculateAgreementSpec privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractAtom hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt KeyPairAt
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
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  forget_ptsTo forget_u64 pqxdhAcceptCallees uninit_merge uninit_split
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  PqxdhMutEnv open_curve_agree_ok pqxdhMutDp pqxdhMutEp pqxdhMutXp
  pqxdhNo31IR pqxdh_forget_dh_slot pqxdh_lift_accept_ok pqxdh_make_callees_ok
  pqxdh_mut_b41_to_ret pqxdh_mut_b9_to_b31
)
open BugInjection.Proofs.Computational.Tier1a.VDecPatch (
  deadBlock irReachesExit_bind_map termSuccs
)
open BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp (
  bug02AcceptAtom bug02AcceptHints bug02AcceptIR bug02AcceptMachCFG
  bug02Accept_all64 bug02Accept_decompiled
)
open VDec.IR (IRReachesExit Val)
open VDec.Lift (abiCallSpecSret)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

/-! ## 1. Pure Evaluator, Happy-Path Domain & `B9..B60` Transfer -/

/-- Pure `Natural/Bug02` `accept` evaluator (omits the 32-byte `0xFF` prefix). -/
def bug02AcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  if !publicKeyIsCanonicalPure theirEk then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
    let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
    if dh1 == List.replicate 32 0#8 then .error .invalidKeyAgreement
    else
      let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
      if dh2 == List.replicate 32 0#8 then .error .invalidKeyAgreement
      else
        let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
        if dh3 == List.replicate 32 0#8 then .error .invalidKeyAgreement
        else
          let secPre : Option (List (BitVec 8)) :=
            match ourOpkKp with
            | none => some (dh1 ++ dh2 ++ dh3)
            | some opk =>
              let dh4 := (x25519Ref opk.privateKey.bytes theirEk.bytes).toList
              if dh4 == List.replicate 32 0#8 then none
              else some (dh1 ++ dh2 ++ dh3 ++ dh4)
          match secPre with
          | none => .error .invalidKeyAgreement
          | some pre =>
            match ctBs with
            | [] => .error .noKeyTypeIdentifier
            | b0 :: ctRest =>
              if b0 != 8#8 then .error (.badKeyType b0)
              else if (b0 :: ctRest).length != 1569 then
                .error (.badKeyLength (b0 :: ctRest).length)
              else if kpkSec.length != 3168 then
                .error (.badKeyLength kpkSec.length)
              else .ok (pqxdhDeriveKeys F (pre ++ kyberDecaps kpkSec ctRest))

/-- Happy-path domain for `bug02_accept_ok` (`theirEk` canonical, `opk = none`,
non-zero `DH1..DH3`, valid 1569B Kyber ciphertext and 3168B secret key). -/
def Bug02HappyDom (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  publicKeyIsCanonicalPure theirEk = true ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ourOpkKp = none ∧
  kpkSec.length = 3168 ∧
  ∃ ctRest : List (BitVec 8), ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568

private def isBug02B9Region (b : Nat) : Bool :=
  (9 ≤ b && b ≤ 31) || (37 ≤ b && b ≤ 60) || b == 62 || b == 63 || b == 64 || b == 67

private theorem isBug02B9Region_closed_check :
    ((List.range pqxdhAcceptIR.blocks.length).all fun b =>
      !isBug02B9Region b || b == 31 ||
      match pqxdhAcceptIR.blocks[b]? with
      | none => true
      | some blk =>
        (bug02AcceptIR.blocks[b]? == some blk) &&
        (termSuccs blk.term).all isBug02B9Region) = true := by
  decide +kernel

private theorem no31_transfer_to_bug02 {callees : VDec.IR.CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : Nat} {args : List Val} {P : SepProp}
    (hb : isBug02B9Region bid = true)
    (h : IRReachesExit pqxdhNo31IR callees ab post tailPost
      (fun _ _ _ => False ∨ False) bid args P) :
    IRReachesExit bug02AcceptIR callees ab post tailPost (fun _ _ _ => False)
      bid args P := by
  have hne31_of : ∀ b blk, pqxdhNo31IR.blocks[b]? = some blk → blk ≠ deadBlock →
      b ≠ 31 ∧ pqxdhAcceptIR.blocks[b]? = some blk := by
    intro b blk hblk hnd
    have hne : b ≠ 31 := by
      intro h31; subst h31
      have h31get : pqxdhNo31IR.blocks[31]? = some deadBlock := by
        dsimp only [pqxdhNo31IR]
        rw [List.getElem?_set_self (by decide : 31 < pqxdhAcceptIR.blocks.length)]
      exact hnd (Option.some.inj (hblk.symm.trans h31get))
    exact ⟨hne, by dsimp only [pqxdhNo31IR] at hblk; rwa [List.getElem?_set_ne (Ne.symm hne)] at hblk⟩
  refine irReachesExit_bind_map (fn1 := pqxdhNo31IR) (fun b => isBug02B9Region b = true)
    (by decide) (fun b blk hR hblk hnd => ?_) (fun b blk hR hblk hnd b' hb' => ?_)
    (fun _ _ _ hx => hx.elim False.elim False.elim) hb h
  · rcases hne31_of b blk hblk hnd with ⟨hne31, hclean⟩
    have hlt : b < pqxdhAcceptIR.blocks.length := (List.getElem?_eq_some_iff.mp hclean).1
    have hall := List.all_eq_true.mp isBug02B9Region_closed_check b (List.mem_range.mpr hlt)
    simp only [hR, Bool.not_true, Bool.false_or, hclean,
      show (b == 31) = false from beq_false_of_ne hne31, Bool.and_eq_true, beq_iff_eq] at hall
    exact hall.1
  · rcases hne31_of b blk hblk hnd with ⟨hne31, hclean⟩
    have hlt : b < pqxdhAcceptIR.blocks.length := (List.getElem?_eq_some_iff.mp hclean).1
    have hall := List.all_eq_true.mp isBug02B9Region_closed_check b (List.mem_range.mpr hlt)
    simp only [hR, Bool.not_true, Bool.false_or, hclean,
      show (b == 31) = false from beq_false_of_ne hne31, Bool.and_eq_true] at hall
    exact List.all_eq_true.mp hall.2 b' hb'

private theorem bug02_symSigs_eq :
    bug02AcceptMachCFG.symSigs = pqxdhAcceptMachCFG.symSigs := by decide

private theorem bug02_sretSyms_eq :
    bug02AcceptMachCFG.sretSyms = pqxdhAcceptMachCFG.sretSyms := by decide

/-! ## 2. Main Happy-Path `AbiCallOk` Theorem -/

/-- Straight-line happy-path `AbiCallOk` for `Natural/Bug02` `bug02AcceptAtom`
(`B0..B5` directly, then `B9..B60` transferred from `PqxdhAcceptTail` with
`secCap := 160`). -/
theorem bug02_accept_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hcode : ctx ⊢ CodeAtomLoaded bug02AcceptAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug02AcceptAtom.id off = none)
    (_hro400 : ctx ⊢ RODataAtomLoaded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (_hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr sz pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hcan : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hagr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr
          dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexp : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hext : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (happend : ∀ selfP otherP dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfP otherP dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hhappy : Bug02HappyDom ourIdSk ourSpkKp theirIk theirEk
      kpkSec ctBs ourOpkKp) :
    AbiCallOk onExit (pl.atomAddr bug02AcceptAtom.id) ctx
      (pqxdhAcceptSpecOf true
        (bug02AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
          kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail
        pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  rcases hhappy with
    ⟨hcanT, hdh1f, hdh2f, hdh3f, rfl, hkpk3168, ctRest, hctEq, hct1568⟩
  have hcallees := pqxdh_make_callees_ok bug02AcceptAtom m F kyberDecaps hnoVen
    halloc hdealloc hshim hcan hagr hdecaps hmemcpy hexp hext happend
  rw [← bug02_symSigs_eq, ← bug02_sretSyms_eq] at hcallees
  refine pqxdh_lift_accept_ok bug02AcceptAtom bug02AcceptMachCFG bug02AcceptHints
    bug02AcceptIR (pqxdhAcceptCallees pl m (pqxdhMutDp kyberDecaps) (pqxdhMutEp F m)
      (pqxdhMutXp F m))
    F kyberDecaps true sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp
    theirIk theirEk kpkPub kpkSec ctBs none selfSess physAvail slotsAvail 160
    (Or.inr rfl) hcode hro362 bug02Accept_decompiled bug02Accept_all64
    rfl rfl rfl rfl hcallees ?_
  intro ab hab_bnd hab_mod16 hsretAl hsret104 hterm_imp hpa0 hsa0 ps pTail pPost hret_any env
  have hterm := hterm_imp rfl
  set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
  have hpa160 : mallocPhysCost 160 ≤ mallocPhysCost 192 := by decide
  have hsa160 : mallocSlotsCost 160 ≤ mallocSlotsCost 192 := by decide
  have heval_ok : bug02AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
      kpkSec ctBs none =
      .ok (pqxdhDeriveKeys F
        (((dh1 ++ (x25519Ref ourIdSk.bytes theirEk.bytes).toList) ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++
          kyberDecaps kpkSec ctRest)) := by
    unfold bug02AcceptEval; rw [hcanT, hctEq]; dsimp only
    rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList =
          dh1 from rfl, hdh1f, hdh2f, hdh3f]
    simp [hct1568, hkpk3168]
  -- B0: is_canonical(theirEk)
  ir_enter
  ir_sep_apply (uninit_split (ab 0) 760 4096 (by decide))
  ir_sep_apply (uninit_split (ab 0 + 760#64) 8 4088 (by decide))
  dsimp only [PqxdhMutEnv.paramsOwn, env, RecipientParamsOwn]
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  ir_steps
  ir_sep_apply (forget_u64 (ab 0 + 760#64) 0#64)
  ir_sep_apply (uninit_merge (ab 0 + 760#64) 8 4088 (by decide))
  ir_sep_apply (uninit_merge (ab 0) 760 4096 (by decide))
  ir_call (publicKeyIsCanonicalSpec (paramsPtr + 0xa0#64) dqP theirEk) with canRet
  · ir_pure_left hcanRet; rw [hcanT] at hcanRet; simp only [↓reduceIte] at hcanRet
    ir_steps
    ir_branch hcanZ
    · exfalso
      have hbit := congrArg (·.getLsbD 0) hcanRet
      rw [BitVec.truncate_eq_setWidth] at hbit; simp at hbit; simp [hbit] at hcanZ
    · -- B1: alloc(160, 1)
      ir_enter; ir_call rustNoAllocShimSpec; ir_steps
      ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) with secBuf
      · ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩; ir_steps
        ir_branch hsecZ
        · exfalso; simp [hsecNe] at hsecZ
        · -- B2..B5: DH1 → B9
          set pa1 := physAvail - mallocPhysCost 160
          set sa1 := slotsAvail - mallocSlotsCost 160
          ir_enter
          ir_sep_apply (uninit_split (ab 0) 8 4848 (by decide))
          ir_sep_apply (uninit_split (ab 0 + 8#64) 8 4840 (by decide))
          ir_sep_apply (uninit_split (ab 0 + 16#64) 8 4832 (by decide))
          ir_sep_apply (uninit_split (ab 0 + 24#64) 24 4808 (by decide))
          dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
          ir_pure_left _; ir_pure_left _; simp only [BitVec.add_assoc]
          ir_steps
          have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by
            unfold pqxdhAcceptPhysNeed at hpa0; omega
          have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by
            unfold pqxdhAcceptSlotsNeed at hsa0; omega
          ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m
            (ab 0 + 24#64) (paramsPtr + 0x60#64) (paramsPtr + 0x80#64)
            dqP dqP ourSpkKp.privateKey theirIk.publicKey pa1 sa1))
          · ir_sep_apply (open_curve_agree_ok hdh1f)
            ir_exists dh1Buf; ir_pure_left ⟨hdh1Ne, hdh1Bnd⟩; ir_steps
            ir_branch heq1
            · exfalso; revert heq1; decide
            · ir_enter; ir_steps
              ir_branch hcs1
              · exfalso; revert hcs1; decide
              · ir_enter; ir_steps
                ir_branch hdh1z
                · exfalso; revert hdh1z; decide
                · ir_enter
                  ir_sep_apply (uninit_split secBuf 32 128 (by decide))
                  ir_call (memcpyUninitSpec .full dh1)
                  · ir_pure_left _; ir_steps
                    ir_sep_apply (forget_ptsTo dh1Buf dh1 32 hdh1_len)
                    set pa2 := pa1 - mallocPhysCost 32
                    set sa2 := sa1 - mallocSlotsCost 32
                    ir_call (freeBlockNoRefundSpec m.Heap m.Block dh1Buf 32
                      pa2 sa2 m.freeStackNeed)
                    · ir_steps
                      ir_sep_apply (pqxdh_forget_dh_slot (ab 0) dh1Buf)
                      simp only [show BitVec.zeroExtend 64 160#32 = 160#64 from rfl]
                      have hb9 := pqxdh_mut_b9_to_b31 env
                        (secBuf := secBuf) (secInit := dh1) (pad6 := pad6)
                        (pa2 := pa2) (sa2 := sa2) hpar304 hpad6 hsecNe
                        (by dsimp only [env]; simpa using hsecBnd)
                        (by dsimp only [env]; omega)
                        (by dsimp only [env, pa2, pa1]; omega)
                        (by dsimp only [env, sa2, sa1]; omega)
                        (fun h => by dsimp only [PqxdhMutEnv.dh2, env] at h; rw [hdh2f] at h; cases h)
                        (fun _ h => by dsimp only [PqxdhMutEnv.dh3, env] at h; rw [hdh3f] at h; cases h)
                        (fun _ _ _ => ⟨
                          fun h => (by dsimp only [env] at h; rw [hctEq] at h; cases h),
                          fun b0 r h hne => (by dsimp only [env] at h; rw [hctEq] at h; cases h; exact absurd rfl hne),
                          fun r h hlen => (by dsimp only [env] at h; rw [hctEq] at h; cases h; simp [hct1568] at hlen)⟩)
                        (fun _ _ _ => False) (fun _ h _ _ => by dsimp only [env] at h; cases h)
                        (fun _ _ _ ctPtr ctRest' hct' hct1568' hctBox16 hctNe hctBnd => by
                          dsimp only [env] at hct'
                          have hcrEq : ctRest' = ctRest := by rw [hctEq] at hct'; cases hct'; rfl
                          subst hcrEq
                          exact pqxdh_mut_b41_to_ret env hdecapsLen hsecNe
                            (by dsimp only [env]; simpa using hsecBnd) hct' hct1568' hctBox16 hctNe hctBnd
                            (Or.inl (by simp [env, hdh1_len, (x25519Ref _ _).toList_length]))
                            heval_ok hterm
                            (by dsimp only [pa2, pa1]; unfold pqxdhAcceptPhysNeed at hpa0; omega)
                            (by dsimp only [sa2, sa1]; unfold pqxdhAcceptSlotsNeed at hsa0; omega)
                            (hret_any _ _
                              (by dsimp only [pa2, pa1]; unfold pqxdhAcceptPhysNeed at hpa0 ⊢; omega)
                              (by dsimp only [sa2, sa1]; unfold pqxdhAcceptSlotsNeed at hsa0 ⊢; omega)))
                      rw [hdh1_len] at hb9
                      exact IRReachesExit.conseq
                        (by dsimp only [PqxdhMutEnv.unpackedParams, PqxdhMutEnv.ctBoxOwn, env]
                            sep_frame)
                        (no31_transfer_to_bug02 (by decide) hb9)
                  · exact ⟨by rw [hdh1_len]; rfl, by bv_omega, by simpa using hdh1Bnd⟩
          · exact ⟨rfl, rfl, rfl, env.ab0_bnd 24 24 (by decide), hpa1_32, hsa1_32⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          by rw [show (BitVec.zeroExtend 64 160#32).toNat = 160 from rfl]
             unfold pqxdhAcceptPhysNeed at hpa0; omega,
          by rw [show (BitVec.zeroExtend 64 160#32).toNat = 160 from rfl]
             unfold pqxdhAcceptSlotsNeed at hsa0; omega⟩
  · exact ⟨rfl, by bv_omega⟩

end BugInjection.Proofs.Computational.Tier1a.Bug02Accept
