/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.FsAtomicBSwap -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.SwapCore
import Computational.Proofs.Fig8SchemeBridge

/-!
# Atomic `dhSchemeFb` + `fsAtomicB → dhScheme` + `lFS` Bridges for Stage-2 Bucket CKA
-/

open OracleSpec OracleComp
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (bucketAuthCfg hooksCKABucket
  implCKABucket redCKAAuthBucket runCKAAuthBucket)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb atomicShortPubB
  fsAtomicB fsAtomicB_send_eq fsAtomicB_receive_eq RSReachB)
open Computational.Proofs.SessionCostedFig8.FsAtomicBSwap (HooksLocalFsAgree
  hooks_vrInv_lFS_pure implE_localFs_eq_gen makesAtMostQueries_to_isGameQuery)
open Computational.Proofs.SessionCostedFig8.SwapCore (CkaSyncPkg ckaBucketUpdateWinEp
  coinsE_ckaSync_support implCKABucket_run_eq_implE implE_ckaSync_eq initCKA_optCKASync
  runCKAAuthBucket_eq_bind_initCKARaw vRecv_hooksCKABucket_eq)
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAead lChainPRG lFS lPubOf)
open CryptoGames.SM.Construction (CKAState Header Mode PartyState SchemeAdversary
  hooksCKA hooksCKA_commit_vR initCKA initCKARaw initCKARaw_inv initCKARaw_vrInv)
open CryptoGames.SM.Engine (Ctx EState HooksVRInv Policy SMEngineInv SMVRInv VP
  coinsE implE implE_inv implE_vrInv)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession.Fig8SchemeBridge (OptCKASync
  badSendMsg_query_bind_step ckaBranch_dhSchemeFb_eq ckaFullImpl ckaStateInv_init
  commitE_ckaSync liftC_corrQuery_support vRecv_hooksCKA_pure_eq vSend_ckaSync_eq)

namespace Computational.Proofs.SessionCostedFig8.BucketCKASwap

public section

set_option autoImplicit false

local notation "SS256" => RatchetSenderState (BitVec 256)
local notation "RS256" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "MsgPt" ℓ:arg => LibsignalMsgPublicPart × Plain ℓ
local notation "CT256" => ℕ × LibsignalCiphertextWithSalt32
private abbrev noDoom : Policy := ⟨false, none, 0⟩

section CKABucketAtomicSwap

theorem hooksCKABucket_startRecv_rs
    {KC Γ CCoins T I KR RSt K SS RS M E : Type} [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (tL : Option ℕ)
    {VROk : RS → Prop} (hInitR : ∀ k, VROk (fs.initReceiver k))
    (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party) (t0 : ℕ)
    (γ0 : Option Γ) (σ0 : RSt) (tn0 : T) (h : CKAState T I)
    (res : Option (Option (Option Γ × RSt × RS)) × CKAState T I)
    (hmem : res ∈ support ((hooksCKABucket cka prng fs Δcka tL).startRecv
      ctx P t0 γ0 σ0 tn0 |>.run h))
    (γ' : Option Γ) (σ' : RSt) (rs : RS) (hEq : res.1 = some (some (γ', σ', rs))) :
    VROk rs :=
  SwapCore.hooksCKABucket_startRecv_rs cka prng fs Δcka tL hInitR
    ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq

private lemma hooksCKABucket_vrInv_lFS {KC Γ CCoins Pt I KR RSt : Type}
    [DecidableEq Pt] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka : ℕ) (tL : Option ℕ) :
    HooksVRInv (RSReachB maxForwardJumps)
      (hooksCKABucket cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka tL) :=
  hooks_vrInv_lFS_pure C ℓ encT idOf _
    (fun ctx P t γ σ Tn h =>
      hooksCKABucket_startRecv_rs cka prng
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka tL
        (RSReachB.init ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD
          (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps)
        ctx P t γ σ Tn h)
    (fun _ _ _ _ _ _ _ => rfl)
    (hooksCKA_commit_vR cka prng
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, 0⟩)

private lemma hooksCKABucket_localFsAgree {KC Γ CCoins Pt I KR RSt : Type}
    [DecidableEq Pt] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B0 Δcka : ℕ) (tL : Option ℕ) :
    HooksLocalFsAgree ℓ B0
      (hooksCKABucket cka prng (fsAtomicB C ℓ encT idOf B0) Δcka tL)
      (hooksCKABucket cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka tL) where
  startSend_eq := by unfold hooksCKABucket hooksCKA fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
  startRecv_eq := by unfold hooksCKABucket fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
  fsSend_eq _ _ _ ss hdr m _ hm := by
    dsimp only [hooksCKABucket, hooksCKA]; rw [fsAtomicB_send_eq C ℓ encT idOf B0 ss hdr m hm]
  fsRecv_eq _ _ _ rs hdr e _ hlen := by
    dsimp only [hooksCKABucket, hooksCKA]; rw [fsAtomicB_receive_eq C ℓ encT idOf B0 rs hdr e hlen]
  commit_eq := by unfold hooksCKABucket hooksCKA; rfl
  reveal_eq := by unfold hooksCKABucket hooksCKA; rfl

private lemma simulateQ_implCKABucket_localFs_eq
    {KC Γ CCoins Pt I KR RSt α : Type} [DecidableEq Pt] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B0 B_q q Δcka qep : ℕ) (tL : Option ℕ)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    {oa : OracleComp (unifSpec + CryptoGames.SM.spec
      (PartyState Γ Pt RSt SS256 RS256) (MsgPt ℓ) CCoins (Header Pt × CT256)) α}
    (hq : oa.IsQueryBoundP (ReductionDsl.isGameQuery
      (G := CryptoGames.SM.spec (PartyState Γ Pt RSt SS256 RS256)
        (MsgPt ℓ) CCoins (Header Pt × CT256))) q)
    (hSendOk : oa.IsQueryBoundP
      (fun t => CryptoGames.LibsignalSM.Proofs.SessionShort.badSendMsg
        (St := PartyState Γ Pt RSt SS256 RS256) (Coins := CCoins) (C := Header Pt × CT256)
        (fun m => atomicShortPubB m.1) t = true) 0)
    (es : EState (VP (Option Γ) Pt RSt SS256 RS256) (MsgPt ℓ) (Header Pt × CT256) (CKAState Pt I))
    (winEp : Option ℕ)
    (hInv : SMEngineInv (B_q + 1) B_q q es.g)
    (hVR : SMVRInv (RSReachB maxForwardJumps) B_q q es.g) :
    (simulateQ (implCKABucket cka prng (fsAtomicB C ℓ encT idOf B0) Δcka qep tL) oa).run (es, winEp) =
      (simulateQ (implCKABucket cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka qep tL)
        oa).run (es, winEp) := by
  let hk₁ := hooksCKABucket cka prng (fsAtomicB C ℓ encT idOf B0) Δcka tL
  let hk₂ := hooksCKABucket cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka tL
  have hAg := hooksCKABucket_localFsAgree cka prng C ℓ encT idOf B0 Δcka tL
  have hVRHk := hooksCKABucket_vrInv_lFS cka prng C ℓ encT idOf Δcka tL
  induction oa using OracleComp.inductionOn generalizing q es winEp with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind qy mx ih =>
    obtain ⟨hq0, hmx⟩ := (OracleComp.isQueryBoundP_query_bind_iff _ _ _ _).mp hq
    obtain ⟨hBad, hSendMx⟩ := badSendMsg_query_bind_step
      (fun (m : MsgPt ℓ) => atomicShortPubB m.1) qy mx hSendOk
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
        (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
    rw [hLift, hLift]; simp only [OracleQuery.input_query, OracleQuery.cont_query]
    have hFsMax1 : (fsAtomicB C ℓ encT idOf B0).maxSkip = maxForwardJumps := rfl
    have hFsMax2 : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip = maxForwardJumps := rfl
    rw [implCKABucket_run_eq_implE, implCKABucket_run_eq_implE, hFsMax1, hFsMax2]
    rcases qy with n | t_sm
    · have hInl₁ : (implE hk₁ (2 + Δcka) qep maxForwardJumps (bucketAuthCfg Δcka tL)
          noDoom (.inl n)).run es = (coinsE n).run es := rfl
      have hInl₂ : (implE hk₂ (2 + Δcka) qep maxForwardJumps (bucketAuthCfg Δcka tL)
          noDoom (.inl n)).run es = (coinsE n).run es := rfl
      rw [hInl₁, hInl₂, bind_assoc, bind_assoc]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem => ?_
      simp only [coinsE, StateT.run_lift, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hmem
      obtain ⟨_, _, hEq⟩ := hmem
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp only [pure_bind, ckaBucketUpdateWinEp]
      exact ih u q (by simpa [ReductionDsl.isGameQuery] using hmx u) (hSendMx u) es' winEp hInv hVR
    · simp only [ReductionDsl.isGameQuery, ↓reduceIte] at hq0 hmx
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq0.resolve_left (by decide); omega⟩
      have hCh : ∀ t (b : Bool) (m₀ m₁ : MsgPt ℓ),
          (bucketAuthCfg (M := MsgPt ℓ) Δcka tL).challAllowedIn t = true →
          atomicShortPubB m₀.1 = true → atomicShortPubB m₁.1 = true →
          atomicShortPubB (((bucketAuthCfg Δcka tL).challMsg t).getD (if b then m₁ else m₀)).1 = true :=
        fun _ _ _ _ h => by cases h
      rw [implE_localFs_eq_gen hAg hVRHk hB0 hCh es t_sm hBad hVR, bind_assoc, bind_assoc]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hmem => ?_
      simp only [pure_bind]
      exact ih u q' (by simpa using hmx u) (hSendMx u) es' _
        (implE_inv hk₂ (bucketAuthCfg Δcka tL) noDoom es t_sm hInv (u, es') hmem)
        (implE_vrInv hk₂ hVRHk (bucketAuthCfg Δcka tL) noDoom es t_sm hInv hVR (u, es') hmem)

private lemma redCKAAuthBucket_fsAtomicB_eq_lFS
    {KC Γ CCoins Pt I KR RSt : Type} [DecidableEq Pt]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : I) (B0 B_q Δcka qep : ℕ) (tL : Option ℕ)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : SchemeAdversary Γ Pt RSt SS256 RS256 (MsgPt ℓ) CCoins CT256)
    (qAdv : ℕ) (hA : CryptoGames.SM.MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q)
    (hSendOk : CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun (m : MsgPt ℓ) => atomicShortPubB m.1) A) :
    redCKAAuthBucket cka prng (fsAtomicB C ℓ encT idOf B0) lam Δcka qep tL A =
      redCKAAuthBucket cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep tL A := by
  have hA' := makesAtMostQueries_to_isGameQuery hA
  unfold redCKAAuthBucket
  rw [runCKAAuthBucket_eq_bind_initCKARaw, runCKAAuthBucket_eq_bind_initCKARaw]
  have hInitEq : initCKARaw cka prng (fsAtomicB C ℓ encT idOf B0) lam ⟨true, tL, 0⟩ false =
      initCKARaw cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps)
        lam ⟨true, tL, 0⟩ false := by
    unfold initCKARaw fsAtomicB lFS CryptoGames.FSAEAD.fromAEADPRG; rfl
  rw [hInitEq]; simp only [bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun es₀ hes₀ => ?_
  have ⟨hInv₀, _⟩ := initCKARaw_inv cka prng
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam ⟨true, tL, 0⟩ false
    hqB le_rfl (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) es₀ hes₀
  have hVRHk := hooksCKABucket_vrInv_lFS cka prng C ℓ encT idOf Δcka tL
  have hVR₀ := initCKARaw_vrInv (B := B_q) (qAdv := qAdv) cka prng
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam ⟨true, tL, 0⟩ false
    (fun k => hVRHk.mono (Nat.zero_le _)
      (RSReachB.init ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD
        (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps k)) es₀ hes₀
  rw [simulateQ_implCKABucket_localFs_eq cka prng C ℓ encT idOf B0 B_q qAdv Δcka qep tL
    hB0 hA' hSendOk es₀ none hInv₀ hVR₀]

private lemma hooksCKABucket_ckaSyncPkg
    {Pt KR RSt K SS RS M E : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [SampleableType K] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δcka tStar : ℕ) (tL : Option ℕ) :
    CkaSyncPkg Dh Δcka tStar
      (hooksCKABucket (dhSchemeFb Dh) prng fs Δcka tL)
      (hooksCKABucket (dhScheme Dh) prng fs Δcka tL) where
  vSend_sync ctx P s m pair r h sc hsc hs :=
    vSend_ckaSync_eq Dh prng fs Δcka tStar ⟨true, tL, 0⟩ ctx P s m pair r h sc hsc hs
  vRecv_pure ctx P s c rec_ h sc hs := by
    rw [vRecv_hooksCKABucket_eq, vRecv_hooksCKABucket_eq]
    exact vRecv_hooksCKA_pure_eq Dh prng fs Δcka _ ctx P s c rec_ h sc hs
  commit_sync s P old new pos es sc hsc hS hEs hNew :=
    commitE_ckaSync Dh prng fs Δcka tStar ⟨true, tL, 0⟩ s P old new pos es sc hsc hS hEs hNew
  reveal_sync := ⟨rfl, fun ctx P vp h sc hsc z hz => by
    dsimp only [hooksCKABucket, hooksCKA] at hz
    rcases hγ : vp.γ with _ | γ
    · simp only [hγ, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨corrAns, h₂⟩, sc₂⟩, hcorr, hz⟩ := hz
      have ⟨heq, _⟩ := liftC_corrQuery_support Dh Δcka tStar P h sc hsc hcorr
      subst heq
      rcases corrAns with _ | γ' <;>
        (simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
         exact (Prod.mk.inj hz).2)
    · simp only [hγ, pure_bind, StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hz
      exact (Prod.mk.inj hz).2⟩

private lemma simulateQ_implCKABucket_ckaSync_eq
    {Pt KR RSt K SS RS M E α : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [SampleableType K]
    [DecidableEq M] [DecidableEq E] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δcka tStar qep : ℕ) (tL : Option ℕ)
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec
      (PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RSt SS RS)
      M (BitVec 256) (Header Pt × E)) α)
    (es : EState (VP (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt)) Pt RSt SS RS)
      M (Header Pt × E) (CKAState Pt Pt))
    (winEp : Option ℕ)
    (sc : CryptoGames.CKA.GameState (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt)
    (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
      ((simulateQ (implCKABucket (dhSchemeFb Dh) prng fs Δcka qep tL) oa).run (es, winEp))).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
      ((simulateQ (implCKABucket (dhScheme Dh) prng fs Δcka qep tL) oa).run (es, winEp))).run sc := by
  have pkg := hooksCKABucket_ckaSyncPkg Dh prng fs Δcka tStar tL
  induction oa using OracleComp.inductionOn generalizing es winEp sc with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind qy mx ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind,
      simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
    have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
        (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
    rw [hLift, hLift]; simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rw [implCKABucket_run_eq_implE, implCKABucket_run_eq_implE]
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc]
    rcases qy with n | t_sm
    · have hInl₁ : (implE (hooksCKABucket (dhSchemeFb Dh) prng fs Δcka tL) (2 + Δcka) qep fs.maxSkip
          (bucketAuthCfg Δcka tL) noDoom (.inl n)).run es = (coinsE n).run es := rfl
      have hInl₂ : (implE (hooksCKABucket (dhScheme Dh) prng fs Δcka tL) (2 + Δcka) qep fs.maxSkip
          (bucketAuthCfg Δcka tL) noDoom (.inl n)).run es = (coinsE n).run es := rfl
      rw [hInl₁, hInl₂]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨u, es'⟩, sc'⟩ hmem => ?_
      obtain ⟨hesEq, hscEq⟩ := coinsE_ckaSync_support Dh Δcka tStar n es sc hmem
      simp only [pure_bind, ckaBucketUpdateWinEp]; rw [hesEq, hscEq]
      exact ih u es winEp sc hSync
    · obtain ⟨hEq, hPost⟩ :=
        implE_ckaSync_eq pkg (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL) noDoom es sc t_sm hSync
      rw [hEq]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨u, es'⟩, sc'⟩ hmem => ?_
      simp only [pure_bind]
      exact ih u es' _ sc' (hPost _ hmem)

private lemma ckaBranch_redCKAAuthBucket_dhSchemeFb_eq
    {Pt KR RSt K SS RS M E : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [SampleableType KR] [SampleableType K]
    [DecidableEq M] [DecidableEq E] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (lam : Pt) (Δcka tStar qep : ℕ)
    (tL : Option ℕ) (b : Bool)
    (A : SchemeAdversary (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RSt SS RS M (BitVec 256) E) :
    CryptoGames.CKA.branch (dhSchemeFb Dh) Δcka tStar b
      (redCKAAuthBucket (dhSchemeFb Dh) prng fs lam Δcka qep tL A) =
    CryptoGames.CKA.branch (dhScheme Dh) Δcka tStar b
      (redCKAAuthBucket (dhScheme Dh) prng fs lam Δcka qep tL A) := by
  rw [ckaBranch_dhSchemeFb_eq]
  unfold CryptoGames.CKA.branch redCKAAuthBucket runCKAAuthBucket
  refine bind_congr fun k => ?_
  rw [StateT.run'_eq, StateT.run'_eq]
  refine congrArg (Prod.fst <$> ·) ?_
  have hInit : initCKA (dhSchemeFb Dh) prng fs lam ⟨true, tL, 0⟩ =
      initCKA (dhScheme Dh) prng fs lam ⟨true, tL, 0⟩ := rfl
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]; rw [hInit]
  let sc := CryptoGames.CKA.initState (dhScheme Dh) k b
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨vs, h⟩, sc₁⟩ hmem => ?_
  obtain ⟨hscEq, hSyncInit⟩ := initCKA_optCKASync Dh prng fs lam Δcka tStar ⟨true, tL, 0⟩ false
    sc (ckaStateInv_init Dh k b) (fun _ => rfl) hmem
  rw [hscEq]
  rcases vs with _ | ⟨vA, vB⟩
  · rfl
  · dsimp only
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc]
    exact congrArg (· >>= _)
      (simulateQ_implCKABucket_ckaSync_eq Dh prng fs Δcka tStar qep tL A _ none sc
        (hSyncInit vA vB rfl))

theorem ckaBranch_redCKAAuthBucket_atomic_eq
    {Pt KR RSt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [SampleableType KR]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt (BitVec 256))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (B0 B_q Δcka tStar qep : ℕ) (tL : Option ℕ) (b : Bool)
    (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : SchemeAdversary (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt RSt
      SS256 RS256 (MsgPt ℓ) (BitVec 256) CT256)
    (qAdv : ℕ) (hA : CryptoGames.SM.MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q)
    (hSendOk : CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun (m : MsgPt ℓ) => atomicShortPubB m.1) A) :
    CryptoGames.CKA.branch (dhSchemeFb Dh) Δcka tStar b
      (redCKAAuthBucket (dhSchemeFb Dh) prng (fsAtomicB C ℓ encT idOf B0) lam Δcka qep tL A) =
    CryptoGames.CKA.branch (dhScheme Dh) Δcka tStar b
      (redCKAAuthBucket (dhScheme Dh) prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps)
        lam Δcka qep tL A) := by
  rw [ckaBranch_redCKAAuthBucket_dhSchemeFb_eq Dh prng (fsAtomicB C ℓ encT idOf B0)
      lam Δcka tStar qep tL b A,
    redCKAAuthBucket_fsAtomicB_eq_lFS (dhScheme Dh) prng C ℓ encT idOf lam B0 B_q Δcka qep tL
      hB0 A qAdv hA hqB hSendOk]

end CKABucketAtomicSwap

end

end Computational.Proofs.SessionCostedFig8.BucketCKASwap
