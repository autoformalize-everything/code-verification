/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.HybridWithProofDefs
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.FSAEAD.HybridRed
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FsAtomicMacrosSim
import Computational.Proofs.ReductionDsl.PubRed
import Computational.Proofs.GameHop.StateSim

/-!
# Evaluation and `CoinSimEquiv` bridges for `fsCostedRedsInst`

Proves exact evaluation equality for `pubRed` and `CoinSimEquiv` soundness with query-count
preservation at `clampedProtoSignalCodec` for `prgRedZero`, `multiRed`, `slotSaltRed`, `lSaltRed`,
`slotWireRed`, and `lWireRed`.
-/

public section

set_option autoImplicit false

open ReductionDsl (Ty Expr Comp Samplers Ops Iface UniformSamplerTag unifSamplers unifSamplers0
  isGameQuery AtomicSort AtomicBaseUnif atomicBaseSamplers salt32V wireSaltCtOfV lctV
  fig8PubAdV fig8PubAdOfV slotAdOfV fsSendStOfV fsRecvStOfV fsRrDec
  coinOnlyBaseIface saltPrfTargetIface wireOtccaTargetIface slotOtccaTargetIface
  fsaeadPubTargetIface fsaeadPubCodec fsaeadRatchetCodec slotOtccaCodec)

namespace Computational.Proofs.ReductionDsl.FsAtomicSoundness

open OracleSpec OracleComp
open _root_.CryptoGames (Party AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  lPubOf lChainPRG lAeadK lAeadR lIdeal lSaltRed lWireRed slotSaltRed slotWireRed)
open _root_.CryptoGames.SM.Construction (Header)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey
  SignalMessageProtoCodec maxForwardJumps)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (LCt FsAdv evalTwoStage1 pubToAD pubToADCosted
  multiSlotAdv multiSlotAdvCosted multiSlotAdvAuthCosted)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal guardTwoStageRed guardTwoStageRed_pos)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (CoinSimEquiv compilePureRed
  compilePureTwoStageRed compilePureRed_eval_eq compilePureRed_coinSimEquiv
  compilePureTwoStageRed_coinSimEquiv
  salt32OfV_salt32V wireSignalHdrOfV_wireSignalHdrV lpubOfV_lpubV wireSaltCtOfV_wireSaltCtV
  lctOfV_lctV fig8PubAdOfV_fig8PubAdV fsSendStOfV_fsSendStV fsRecvStOfV_fsRecvStV fitBytesN_toList)
open Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out (advBit
  cumulativeChainPrgReductionOut multiSlotOtccaReductionOut)
open Computational.Proofs.ReductionDsl.FsAtomicOps (env_get_zero clampedProtoSignalCodec
  lPubOfExpr_eval chainGenExpr_eval lIdsExpr_eval lHeaderExpr_eval eqWireSignalHdrExpr_eval
  fitPlainExpr_eval eqPlainExpr_eval eqSaltExpr_eval saltOfSlotAdExpr_eval
  eqFig8PubAdExpr_eval eqSlotAdExpr_eval eqWireSaltCtExpr_eval
  aeadKEncExpr_eval aeadKDecExpr_eval aeadREncExpr_eval aeadRDecExpr_eval
  sampleMsgKeyComp_coinSimEquiv sampleIdealComp_coinSimEquiv)
open Computational.Proofs.ReductionDsl.FsAtomicBundles
open CryptoGames.FSAEAD.Costed (fsSig fsOps fsaeadIface bt rrTy pubCodec pubR rrDec
  pubRedProg pubRedProg_eval pubRedProg_queries fsStateSampleSort ratchetCodec ratchetR
  rssTy rrsTy rssDec rrsDec rrDecM)
open CryptoGames.FSAEAD.Thm5.Costed (prgRedZeroProg_eval prgRedAuthProg_eval
  multiRedProg_eval multiRedProg_queries multiRedAuthProg_eval multiRedAuthProg_queries)
open CryptoGames.OTCCA.Costed (otccaOps otccaIface idealSamplers otccaCodec)
open CryptoGames.PRG.Costed (prgOps prgIface)
open CryptoGames.PRF.Costed (prfIface)
open CryptoGames.AEAD.Costed (saltWireSig SaltWireSort saltWireOps wireOps slotAdTy lctTy
  wireTagTy libsignalAeadKeyIndexedAd slotOtccaIface slotKeySort saltRedIface wireRedIface wireIface)
open CryptoGames.Ratchet.LibsignalInst.Costed (slotSaltRedProg_eval lSaltRedProg_eval
  slotWireRedProg_eval slotWireRedProg_queries lWireRedProg_eval)

private lemma slotAdOfV_fig8 {Pt : Type} (ℓ : ℕ) (i : ℕ)
    (a : Header Pt × LibsignalMsgPublicPart) :
    slotAdOfV (ℓ := ℓ) (Pt := Pt) (i, fig8PubAdV (ℓ := ℓ) (Pt := Pt) a) = (i, a) := by
  simp [slotAdOfV, fig8PubAdOfV_fig8PubAdV]

private lemma wireSaltCtOfV_eq {Pt : Type} (ℓ : ℕ) (c : LCt) :
    wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) ((c.1.1, c.1.2), salt32V c.2) = c := by
  rcases c with ⟨⟨w, tg⟩, s⟩; simp [wireSaltCtOfV, salt32OfV_salt32V]

local macro "ideal_samp_equiv" I:term : tactic =>
  `(tactic| (
    refine (sampleIdealComp_coinSimEquiv _ _ _ _ (I := $I)
      (fun b => Comp.sample (I := $I) (UniformSamplerTag.base b) .unit)
      (fun b _ => by cases b <;> rfl) (_, fig8PubAdV _)).trans (.of_eq ?_);
    rw [slotAdOfV_fig8]))

section PubBridge

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

omit [DecidableEq Pt] in
theorem fsPubRedAtomic_eval_eq (A : FsAdv Pt ℓ) :
    (fsPubRedAtomic C ℓ encT).eval (fun _ => A) () = pubToAD protoSignalCodec A := by
  have hRed := compilePureRed_eval_eq (fsaeadPubCodec ℓ Pt)
    (pubMacroBundle (Pt := Pt) C ℓ encT)
    (pubRedProg (SS := RatchetSenderState (BitVec 256))
      (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
      (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2) 1)
    rfl rfl (fun _ => rfl)
    (fun o x => by
      cases o; rcases x with ⟨i, c⟩
      dsimp only [pubMacroBundle, pubBaseTy, pubToDen, mapTy, toVal, fsOps, lctV, id]
      rw [lPubOfExpr_eval]; simp only [Expr.eval, env_get_zero, wireSaltCtOfV_wireSaltCtV])
    (fun s => nomatch s)
    (fun g x => by
      cases g
      all_goals
        dsimp only [pubMacroBundle, pubBaseTy, pubToDen, mapTy, toVal, fsaeadPubTargetIface,
          fsaeadIface, fsSig, bt, rrTy, Ty.denote, Comp.eval, Expr.eval, fig8PubAdOfV, id] at x ⊢
      · rcases x with ⟨⟨h, p⟩, m⟩; simp only [env_get_zero, Functor.map_map]; rw [lpubOfV_lpubV]
      · rcases x with ⟨⟨h, p⟩, m0, m1⟩
        simp only [env_get_zero, Functor.map_map]; rw [lpubOfV_lpubV]
      · cases x; simp only [Functor.map_map]
      · cases x; simp only [Functor.map_map]
      all_goals
        rcases x with ⟨⟨h, p⟩, c⟩
        simp only [env_get_zero, Functor.map_map]; rw [lpubOfV_lpubV, lctOfV_lctV]
        congr 1; funext r; rcases r with _ | (⟨⟩ | ⟨st, _ | m⟩) <;> rfl)
    (fun t => by
      rcases t with (((((⟨h, p, m⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h, c⟩) | ⟨h, c⟩) <;> rfl)
    (fun t r₁ => by
      dsimp only [pubMacroBundle, fsaeadPubCodec, pubCodec, pubR, bt, rrTy,
        pubBaseTy, mapTy, toVal, pubToDen]
      rcases t with (((((⟨h, p, m⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h, c⟩) | ⟨h, c⟩) <;>
        rcases r₁ with (r | (r | (r | r))) <;> try rfl
      · cases r <;> simp [lctOfV_lctV]
      · cases r <;> simp [lctOfV_lctV]
      · cases r <;> simp [fsSendStOfV_fsSendStV]
      · cases r <;> simp [fsSendStOfV_fsSendStV, fsRecvStOfV_fsRecvStV]
      all_goals
        rcases r with _ | (⟨⟩ | ⟨st, _ | ⟨pv, m⟩⟩) <;> simp [rrDec, fsRrDec, lpubOfV_lpubV])
    (fun _ => A) ()
  exact hRed.trans (pubRedProg_eval (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2) 1 A)

theorem pubToADCosted_inst_eq (qR : ℕ) (hℓ : ℓ < 10 ^ 6) (A : FsAdv Pt ℓ) :
    pubToADCosted (fsCostedRedsInst C codec ℓ encT idOf qR) A =
      pubToAD protoSignalCodec A := by
  unfold pubToADCosted fsCostedRedsInst; simp only [hℓ, ↓reduceIte]
  exact fsPubRedAtomic_eval_eq C ℓ encT A

end PubBridge

section HybBridges

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

local notation "HSig" =>
  fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt
set_option quotPrecheck false in
local notation "PrgI" =>
  Iface.withSamp
    (Iface.withSamp (prgIface HSig)
      (idealSamplers (S := HSig) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (unifSamplers (S := HSig) fsStateSampleSort (fun _ => 1))
set_option quotPrecheck false in
local notation "MultiI" =>
  Iface.withSamp
    (otccaIface (S := HSig) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    (unifSamplers (S := HSig) fsStateSampleSort (fun _ => 1))

omit [DecidableEq Pt] in
private lemma isQueryBoundP_pubToAD {A : FsAdv Pt ℓ} {qR : ℕ}
    (hA : CryptoGames.FSAEAD.MakesAtMostQueries A qR) :
    (pubToAD clampedProtoSignalCodec A).IsQueryBoundP
      (isGameQuery (G := CryptoGames.FSAEAD.spec
        (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))) qR := by
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := CryptoGames.FSAEAD.spec
        (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LCt))) qR :=
    Computational.Proofs.GameHop.StateSim.isQueryBoundP_congr_pred
      (fun x => by cases x <;> simp [isGameQuery]) hA
  have hq := pubRedProg_queries (fun c : ℕ × LCt => lPubOf clampedProtoSignalCodec c.2) 1 A qR hA'
  rwa [pubRedProg_eval] at hq

private lemma hybOpMacro_eval (hinj : Function.Injective encT) (o) (x) :
    (hybOpMacro (Pt := Pt) C ℓ encT idOf o).eval
      (.cons (toVal hybBaseTy hybToDen _ x) .nil) =
    toVal hybBaseTy hybToDen _
      ((Ops.sum
        (prgOps (S := HSig) (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
          (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
        (otccaOps (S := HSig) (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg)
          (.base .ct) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))).eval
        o x) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  all_goals
    dsimp only [hybOpMacro, hybBaseTy, hybToDen, mapTy, toVal, Ops.sum, Sum.elim,
      prgOps, otccaOps, bt, id]
  · rcases x with ⟨p, ck⟩
    exact chainGenExpr_eval ℓ Pt C encT (.snd (.var .zero))
      (.cons (t := .prod .nat (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))) (p, ck) .nil) p
  · rcases x with ⟨seed, ⟨i, a⟩, m⟩
    rw [aeadREncExpr_eval]; simp [slotAdOfV_fig8 ℓ]
  · rcases x with ⟨seed, ⟨i, a⟩, e⟩
    rw [aeadRDecExpr_eval]
    simp only [slotAdOfV_fig8 ℓ, wireSaltCtOfV_wireSaltCtV]
    cases (lAeadR C clampedProtoSignalCodec ℓ encT idOf).dec seed (i, a) e <;> rfl
  · rcases x with ⟨a₁, a₂⟩
    rw [eqFig8PubAdExpr_eval ℓ Pt C encT hinj]
    simp only [Expr.eval, env_get_zero, fig8PubAdOfV_fig8PubAdV]
    by_cases h : a₁ = a₂ <;> simp [h]
  · rcases x with ⟨m₁, m₂⟩
    rw [eqPlainExpr_eval]; simp only [Expr.eval, env_get_zero]
    by_cases h : m₁ = m₂ <;> simp [h]
  · rcases x with ⟨c₁, c₂⟩
    rw [eqWireSaltCtExpr_eval]; simp only [Expr.eval, env_get_zero, wireSaltCtOfV_wireSaltCtV]
    by_cases h : c₁ = c₂ <;> simp [h]
  · rcases x with ⟨_, _⟩; rfl

omit [DecidableEq Pt] in
private lemma hybRdec_eq (t) (r₁) :
    (fsaeadRatchetCodec ℓ Pt).rdec t (toVal hybBaseTy hybToDen _ r₁) =
      (ratchetCodec (CK := BitVec 256) (MK := BitVec 256)
        (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)).rdec t r₁ := by
  dsimp only [fsaeadRatchetCodec, ratchetCodec, ratchetR, rssTy, rrsTy, rrTy, bt,
    hybBaseTy, mapTy, toVal, hybToDen]
  rcases t with (((((⟨a, m⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩) <;>
    rcases r₁ with (r | (r | (r | r))) <;> try rfl
  · rcases r with _ | ⟨i, c⟩ <;> simp [ReductionDsl.lctOfV, wireSaltCtOfV_wireSaltCtV]
  · rcases r with _ | ⟨i, c⟩ <;> simp [ReductionDsl.lctOfV, wireSaltCtOfV_wireSaltCtV]
  · rcases r with _ | ⟨ck, idx⟩ <;> simp [rssDec, fsSendStOfV]
  · rcases r with _ | ⟨⟨ckA, idxA⟩, ⟨ckB, idxB, skB⟩⟩ <;>
      simp [rssDec, rrsDec, fsSendStOfV, fsRecvStOfV]
  all_goals rcases r with _ | (⟨⟩ | ⟨st, _ | m⟩) <;> simp [rrDecM, fsRrDec]

private lemma prgZeroSamp_coinSimEquiv (s) (x) :
    CoinSimEquiv (coinOnlyBaseIface ℓ Pt).fwdU
      (((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).eval
        (.cons (toVal (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hybToDen ((PrgI).smp.sDom s) x) .nil))
      (toVal (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hybToDen ((PrgI).smp.sTy s) <$>
        (PrgI).liftP ((PrgI).smp.samp s x)) := by
  rcases s with (e | ⟨⟩) | (_ | N | (_ | _))
  · exact nomatch e
  · rcases x with ⟨i, a⟩
    ideal_samp_equiv (coinOnlyBaseIface ℓ Pt)
    dsimp only [prgZeroMacroBundle, Iface.withSamp, Samplers.sum, prgIface, idealSamplers,
      coinOnlyBaseIface, Iface.liftP, toVal, hybToDen, hybBaseTy, mapTy, bt]; rfl
  · exact .of_eq rfl
  · exact .of_eq (by
      dsimp only [prgZeroMacroBundle, coinOnlyBaseIface, Iface.withSamp, Samplers.sum, Sum.elim,
        prgIface, Iface.liftP, unifSamplers, fsStateSampleSort, fsSig, Comp.eval,
        atomicBaseSamplers, AtomicBaseUnif.sort, AtomicSort.den, toVal, hybToDen, hybBaseTy, mapTy]
      exact (id_map _).symm)
  · exact .of_eq rfl
  · exact .of_eq rfl

private lemma multiSamp_coinSimEquiv (s) (x) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).eval
        (.cons (toVal (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hybToDen ((MultiI).smp.sDom s) x) .nil))
      (toVal (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hybToDen ((MultiI).smp.sTy s) <$>
        (MultiI).liftP ((MultiI).smp.samp s x)) := by
  rcases s with ⟨⟩ | (_ | N | (_ | _))
  · rcases x with ⟨i, a⟩
    ideal_samp_equiv (slotOtccaTargetIface ℓ Pt)
    dsimp only [multiMacroBundle, Iface.withSamp, Samplers.sum, otccaIface, idealSamplers,
      slotOtccaTargetIface, Iface.liftP, toVal, hybToDen, hybBaseTy, mapTy, bt]; rfl
  · exact .of_eq rfl
  · exact .of_eq (by
      dsimp only [multiMacroBundle, slotOtccaTargetIface, Iface.withSamp, Samplers.sum, Sum.elim,
        otccaIface, Iface.liftP, unifSamplers, fsStateSampleSort, fsSig, Comp.eval,
        atomicBaseSamplers, AtomicBaseUnif.sort, AtomicSort.den, toVal, hybToDen, hybBaseTy, mapTy]
      exact (id_map _).symm)
  · exact .of_eq rfl
  · exact .of_eq rfl

private lemma multiQuery_coinSimEquiv (g) (x) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g).eval
        (.cons (toVal (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hybToDen ((MultiI).dom g) x) .nil))
      (toVal (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hybToDen ((MultiI).cod g) <$>
        ((MultiI).dec g x <$>
          liftM ((unifSpec + AEADScheme.otccaSpec _ _ _).query ((MultiI).enc g x)))) := by
  cases g
  all_goals
    apply CoinSimEquiv.of_eq
    dsimp only [multiMacroBundle, slotOtccaTargetIface, Iface.withSamp, otccaIface, fsSig, bt,
      Ty.denote, Comp.eval, Expr.eval, hybBaseTy, mapTy, toVal, hybToDen, slotAdOfV, id] at x ⊢
  · rcases x with ⟨⟨i, a⟩, m⟩; simp only [env_get_zero, Functor.map_map]; rw [fig8PubAdOfV_fig8PubAdV]
  · rcases x with ⟨⟨i, a⟩, e⟩
    simp only [env_get_zero, Functor.map_map]; rw [fig8PubAdOfV_fig8PubAdV, wireSaltCtOfV_wireSaltCtV]
    congr 1; funext r; cases r <;> rfl

set_option quotPrecheck false in
local notation "HOps" =>
  Ops.sum
    (prgOps (S := HSig) (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (otccaOps (S := HSig) (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg)
      (.base .ct) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))
local notation "RCodec" =>
  ratchetCodec (CK := BitVec 256) (MK := BitVec 256)
    (AD := Header Pt × LibsignalMsgPublicPart) (Pub := Unit) (M := Plain ℓ) (C := LCt)

local notation "RSpec" =>
  CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt)

private lemma prgTwoStage_coinSimEquiv (qR : ℕ) (hinj : Function.Injective encT) (A : FsAdv Pt ℓ)
    (mt : BitVec 256 × BitVec 256)
    (R : ReductionDsl.TwoStageCostedReduction HOps (PrgI) RSpec RCodec
      (.prod (.base .ss) (.base .rs)) .unit .bool .unit .unit .bool) :
    CoinSimEquiv (coinOnlyBaseIface ℓ Pt).fwdU
      (evalTwoStage1
        (compilePureTwoStageRed (rIn₁ := .prod (.base .ss) (.base .rs)) (fsaeadRatchetCodec ℓ Pt)
          (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) R rfl rfl)
        qR false (fun _ => pubToAD clampedProtoSignalCodec A) mt)
      (evalTwoStage1 (S := HSig) (rIn := .prod (.base .ss) (.base .rs)) R qR false
        (fun _ => pubToAD clampedProtoSignalCodec A) mt) :=
  compilePureTwoStageRed_coinSimEquiv (rIn₁ := .prod (.base .ss) (.base .rs))
    (fsaeadRatchetCodec ℓ Pt) (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) R rfl rfl (fun _ => rfl)
    (hybOpMacro_eval C ℓ encT idOf hinj) (prgZeroSamp_coinSimEquiv C ℓ encT idOf) (fun g => nomatch g)
    (fun t => by rcases t with (((((⟨a, m⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩) <;> rfl)
    (fun t r₁ => hybRdec_eq (Pt := Pt) ℓ t r₁)
    qR false (fun _ => pubToAD clampedProtoSignalCodec A) mt

private lemma multiTwoStage_coinSimEquiv (qR : ℕ) (hinj : Function.Injective encT) (A : FsAdv Pt ℓ)
    (R : ReductionDsl.TwoStageCostedReduction HOps (MultiI) RSpec RCodec
      .unit .unit .bool .unit .unit .bool) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (evalTwoStage1
        (compilePureTwoStageRed (rIn₁ := .unit) (fsaeadRatchetCodec ℓ Pt)
          (multiMacroBundle (Pt := Pt) C ℓ encT idOf) R rfl rfl)
        qR false (fun _ => pubToAD clampedProtoSignalCodec A) ())
      (evalTwoStage1 (S := HSig) (rIn := .unit) R qR false
        (fun _ => pubToAD clampedProtoSignalCodec A) ()) :=
  compilePureTwoStageRed_coinSimEquiv (rIn₁ := .unit) (fsaeadRatchetCodec ℓ Pt)
    (multiMacroBundle (Pt := Pt) C ℓ encT idOf) R rfl rfl (fun _ => rfl)
    (hybOpMacro_eval C ℓ encT idOf hinj) (multiSamp_coinSimEquiv C ℓ encT idOf)
    (multiQuery_coinSimEquiv C ℓ encT idOf)
    (fun t => by rcases t with (((((⟨a, m⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩) <;> rfl)
    (fun t r₁ => hybRdec_eq (Pt := Pt) ℓ t r₁)
    qR false (fun _ => pubToAD clampedProtoSignalCodec A) ()

theorem prgRedZero_inst_coinSimEquiv (qR j : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hj : j ≤ 2 * (qR + maxForwardJumps + 1))
    (hinj : Function.Injective encT) (A : FsAdv Pt ℓ)
    (hA : CryptoGames.FSAEAD.MakesAtMostQueries A qR) (mt : BitVec 256 × BitVec 256) :
    CoinSimEquiv (coinOnlyBaseIface ℓ Pt).fwdU
      (evalTwoStage1 ((fsCostedRedsInst C codec ℓ encT idOf qR).prgRedZero j) qR false
        (fun _ => pubToADCosted (fsCostedRedsInst C codec ℓ encT idOf qR) A) mt)
      (CryptoGames.FSAEAD.Thm5.cumulativeChainPrgReduction
        (lIdeal C clampedProtoSignalCodec ℓ encT)
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) maxForwardJumps j (pubToAD clampedProtoSignalCodec A) mt) := by
  rw [pubToADCosted_inst_eq C codec ℓ encT idOf qR hℓ A]
  change CoinSimEquiv _
    (evalTwoStage1 ((fsCostedRedsInst C codec ℓ encT idOf qR).prgRedZero j) qR false
      (fun _ => pubToAD clampedProtoSignalCodec A) mt) _
  dsimp only [fsCostedRedsInst, guardTwoStageRed, fsPrgRedZeroAtomic]
  simp only [hℓ, hj, and_self, ↓reduceIte]
  exact (prgTwoStage_coinSimEquiv C ℓ encT idOf qR hinj A mt _).trans (.of_eq
    (prgRedZeroProg_eval _ _ 1 1 _ 1 qR maxForwardJumps j
      (pubToAD clampedProtoSignalCodec A) (isQueryBoundP_pubToAD ℓ hA) mt))

theorem multiSlotAdvCosted_inst_coinSimEquiv (qR : ℕ) (la : Bool)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT) (A : FsAdv Pt ℓ)
    (hA : CryptoGames.FSAEAD.MakesAtMostQueries A qR) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (multiSlotAdvCosted qR (fsCostedRedsInst C codec ℓ encT idOf qR) la A)
      (multiSlotAdv C clampedProtoSignalCodec ℓ encT idOf qR la A) := by
  unfold multiSlotAdvCosted; rw [pubToADCosted_inst_eq C codec ℓ encT idOf qR hℓ A]
  change CoinSimEquiv _
    (evalTwoStage1 ((fsCostedRedsInst C codec ℓ encT idOf qR).multiRed la) qR false
      (fun _ => pubToAD clampedProtoSignalCodec A) ()) _
  dsimp only [fsCostedRedsInst]; rw [guardTwoStageRed_pos hℓ]; dsimp only [fsMultiRedAtomic]
  exact (multiTwoStage_coinSimEquiv C ℓ encT idOf qR hinj A _).trans (.of_eq
    (multiRedProg_eval _ _ 1 1 _ 1 qR maxForwardJumps _ la
      (pubToAD clampedProtoSignalCodec A) (isQueryBoundP_pubToAD ℓ hA)))

theorem multiSlotAdv_clamped_queries (qR : ℕ) (la : Bool) (A : FsAdv Pt ℓ)
    (hA : CryptoGames.FSAEAD.MakesAtMostQueries A qR) :
    (multiSlotAdv C clampedProtoSignalCodec ℓ encT idOf qR la A).IsQueryBoundP
      (isGameQuery (G := AEADScheme.otccaSpec
        (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt)) qR := by
  unfold multiSlotAdv
  rw [← multiRedProg_eval _ _ 1 1 _ 1 qR maxForwardJumps _ la
    (pubToAD clampedProtoSignalCodec A) (isQueryBoundP_pubToAD ℓ hA)]
  exact multiRedProg_queries _ _ 1 1 _ 1 qR maxForwardJumps _ la
    (pubToAD clampedProtoSignalCodec A) (isQueryBoundP_pubToAD ℓ hA)

/-- Direct-output (`advBit`) uncosted multi-slot OT-CCA reduction matching `multiSlotAdvAuthCosted`. -/
@[expose] def multiSlotAdvAuth (qR : ℕ) (la : Bool) (A : FsAdv Pt ℓ) :=
  multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf) (lChainPRG C.F)
    maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la advBit (pubToAD codec A)

theorem prgRedAuth_inst_coinSimEquiv (qR j : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hj : j ≤ 2 * (qR + maxForwardJumps + 1))
    (hinj : Function.Injective encT) (A : FsAdv Pt ℓ)
    (hA : CryptoGames.FSAEAD.MakesAtMostQueries A qR) (mt : BitVec 256 × BitVec 256) :
    CoinSimEquiv (coinOnlyBaseIface ℓ Pt).fwdU
      (evalTwoStage1 ((fsCostedRedsInst C codec ℓ encT idOf qR).prgRedAuth j) qR false
        (fun _ => pubToADCosted (fsCostedRedsInst C codec ℓ encT idOf qR) A) mt)
      (cumulativeChainPrgReductionOut
        (lIdeal C clampedProtoSignalCodec ℓ encT)
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) maxForwardJumps j advBit (pubToAD clampedProtoSignalCodec A) mt) := by
  rw [pubToADCosted_inst_eq C codec ℓ encT idOf qR hℓ A]
  change CoinSimEquiv _
    (evalTwoStage1 ((fsCostedRedsInst C codec ℓ encT idOf qR).prgRedAuth j) qR false
      (fun _ => pubToAD clampedProtoSignalCodec A) mt) _
  dsimp only [fsCostedRedsInst, guardTwoStageRed, fsPrgRedAuthAtomic]
  simp only [hℓ, hj, and_self, ↓reduceIte]
  exact (prgTwoStage_coinSimEquiv C ℓ encT idOf qR hinj A mt _).trans (.of_eq
    (prgRedAuthProg_eval _ _ 1 1 _ 1 qR maxForwardJumps j
      (pubToAD clampedProtoSignalCodec A) (isQueryBoundP_pubToAD ℓ hA) mt))

theorem multiSlotAdvAuthCosted_inst_coinSimEquiv (qR : ℕ) (la : Bool)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT) (A : FsAdv Pt ℓ)
    (hA : CryptoGames.FSAEAD.MakesAtMostQueries A qR) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (multiSlotAdvAuthCosted qR (fsCostedRedsInst C codec ℓ encT idOf qR) la A)
      (multiSlotAdvAuth C clampedProtoSignalCodec ℓ encT idOf qR la A) := by
  unfold multiSlotAdvAuthCosted multiSlotAdvAuth
  rw [pubToADCosted_inst_eq C codec ℓ encT idOf qR hℓ A]
  change CoinSimEquiv _
    (evalTwoStage1 ((fsCostedRedsInst C codec ℓ encT idOf qR).multiRedAuth la) qR false
      (fun _ => pubToAD clampedProtoSignalCodec A) ()) _
  dsimp only [fsCostedRedsInst]; rw [guardTwoStageRed_pos hℓ]; dsimp only [fsMultiRedAuthAtomic]
  exact (multiTwoStage_coinSimEquiv C ℓ encT idOf qR hinj A _).trans (.of_eq
    (multiRedAuthProg_eval _ _ 1 1 _ 1 qR maxForwardJumps _ la
      (pubToAD clampedProtoSignalCodec A) (isQueryBoundP_pubToAD ℓ hA)))

theorem multiSlotAdvAuth_clamped_queries (qR : ℕ) (la : Bool) (A : FsAdv Pt ℓ)
    (hA : CryptoGames.FSAEAD.MakesAtMostQueries A qR) :
    (multiSlotAdvAuth C clampedProtoSignalCodec ℓ encT idOf qR la A).IsQueryBoundP
      (isGameQuery (G := AEADScheme.otccaSpec
        (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt)) qR := by
  unfold multiSlotAdvAuth
  rw [← multiRedAuthProg_eval _ _ 1 1 _ 1 qR maxForwardJumps _ la
    (pubToAD clampedProtoSignalCodec A) (isQueryBoundP_pubToAD ℓ hA)]
  exact multiRedAuthProg_queries _ _ 1 1 _ 1 qR maxForwardJumps _ la
    (pubToAD clampedProtoSignalCodec A) (isQueryBoundP_pubToAD ℓ hA)

end HybBridges

section SaltWireBridges

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

local notation "SlotAdv" =>
  AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt
local notation "SlotSpec" =>
  AEADScheme.otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt
local notation "SlotI" => slotOtccaIface C clampedProtoSignalCodec ℓ encT 1

private lemma swOpMacro_eval (hinj : Function.Injective encT) (o) (x) :
    (swOpMacro (Pt := Pt) C ℓ encT idOf o).eval (.cons (toVal swBaseTy swToDen _ x) .nil) =
    toVal swBaseTy swToDen _
      ((saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1).eval o x) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  all_goals
    dsimp only [swOpMacro, swBaseTy, swToDen, mapTy, toVal, saltWireOps, slotAdTy, lctTy,
      wireTagTy, Ops.sum, Sum.elim, otccaOps, wireOps, libsignalAeadKeyIndexedAd, id]
    first
    | (rcases x with ⟨mk, ⟨i, a⟩, m⟩; rw [aeadKEncExpr_eval]
       simp [slotAdOfV_fig8 ℓ, ReductionDsl.wireSaltCtV, salt32V])
    | (rcases x with ⟨mk, ⟨i, a⟩, e⟩; rw [aeadKDecExpr_eval]
       simp only [slotAdOfV_fig8 ℓ, wireSaltCtOfV_eq ℓ]
       cases (lAeadK C clampedProtoSignalCodec ℓ encT idOf).dec mk ((i, a.1), a.2) e <;> rfl)
    | (rcases x with ⟨seed, ⟨i, a⟩, m⟩; rw [aeadREncExpr_eval]
       simp [slotAdOfV_fig8 ℓ, ReductionDsl.wireSaltCtV, salt32V])
    | (rcases x with ⟨seed, ⟨i, a⟩, e⟩; rw [aeadRDecExpr_eval]
       simp only [slotAdOfV_fig8 ℓ, wireSaltCtOfV_eq ℓ]
       cases (lAeadR C clampedProtoSignalCodec ℓ encT idOf).dec seed (i, a) e <;> rfl)
    | (rcases x with ⟨i, a⟩; rw [saltOfSlotAdExpr_eval]
       simp [Expr.eval, env_get_zero, slotAdOfV_fig8 ℓ, salt32V])
    | (rcases x with ⟨⟨i₁, a₁⟩, ⟨i₂, a₂⟩⟩; rw [eqSlotAdExpr_eval ℓ Pt C encT hinj]
       simp only [Expr.eval, env_get_zero, slotAdOfV_fig8 ℓ]
       by_cases h : (i₁, a₁) = (i₂, a₂) <;> simp [h])
    | (rcases x with ⟨m₁, m₂⟩; rw [eqPlainExpr_eval]; simp only [Expr.eval, env_get_zero]
       by_cases h : m₁ = m₂ <;> simp [h])
    | (rcases x with ⟨c₁, c₂⟩; rw [eqWireSaltCtExpr_eval]
       simp only [Expr.eval, env_get_zero, wireSaltCtOfV_eq ℓ]
       by_cases h : c₁ = c₂ <;> simp [h])
    | (rcases x with ⟨s₁, s₂⟩; rw [eqSaltExpr_eval]
       simp [Expr.eval, env_get_zero, salt32OfV_salt32V])
    | (rcases x with ⟨i, ⟨t, T?⟩, pub⟩; dsimp only [fig8PubAdV]
       rw [lIdsExpr_eval]; simp [Expr.eval, env_get_zero])
    | (rcases x with ⟨i, a⟩; rw [lHeaderExpr_eval]; simp [Expr.eval, env_get_zero, slotAdOfV_fig8 ℓ])
    | (rcases x with ⟨h₁, h₂⟩; rw [eqWireSignalHdrExpr_eval]
       simp only [Expr.eval, env_get_zero, wireSignalHdrOfV_wireSignalHdrV])
    | (rw [fitPlainExpr_eval]; rfl)

omit [DecidableEq Pt] in
private lemma swRdec_eq (t) (r₁) :
    (slotOtccaCodec ℓ Pt).rdec t
      (toVal swBaseTy swToDen (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).R r₁) =
    (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).rdec t r₁ := by
  cases t
  · rcases r₁ with (_ | ⟨⟨w, tg⟩, s⟩) | r
    · rfl
    · simp [CryptoGames.AEAD.Costed.slotOtccaCodec, lctTy, wireTagTy, otccaCodec, swBaseTy,
        mapTy, toVal, swToDen, wireSaltCtOfV, salt32OfV_salt32V]
    · rfl
  · rcases r₁ with l | (_ | m) <;> rfl

private lemma slotSwSamp_coinSimEquiv (s) (x) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).eval
        (.cons (toVal swBaseTy swToDen ((SlotI).smp.sDom s) x) .nil))
      (toVal (swBaseTy (Pt := Pt) (ℓ := ℓ)) swToDen ((SlotI).smp.sTy s) <$>
        (SlotI).liftP ((SlotI).smp.samp s x)) := by
  rcases s with ⟨⟩ | (_ | N | (_ | _))
  · rcases x with ⟨i, a⟩
    ideal_samp_equiv (slotOtccaTargetIface ℓ Pt)
    dsimp only [slotSwMacroBundle, slotOtccaIface, Iface.withSamp, Samplers.sum, otccaIface,
      idealSamplers, slotOtccaTargetIface, Iface.liftP, lctTy, wireTagTy, swBaseTy, mapTy,
      toVal, swToDen, ReductionDsl.wireSaltCtV, salt32V]; rfl
  · exact .of_eq (by
      simp [slotSwMacroBundle, slotOtccaTargetIface, slotOtccaIface, otccaIface, Iface.withSamp,
        Samplers.sum, Iface.liftP, unifSamplers, Comp.eval, atomicBaseSamplers,
        AtomicBaseUnif.sort, swBaseTy, mapTy, toVal])
  · exact .of_eq (by
      simp [slotSwMacroBundle, slotOtccaTargetIface, slotOtccaIface, otccaIface, Iface.withSamp,
        Samplers.sum, Iface.liftP, unifSamplers, Comp.eval, atomicBaseSamplers,
        AtomicBaseUnif.sort, swBaseTy, mapTy, toVal])
  · refine (sampleMsgKeyComp_coinSimEquiv ℓ Pt C encT (I := slotOtccaTargetIface ℓ Pt)
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun b _ => by cases b <;> rfl) _).trans (.of_eq ?_)
    dsimp only [slotSwMacroBundle, slotOtccaIface, Iface.withSamp, Samplers.sum, otccaIface,
      slotOtccaTargetIface, Iface.liftP, unifSamplers, slotKeySort, swBaseTy, mapTy, toVal,
      swToDen]; rfl
  · exact .of_eq (by
      dsimp only [slotSwMacroBundle, slotOtccaTargetIface, slotOtccaIface, saltWireSig,
        SaltWireSort.den, otccaIface, Iface.withSamp, Samplers.sum, Sum.elim, Iface.liftP,
        unifSamplers, slotKeySort, Comp.eval, atomicBaseSamplers, AtomicBaseUnif.sort,
        AtomicSort.den, swBaseTy, mapTy, toVal, swToDen]
      simp only [id_map]; rfl)

private lemma slotSwQuery_coinSimEquiv (g) (x) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g).eval
        (.cons (toVal swBaseTy swToDen ((SlotI).dom g) x) .nil))
      (toVal (swBaseTy (Pt := Pt) (ℓ := ℓ)) swToDen ((SlotI).cod g) <$>
        ((SlotI).dec g x <$> liftM ((unifSpec + SlotSpec).query ((SlotI).enc g x)))) := by
  cases g
  all_goals
    apply CoinSimEquiv.of_eq
    dsimp only [slotSwMacroBundle, slotOtccaTargetIface, slotOtccaIface, saltWireSig,
      SaltWireSort.den, slotAdTy, lctTy, wireTagTy, Iface.withSamp, otccaIface, Ty.denote,
      Comp.eval, Expr.eval, swBaseTy, mapTy, toVal, swToDen, slotAdOfV, wireSaltCtOfV, id] at x ⊢
  · rcases x with ⟨⟨i, a⟩, m⟩
    simp only [env_get_zero, Functor.map_map]; rw [fig8PubAdOfV_fig8PubAdV]; congr 1
  · rcases x with ⟨⟨i, a⟩, ⟨⟨w, tg⟩, s⟩⟩
    simp only [env_get_zero, Functor.map_map]; rw [fig8PubAdOfV_fig8PubAdV, salt32OfV_salt32V]
    congr 1; funext r; cases r <;> rfl

private lemma slotSwRed_coinSimEquiv (hinj : Function.Injective encT) (B : SlotAdv)
    (R : ReductionDsl.CostedReduction (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (SlotI) SlotSpec (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ) .unit .unit .bool .bool) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      ((compilePureRed (rIn₁ := .unit) (slotOtccaCodec ℓ Pt)
        (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) R rfl rfl).eval (fun _ => B) ())
      (R.eval (fun _ => B) ()) :=
  compilePureRed_coinSimEquiv (rIn₁ := .unit) (slotOtccaCodec ℓ Pt)
    (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) R rfl rfl (fun _ => rfl)
    (swOpMacro_eval C ℓ encT idOf hinj) (slotSwSamp_coinSimEquiv C ℓ encT idOf)
    (slotSwQuery_coinSimEquiv C ℓ encT idOf)
    (fun t => by rcases t with ⟨⟨i, a⟩, m⟩ | ⟨⟨i, a⟩, ⟨⟨w, tg⟩, s⟩⟩ <;> rfl)
    (fun t r₁ => swRdec_eq (Pt := Pt) ℓ t r₁) (fun _ => B) ()

theorem slotSaltRed_inst_coinSimEquiv (qR j : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1)) (hinj : Function.Injective encT)
    (B : SlotAdv) (hB : B.IsQueryBoundP (isGameQuery (G := SlotSpec)) qR) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (((fsCostedRedsInst C codec ℓ encT idOf qR).slotSaltRed j).eval (fun _ => B) ())
      (slotSaltRed C clampedProtoSignalCodec ℓ encT idOf
        (if CryptoGames.FSAEAD.Thm5.isLookaheadHop j then qR + (maxForwardJumps + 1) else qR)
        (j / 2) B) := by
  dsimp only [fsCostedRedsInst, fsSlotSaltRedAtomic]; simp only [hℓ, hj, and_self, ↓reduceIte]
  exact (slotSwRed_coinSimEquiv C ℓ encT idOf hinj B _).trans (.of_eq
    (slotSaltRedProg_eval C clampedProtoSignalCodec ℓ encT idOf 1 1 _ (j / 2) qR B hB))

theorem lSaltRed_inst_coinSimEquiv (qR : ℕ) (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (B : SlotAdv) :
    CoinSimEquiv (saltPrfTargetIface ℓ Pt).fwdU
      ((fsCostedRedsInst C codec ℓ encT idOf qR).lSaltRed.eval (fun _ => B) ())
      (lSaltRed C clampedProtoSignalCodec ℓ encT idOf B) := by
  dsimp only [fsCostedRedsInst, fsLSaltRedAtomic]; simp only [hℓ, ↓reduceIte]
  refine (compilePureRed_coinSimEquiv (rIn₁ := .unit) (slotOtccaCodec ℓ Pt)
    (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl (fun _ => rfl)
    (swOpMacro_eval C ℓ encT idOf hinj)
    (fun s x => by
      rcases s with (e | ⟨⟩) | (_ | N | e)
      · exact nomatch e
      · rcases x with ⟨i, a⟩
        ideal_samp_equiv (saltPrfTargetIface ℓ Pt)
        dsimp only [lSaltMacroBundle, saltRedIface, Iface.withSamp, Samplers.sum, idealSamplers,
          prfIface, saltPrfTargetIface, Iface.liftP, lctTy, wireTagTy, swBaseTy, mapTy,
          toVal, swToDen, ReductionDsl.wireSaltCtV, salt32V]; rfl
      · exact .of_eq (by
          simp [lSaltMacroBundle, saltPrfTargetIface, saltRedIface, Iface.withSamp, Samplers.sum,
            prfIface, Iface.liftP, unifSamplers, unifSamplers0, Comp.eval, atomicBaseSamplers,
            AtomicBaseUnif.sort, swBaseTy, mapTy, toVal])
      · exact .of_eq (by
          simp [lSaltMacroBundle, saltPrfTargetIface, saltRedIface, Iface.withSamp, Samplers.sum,
            prfIface, Iface.liftP, unifSamplers, unifSamplers0, Comp.eval, atomicBaseSamplers,
            AtomicBaseUnif.sort, swBaseTy, mapTy, toVal])
      · exact nomatch e)
    (fun g x => by
      cases g; apply CoinSimEquiv.of_eq
      dsimp only [lSaltMacroBundle, saltPrfTargetIface, saltRedIface, saltWireSig,
        SaltWireSort.den, Iface.withSamp, prfIface, Ty.denote, Comp.eval, Expr.eval,
        swBaseTy, mapTy, toVal, swToDen, id] at x ⊢
      simp only [env_get_zero, Functor.map_map]; rw [salt32OfV_salt32V])
    (fun t => by rcases t with ⟨⟨i, a⟩, m⟩ | ⟨⟨i, a⟩, ⟨⟨w, tg⟩, s⟩⟩ <;> rfl)
    (fun t r₁ => swRdec_eq (Pt := Pt) ℓ t r₁) (fun _ => B) ()).trans (.of_eq ?_)
  exact lSaltRedProg_eval C clampedProtoSignalCodec ℓ encT idOf 1 1 B

theorem slotWireRed_inst_coinSimEquiv (qR j : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1)) (hinj : Function.Injective encT)
    (B : SlotAdv) (hB : B.IsQueryBoundP (isGameQuery (G := SlotSpec)) qR) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (((fsCostedRedsInst C codec ℓ encT idOf qR).slotWireRed j).eval (fun _ => B) ())
      (slotWireRed C clampedProtoSignalCodec ℓ encT idOf (j / 2) B) := by
  dsimp only [fsCostedRedsInst, fsSlotWireRedAtomic]; simp only [hℓ, hj, and_self, ↓reduceIte]
  exact (slotSwRed_coinSimEquiv C ℓ encT idOf hinj B _).trans (.of_eq
    (slotWireRedProg_eval C clampedProtoSignalCodec ℓ encT idOf 1 1 (j / 2) qR B hB))

theorem slotWireRed_clamped_queries (qR j : ℕ) (B : SlotAdv)
    (hB : B.IsQueryBoundP (isGameQuery (G := SlotSpec)) qR) :
    (slotWireRed C clampedProtoSignalCodec ℓ encT idOf (j / 2) B).IsQueryBoundP
      (isGameQuery (G := SlotSpec)) qR := by
  rw [← slotWireRedProg_eval C clampedProtoSignalCodec ℓ encT idOf 1 1 (j / 2) qR B hB]
  exact slotWireRedProg_queries C clampedProtoSignalCodec ℓ encT idOf 1 1 (j / 2) qR B hB

theorem lWireRed_inst_coinSimEquiv (qR : ℕ) (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (B : SlotAdv) (hB : B.IsQueryBoundP (isGameQuery (G := SlotSpec)) qR) :
    CoinSimEquiv (wireOtccaTargetIface ℓ Pt).fwdU
      ((fsCostedRedsInst C codec ℓ encT idOf qR).lWireRed.eval (fun _ => B) ())
      (lWireRed C clampedProtoSignalCodec ℓ encT idOf 0 B) := by
  dsimp only [fsCostedRedsInst, fsLWireRedAtomic]; simp only [hℓ, ↓reduceIte]
  refine (compilePureRed_coinSimEquiv (rIn₁ := .unit) (slotOtccaCodec ℓ Pt)
    (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl (fun _ => rfl)
    (swOpMacro_eval C ℓ encT idOf hinj)
    (fun s x => by
      rcases s with e | (_ | N | e)
      · exact nomatch e
      · exact .of_eq (by
          simp [lWireMacroBundle, wireOtccaTargetIface, wireRedIface, Iface.withSamp, Samplers.sum,
            wireIface, Iface.liftP, unifSamplers, unifSamplers0, Comp.eval, atomicBaseSamplers,
            AtomicBaseUnif.sort, swBaseTy, mapTy, toVal])
      · exact .of_eq (by
          simp [lWireMacroBundle, wireOtccaTargetIface, wireRedIface, Iface.withSamp, Samplers.sum,
            wireIface, Iface.liftP, unifSamplers, unifSamplers0, Comp.eval, atomicBaseSamplers,
            AtomicBaseUnif.sort, swBaseTy, mapTy, toVal])
      · exact nomatch e)
    (fun g x => by
      cases g
      all_goals
        apply CoinSimEquiv.of_eq
        dsimp only [lWireMacroBundle, wireOtccaTargetIface, wireRedIface, saltWireSig,
          SaltWireSort.den, Iface.withSamp, wireIface, Ty.denote, Comp.eval, Expr.eval,
          swBaseTy, mapTy, toVal, swToDen, id] at x ⊢
      · rcases x with ⟨ad, h, m⟩
        simp only [env_get_zero, Functor.map_map]
        rw [fitBytesN_toList, wireSignalHdrOfV_wireSignalHdrV]
        congr 1; funext r; rcases r with _ | ⟨w, tg⟩ <;> rfl
      · rcases x with ⟨ad, w, tg⟩; simp only [env_get_zero, Functor.map_map]; rw [fitBytesN_toList])
    (fun t => by rcases t with ⟨⟨i, a⟩, m⟩ | ⟨⟨i, a⟩, ⟨⟨w, tg⟩, s⟩⟩ <;> rfl)
    (fun t r₁ => swRdec_eq (Pt := Pt) ℓ t r₁) (fun _ => B) ()).trans (.of_eq ?_)
  exact lWireRedProg_eval C clampedProtoSignalCodec ℓ encT idOf 1 0 qR B hB

end SaltWireBridges

end Computational.Proofs.ReductionDsl.FsAtomicSoundness
