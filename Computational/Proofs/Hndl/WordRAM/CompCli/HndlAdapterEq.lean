/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import HNDL CLI experiment and TargetFsGuarded appear in public theorems
public import Computational.Proofs.E2E.Dsl.CliAdapterCosted -- proof-setup: allow-public-import KiFreshKeys appears in public theorems
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 and cliAdapterHop1Atomic appear in public theorems
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import SessionHaltTracker and kemFailCoreTracker appear in public theorems
public import Computational.Proofs.SpecLemmas.Game.BhShallowHelpers -- proof-setup: allow-public-import L_bh appears in public theorems
import Computational.Proofs.Hndl.CompCli.AdapterRefinement
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.SmReachInv
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core

/-!
# HNDL Session-Tracked Adapter Equality (`HndlAdapterEq`)

Untrusted, proofs only (`Computational/Proofs/`).

Bridges the `w = 64`-safe Hop-1 DSL CLI adapter `cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)`
directly into the HNDL session-tracked model experiment `bhE2EHndlExpWithKiSessionTracked`:
1. `kiFreshKeys_pqxdhKeyIndImpl1KeyHndl`: establishes `KiFreshKeys S (pqxdhKeyIndImpl1KeyHndl S P)`.
2. `targetFsGuarded_cliDslBA_hop1_guardPostCorrCli`: proves `TargetFsGuarded` on `cliDslBA_hop1`.
3. `bhE2EHndlExpWithKiSessionTracked_cliDslBA_hop1_eq_L_bh`: exact distribution equality between
   `cliDslBA_hop1` and `L_bh` under `bhE2EHndlExpWithKiSessionTracked`.
4. `cliRun_hndl_refines_model_cliDslBA_hop1_excused`: plugs (3) into
   `AdapterRefinement.cliRun_hndl_refines_model_excused`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlAdapterEq

open scoped ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse KeyIndState Primitives QueryBudget Setup)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey Mut OutgoingTripleRatchet
  PublicKey SessionState SignalMessage SignalProtocolError aesCbcEncrypt liftE serializeContent
  versionByte)
open _root_.CryptoGames.Ratchet.LibsignalInst (dummyKey)
open _root_.CryptoGames.SM (ConfigR GameState RecvResult corrR deliverR initState injectR oracleImplR)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (CliRun CliSpecPqxdhOrExcusedAbort Inputs stdinCapBytes)
open CryptoVerification.E2E (BHAdapterInstMeta BHDRCtlQuery BHE2EDrvState BHE2ESmResp
  BHModelInst BinState Bytes CliAdapterState CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliPqxdhExcusedAbort L_bh MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds ModelDriverBase PEParams
  SampledSessionKey UnreachedPqxdhPrimitives bhBaseMirror bhBinStateOfParty bhDecodePreKeyMsgE
  bhE2EFinishStartSpk bhE2EGuard bhE2EMirror bhExpectedPreKeyMsg bhFwdU bhGameSpec bhHdrOfPreKeyMsg
  bhInitRegId bhIsBobRecvSMQuery bhKiRefusedByInstMeta bhNoOpkRespPromoted bhPackSmResp
  bhShallowAdapterGameStep bhShallowAdapterImpl bhShallowAliceUpdate bhShallowBobUpdate
  bhShallowParsePreKey bhShallowQueryTarget bhShallowSplitWhisper bhShallowStepMirrorGuard
  bhShallowUpdateInstMeta bhShallowWrapWhisper bhTargetGameSpec bhUnpackSmResp bhWrapSendOut
  cliAdapterInitState cliGameAdversaryReassoc cliGameSmSpec configRefuseEarlyBobCorr modelPrims
  paramsIdsWithSpqr sessionSchemeFixedSpk shortCiphertext wirePrekey wireWhisper)
open CryptoVerification.E2E.BhAdapterIjHelpersV1 (injectPost injectR_run
  params_receive_wireWhisper_cons ratchetKeyOnCurve_wireWhisper_cons)
open CryptoVerification.E2E.Costed (E2EPureOp e2eAdapterCodec e2eAdapterIface e2eAdapterOps
  e2eEncodeSessionRecord e2ePureOps e2eRecordExtras e2eSig hdrV keyIndQT keyIndQdec keyIndQenc
  keyIndRT keyIndRdec keyIndRenc recvResultEnc recvResultT sidOfV sidT sidV smQenc smRdec)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Ty Var boolToParty handlerImpl
  partyToBool)
open Computational.Proofs.E2E.Dsl.ClampsLossless (aesCbcEncrypt_length_eq
  e2ePartneredInnerBytes_lossless e2ePureOps_eval_parsePreKeyWire_lossless
  e2ePureOps_eval_wrapPreKeyWire_lossless e2ePureOps_eval_wrapWhisperWire_lossless
  signalMsgNew_serialized_length_le)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT adapterNoneSmRespExpr
  adapterPureOp hdrOfV_hdrV keyIndQdec_keyIndQenc keyIndRdec_keyIndRenc sidOfV_sidV)
open Computational.Proofs.E2E.Dsl.SmReachInv (DrvSmReachInv GameReachInv gameReachInv_oracleImplR
  drvSmReachInv_finishStartSpk)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv serializedPartyAddresses_length_le_128
  spqrV1Send_pqMsg_length_le_96)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (KiFreshKeys cliAdapterChArm cliAdapterDlArm
  cliAdapterIjArm cliAdapterStateToV cliAdapterStateTy cliAdapterTrArm cliAliceUpdateStateExpr
  cliBobUpdateStateExpr cliToModelAdapterProg drvMirrorToV drvMirrorTy eval_and_capOkBytesExpr_checkShort_none
  eval_and_capOkBytesExpr_checkShort_some eval_guardPromoteExpr eval_isEmptyBytesExpr
  eval_stepBaseMirrorExpr e2eDecodePreKeyMsg_eq instMetaToV kiFreshKeys_pqxdhKeyIndImpl
  kiFreshKeys_pqxdhKeyIndImpl1KeyReal)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (bhCtlUnStart cliQuery e2eBhAdapterCodec
  e2eBhAdapterIface)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_on M_opk_on M_send_on
  M_spk_on cliAdapterHop1Atomic cliAdapterHop1Atomic_eval_eq cliAdapterHop1Handle
  cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch cliDslBA_hop1
  guardPromoteHop1Expr stepBaseMirrorHop1Expr)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker
  bhE2ELocalStartSessionTracked bhE2EStepLocalSmSessionTracked
  bhE2EStepLocalSmSessionTracked_eq_filter bhFilterSmQuery challRSessionTracked
  deliverRSessionTracked oracleImplRSessionTracked smSchemeTrackState transmitRSessionTracked)
open Computational.Proofs.Hndl.CompCli.Defs (CliFsGuarded CliKemFailProbHndl CliPqxdhHndlAdvantage
  CliPqxdhHndlFlagProb TargetFsGuarded bhE2EHndlDrvImplWithSessionTracked
  bhE2EHndlExpWithKiSessionTracked bhHndlDrvKiQueryOk guardPostCorrCli pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (cliFsGuarded_guardPostCorrCli
  cliGameAdversaryPerInstanceBounded_guardPostCorrCli)
open Computational.Proofs.Hndl.CompCli.AdapterRefinement (cliRun_hndl_refines_model_excused)

/-! ## §1. `KiFreshKeys` & `TargetFsGuarded` for `cliDslBA_hop1` -/

theorem kiFreshKeys_pqxdhKeyIndImpl1KeyHndl (S : Setup) (P : Primitives) :
    KiFreshKeys S (pqxdhKeyIndImpl1KeyHndl S P) where
  mono kq st kr st' h := by
    cases kq with
    | revealDhSecrets => exact (kiFreshKeys_pqxdhKeyIndImpl false S P).mono .revealDhSecrets st kr st' h
    | _ => exact (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).mono _ st kr st' h
  initPrin_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).initPrin_fresh
  genSPK_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).genSPK_fresh
  genOPK_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).genOPK_fresh
  initiateOPK_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).initiateOPK_fresh
  initiateNoOPK_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).initiateNoOPK_fresh

@[local simp] private theorem env_get_zero {S₀ : _root_.ReductionDsl.Sig}
    {Γ : List (Ty S₀)} {t : Ty S₀} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get Var.zero = x := rfl

@[local simp] private theorem env_get_succ {S₀ : _root_.ReductionDsl.Sig}
    {Γ : List (Ty S₀)} {t u : Ty S₀} (x : t.denote) (ρ : Env Γ) (v : Var Γ u) :
    (Env.cons x ρ).get (Var.succ v) = ρ.get v := rfl

private theorem isQueryBoundP_query_bind_iff' {ι : Type} {T : OracleSpec ι} {α : Type}
    (p : T.Domain → Prop) [DecidablePred p] (n : ℕ)
    (q : T.Domain) (mx : T.Range q → OracleComp T α) :
    (query (spec := T) q >>= mx).IsQueryBoundP p n ↔
      (¬ p q ∨ 0 < n) ∧ ∀ a, (mx a).IsQueryBoundP p (if p q then n - 1 else n) := by
  simpa [OracleSpec.query] using
    (OracleComp.isQueryBoundP_query_bind_iff (p := p) (n := n) (t := q) (mx := mx))

private theorem isQueryBoundP_step_of_false {ι : Type} {T : OracleSpec ι} {α : Type}
    {p : T.Domain → Prop} [DecidablePred p] {q : T.Domain} {n : ℕ} {mx : T.Range q → OracleComp T α}
    (h : (liftM (OracleSpec.query q) >>= mx).IsQueryBoundP p n) (hf : ¬ p q) (r : T.Range q) :
    (mx r).IsQueryBoundP p n := by
  rw [OracleComp.isQueryBoundP_query_bind_iff] at h
  simpa [hf] using h.2 r

private theorem isQueryBoundP_step_of_true {ι : Type} {T : OracleSpec ι} {α : Type}
    {p : T.Domain → Prop} [DecidablePred p] {q : T.Domain} {n : ℕ} {mx : T.Range q → OracleComp T α}
    (h : (liftM (OracleSpec.query q) >>= mx).IsQueryBoundP p n) (ht : p q) (r : T.Range q) :
    (mx r).IsQueryBoundP p (n - 1) := by
  rw [OracleComp.isQueryBoundP_query_bind_iff] at h
  simpa [ht] using h.2 r

private def TargetFsGuardedWith {S : Setup} {ℓ : ℕ} {PQC α : Type}
    (Post : (ℕ → Bool) → α → Prop) :
    (ℕ → Bool) → OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α → Prop
  | corr, .pure a => Post corr a
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      TargetFsGuardedWith Post corr (k none) ∧
        ∀ st, TargetFsGuardedWith Post (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, TargetFsGuardedWith Post corr (k r)
    | _ => ∀ r, TargetFsGuardedWith Post corr (k r)

private theorem targetFsGuarded_iff_with_loc {S : Setup} {ℓ : ℕ} {PQC α : Type}
    {corr : ℕ → Bool} {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α} :
    TargetFsGuarded corr oa ↔ TargetFsGuardedWith (fun _ _ => True) corr oa := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure _ => rfl
  | query_bind q k ih =>
    rcases q with _ | ((_ | _) | ⟨_, _ | _⟩)
    · exact forall_congr' fun _ => ih _
    · exact forall_congr' fun _ => ih _
    · exact forall_congr' fun _ => ih _
    · exact and_congr Iff.rfl (forall_congr' fun _ => ih _)
    · exact and_congr (ih none) (forall_congr' fun _ => ih _)

private theorem targetFsGuardedWith_bind_loc {S : Setup} {ℓ : ℕ} {PQC α β : Type}
    {P : (ℕ → Bool) → α → Prop} {Q : (ℕ → Bool) → β → Prop}
    {corr : ℕ → Bool} {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α}
    {f : α → OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) β}
    (hoa : TargetFsGuardedWith P corr oa)
    (hf : ∀ c a, P c a → TargetFsGuardedWith Q c (f a)) :
    TargetFsGuardedWith Q corr (oa >>= f) := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => simpa using hf corr a hoa
  | query_bind q k ih =>
    rcases q with _ | ((_ | _) | ⟨_, _ | _⟩)
    · exact fun r => ih r (hoa r)
    · exact fun r => ih r (hoa r)
    · exact fun r => ih r (hoa r)
    · exact ⟨hoa.1, fun r => ih r (hoa.2 r)⟩
    · exact ⟨ih none hoa.1, fun st => ih (some st) (hoa.2 st)⟩

private theorem targetFsGuardedWith_liftP_loc {S : Setup} {ℓ : ℕ} {α : Type}
    (corr : ℕ → Bool) (p : ProbComp α) :
    TargetFsGuardedWith (fun c' _ => c' = corr) corr ((e2eBhAdapterIface S ℓ).liftP p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_pure]; rfl
  | query_bind q mx ih =>
      simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map]
      exact fun r => ih r

private def OnlyNonCorrSmEnv {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (allowIdx : ℕ → Prop) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)},
      Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ t → Env Γ → Prop
  | _, _, .ret _, _ => True
  | _, _, .sample _ _, _ => True
  | _, _, .query g e, ρ =>
      match g with
      | .ki | .ctl => True
      | .tr | .ch | .dl | .ij => allowIdx (e.eval ρ).1
      | .cr => False
  | _, _, .bind c k, ρ =>
      match c with
      | .ret e => OnlyNonCorrSmEnv allowIdx k (.cons (e.eval ρ) ρ)
      | _ => OnlyNonCorrSmEnv allowIdx c ρ ∧ ∀ a, OnlyNonCorrSmEnv allowIdx k (.cons a ρ)
  | _, _, .ite _ c d, ρ => OnlyNonCorrSmEnv allowIdx c ρ ∧ OnlyNonCorrSmEnv allowIdx d ρ
  | _, _, .caseOpt _ n s, ρ =>
      OnlyNonCorrSmEnv allowIdx n ρ ∧ ∀ a, OnlyNonCorrSmEnv allowIdx s (.cons a ρ)
  | _, _, .caseSum _ l r, ρ =>
      (∀ a, OnlyNonCorrSmEnv allowIdx l (.cons a ρ)) ∧ (∀ b, OnlyNonCorrSmEnv allowIdx r (.cons b ρ))
  | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _ | _, _, .anyM _ _ _, _
  | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _ | _, _, .foldM _ _ _ _, _ => False

private theorem targetFsGuardedWith_of_onlyNonCorrSmEnv {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (corr : ℕ → Bool) {allowIdx : ℕ → Prop} (hAllow : ∀ j, allowIdx j → corr j = false)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ t)
    (ρ : Env Γ) (h : OnlyNonCorrSmEnv allowIdx c ρ) :
    TargetFsGuardedWith (fun c' _ => c' = corr) corr (c.eval ρ) := by
  induction c with
  | ret _ => rfl
  | sample _ _ => exact targetFsGuardedWith_liftP_loc corr _
  | query g e =>
      cases g with
      | ki | ctl =>
          simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp]
          exact fun _ => rfl
      | tr | ch | dl | ij =>
          simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp]
          exact ⟨hAllow _ h, fun _ => rfl⟩
      | cr => exact False.elim h
  | bind c k ihc ihk =>
      cases c with
      | ret e => dsimp only [Comp.eval]; rw [pure_bind]; exact ihk (.cons (e.eval ρ) ρ) h
      | _ => exact targetFsGuardedWith_bind_loc (ihc ρ h.1) (fun c' a hc' => hc' ▸ ihk (.cons a ρ) (h.2 a))
  | ite b c d ihc ihd =>
      dsimp only [Comp.eval]; split_ifs
      · exact ihc ρ h.1
      · exact ihd ρ h.2
  | caseOpt e n s ihn ihs =>
      dsimp only [Comp.eval]; cases e.eval ρ with
      | none => exact ihn ρ h.1
      | some a => exact ihs (.cons a ρ) (h.2 a)
  | caseSum e l r ihl ihr =>
      dsimp only [Comp.eval]; cases e.eval ρ with
      | inl a => exact ihl (.cons a ρ) (h.1 a)
      | inr b => exact ihr (.cons b ρ) (h.2 b)
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => exact False.elim h

private def BhFsGuardedLoc {S : Setup} {ℓ : ℕ} {PQC α : Type} :
    (ℕ → Bool) → OracleComp (unifSpec + bhGameSpec S ℓ PQC) α → Prop
  | _, .pure _ => True
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      BhFsGuardedLoc corr (k none) ∧
        ∀ st, BhFsGuardedLoc (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, BhFsGuardedLoc corr (k r)
    | _ => ∀ r, BhFsGuardedLoc corr (k r)

private theorem bhFsGuardedLoc_cliGameAdversaryReassoc {S : Setup} {ℓ : ℕ} {PQC : Type}
    {corr : ℕ → Bool} {A : CliGameAdversary S ℓ PQC} (hA : CliFsGuarded corr A.run) :
    BhFsGuardedLoc corr (cliGameAdversaryReassoc A) := by
  unfold cliGameAdversaryReassoc
  generalize A.run = oa at hA ⊢
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure _ => trivial
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((qu | qk) | qc) | ⟨i, sq | qp⟩
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inl qu)) : OracleComp _ _) >>= _)
      exact fun r => ih r (hA r)
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inl (.inl qk)))) : OracleComp _ _) >>= _)
      exact fun r => ih r (hA r)
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inl (.inr qc)))) : OracleComp _ _) >>= _)
      exact fun r => ih r (hA r)
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inr ⟨i, .inl sq⟩))) : OracleComp _ _) >>= _)
      exact ⟨hA.1, fun r => ih r (hA.2 r)⟩
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inr ⟨i, .inr qp⟩))) : OracleComp _ _) >>= _)
      exact ⟨ih none hA.1, fun st => ih (some st) (hA.2 st)⟩

/-- Composing `cliDslBA_hop1` with `guardPostCorrCli A` unconditionally satisfies
`TargetFsGuarded (fun _ => false)`. -/
theorem targetFsGuarded_cliDslBA_hop1_guardPostCorrCli (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) :
    TargetFsGuarded (fun _ => false) (cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)) := by
  unfold cliDslBA_hop1; rw [cliAdapterHop1Atomic_eval_eq]
  have hStep : ∀ (corr : ℕ → Bool) (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
      (s : (cliAdapterStateTy S ℓ).denote),
      (match t with | .inr ⟨i, .inl _⟩ => corr i = false | _ => True) →
      TargetFsGuardedWith
        (fun c' p => match t with
          | .inr ⟨i, .inr _⟩ =>
            (p.1 = none → c' = corr) ∧ (p.1.isSome = true → c' = Function.update corr i true)
          | _ => c' = corr)
        corr
        ((handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHop1Handle S ℓ b qStart x25519DecT x25519EncT) (.inr t)).run s) := by
    intro corr t s ht
    dsimp only [handlerImpl]
    have hKiCtl : ∀ (v : (Ty.sum (keyIndQT (ℓ := ℓ) S) (sidT (ℓ := ℓ) S)).denote)
        (q : (e2eBhAdapterCodec S ℓ).Q.denote),
        TargetFsGuardedWith (fun c' _ => c' = corr) corr
          ((cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT).eval
              (.cons v (.cons s (.cons q .nil))) >>=
            fun res => pure ((e2eBhAdapterCodec S ℓ).rdec t res.1, res.2)) := fun _ _ =>
      targetFsGuardedWith_bind_loc (targetFsGuardedWith_of_onlyNonCorrSmEnv corr
        (allowIdx := fun _ => False) (fun _ h => False.elim h)
        (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT) _
        (by simp [cliAdapterKiOrCtlArmHop1, cliQuery, OnlyNonCorrSmEnv])) (fun _ _ h => h)
    have hSmNonCorr : ∀ (i : ℕ) (hlt : corr i = false) {Γ : List (Ty (e2eSig ℓ))}
        (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ) Γ
          (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)))
        (ρ : Env Γ) (hnc : OnlyNonCorrSmEnv (· = i) c ρ),
        TargetFsGuardedWith (fun c' _ => c' = corr) corr
          ((if decide (i < qStart) = true then c.eval ρ
            else pure (.inr (none, (none, none)), s)) >>=
            fun res => pure ((e2eBhAdapterCodec S ℓ).rdec t res.1, res.2)) := fun i hlt {_} c ρ hnc => by
      have hInner : TargetFsGuardedWith (fun c' _ => c' = corr) corr
          (if decide (i < qStart) = true then c.eval ρ
            else pure (.inr (none, (none, none)), s)) := by
        by_cases hi : i < qStart
        · simp only [hi, decide_true, ↓reduceIte]
          exact targetFsGuardedWith_of_onlyNonCorrSmEnv corr (allowIdx := (· = i))
            (fun _ h => h ▸ hlt) c ρ hnc
        · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      exact targetFsGuardedWith_bind_loc hInner (fun _ _ h => h)
    rcases t with (kq | cq) | ⟨i, (((⟨p, m, optR⟩ | ⟨p, m0, m1, optR⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
    · dsimp only [cliAdapterHop1Handle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
      exact hKiCtl _ _
    · dsimp only [cliAdapterHop1Handle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
      exact hKiCtl _ _
    · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval,
        Expr.v0, Expr.v1, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smQenc]
      exact hSmNonCorr i ht (cliAdapterTrArm S ℓ x25519DecT x25519EncT) _
        (by simp [cliAdapterTrArm, cliQuery, OnlyNonCorrSmEnv, Expr.eval,
              Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ])
    · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval,
        Expr.v0, Expr.v1, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smQenc]
      exact hSmNonCorr i ht (cliAdapterChArm S ℓ x25519DecT x25519EncT) _
        (by simp [cliAdapterChArm, cliQuery, OnlyNonCorrSmEnv, Expr.eval,
              Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ])
    · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval,
        Expr.v0, Expr.v1, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
      exact hSmNonCorr i ht (cliAdapterDlArm S ℓ x25519DecT x25519EncT) _
        (by simp [cliAdapterDlArm, cliQuery, OnlyNonCorrSmEnv, Expr.eval,
              Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ])
    · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval,
        Expr.v0, Expr.v1, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
      exact hSmNonCorr i ht (cliAdapterIjArm S ℓ x25519DecT x25519EncT) _
        (by simp [cliAdapterIjArm, cliQuery, OnlyNonCorrSmEnv, Expr.eval,
              Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ])
    · dsimp only [StateT.run, StateT.mk, cliAdapterHop1Handle, cliAdapterSmDispatch, adapterCrArm,
        Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface,
        e2eAdapterIface, smQenc, adapterNoneSmRespExpr]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        cases s.1 i with
        | none => simp only [pure_bind, smRdec, Option.map]; exact ⟨fun _ => rfl, fun h => by simp at h⟩
        | some inst =>
            simp only [map_eq_bind_pure_comp, bind_assoc]
            change TargetFsGuardedWith _ corr
              ((liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
                (.inr (.inr ⟨i, .inr (boolToParty (partyToBool p))⟩))) : OracleComp _ _) >>= _)
            exact ⟨by simp only [smRdec, Option.map]; exact ⟨fun _ => rfl, fun h => by simp at h⟩,
              fun _ => by simp only [smRdec, Option.map]; exact ⟨(fun h => nomatch h), fun _ => rfl⟩⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind, smRdec, Option.map]
        exact ⟨fun _ => rfl, fun h => by simp at h⟩
  have hLoop : ∀ (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool)
      (corr : ℕ → Bool) (s : (cliAdapterStateTy S ℓ).denote),
      BhFsGuardedLoc corr oa →
      TargetFsGuardedWith (fun _ _ => True) corr
        ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ)
          (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHop1Handle S ℓ b qStart x25519DecT x25519EncT)) oa).run s) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; trivial
    | query_bind q mx ih =>
        intro corr s hoa
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        rcases q with u | ((kq | cq) | ⟨i, sq | qp⟩)
        · simp only [handlerImpl, StateT.run_lift, e2eBhAdapterIface,
            e2eAdapterIface, bind_assoc, pure_bind]
          change TargetFsGuardedWith _ corr
            ((liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inl u)) : OracleComp _ _) >>= _)
          exact fun r => ih r corr s (hoa r)
        · exact targetFsGuardedWith_bind_loc (hStep corr (.inl (.inl kq)) s trivial)
            fun _ p hp => hp ▸ ih p.1 corr p.2 (hoa p.1)
        · exact targetFsGuardedWith_bind_loc (hStep corr (.inl (.inr cq)) s trivial)
            fun _ p hp => hp ▸ ih p.1 corr p.2 (hoa p.1)
        · exact targetFsGuardedWith_bind_loc (hStep corr (.inr ⟨i, .inl sq⟩) s hoa.1)
            fun _ p hp => hp ▸ ih p.1 corr p.2 (hoa.2 p.1)
        · refine targetFsGuardedWith_bind_loc (hStep corr (.inr ⟨i, .inr qp⟩) s trivial)
            fun _ p hp => ?_
          rcases p with ⟨r, s'⟩
          cases r with
          | none => rw [hp.1 rfl]; exact ih none corr s' hoa.1
          | some bs => rw [hp.2 (by simp)]; exact ih (some bs) (Function.update corr i true) s' (hoa.2 bs)
  dsimp only [CostedReduction.eval, CostedReduction.impl, cliAdapterHop1Prog, cliToModelAdapterProg,
    Comp.eval, Expr.eval, Env.get]
  simp only [pure_bind]; rw [targetFsGuarded_iff_with_loc]
  exact targetFsGuardedWith_bind_loc
    (hLoop _ _ _ (bhFsGuardedLoc_cliGameAdversaryReassoc (cliFsGuarded_guardPostCorrCli A)))
    (fun _ _ _ => trivial)

/-! ## §2. Send-Wire Properties & Unified Session-Tracked SM Elimination -/

private theorem versionByte_ne_wireWhisper (v : BitVec 8) :
    versionByte v ≠ wireWhisper :=
  (by decide : ∀ w : BitVec 8, versionByte w ≠ wireWhisper) v

private theorem mut_exec_bind {σ α β : Type} (m : Mut σ α)
    (f : α → Mut σ β) (s : σ) :
    (m >>= f).exec s =
      match m.exec s with | (.error e, s') => (.error e, s') | (.ok a, s') => (f a).exec s' := by
  unfold Mut.exec; rw [ExceptT.run_bind, StateT.run_bind]
  cases m.run.run s with | mk res _ => cases res <;> rfl

private theorem mut_exec_get {σ : Type} (s : σ) :
    (get : Mut σ σ).exec s = (.ok s, s) := rfl

private theorem mut_exec_set {σ : Type} (s' s : σ) :
    (set s' : Mut σ Unit).exec s = (.ok (), s') := rfl

private theorem mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    (throw e : Mut σ α).exec s = (.error e, s) := rfl

private theorem mut_exec_liftE {σ α : Type}
    (r : Except SignalProtocolError α) (s : σ) :
    (liftE r : Mut σ α).exec s = (r, s) := by
  cases r <;> rfl

private theorem fixedSpk_send_wire_props (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (ℓ : ℕ) (spkCoins : BitVec 256) (g : GhostState Bytes) (pt : Plain ℓ) (r : BitVec 512) :
    let ct := (sessionSchemeFixedSpk
      (paramsIdsWithSpqr C (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
        idA idB) ℓ spkCoins).send g pt r |>.2
    ct.length ≤ 32 * (ℓ / 32) + 450 ∧ ∀ rest, ct ≠ wireWhisper :: rest := by
  dsimp only [sessionSchemeFixedSpk, CryptoGames.LibsignalSession.Params.send,
    SessionState.messageEncrypt]
  cases hfrom : OutgoingTripleRatchet.fromSessionState.exec g.session with
  | mk resFrom taken =>
    cases resFrom with
    | error _ => exact ⟨by simp, fun _ h => nomatch h⟩
    | ok o0 =>
      dsimp only
      let P0 := paramsIdsWithSpqr C
        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB
      cases henc : (OutgoingTripleRatchet.encrypt P0.C P0.codec P0.spqr
          pt.toList (g.session.encryptAddresses (P0.sendAddrs g.party)) r).exec o0 with
      | mk resEnc o1 =>
        cases resEnc with
        | error _ => exact ⟨by simp, fun _ h => nomatch h⟩
        | ok msg =>
          dsimp only
          unfold OutgoingTripleRatchet.encrypt at henc
          rw [mut_exec_bind, mut_exec_get] at henc; dsimp only at henc
          cases hpan : P0.spqr.sendPanics o0.pqrState r
          · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc
            cases hsp : P0.spqr.send o0.pqrState r with
            | none => rw [hsp, mut_exec_throw] at henc; cases henc
            | some triple =>
              rcases triple with ⟨newPq, pqKey, pqMsg⟩
              rw [hsp] at henc; dsimp only at henc
              rw [mut_exec_bind, mut_exec_liftE] at henc
              cases hnext : o0.senderChainKey.nextChainKey P0.C.F with
              | error _ => rw [hnext] at henc; cases henc
              | ok ckNext =>
                rw [hnext] at henc; dsimp only at henc
                rw [mut_exec_bind, mut_exec_set] at henc; dsimp only at henc
                change ((pure _ : Mut _ _).exec _) = _ at henc
                injection henc with hok _; injection hok with hmsg; rw [← hmsg]
                have hct : (aesCbcEncrypt C.E
                      ((o0.senderChainKey.messageKeys C.F).generateKeys C.F pqKey).cipherKey
                      ((o0.senderChainKey.messageKeys C.F).generateKeys C.F pqKey).iv
                      pt.toList).length ≤ 32 * (ℓ / 32 + 2) := by
                  rw [aesCbcEncrypt_length_eq]; omega
                have hpq := spqrV1Send_pqMsg_length_le_96 C.F K o0.pqrState r hsp
                have haddr : ∀ a ∈ g.session.encryptAddresses (P0.sendAddrs g.party), a.length ≤ 128 := by
                  intro a ha; unfold SessionState.encryptAddresses at ha
                  cases hp : g.session.pendingPreKey with
                  | false => simp [hp] at ha
                  | true =>
                    simp only [hp, ↓reduceIte] at ha
                    cases hgP : g.party <;> (rw [hgP] at ha; exact serializedPartyAddresses_length_le_128 _ _ _ a ha)
                refine ⟨signalMsgNew_serialized_length_le C.F o0.sessionVersion _ _
                  o0.senderRatchetKey.publicKey o0.senderChainKey.index o0.previousCounter _
                  o0.localIdentityKey o0.remoteIdentityKey pqMsg hct hpq haddr, fun rest hcons => ?_⟩
                dsimp only [SignalMessage.new,
                  serializeContent, List.cons_append] at hcons
                exact versionByte_ne_wireWhisper o0.sessionVersion (List.cons.inj hcons).1
          · simp only [hpan, ↓reduceIte] at henc
            rw [mut_exec_bind, mut_exec_throw] at henc; cases henc

private def DrvNoWhisperTrans {S : Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) : Prop :=
  ∀ d ∈ σ.insts, ∀ gs ∈ d.gs, ∀ rec_ ∈ gs.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest

private theorem inTransit_wireWhisper_isSome_eq_false {ℓ : ℕ}
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (h : ∀ rec_ ∈ gs.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest) (P : Party) (rest : Bytes) :
    (gs.inTransit P (wireWhisper :: rest)).isSome = false := by
  cases hfind : gs.inTransit P (wireWhisper :: rest) with
  | none => rfl
  | some rec_ =>
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
      exact False.elim (h rec_ (List.mem_of_find?_eq_some hfind) rest hpred.2)

private theorem bhDecodePreKeyMsgE_wireWhisper_cons (rest : Bytes) :
    bhDecodePreKeyMsgE (wireWhisper :: rest) = none := by
  unfold bhDecodePreKeyMsgE wireWhisper wirePrekey; split <;> rfl

private theorem bhE2ELocalStartSessionTracked_props {τ : Type} {S : Setup} {ℓ : ℕ}
    (initTrack : SampledSessionKey → τ)
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    {σH : BHE2EDrvState S ℓ × List τ} (hNW : DrvNoWhisperTrans σH.1)
    (hReach : DrvSmReachInv C K σH.1)
    (sid : SignalPqxdh.SessionId S) {out : Option ℕ × (BHE2EDrvState S ℓ × List τ)}
    (hout : out ∈ support (bhE2ELocalStartSessionTracked initTrack ki C K bMode? σH sid)) :
    out.2.1.toModelDriverBase = σH.1.toModelDriverBase ∧ DrvNoWhisperTrans out.2.1 ∧
    DrvSmReachInv C K out.2.1 ∧
    (out.1 = none → out.2.1.insts.length = σH.1.insts.length) ∧
    (∀ idx, out.1 = some idx → idx = σH.1.insts.length ∧
      out.2.1.insts.length = σH.1.insts.length + 1) ∧
    (σH.1.st.principals.map Prod.fst ⊆ out.2.1.st.principals.map Prod.fst ∧
     σH.1.st.spkBundles.map Prod.fst ⊆ out.2.1.st.spkBundles.map Prod.fst ∧
     σH.1.st.opkEntries.map Prod.fst ⊆ out.2.1.st.opkEntries.map Prod.fst ∧
     σH.1.st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
       out.2.1.st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) := by
  unfold bhE2ELocalStartSessionTracked at hout; dsimp only at hout
  split at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout
    exact ⟨rfl, hNW, hReach, fun _ => rfl, fun _ h => (by cases h),
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩⟩
  · simp only [mem_support_bind_iff] at hout
    rcases hout with ⟨⟨kr1, st1⟩, h1, hout⟩
    have hm1 := hKi.mono _ σH.1.st kr1 st1 h1
    cases kr1 with
    | drKeyResp dk =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨kr2, st2⟩, h2, ac, -, rfl⟩
      have hm2 := hKi.mono _ st1 kr2 st2 h2
      have hMono := And.intro (List.Subset.trans hm1.1 hm2.1)
        (And.intro (List.Subset.trans hm1.2.1 hm2.2.1)
          (And.intro (List.Subset.trans hm1.2.2.1 hm2.2.2.1) (List.Subset.trans hm1.2.2.2 hm2.2.2.2)))
      have hReach2 := drvSmReachInv_finishStartSpk C K bMode? (σ := { σH.1 with st := st2 })
        hReach sid (.drKeyResp dk) kr2 ac
      revert hReach2; dsimp only [bhE2EFinishStartSpk]
      split
      · split_ifs
        · intro hReach2
          refine ⟨rfl, ?_, hReach2, fun h => (by cases h), fun idx h => (by cases h; simp), hMono⟩
          intro d hd gs hgs rec_ hrec
          rw [List.mem_append, List.mem_singleton] at hd
          rcases hd with hd | rfl
          · exact hNW d hd gs hgs rec_ hrec
          · cases bMode? with
            | none => simp at hgs
            | some _ => simp at hgs; subst hgs; simp [initState] at hrec
        · intro hReach2; exact ⟨rfl, hNW, hReach2, fun _ => rfl, fun _ h => (by cases h), hMono⟩
      · intro hReach2; exact ⟨rfl, hNW, hReach2, fun _ => rfl, fun _ h => (by cases h), hMono⟩
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨rfl, hNW, hReach, fun _ => rfl, fun _ h => (by cases h), hm1⟩

private theorem liftStateT_run_state {σ τ α : Type} (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((CryptoVerification.E2E.liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (m.run s >>= fun x => pure (x, tr)) := by
  change (StateT.lift (m.run s) : StateT τ ProbComp (α × σ)).run tr = _; simp [StateT.run_lift]

private theorem deliverRM_smSchemeTrackState_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : CryptoGames.SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C)
    (q : Party × C) :
    CryptoVerification.E2E.deliverRM (smSchemeTrackState (τ := τ) sm) cfg q =
      CryptoVerification.E2E.liftStateT (deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr; rw [liftStateT_run_state]
  unfold CryptoVerification.E2E.deliverRM deliverR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
  cases s.inTransit P.other c with
  | none => simp
  | some r =>
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind]
    congr 1; funext rc
    cases sm.receive (s.st P) c rc with
    | none => split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]
    | some x => rcases x with ⟨_, _, _, _⟩; dsimp only; split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]

private theorem injectRM_smSchemeTrackState_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : CryptoGames.SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ)
    (cfg : ConfigR St Msg C) :
    CryptoVerification.E2E.injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg =
      fun q => CryptoVerification.E2E.liftStateT (injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr; rw [liftStateT_run_state]
  unfold CryptoVerification.E2E.injectRM injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c)) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, StateT.run_bind,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc]
  congr 1; funext rc
  cases sm.receive (s.st P) c rc with
  | none => simp
  | some x => rcases x with ⟨_, _, _, _⟩; dsimp only; split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]

private abbrev SmSpecA (ℓ : ℕ) :=
  CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes

private abbrev TrackA (ℓ : ℕ) (τ : Type) :=
  SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ

private abbrev DrvStA (S : Setup) (ℓ : ℕ) (τ : Type) := BHE2EDrvState S ℓ × List τ

private abbrev TgtCompA (S : Setup) (ℓ : ℕ) :=
  OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))

private abbrev smQBin {ℓ : ℕ} := @smQenc ℓ BinState

private abbrev qTgtA {S : Setup} {ℓ : ℕ} := @bhShallowQueryTarget S ℓ (BitVec 512)

/-- **Unified tracked-SM support reduction:** every step of `oracleImplRSessionTracked` either lies
in the support of the untracked `oracleImplR`, OR is a halt-noop leaving `gs' = gs`
and returning `none` (on `tr`/`ch`). Unifies `noWhisp`, `gameReachInv`, `cr_partyReachInv`, and
`tr`/`ch` send-length bounds! -/
private theorem oracleImplRSessionTracked_support_sub {τ RCoins : Type} [SampleableType RCoins] {ℓ : ℕ}
    (T : TrackA ℓ τ)
    {sch : CryptoGames.SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes}
    {Δ qep : ℕ} {cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes}
    (q : (SmSpecA ℓ).Domain)
    {gs gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes} {tr tr' : τ}
    {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q}
    (hout : ((r, gs'), tr') ∈ support (((oracleImplRSessionTracked T sch Δ qep cfg q).run gs).run tr)) :
    (r, gs') ∈ support ((oracleImplR sch Δ qep cfg q).run gs) ∨
      (gs' = gs ∧ match q with
        | .inl (.inl (.inl (.inl _))) => r = none
        | .inl (.inl (.inl (.inr _))) => r = none
        | _ => False) := by
  have hLiftRun : ∀ (f : τ → ProbComp (Bool × τ))
      (k : Bool → StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) (Option Bytes))
      (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (t : τ),
      ((StateT.lift f >>= k).run s).run t = (f t >>= fun p => ((k p.1).run s).run p.2) :=
    fun _ _ _ _ => by simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]; rfl
  rcases q with (((⟨P, m, optR⟩ | ⟨P, m0, m1, optR⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change _ ∈ support (((transmitRSessionTracked T sch Δ qep cfg (P, m, optR)).run gs).run tr) at hout
    unfold transmitRSessionTracked at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout with h1 h2
    · simp [StateT.run_pure] at hout; exact Or.inr ⟨hout.1.2, hout.1.1⟩
    · simp [StateT.run_pure] at hout; exact Or.inr ⟨hout.1.2, hout.1.1⟩
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
        bind_assoc, pure_bind, mem_support_bind_iff] at hout
      rcases hout with ⟨⟨coins, bad⟩, hS, hout⟩
      cases hep : gs.epMgmt Δ qep P bad with
      | none => simp [hep, StateT.run_pure] at hout; exact Or.inr ⟨hout.1.2, hout.1.1⟩
      | some s1 =>
          simp only [hep] at hout; rw [hLiftRun] at hout
          rcases hOn : T.onSend s1 P coins tr with ⟨isB, trHalt, mkOk⟩
          simp only [hOn, pure_bind] at hout
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
            obtain ⟨⟨rfl, rfl⟩, _⟩ := hout; left
            change _ ∈ support ((CryptoGames.SM.transmitR sch Δ qep cfg (P, m, optR)).run gs)
            unfold CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl
            simp only [StateT.run_bind, StateT.run_get, pure_bind, h1, h2, ↓reduceIte,
              Bool.false_eq_true, StateT.run_monadLift, monadLift_self, bind_assoc,
              mem_support_bind_iff]
            exact ⟨(coins, bad), hS, by simp [hep, StateT.run_set]; exact ⟨rfl, rfl⟩⟩
          · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq] at hout
            exact Or.inr ⟨hout.1.2, hout.1.1⟩
  · change _ ∈ support (((challRSessionTracked T sch Δ qep cfg (P, m0, m1, optR)).run gs).run tr) at hout
    unfold challRSessionTracked at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    by_cases hSend : cfg.sendOK gs P = false
    · simp [hSend, StateT.run_pure] at hout; exact Or.inr ⟨hout.1.2, hout.1.1⟩
    · have hSendT := Bool.eq_true_of_not_eq_false hSend
      simp only [hSendT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
      by_cases hWin : gs.win = true
      · simp [hWin, StateT.run_pure] at hout; exact Or.inr ⟨hout.1.2, hout.1.1⟩
      · simp only [hWin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hout
        rcases hout with ⟨⟨coins, bad⟩, hS, hout⟩
        cases hep : gs.epMgmt Δ qep P bad with
        | none => simp [hep, StateT.run_pure] at hout; exact Or.inr ⟨hout.1.2, hout.1.1⟩
        | some s1 =>
            simp only [hep] at hout
            by_cases hSafe : (!(s1.safeCh Δ P) || !cfg.base.challAllowedIn (s1.epoch P)) = true
            · simp [hSafe, StateT.run_pure] at hout; exact Or.inr ⟨hout.1.2, hout.1.1⟩
            · simp only [hSafe, Bool.false_eq_true, ↓reduceIte] at hout; rw [hLiftRun] at hout
              rcases hOn : T.onSend s1 P coins tr with ⟨isB, trHalt, mkOk⟩
              simp only [hOn, pure_bind] at hout
              cases isB
              · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                  StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
                obtain ⟨⟨rfl, rfl⟩, _⟩ := hout; left
                change _ ∈ support ((CryptoGames.SM.challR sch Δ qep cfg (P, m0, m1, optR)).run gs)
                unfold CryptoGames.SM.challR CryptoGames.SM.challImpl
                simp only [StateT.run_bind, StateT.run_get, pure_bind, hSendT, hWin, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, monadLift_self, bind_assoc,
                  mem_support_bind_iff]
                exact ⟨(coins, bad), hS, by simp [hep, hSafe, StateT.run_set]; exact ⟨rfl, rfl⟩⟩
              · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
                  Prod.mk.injEq] at hout
                exact Or.inr ⟨hout.1.2, hout.1.1⟩
  · change _ ∈ support (((deliverRSessionTracked T sch cfg (P, c)).run gs).run tr) at hout
    unfold deliverRSessionTracked at hout; dsimp only at hout
    rw [deliverRM_smSchemeTrackState_eq] at hout
    simp only [StateT.run_bind, StateT.run_get, liftStateT_run_state, bind_assoc, pure_bind,
      mem_support_bind_iff] at hout
    rcases hout with ⟨⟨res0, s0⟩, hdl, hout⟩
    simp only [StateT.run] at hout
    rcases hout with ⟨_, rfl, hEq⟩
    obtain ⟨h1, _⟩ := Prod.mk.inj hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact Or.inl hdl
  · change _ ∈ support (((CryptoVerification.E2E.injectRM (smSchemeTrackState (τ := τ) sch)
        Δ qep cfg (P, c)).run gs).run tr) at hout
    rw [injectRM_smSchemeTrackState_eq, liftStateT_run_state] at hout
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨⟨res0, s0⟩, hij, hEq⟩
    obtain ⟨h1, _⟩ := Prod.mk.inj hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact Or.inl hij
  · change _ ∈ support (((CryptoVerification.E2E.liftStateT
        (corrR (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) cfg P) :
        StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) _).run gs).run tr) at hout
    rw [liftStateT_run_state] at hout
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨⟨res0, s0⟩, hcr, hEq⟩
    obtain ⟨h1, _⟩ := Prod.mk.inj hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact Or.inl hcr

private theorem oracleImplR_send_elim {ℓ : ℕ} {RCoins : Type} [SampleableType RCoins]
    {sch : CryptoGames.SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes}
    {qep : ℕ} {cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes}
    {gs gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (sq : (Party × Plain ℓ × Option (BitVec 512)) ⊕ (Party × Plain ℓ × Plain ℓ × Option (BitVec 512)))
    {r : Option Bytes}
    (hout : match sq with
      | .inl q => (r, gs') ∈ support ((oracleImplR sch (2 + 1) qep cfg (.inl (.inl (.inl (.inl q))))).run gs)
      | .inr q => (r, gs') ∈ support ((oracleImplR sch (2 + 1) qep cfg (.inl (.inl (.inl (.inr q))))).run gs)) :
    (gs' = gs ∧ r = none) ∨
    ∃ (P : Party) (msg : Plain ℓ) (coins : BitVec 512) (s1 : GameState (GhostState Bytes) (Plain ℓ) Bytes),
      let ct := (sch.send (s1.st P) msg coins).2
      r = some ct ∧ ∀ rec_ ∈ gs'.trans, rec_ ∈ gs.trans ∨ rec_.ct = ct := by
  have hEpTrans : ∀ {P : Party} {bad : Bool} {s1 : GameState (GhostState Bytes) (Plain ℓ) Bytes},
      gs.epMgmt (2 + 1) qep P bad = some s1 → ∀ r0 ∈ s1.trans, r0 ∈ gs.trans := by
    intro P bad s1 hep r0 hr0; unfold GameState.epMgmt at hep; split_ifs at hep <;> cases hep <;> exact hr0
  rcases sq with ⟨P, m, optR⟩ | ⟨P, m0, m1, optR⟩
  · change _ ∈ support ((CryptoGames.SM.transmitR sch (2 + 1) qep cfg (P, m, optR)).run gs) at hout
    unfold CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout
    · simp [StateT.run_pure] at hout; exact Or.inl ⟨hout.2, hout.1⟩
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · simp [StateT.run_pure] at hout; exact Or.inl ⟨hout.2, hout.1⟩
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
          mem_support_bind_iff] at hout
        rcases hout with ⟨⟨coins, bad⟩, -, hout⟩
        cases hep : gs.epMgmt (2 + 1) qep P bad with
        | none => simp [hep, StateT.run_pure] at hout; exact Or.inl ⟨hout.2, hout.1⟩
        | some s1 =>
            simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
            refine Or.inr ⟨P, m, coins, s1, hout.1, fun r0 hr0 => ?_⟩
            rw [hout.2] at hr0
            rcases List.mem_cons.mp hr0 with rfl | hr0
            · exact Or.inr rfl
            · exact Or.inl (hEpTrans hep r0 hr0)
  · change _ ∈ support ((CryptoGames.SM.challR sch (2 + 1) qep cfg (P, m0, m1, optR)).run gs) at hout
    unfold CryptoGames.SM.challR CryptoGames.SM.challImpl at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout
    · simp [StateT.run_pure] at hout; exact Or.inl ⟨hout.2, hout.1⟩
    · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
      by_cases hwin : gs.win = true
      · simp [hwin, StateT.run_pure] at hout; exact Or.inl ⟨hout.2, hout.1⟩
      · simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hout
        rcases hout with ⟨⟨coins, bad⟩, -, hout⟩
        cases hep : gs.epMgmt (2 + 1) qep P bad with
        | none => simp [hep, StateT.run_pure] at hout; exact Or.inl ⟨hout.2, hout.1⟩
        | some s1 =>
            simp only [hep] at hout
            by_cases hch : (!(s1.safeCh (2 + 1) P) || !cfg.base.challAllowedIn (s1.epoch P)) = true
            · simp [hch, StateT.run_pure] at hout; exact Or.inl ⟨hout.2, hout.1⟩
            · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
              refine Or.inr ⟨P, (cfg.base.challMsg (s1.epoch P)).getD (if gs.b then m1 else m0),
                coins, s1, hout.1, fun r0 hr0 => ?_⟩
              rw [hout.2] at hr0
              rcases List.mem_cons.mp hr0 with rfl | hr0
              · exact Or.inr rfl
              · exact Or.inl (hEpTrans hep r0 hr0)

private theorem oracleImplR_preserves_noWhisp {ℓ : ℕ} (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (spkCoins : BitVec 256) (qep : ℕ)
    (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {gs gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q}
    (hNW : ∀ rec_ ∈ gs.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest)
    (hout : (r, gs') ∈ support ((oracleImplR
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C
        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins)
      (2 + 1) qep cfg q).run gs)) :
    ∀ rec_ ∈ gs'.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest := by
  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C
    (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins
  rcases q with (((qtr | qch) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · rcases oracleImplR_send_elim (.inl qtr) hout with ⟨rfl, _⟩ | ⟨P, msg, coins, s1, _, hTr⟩
    · exact hNW
    · intro r0 hr0
      rcases hTr r0 hr0 with h0 | hct
      · exact hNW r0 h0
      · rw [hct]; exact (fixedSpk_send_wire_props C K idA idB ℓ spkCoins (s1.st P) msg coins).2
  · rcases oracleImplR_send_elim (.inr qch) hout with ⟨rfl, _⟩ | ⟨P, msg, coins, s1, _, hTr⟩
    · exact hNW
    · intro r0 hr0
      rcases hTr r0 hr0 with h0 | hct
      · exact hNW r0 h0
      · rw [hct]; exact (fixedSpk_send_wire_props C K idA idB ℓ spkCoins (s1.st P) msg coins).2
  · change _ ∈ support ((deliverR sch cfg (P, c)).run gs) at hout
    unfold deliverR at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout
    · simp [StateT.run_pure] at hout; rw [hout.2]; exact hNW
    · cases hfind : gs.inTransit P.other c with
      | none => simp [hfind, StateT.run_pure] at hout; rw [hout.2]; exact hNW
      | some _ =>
          simp only [hfind, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
            mem_support_bind_iff] at hout
          rcases hout with ⟨rc, -, hout⟩
          cases hrcv : sch.receive (gs.st P) c rc with
          | none =>
              simp only [hrcv] at hout
              split_ifs at hout <;>
                (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout; rw [hout.2]; exact hNW)
          | some quad =>
              rcases quad with ⟨_, _, _, _⟩; simp only [hrcv] at hout
              split_ifs at hout <;>
                (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout;
                 rw [hout.2]; intro r0 hr0;
                 simp only [GameState.accept, GameState.delete, List.mem_filter] at hr0;
                 exact hNW r0 hr0.1)
  · change _ ∈ support ((injectR sch (2 + 1) qep cfg (P, c)).run gs) at hout
    unfold injectR at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout
    · simp [StateT.run_pure] at hout; rw [hout.2]; exact hNW
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
        mem_support_bind_iff] at hout
      rcases hout with ⟨rc, -, hout⟩
      cases hrcv : sch.receive (gs.st P) c rc with
      | none => simp [hrcv, StateT.run_pure] at hout; rw [hout.2]; exact hNW
      | some quad =>
          rcases quad with ⟨_, _, _, _⟩; simp only [hrcv] at hout
          split_ifs at hout <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout;
             rw [hout.2]; first
               | exact hNW
               | (intro r0 hr0; simp only [GameState.accept, GameState.delete, List.mem_filter] at hr0;
                  exact hNW r0 hr0.1))
  · change _ ∈ support ((corrR cfg P).run gs) at hout
    unfold corrR at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout <;> (simp [StateT.run_set, StateT.run_pure] at hout; rw [hout.2]; exact hNW)

section SmTrackedPrivate

variable {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
variable (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
variable (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private theorem bhE2EStepLocalSmSessionTracked_elim
    {σH σH' : DrvStA S ℓ τ} {i : ℕ} {sq : (SmSpecA ℓ).Domain} {sr : BHE2ESmResp ℓ}
    (hout : (sr, σH') ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    (sr = (none, none, none) ∧ σH'.1.toModelDriverBase = σH.1.toModelDriverBase ∧
      σH'.1.st = σH.1.st ∧ σH'.1.insts = σH.1.insts) ∨
    ∃ d im gs q' r gs' tr',
      σH.1.insts[i]? = some d ∧ σH.1.instMeta[i]? = some im ∧ d.gs = some gs ∧
      bhFilterSmQuery d im sq = some q' ∧
      ((r, gs'), tr') ∈ support (((oracleImplRSessionTracked T
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C
          (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) d.idA d.idB)
          ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) q').run gs).run
        ((σH.2[i]?).getD (T.init default))) ∧
      sr = bhPackSmResp q' r ∧
      σH'.1.toModelDriverBase = σH.1.toModelDriverBase ∧ σH'.1.st = σH.1.st ∧
      σH'.1.insts = σH.1.insts.set i { d with gs := some gs' } := by
  have hNone : ∀ {m : ProbComp (BHE2ESmResp ℓ × (DrvStA S ℓ τ))},
      m = pure ((none, none, none), σH) → (sr, σH') ∈ support m →
      sr = (none, none, none) ∧ σH'.1.toModelDriverBase = σH.1.toModelDriverBase ∧
        σH'.1.st = σH.1.st ∧ σH'.1.insts = σH.1.insts := fun hm h => by
    rw [hm, support_pure, Set.mem_singleton_iff] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [bhE2EStepLocalSmSessionTracked_eq_filter] at hout
  split_ifs at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  rcases hd : σH.1.insts[i]? with _ | d <;> simp only [hd] at hout; · exact Or.inl (hNone rfl hout)
  rcases him : σH.1.instMeta[i]? with _ | im <;> simp only [him] at hout; · exact Or.inl (hNone rfl hout)
  split_ifs at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  rcases hgs : d.gs with _ | gs <;> simp only [hgs] at hout; · exact Or.inl (hNone rfl hout)
  rcases hflt : bhFilterSmQuery d im sq with _ | q' <;> simp only [hflt] at hout; · exact Or.inl (hNone rfl hout)
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
  rcases hout with ⟨⟨⟨r, gs'⟩, tr'⟩, hor, hEq⟩; rcases hEq with ⟨rfl, rfl⟩
  exact Or.inr ⟨d, im, gs, q', r, gs', tr', rfl, rfl, hgs, hflt, hor, rfl, rfl, rfl, rfl⟩

private theorem bhE2EStepLocalSmSessionTracked_props
    {σH : DrvStA S ℓ τ} (hNW : DrvNoWhisperTrans σH.1)
    (hReach : DrvSmReachInv C K σH.1) (i : ℕ) (sq : (SmSpecA ℓ).Domain)
    {sr : BHE2ESmResp ℓ} {σH' : DrvStA S ℓ τ}
    (hout : (sr, σH') ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    σH'.1.toModelDriverBase = σH.1.toModelDriverBase ∧ σH'.1.st = σH.1.st ∧
    σH'.1.insts.length = σH.1.insts.length ∧ DrvNoWhisperTrans σH'.1 ∧ DrvSmReachInv C K σH'.1 := by
  rcases bhE2EStepLocalSmSessionTracked_elim T C K qep decT encT hout with
    ⟨_, hB, hS, hI⟩ | ⟨d, im, gs, q', r, gs', tr', hd, _, hgs, _, hor, _, hB, hS, hI⟩
  · exact ⟨hB, hS, by rw [hI], fun d hd => hNW d (hI ▸ hd), fun d hd => hReach d (hI ▸ hd)⟩
  · have hlen : i < σH.1.insts.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hd; cases hd
    have hSub := oracleImplRSessionTracked_support_sub T q' hor
    have hNWgs : ∀ rec_ ∈ gs'.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest := by
      rcases hSub with hmem | ⟨hgsEq, _⟩
      · exact oracleImplR_preserves_noWhisp C K d.idA d.idB d.spkCoins qep _ q'
          (hNW d (List.mem_of_getElem? hd) gs hgs) hmem
      · rw [hgsEq]; exact hNW d (List.mem_of_getElem? hd) gs hgs
    have hRgs : GameReachInv C K gs' := by
      rcases hSub with hmem | ⟨hgsEq, _⟩
      · exact gameReachInv_oracleImplR C K d.idA d.idB ℓ (2 + 1) qep d.spkCoins _ q'
          (hReach d (List.mem_of_getElem? hd) gs hgs) hmem
      · rw [hgsEq]; exact hReach d (List.mem_of_getElem? hd) gs hgs
    refine ⟨hB, hS, by rw [hI, List.length_set], fun d' hd' gs0 hgs0 rec_ hrec => ?_,
      fun d' hd' gs0 hgs0 => ?_⟩
    · rw [hI, List.mem_iff_getElem?] at hd'; obtain ⟨k, hk⟩ := hd'
      by_cases hki : k = i
      · subst k; rw [List.getElem?_set_self hlen] at hk; cases hk; cases hgs0; exact hNWgs rec_ hrec
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hNW d' (List.mem_of_getElem? hk) gs0 hgs0 rec_ hrec
    · rw [hI, List.mem_iff_getElem?] at hd'; obtain ⟨k, hk⟩ := hd'
      by_cases hki : k = i
      · subst k; rw [List.getElem?_set_self hlen] at hk; cases hk; cases hgs0; exact hRgs
      · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
        exact hReach d' (List.mem_of_getElem? hk) gs0 hgs0

private theorem bhE2EStepLocalSmSessionTracked_cr_partyReachInv
    {σH : DrvStA S ℓ τ} (hReach : DrvSmReachInv C K σH.1) (i : ℕ) (p : Party)
    {r1 : Option Bytes} {r2 : Option (RecvResult (Plain ℓ))}
    {g : GhostState Bytes} {σH' : DrvStA S ℓ τ}
    (hout : ((r1, r2, some g), σH') ∈
      support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inr p))) :
    PartyReachInv C K g := by
  rcases bhE2EStepLocalSmSessionTracked_elim T C K qep decT encT hout with
    ⟨hEq, _⟩ | ⟨d, im, gs, q', r, gs', tr', hd, _, hgs, hflt, hor, hEq, _⟩
  · cases hEq
  · dsimp only [bhFilterSmQuery] at hflt; cases hflt
    have hrEq : r = some g := (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm; subst hrEq
    rcases oracleImplRSessionTracked_support_sub T (.inr p) hor with hcr | ⟨_, hF⟩
    · change _ ∈ support ((corrR _ p).run gs) at hcr
      unfold corrR at hcr
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hcr
      split_ifs at hcr
      · simp [StateT.run_pure] at hcr
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hcr
        obtain ⟨hEq1, _⟩ := hcr; cases hEq1; exact (hReach d (List.mem_of_getElem? hd) gs hgs).party p
    · exact False.elim hF

private theorem bhE2EStepLocalSmSessionTracked_send_len_le
    (σH : DrvStA S ℓ τ) (i : ℕ)
    (sq : (Party × Plain ℓ × Option (BitVec 512)) ⊕ (Party × Plain ℓ × Plain ℓ × Option (BitVec 512)))
    {ct : Bytes} {r2 : Option (RecvResult (Plain ℓ))}
    {r3 : Option (GhostState Bytes)} {σH' : DrvStA S ℓ τ}
    (hout : ((some ct, r2, r3), σH') ∈ support
      (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inl (.inl sq))))) :
    ct.length ≤ 32 * (ℓ / 32) + 450 := by
  rcases bhE2EStepLocalSmSessionTracked_elim T C K qep decT encT hout with
    ⟨hEq, _⟩ | ⟨d, im, gs, q', r, gs', tr', _, _, _, hflt, hor, hEq, _⟩
  · cases hEq
  · rcases sq with qtr | qch <;>
      (dsimp only [bhFilterSmQuery] at hflt; cases hflt;
       have hr : r = some ct := (Prod.mk.inj hEq).1.symm; subst hr;
       rcases oracleImplRSessionTracked_support_sub T _ hor with hmem | ⟨_, hN⟩)
    · rcases oracleImplR_send_elim (.inl qtr) hmem with ⟨_, hNone⟩ | ⟨P, msg, coins, s1, hSome, _⟩
      · cases hNone
      · cases hSome; exact (fixedSpk_send_wire_props C K d.idA d.idB ℓ d.spkCoins (s1.st P) msg coins).1
    · cases hN
    · rcases oracleImplR_send_elim (.inr qch) hmem with ⟨_, hNone⟩ | ⟨P, msg, coins, s1, hSome, _⟩
      · cases hNone
      · cases hSome; exact (fixedSpk_send_wire_props C K d.idA d.idB ℓ d.spkCoins (s1.st P) msg coins).1
    · cases hN

private theorem bhE2EStepLocalSmSessionTracked_ij_wireWhisper_irrel
    {σH : DrvStA S ℓ τ} (hNoWhisp : DrvNoWhisperTrans σH.1)
    (i : ℕ) (P : Party) (r₁ r₂ : Bytes) :
    bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (P, wireWhisper :: r₁))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (P, wireWhisper :: r₂))) := by
  rw [bhE2EStepLocalSmSessionTracked_eq_filter, bhE2EStepLocalSmSessionTracked_eq_filter]
  split_ifs; · rfl
  cases hd : σH.1.insts[i]? with | none => rfl | some d =>
  cases him : σH.1.instMeta[i]? with | none => rfl | some im =>
  have hBobEq : bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512)
      (.inl (.inr (P, wireWhisper :: r₁))) =
      bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512)
        (.inl (.inr (P, wireWhisper :: r₂))) := by cases P <;> rfl
  simp only [hBobEq]; split_ifs; · rfl
  cases hgs : d.gs with | none => rfl | some gs =>
  have hgsNW := hNoWhisp d (List.mem_of_getElem? hd) gs hgs
  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C
    (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
  let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
  let tr₀ := (σH.2[i]?).getD (T.init default)
  have hRunEq :
      ((oracleImplRSessionTracked T sch (2 + 1) qep cfg (.inl (.inr (P, wireWhisper :: r₁)))).run gs).run tr₀ =
      ((oracleImplRSessionTracked T sch (2 + 1) qep cfg (.inl (.inr (P, wireWhisper :: r₂)))).run gs).run tr₀ := by
    have hLift : ∀ c : Bytes,
        ((oracleImplRSessionTracked T sch (2 + 1) qep cfg (.inl (.inr (P, c)))).run gs).run tr₀ =
          (fun p => (p, tr₀)) <$> (injectR sch (2 + 1) qep cfg (P, c)).run gs := fun c => by
      change ((CryptoVerification.E2E.injectRM (smSchemeTrackState (τ := τ) sch) (2 + 1) qep cfg (P, c)).run gs).run tr₀ = _
      rw [injectRM_smSchemeTrackState_eq, liftStateT_run_state, map_eq_bind_pure_comp]; rfl
    rw [hLift, hLift]; congr 1
    rw [injectR_run,
      injectR_run,
      inTransit_wireWhisper_isSome_eq_false hgsNW P.other r₁,
      inTransit_wireWhisper_isSome_eq_false hgsNW P.other r₂,
      show cfg.injOK (wireWhisper :: r₁) = true from
        ratchetKeyOnCurve_wireWhisper_cons
          (Pt := Pt) CryptoVerification.LibsignalProtoCodec.protoSignalCodec decT encT r₁,
      show cfg.injOK (wireWhisper :: r₂) = true from
        ratchetKeyOnCurve_wireWhisper_cons
          (Pt := Pt) CryptoVerification.LibsignalProtoCodec.protoSignalCodec decT encT r₂]
    cases (gs.win || false || !gs.safeInj (2 + 1) || !true)
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; funext rc
      dsimp only [injectPost, sch, sessionSchemeFixedSpk]
      rw [params_receive_wireWhisper_cons,
        params_receive_wireWhisper_cons]
    · rfl
  cases P
  · simp only [bhFilterSmQuery, bhDecodePreKeyMsgE_wireWhisper_cons, Option.isSome,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [sch, cfg, tr₀] at hRunEq; rw [hRunEq]; rfl
  · cases hba : im.bobAccepted
    · simp [bhFilterSmQuery, hba]
    · simp only [bhFilterSmQuery, hba, Bool.not_true,
        bhDecodePreKeyMsgE_wireWhisper_cons, Bool.false_eq_true, ↓reduceIte]
      dsimp only [sch, cfg, tr₀] at hRunEq; rw [hRunEq]; rfl

private theorem bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq
    {σH : DrvStA S ℓ τ} (hNoWhisp : DrvNoWhisperTrans σH.1)
    (i : ℕ) (P : Party) (y : Bytes) :
    bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (.inl (.inr (P, E2EPureOp.eval ℓ .wrapWhisperWire y))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (.inl (.inr (P, bhShallowWrapWhisper y))) := by
  cases y with
  | nil => rfl
  | cons b bs =>
    simp only [E2EPureOp.eval, bhShallowWrapWhisper, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m, 32 * (2 * (ℓ / 32) + 26) = m + 1 := ⟨32 * (2 * (ℓ / 32) + 26) - 1, by omega⟩
    rw [hm, List.take_succ_cons]
    exact bhE2EStepLocalSmSessionTracked_ij_wireWhisper_irrel T C K qep decT encT hNoWhisp i P _ (b :: bs)

end SmTrackedPrivate

private theorem encodeSessionRecord_instMetaToV_eq_loc
    {S : Setup} {ℓ : ℕ} {C : Crypto} {K : MlKem}
    (inst : BHAdapterInstMeta S) (g : GhostState Bytes) (hg : PartyReachInv C K g) :
    e2eEncodeSessionRecord (ℓ := ℓ) ((instMetaToV (ℓ := ℓ) inst).1, g) = bhBinStateOfParty inst g := by
  dsimp only [instMetaToV]; rw [hg.encodeSessionRecord_lossless]
  unfold bhBinStateOfParty CryptoVerification.E2E.binStateOfUnderExtras
    CryptoVerification.E2E.encodeRecordUnderExtras e2eRecordExtras
  rw [hdrOfV_hdrV]; cases g.party <;> rfl

/-! ## §3. Mirror Invariant & Clamped Hop-1 Expression Equalities -/

private def initSidToSum? {S : Setup} :
    SignalPqxdh.SessionId S →
      Option ((Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk))
  | .sendOPK u i => some (.inl (u, i))
  | .sendNoOPK u i => some (.inr (u, i))
  | .recvOPK .. | .recvNoOPK .. => none

private theorem initSidToSum?_inj {S : Setup} {s₁ s₂ : SignalPqxdh.SessionId S}
    {y : (Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk)}
    (h₁ : initSidToSum? s₁ = some y) (h₂ : initSidToSum? s₂ = some y) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [initSidToSum?] at h₁ h₂
  · rcases Sum.inl.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩; rfl
  · cases h₁.trans h₂.symm
  · cases h₁.trans h₂.symm
  · rcases Sum.inr.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩; rfl

private structure MirrorKiInv {S : Setup} (d : ModelDriverBase S) (st : KeyIndState S) : Prop where
  prins_sub : ∀ u, u ∈ d.prins.map Prod.fst → u.val ∈ st.principals.map Prod.fst
  prins_nodup : (d.prins.map Prod.fst).Nodup
  bundles_sub : ∀ p, p ∈ d.bundles.map Prod.fst → (p.1.val, p.2.val) ∈ st.spkBundles.map Prod.fst
  bundles_nodup : (d.bundles.map Prod.fst).Nodup
  opks_sub : ∀ p, p ∈ d.opks.map Prod.fst → (p.1.val, p.2.1.val, p.2.2.val) ∈ st.opkEntries.map Prod.fst
  opks_nodup : (d.opks.map Prod.fst).Nodup
  sends_sub : ∀ sid, sid ∈ d.sends.map Prod.fst → sid ∈ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid
  sends_nodup : (d.sends.map Prod.fst).Nodup
  sends_init : ∀ sid, sid ∈ d.sends.map Prod.fst → (initSidToSum? sid).isSome = true

private theorem mirrorKiInv_empty {S : Setup} (st : KeyIndState S) :
    MirrorKiInv ({} : ModelDriverBase S) st :=
  ⟨(fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil,
   (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h)⟩

private theorem mirrorKiInv_mono {S : Setup} {d : ModelDriverBase S} {st st' : KeyIndState S}
    (h : MirrorKiInv d st)
    (hm : st.principals.map Prod.fst ⊆ st'.principals.map Prod.fst ∧
          st.spkBundles.map Prod.fst ⊆ st'.spkBundles.map Prod.fst ∧
          st.opkEntries.map Prod.fst ⊆ st'.opkEntries.map Prod.fst ∧
          st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
            st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) :
    MirrorKiInv d st' :=
  ⟨fun _ hu => hm.1 (h.prins_sub _ hu), h.prins_nodup, fun _ hp => hm.2.1 (h.bundles_sub _ hp),
   h.bundles_nodup, fun _ hp => hm.2.2.1 (h.opks_sub _ hp), h.opks_nodup,
   fun _ hs => hm.2.2.2 (h.sends_sub _ hs), h.sends_nodup, h.sends_init⟩

private theorem mirrorKiInv_lengths {S : Setup} {d : ModelDriverBase S} {st : KeyIndState S}
    (h : MirrorKiInv d st) :
    d.prins.length ≤ S.N_id ∧ d.bundles.length ≤ S.N_spk_tot ∧
    d.opks.length ≤ S.N_opk_tot ∧ d.sends.length ≤ S.N_send_tot := by
  refine ⟨by simpa [Fintype.card_fin] using h.prins_nodup.length_le_card,
    by simpa [SignalPqxdh.Setup.N_spk_tot, Fintype.card_prod, Fintype.card_fin] using h.bundles_nodup.length_le_card,
    by simpa [SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_spk_tot, Fintype.card_prod,
         Fintype.card_fin, Nat.mul_assoc] using h.opks_nodup.length_le_card, ?_⟩
  have hnd : ∀ l : List (SignalPqxdh.SessionId S), l.Nodup → (l.filterMap initSidToSum?).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
        intro hl; rw [List.nodup_cons] at hl
        cases hx : initSidToSum? x with
        | none => simp [hx, ih hl.2]
        | some y =>
            simp only [List.filterMap_cons, hx, List.nodup_cons]
            refine ⟨fun hmem => ?_, ih hl.2⟩
            obtain ⟨z, hz, hzy⟩ := List.mem_filterMap.mp hmem
            exact hl.1 (initSidToSum?_inj hx hzy ▸ hz)
  have hlen : ∀ l : List (SignalPqxdh.SessionId S),
      (∀ s ∈ l, (initSidToSum? s).isSome = true) → (l.filterMap initSidToSum?).length = l.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hxs
        cases hx : initSidToSum? x with
        | none => have := hxs x List.mem_cons_self; simp [hx] at this
        | some _ => simp [hx, ih fun s hs => hxs s (List.mem_cons_of_mem _ hs)]
  have hcard := (hnd _ h.sends_nodup).length_le_card
  rw [hlen _ h.sends_init, List.length_map] at hcard
  simpa [SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_send_opk_tot,
    SignalPqxdh.Setup.N_send_no_opk_tot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hcard

private theorem mirrorKiInv_bhBaseMirror {S : Setup}
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) {d : ModelDriverBase S} {st st' : KeyIndState S}
    (h : MirrorKiInv d st) (kq : KeyIndQuery S) (kr : KeyIndResponse)
    (hsup : (kr, st') ∈ support ((ki kq).run st)) :
    MirrorKiInv (bhBaseMirror d kq kr) st' := by
  have h' := mirrorKiInv_mono h (hKi.mono kq st kr st' hsup)
  cases kq with
  | initPrin u =>
      cases kr with
      | initPrinResp ikPk sPk =>
          obtain ⟨hnot, hin⟩ := hKi.initPrin_fresh u st ikPk sPk st' hsup
          refine { h' with
            prins_sub := fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hv; exact hin; exact h'.prins_sub v hv
            prins_nodup := List.nodup_cons.mpr ⟨fun hm => hnot (h.prins_sub u hm), h.prins_nodup⟩ }
      | _ => exact h'
  | genSPK u j =>
      cases kr with
      | bundleResp bnd =>
          obtain ⟨hnot, hin⟩ := hKi.genSPK_fresh u j st bnd st' hsup
          refine { h' with
            bundles_sub := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp; exact hin; exact h'.bundles_sub p hp
            bundles_nodup := List.nodup_cons.mpr ⟨fun hm => hnot (h.bundles_sub (u, j) hm), h.bundles_nodup⟩ }
      | _ => exact h'
  | genOPK u j o =>
      cases kr with
      | pkResp pk =>
          obtain ⟨hnot, hin⟩ := hKi.genOPK_fresh u j o st pk st' hsup
          refine { h' with
            opks_sub := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp; exact hin; exact h'.opks_sub p hp
            opks_nodup := List.nodup_cons.mpr ⟨fun hm => hnot (h.opks_sub (u, j, o) hm), h.opks_nodup⟩ }
      | _ => exact h'
  | initiateOPK u i bnd =>
      cases kr with
      | hdrResp hdr =>
          obtain ⟨hnot, hin⟩ := hKi.initiateOPK_fresh u i bnd st hdr st' hsup
          refine { h' with
            sends_sub := fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hs; exact hin; exact h'.sends_sub s hs
            sends_nodup := List.nodup_cons.mpr ⟨fun hm => hnot (h.sends_sub (.sendOPK u i) hm), h.sends_nodup⟩
            sends_init := fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hs; rfl; exact h.sends_init s hs }
      | _ => exact h'
  | initiateNoOPK u i bnd =>
      cases kr with
      | hdrResp hdr =>
          obtain ⟨hnot, hin⟩ := hKi.initiateNoOPK_fresh u i bnd st hdr st' hsup
          refine { h' with
            sends_sub := fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hs; exact hin; exact h'.sends_sub s hs
            sends_nodup := List.nodup_cons.mpr ⟨fun hm => hnot (h.sends_sub (.sendNoOPK u i) hm), h.sends_nodup⟩
            sends_init := fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hs; rfl; exact h.sends_init s hs }
      | _ => exact h'
  | _ => exact h'

private theorem eval_stepBaseMirrorHop1Expr_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (b : QueryBudget) {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT)
    (d : ModelDriverBase S) (ρ : Env Γ)
    (hdrv : drv.eval ρ = drvMirrorToV (ℓ := ℓ) d)
    (h1 : (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))).prins.length ≤ M_id_on S b)
    (h2 : (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))).bundles.length ≤ M_spk_on S b)
    (h3 : (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))).opks.length ≤ M_opk_on S b)
    (h4 : (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))).sends.length ≤ M_send_on S b) :
    (stepBaseMirrorHop1Expr S b drv kq kr).eval ρ =
      drvMirrorToV (ℓ := ℓ)
        (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))) := by
  rw [← eval_stepBaseMirrorExpr drv kq kr d ρ hdrv]
  unfold stepBaseMirrorHop1Expr Computational.Proofs.E2E.Dsl.CliAdapterCosted.stepBaseMirrorExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    env_get_zero, env_get_succ]
  rw [hdrv]
  rcases hkq : kq.eval ρ with
      u | (u | (⟨u, j⟩ | (⟨u, j, o⟩ | (⟨u, i, bnd⟩ | (⟨u, i, bnd⟩ | rest)))))
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;> try rfl
    rw [hkq, hkr] at h1; dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h1 ⊢
    rw [List.take_of_length_le (by simp at h1 ⊢; omega)]
  · rfl
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;> try rfl
    rw [hkq, hkr] at h2; dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h2 ⊢
    rw [List.take_of_length_le (by simp at h2 ⊢; omega)]
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;> try rfl
    rw [hkq, hkr] at h3; dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h3 ⊢
    rw [List.take_of_length_le (by simp at h3 ⊢; omega)]
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;> try rfl
    rw [hkq, hkr] at h4; dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h4 ⊢
    rw [List.take_of_length_le (by simp at h4 ⊢; omega)]
  · rcases hkr : kr.eval ρ with _ | (⟨_, _⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))))) <;> try rfl
    rw [hkq, hkr] at h4; dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h4 ⊢
    rw [List.take_of_length_le (by simp at h4 ⊢; omega)]
  · rcases rest with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl

private theorem eval_guardPromoteHop1Expr_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (b : QueryBudget) {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S))
    (d : ModelDriverBase S) (ρ : Env Γ) (hdrv : drv.eval ρ = drvMirrorToV (ℓ := ℓ) d)
    (h1 : d.prins.length ≤ M_id_on S b) (h2 : d.bundles.length ≤ M_spk_on S b)
    (h3 : d.opks.length ≤ M_opk_on S b) (h4 : d.sends.length ≤ M_send_on S b) :
    (guardPromoteHop1Expr S b drv sid).eval ρ =
      ((bhShallowStepMirrorGuard (.inr (d, sidOfV (ℓ := ℓ) (sid.eval ρ)))).2).map (instMetaToV (ℓ := ℓ)) := by
  rw [← eval_guardPromoteExpr drv sid d ρ hdrv (h1.trans (Nat.min_le_right _ _))
    (h2.trans (Nat.min_le_right _ _)) (h3.trans (Nat.min_le_right _ _)) (h4.trans (Nat.min_le_right _ _))]
  unfold guardPromoteHop1Expr Computational.Proofs.E2E.Dsl.CliAdapterCosted.guardPromoteExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]; rw [hdrv]
  have hb1 : (drvMirrorToV (ℓ := ℓ) d).1.length ≤ M_id_on S b := by simp [drvMirrorToV]; omega
  have hb2 : (drvMirrorToV (ℓ := ℓ) d).2.1.length ≤ M_spk_on S b := by simp [drvMirrorToV]; omega
  have hb3 : (drvMirrorToV (ℓ := ℓ) d).2.2.1.length ≤ M_opk_on S b := by simp [drvMirrorToV]; omega
  have hb4 : (drvMirrorToV (ℓ := ℓ) d).2.2.2.length ≤ M_send_on S b := by simp [drvMirrorToV]; omega
  have hn1 := hb1.trans (Nat.min_le_right _ _); have hn2 := hb2.trans (Nat.min_le_right _ _)
  have hn3 := hb3.trans (Nat.min_le_right _ _); have hn4 := hb4.trans (Nat.min_le_right _ _)
  rw [List.take_of_length_le hb4, List.take_of_length_le hn4]
  cases List.find? _ (drvMirrorToV (ℓ := ℓ) d).2.2.2 with
  | none => rfl
  | some sbh =>
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [List.take_of_length_le hb2, List.take_of_length_le hn2]
      cases List.find? _ (drvMirrorToV (ℓ := ℓ) d).2.1 with
      | none => rfl
      | some _ =>
          simp only [List.take_of_length_le hb1, List.take_of_length_le hn1]
          cases sbh.2.1.2.2.2.2.1 with
          | none => rfl
          | some _ => simp only [List.take_of_length_le hb3, List.take_of_length_le hn3]

/-! ## §4. Direct Session-Tracked Coupling (`cliAdapterHop1Prog` = `L_bh`) -/

private structure HndlTrackInv {τ : Type} {S : Setup} {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (b : QueryBudget) (qStart : ℕ) (usedOn usedStart : ℕ)
    (s_ad : CliAdapterState S) (σH : DrvStA S ℓ τ) : Prop where
  no_ack : ∀ k inst, s_ad.1 k = some inst → inst.aliceAcked = false
  drv_eq : s_ad.2.2 = σH.1.toModelDriverBase
  mirror_ki : MirrorKiInv s_ad.2.2 σH.1.st
  no_whisp : DrvNoWhisperTrans σH.1
  reach : DrvSmReachInv C K σH.1
  lens_le : σH.1.toModelDriverBase.prins.length ≤ usedOn ∧
            σH.1.toModelDriverBase.bundles.length ≤ usedOn ∧
            σH.1.toModelDriverBase.opks.length ≤ usedOn ∧
            σH.1.toModelDriverBase.sends.length ≤ usedOn
  insts_le : σH.1.insts.length ≤ usedStart
  s_none_ge : ∀ j, σH.1.insts.length ≤ j → s_ad.1 j = none

private theorem HndlTrackInv.mirror_bounds {τ : Type} {S : Setup} {ℓ : ℕ}
    {C : Crypto} {K : MlKem} {b : QueryBudget} {qStart usedOn usedStart : ℕ}
    {s_ad : CliAdapterState S} {σH : DrvStA S ℓ τ}
    (h : HndlTrackInv C K b qStart usedOn usedStart s_ad σH) (hOn : usedOn ≤ M_on b) :
    σH.1.toModelDriverBase.prins.length ≤ M_id_on S b ∧
    σH.1.toModelDriverBase.bundles.length ≤ M_spk_on S b ∧
    σH.1.toModelDriverBase.opks.length ≤ M_opk_on S b ∧
    σH.1.toModelDriverBase.sends.length ≤ M_send_on S b := by
  obtain ⟨hL1, hL2, hL3, hL4⟩ := mirrorKiInv_lengths h.mirror_ki
  rw [h.drv_eq] at hL1 hL2 hL3 hL4
  exact ⟨by unfold M_id_on; have := h.lens_le.1; omega,
    by unfold M_spk_on; have := h.lens_le.2.1; omega,
    by unfold M_opk_on; have := h.lens_le.2.2.1; omega,
    by unfold M_send_on; have := h.lens_le.2.2.2; omega⟩

private theorem wrapSendWire_eq_of_len_le {S : Setup} {ℓ : ℕ}
    (inst : BHAdapterInstMeta S) (hAck : inst.aliceAcked = false)
    (bParty ackFlag : Bool) {ct : Bytes} (hct : ct.length ≤ 32 * (ℓ / 32) + 450) :
    (if bParty then E2EPureOp.eval ℓ .wrapWhisperWire ct
     else if ackFlag then E2EPureOp.eval ℓ .wrapWhisperWire ct
     else E2EPureOp.eval ℓ .wrapPreKeyWire (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, ct))) =
    (if bParty then bhShallowWrapWhisper ct
     else if ackFlag then bhShallowWrapWhisper ct
     else bhWrapSendOut inst .A ct) := by
  have hw : E2EPureOp.eval ℓ .wrapWhisperWire ct = (if ct.isEmpty then [] else wireWhisper :: ct) :=
    e2ePureOps_eval_wrapWhisperWire_lossless ℓ ct (by omega)
  cases bParty
  · cases ackFlag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change (e2ePureOps ℓ).eval .wrapPreKeyWire (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, ct)) = _
      rw [e2ePureOps_eval_wrapPreKeyWire_lossless ℓ _ _ ct (by omega)]
      dsimp only [bhWrapSendOut, CryptoVerification.E2E.bhAlicePreKeyMsgE]
      rw [hdrOfV_hdrV, hAck]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, bhShallowWrapWhisper]; exact hw
  · simp only [↓reduceIte, bhShallowWrapWhisper]; exact hw

private theorem splitWhisperWire_eval_eq {ℓ : ℕ} (c : Bytes) :
    E2EPureOp.eval ℓ .splitWhisperWire c = bhShallowSplitWhisper c := by cases c <;> rfl

private theorem parsePreKeyWire_eval_eq (ℓ : ℕ) (c : Bytes) :
    E2EPureOp.eval ℓ .parsePreKeyWire c =
      (bhDecodePreKeyMsgE c).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)) := by
  change (e2ePureOps ℓ).eval .parsePreKeyWire c = _
  rw [e2ePureOps_eval_parsePreKeyWire_lossless, e2eDecodePreKeyMsg_eq]; rfl

private theorem bh_split_wrapWhisperWire (y : Bytes) :
    bhShallowSplitWhisper (bhShallowWrapWhisper y) = if y.isEmpty then none else some y := by
  cases y with
  | nil => rfl
  | cons _ _ => simp [bhShallowWrapWhisper, bhShallowSplitWhisper]

private theorem partneredInnerBytes_isSome_eq_updateInstMeta_fst {S : Setup} {ℓ : ℕ}
    (inst : BHAdapterInstMeta S) (c : Bytes) (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hm : bhDecodePreKeyMsgE c = some m) :
    (match E2EPureOp.eval ℓ .partneredInnerBytes
        (inst.bobAccepted, (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, c))) with
     | none => false | some _ => true) = (bhShallowUpdateInstMeta inst false false c).1 := by
  dsimp only [E2EPureOp.eval, bhShallowUpdateInstMeta]
  rw [e2ePartneredInnerBytes_lossless, e2eDecodePreKeyMsg_eq, hdrOfV_hdrV, hm]
  cases inst.bobAccepted
  · dsimp only [Bool.not_false, ↓reduceIte]
    have hExp : CryptoVerification.E2E.Costed.e2eExpectedPreKeyMsg (bhInitRegId inst.sid)
        inst.hdr m.inner = bhExpectedPreKeyMsg (bhInitRegId inst.sid) inst.hdr m.inner := rfl
    rw [hExp]
    cases (c == wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId inst.sid) inst.hdr m.inner).bytes) <;> rfl
  · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hHdr : CryptoVerification.E2E.Costed.e2eHdrOfPreKeyMsg m = bhHdrOfPreKeyMsg m := rfl
    rw [hHdr]
    cases (bhHdrOfPreKeyMsg m == inst.hdr) <;> rfl

private theorem comp_eval_ite_of_eq {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {v : Bool} (hb : b.eval ρ = v) :
    (Comp.ite b c d).eval ρ = (if v then c.eval ρ else d.eval ρ) := by rw [Comp.eval, hb]

private theorem comp_eval_caseOpt_of_eq {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u} {ρ : Env Γ}
    {v : Option t.denote} (he : e.eval ρ = v) :
    (Comp.caseOpt e n s).eval ρ = Option.casesOn v (n.eval ρ) (fun x => s.eval (.cons x ρ)) := by
  rw [Comp.eval, he]; cases v <;> rfl

private theorem eval_adapterPureOp {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (op : E2EPureOp)
    (arg : Expr (e2eAdapterOps ℓ decT encT) Γ ((e2ePureOps ℓ).dom op)) (ρ : Env Γ) :
    (adapterPureOp op arg).eval ρ = E2EPureOp.eval ℓ op (arg.eval ρ) := rfl

private def aliceUpdV {S : Setup} {ℓ : ℕ} (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote)
    (sV : (cliAdapterStateTy S ℓ).denote) (i : ℕ) : (cliAdapterStateTy S ℓ).denote :=
  match v with
  | none | some (.inl _) => sV
  | some (.inr _) => (sV.1, ((fun j => if j = i then true else sV.2.1 j), sV.2.2))

private def bobUpdV {S : Setup} {ℓ : ℕ} (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote)
    (sV : (cliAdapterStateTy S ℓ).denote) (i : ℕ) (instV : (adapterInstMetaT (ℓ := ℓ)).denote)
    (mRegId : BitVec 32) : (cliAdapterStateTy S ℓ).denote :=
  match v with
  | none | some (.inl _) => sV
  | some (.inr _) =>
      let newBobRem := if !instV.2 then mRegId else instV.1.2.2.1
      ((fun j => if j = i then some ((instV.1.1, (instV.1.2.1, (newBobRem, instV.1.2.2.2))), true)
        else sV.1 j), sV.2)

private theorem eval_cliAliceUpdateStateExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (cliAdapterStateTy S ℓ))
    (idxVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) .nat)
    (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote) (ρ : Env Γ) :
    (cliAliceUpdateStateExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) σVar idxVar).eval (.cons v ρ) =
      aliceUpdV v ((Expr.var (O := e2eAdapterOps ℓ decT encT) σVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) idxVar).eval (.cons v ρ)) := by
  rcases v with _ | ⟨_ | _⟩ <;> rfl

private theorem eval_cliBobUpdateStateExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (cliAdapterStateTy S ℓ))
    (idxVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) .nat)
    (instVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (adapterInstMetaT (ℓ := ℓ)))
    (mRegIdVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) CryptoVerification.E2E.Costed.U32)
    (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote) (ρ : Env Γ) :
    (cliBobUpdateStateExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
        σVar idxVar instVar mRegIdVar).eval (.cons v ρ) =
      bobUpdV v ((Expr.var (O := e2eAdapterOps ℓ decT encT) σVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) idxVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) instVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) mRegIdVar).eval (.cons v ρ)) := by
  rcases v with _ | ⟨_ | _⟩ <;> rfl

private theorem bobUpd_stateToV {S : Setup} {ℓ : ℕ} (optR : Option (RecvResult (Plain ℓ)))
    (s_ad : CliAdapterState S) (i : ℕ) (inst : BHAdapterInstMeta S) (c : Bytes)
    (m : CryptoVerification.E2E.PreKeyMessageFields) (hm : bhDecodePreKeyMsgE c = some m) :
    bobUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i
        (instMetaToV (ℓ := ℓ) inst) m.regId =
      cliAdapterStateToV (ℓ := ℓ) (bhShallowBobUpdate s_ad i inst c optR) := by
  rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩
  · rfl
  · rfl
  · dsimp only [Option.map, recvResultEnc, bobUpdV, bhShallowBobUpdate,
      bhShallowUpdateInstMeta, cliAdapterStateToV, instMetaToV]
    rw [hm]; congr 1; funext j; by_cases hji : j = i <;> simp [hji]

section HndlStepCoupling

variable {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
variable {T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ}
variable {P : Primitives} {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
variable {C : Crypto} {K : MlKem} {qep : ℕ} {b : QueryBudget} {qStart usedOn usedStart : ℕ}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
variable {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}

private theorem hndlTrackInv_of_sm_step {s_ad' : CliAdapterState S} {σH' : DrvStA S ℓ τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (hNoAck' : ∀ k inst, s_ad'.1 k = some inst → inst.aliceAcked = false)
    (hDrv' : s_ad'.2.2 = s_ad.2.2) (hNone' : ∀ j, σH.1.insts.length ≤ j → s_ad'.1 j = none)
    {i : ℕ} {sq : (SmSpecA ℓ).Domain} {sr : BHE2ESmResp ℓ}
    (hout : (sr, σH') ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    HndlTrackInv C K b qStart usedOn usedStart s_ad' σH' := by
  obtain ⟨hBaseEq, hStEq, hInstLen, hNW', hReach'⟩ :=
    bhE2EStepLocalSmSessionTracked_props T C K qep decT encT hInv.no_whisp hInv.reach i sq hout
  exact ⟨hNoAck', by rw [hDrv', hInv.drv_eq, hBaseEq], by rw [hDrv', hStEq]; exact hInv.mirror_ki,
    hNW', hReach', by rw [hBaseEq]; exact hInv.lens_le, by rw [hInstLen]; exact hInv.insts_le,
    fun j hj => hNone' j (hInstLen ▸ hj)⟩

private theorem probComp_bind_eq_map_bind {α β γ : Type}
    (p : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ) (h : γ → β)
    (hfg : ∀ a ∈ support p, f a = h <$> g a) : p >>= f = h <$> (p >>= g) := by
  rw [map_bind]; exact bind_congr_of_forall_mem_support p hfg

/-- Step-level coupling predicate for `cliAdapterHop1Prog` vs `L_bh` under
`bhE2EHndlDrvImplWithSessionTracked`. -/
private def HndlStepCoupled {α : Type} (C : Crypto) (K : MlKem) (b : QueryBudget)
    (qStart usedOn' usedStart' : ℕ)
    (c_hon : ProbComp ((α × (cliAdapterStateTy S ℓ).denote) × (DrvStA S ℓ τ)))
    (c_ref : ProbComp ((α × CliAdapterState S) × (DrvStA S ℓ τ))) : Prop :=
  c_hon = (fun p => ((p.1.1, cliAdapterStateToV (ℓ := ℓ) p.1.2), p.2)) <$> c_ref ∧
  ∀ out ∈ support c_ref, HndlTrackInv C K b qStart usedOn' usedStart' out.1.2 out.2

private def EvalArmHndlHon
    (drv : QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (DrvStA S ℓ τ) ProbComp))
    (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
    (c_hon : TgtCompA S ℓ
      ((e2eBhAdapterCodec S ℓ).R.denote × (cliAdapterStateTy S ℓ).denote))
    (σH : DrvStA S ℓ τ) :
    ProbComp (((bhGameSpec S ℓ (BitVec 512)).Range t × (cliAdapterStateTy S ℓ).denote) ×
      (DrvStA S ℓ τ)) :=
  (simulateQ drv (c_hon >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec t p.1, p.2))).run σH

private def EvalArmHndlRef
    (drv : QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (DrvStA S ℓ τ) ProbComp))
    (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
    (c_ref : TgtCompA S ℓ
      ((bhGameSpec S ℓ (BitVec 512)).Range t × CliAdapterState S))
    (σH : DrvStA S ℓ τ) :
    ProbComp (((bhGameSpec S ℓ (BitVec 512)).Range t × CliAdapterState S) ×
      (DrvStA S ℓ τ)) :=
  (simulateQ drv c_ref).run σH

private theorem run_hndlDrv_sm (i : ℕ) (sq : (SmSpecA ℓ).Domain) (σH : DrvStA S ℓ τ) :
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
      (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, sq⟩))))).run σH =
    (fun p => (bhUnpackSmResp sq p.1, p.2)) <$>
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq := by
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    bhE2EHndlDrvImplWithSessionTracked, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
    monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp]
  rfl

private theorem run_hndlDrv_sm_target (i : ℕ) (sq : (SmSpecA ℓ).Domain)
    (σH : DrvStA S ℓ τ) :
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
      (qTgtA (.inr ⟨i, sq⟩))).run σH =
    (fun p => (bhUnpackSmResp sq p.1, p.2)) <$>
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq :=
  run_hndlDrv_sm i sq σH

private theorem leaf_hndl_ret_none (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    {t : (bhGameSpec S ℓ (BitVec 512)).Domain} {v : (bhGameSpec S ℓ (BitVec 512)).Range t}
    (hv : (e2eBhAdapterCodec S ℓ).rdec t (.inr (none, (none, none))) = v) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) t
        (pure (.inr (none, (none, none)), cliAdapterStateToV (ℓ := ℓ) s_ad)) σH)
      (EvalArmHndlRef (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) t
        (pure (v, s_ad)) σH) := by
  subst hv; unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff]
  exact ⟨trivial, fun _ h => by subst h; exact hInv⟩

private theorem leaf_hndl_ij_discard (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    {t : (bhGameSpec S ℓ (BitVec 512)).Domain} {v : (bhGameSpec S ℓ (BitVec 512)).Range t}
    (hv : (e2eBhAdapterCodec S ℓ).rdec t (.inr (none, (none, none))) = v)
    (i : ℕ) (bFlag : Bool) (cHon cRef : Bytes)
    (hStepEq : bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (boolToParty bFlag, cHon))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (boolToParty bFlag, cRef)))) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) t
        (do let _ ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inr (boolToParty bFlag, cHon))⟩)))
            pure (.inr (none, (none, none)), cliAdapterStateToV (ℓ := ℓ) s_ad)) σH)
      (EvalArmHndlRef (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) t
        (do let _ ← qTgtA
              (.inr ⟨i, .inl (.inr (boolToParty bFlag, cRef))⟩)
            return (v, s_ad)) σH) := by
  subst hv; unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    run_hndlDrv_sm, run_hndlDrv_sm_target, bind_map_left, hStepEq]
  refine ⟨probComp_bind_eq_map_bind _ _ _ _ fun _ _ => by simp only [map_pure], ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
  rintro _ ⟨⟨_, _⟩, hout, rfl⟩
  exact hndlTrackInv_of_sm_step hInv hInv.no_ack rfl hInv.s_none_ge hout

private theorem leaf_hndl_recv (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (isIj : Bool) (i : ℕ) (p : Party) (c : Bytes) (bFlag : Bool) (cHon cRef : Bytes)
    (hb : boolToParty bFlag = p)
    (updV : (Ty.opt (recvResultT (ℓ := ℓ))).denote → (cliAdapterStateTy S ℓ).denote)
    (updRef : Option (RecvResult (Plain ℓ)) → CliAdapterState S)
    (hUpdV : ∀ optR, updV (optR.map (recvResultEnc (ℓ := ℓ))) = cliAdapterStateToV (ℓ := ℓ) (updRef optR))
    (hUpdInv : ∀ optR,
      (∀ k inst, (updRef optR).1 k = some inst → inst.aliceAcked = false) ∧
      (updRef optR).2.2 = s_ad.2.2 ∧
      (∀ j, σH.1.insts.length ≤ j → (updRef optR).1 j = none))
    (hStepEq : bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (if isIj then .inl (.inr (p, cHon)) else .inl (.inl (.inr (p, cHon)))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (if isIj then .inl (.inr (p, cRef)) else .inl (.inl (.inr (p, cRef))))) :
    let qT : (bhGameSpec S ℓ (BitVec 512)).Domain :=
      if isIj then .inr ⟨i, .inl (.inr (p, c))⟩ else .inr ⟨i, .inl (.inl (.inr (p, c)))⟩
    let drv := bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon drv qT
        (if isIj then
          do let optR ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
               (.inr (.inr ⟨i, .inl (.inr (boolToParty bFlag, cHon))⟩)))
             pure (.inr (none, (optR.map (recvResultEnc (ℓ := ℓ)), none)),
               updV (optR.map (recvResultEnc (ℓ := ℓ))))
         else
          do let optR ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
               (.inr (.inr ⟨i, .inl (.inl (.inr (boolToParty bFlag, cHon)))⟩)))
             pure (.inr (none, (optR.map (recvResultEnc (ℓ := ℓ)), none)),
               updV (optR.map (recvResultEnc (ℓ := ℓ))))) σH)
      (EvalArmHndlRef drv qT
        (by
          cases isIj
          · exact do
              let optR ← qTgtA
                (.inr ⟨i, .inl (.inl (.inr (p, cRef)))⟩)
              pure (optR, updRef optR)
          · exact do
              let optR ← qTgtA
                (.inr ⟨i, .inl (.inr (p, cRef))⟩)
              pure (optR, updRef optR)) σH) := by
  subst hb
  cases isIj <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hStepEq ⊢;
     unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef;
     simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
       run_hndlDrv_sm, run_hndlDrv_sm_target, bind_map_left, hStepEq];
     refine ⟨probComp_bind_eq_map_bind _ _ _ _ fun ⟨sr, σH'⟩ _ => ?_, ?_⟩)
  · simp only [map_pure, bhUnpackSmResp, hUpdV, smRdec]
    cases sr.2.1 with | none => rfl | some rr => cases rr <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    rintro _ ⟨⟨sr, _⟩, hout, rfl⟩
    have hU := hUpdInv sr.2.1
    exact hndlTrackInv_of_sm_step hInv hU.1 hU.2.1 hU.2.2 hout
  · simp only [map_pure, bhUnpackSmResp, hUpdV, smRdec]
    cases sr.2.1 with | none => rfl | some rr => cases rr <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    rintro _ ⟨⟨sr, _⟩, hout, rfl⟩
    have hU := hUpdInv sr.2.1
    exact hndlTrackInv_of_sm_step hInv hU.1 hU.2.1 hU.2.2 hout

private theorem aliceUpdInv_loc (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH) (i : ℕ)
    (optR : Option (RecvResult (Plain ℓ))) :
    (∀ k inst, (bhShallowAliceUpdate s_ad i optR).1 k = some inst → inst.aliceAcked = false) ∧
    (bhShallowAliceUpdate s_ad i optR).2.2 = s_ad.2.2 ∧
    (∀ j, σH.1.insts.length ≤ j → (bhShallowAliceUpdate s_ad i optR).1 j = none) := by
  rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> exact ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩

private theorem bobUpdInv_loc (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH) (i : ℕ)
    {inst : BHAdapterInstMeta S} (hInst : s_ad.1 i = some inst) (c : Bytes)
    (optR : Option (RecvResult (Plain ℓ))) :
    (∀ k inst0, (bhShallowBobUpdate s_ad i inst c optR).1 k = some inst0 → inst0.aliceAcked = false) ∧
    (bhShallowBobUpdate s_ad i inst c optR).2.2 = s_ad.2.2 ∧
    (∀ j, σH.1.insts.length ≤ j → (bhShallowBobUpdate s_ad i inst c optR).1 j = none) := by
  have hiLt : i < σH.1.insts.length := by
    by_contra hge; have := hInv.s_none_ge i (Nat.le_of_not_lt hge); rw [hInst] at this; cases this
  rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩
  · exact ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩
  · exact ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩
  · refine ⟨fun k inst0 hk => ?_, rfl, fun j hj => ?_⟩
    · dsimp only [bhShallowBobUpdate] at hk; split_ifs at hk
      · cases hk; simp [bhShallowUpdateInstMeta, hInv.no_ack i inst hInst]
      · exact hInv.no_ack k inst0 hk
    · have hne : j ≠ i := by omega
      simp [bhShallowBobUpdate, hne, hInv.s_none_ge j hj]

/-- Out-of-range SM query (`i ≥ σH.1.insts.length`, `s_ad.1 i = none`): `L_bh` returns `none`
with unchanged state under `bhE2EHndlDrvImplWithSessionTracked`, matching `cliAdapterHop1Handle`'s
`idx < qStart` guard! -/
private theorem lbh_sm_out_of_range {i : ℕ} (hsNone : s_ad.1 i = none)
    (hInstNone : σH.1.insts[i]? = none)
    (sq : (cliGameSmSpec ℓ (BitVec 512)).Domain) :
    EvalArmHndlRef (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) (.inr ⟨i, sq⟩)
      (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) s_ad) σH =
      pure (((e2eBhAdapterCodec S ℓ).rdec (.inr ⟨i, sq⟩) (.inr (none, (none, none))), s_ad), σH) := by
  have hStepNone : ∀ sq', bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq' =
      pure ((none, none, none), σH) := fun sq' => by
    unfold bhE2EStepLocalSmSessionTracked; dsimp only; split_ifs <;> simp [hInstNone]
  have hRunDl : ∀ p' c',
      (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
        (qTgtA
          (.inr (i, .inl (.inl (.inr (p', c'))))))).run σH = pure (none, σH) := fun _ _ => by
    rw [run_hndlDrv_sm_target, hStepNone]; rfl
  have hRunIj : ∀ p' c',
      (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
        (qTgtA
          (.inr (i, .inl (.inr (p', c')))))).run σH = pure (none, σH) := fun _ _ => by
    rw [run_hndlDrv_sm_target, hStepNone]; rfl
  unfold EvalArmHndlRef bhShallowAdapterGameStep
  rcases sq with (((⟨p, m, optR⟩ | ⟨p, m0, m1, optR⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · simp [hsNone, smRdec]
  · simp [hsNone, smRdec]
  · cases p
    · dsimp only; cases bhShallowSplitWhisper c with
      | none => dsimp only; cases bhShallowSplitWhisper (bhShallowWrapWhisper c) with
        | none => simp [hRunDl, smRdec] | some _ => simp [smRdec]
      | some body => dsimp only; cases bhShallowSplitWhisper (bhShallowWrapWhisper body) with
        | none => simp [smRdec] | some _ => simp [hRunDl, bhShallowAliceUpdate, smRdec]
    · simp [hsNone, smRdec]
  · cases p
    · dsimp only; cases bhShallowSplitWhisper c with
      | none => simp [smRdec]
      | some body =>
          dsimp only; split_ifs
          · cases bhShallowParsePreKey body with
            | none => cases bhShallowSplitWhisper (bhShallowWrapWhisper body) <;>
                simp [hRunIj, bhShallowAliceUpdate, smRdec]
            | some _ => simp [hRunIj, bhShallowAliceUpdate, smRdec]
          · simp [smRdec]
    · dsimp only; cases bhShallowSplitWhisper c with
      | none =>
          dsimp only; cases bhShallowParsePreKey c with
          | none => simp [hRunIj, smRdec]
          | some _ => dsimp only; split_ifs <;> simp [hsNone, hRunIj, smRdec]
      | some body =>
          dsimp only; split_ifs
          · cases bhShallowParsePreKey body with
            | none => cases bhShallowSplitWhisper (bhShallowWrapWhisper body) <;> simp [hRunIj, smRdec]
            | some _ => simp [hRunIj, smRdec]
          · simp [hRunIj, smRdec]
  · simp [hsNone, smRdec]

private theorem leaf_hndl_send (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (isCh : Bool) (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (optR : Option (BitVec 512))
    {inst : BHAdapterInstMeta S} (hInst : s_ad.1 i = some inst) :
    let drv := bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
    let mkHon := fun (optCt : Option Bytes) =>
      match optCt with
      | none => (pure (.inr (none, (none, none)), cliAdapterStateToV (ℓ := ℓ) s_ad) :
          TgtCompA S ℓ _)
      | some ct =>
          let wire := if partyToBool p then E2EPureOp.eval ℓ .wrapWhisperWire ct
            else if s_ad.2.1 i then E2EPureOp.eval ℓ .wrapWhisperWire ct
            else E2EPureOp.eval ℓ .wrapPreKeyWire (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, ct))
          pure (.inr (some wire, (none, none)), cliAdapterStateToV (ℓ := ℓ) s_ad)
    let mkRef := fun (optCt : Option Bytes) =>
      match optCt with
      | none => (pure (none, s_ad) : TgtCompA S ℓ (Option Bytes × CliAdapterState S))
      | some ct =>
          let wire := match p with
            | .A => if s_ad.2.1 i then bhShallowWrapWhisper ct else bhWrapSendOut inst .A ct
            | .B => bhShallowWrapWhisper ct
          pure (some wire, s_ad)
    match isCh with
    | true =>
        HndlStepCoupled C K b qStart usedOn usedStart
          (EvalArmHndlHon drv (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩)
            (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩))) >>= mkHon) σH)
          (EvalArmHndlRef drv (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩)
            (qTgtA
              (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩) >>= mkRef) σH)
    | false =>
        HndlStepCoupled C K b qStart usedOn usedStart
          (EvalArmHndlHon drv (.inr ⟨i, .inl (.inl (.inl (.inl (p, m0, optR))))⟩)
            (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inl (.inl (.inl (p, m0, optR))))⟩))) >>= mkHon) σH)
          (EvalArmHndlRef drv (.inr ⟨i, .inl (.inl (.inl (.inl (p, m0, optR))))⟩)
            (qTgtA
              (.inr ⟨i, .inl (.inl (.inl (.inl (p, m0, optR))))⟩) >>= mkRef) σH) := by
  cases isCh <;>
    (unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef;
     simp only [bind_assoc, simulateQ_bind, StateT.run_bind, run_hndlDrv_sm,
       run_hndlDrv_sm_target, bind_map_left];
     refine ⟨probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨optCt, r2, r3⟩, σH'⟩ hout => ?_,
       fun _ h => ?_⟩)
  · cases optCt with
    | none =>
        dsimp only [bhUnpackSmResp, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
        simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
    | some ct =>
        have hlen := bhE2EStepLocalSmSessionTracked_send_len_le T C K qep decT encT σH i (.inl (p, m0, optR)) hout
        have hw := wrapSendWire_eq_of_len_le (ℓ := ℓ) inst (hInv.no_ack i inst hInst)
          (partyToBool p) (s_ad.2.1 i) hlen
        cases p <;>
          (dsimp only [bhUnpackSmResp, partyToBool, e2eBhAdapterCodec, e2eAdapterCodec, smRdec] at hw ⊢;
           simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure, Bool.false_eq_true, ↓reduceIte] at hw ⊢;
           exact congrArg (fun wire => (pure ((some wire, cliAdapterStateToV (ℓ := ℓ) s_ad), σH') : ProbComp _)) hw)
  · simp only [mem_support_bind_iff] at h
    rcases h with ⟨⟨⟨optCt, r2, r3⟩, σH'⟩, hout, hEq⟩
    cases optCt <;>
      (dsimp only [bhUnpackSmResp] at hEq;
       simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hEq;
       subst hEq; exact hndlTrackInv_of_sm_step hInv hInv.no_ack rfl hInv.s_none_ge hout)
  · cases optCt with
    | none =>
        dsimp only [bhUnpackSmResp, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
        simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
    | some ct =>
        have hlen := bhE2EStepLocalSmSessionTracked_send_len_le T C K qep decT encT σH i (.inr (p, m0, m1, optR)) hout
        have hw := wrapSendWire_eq_of_len_le (ℓ := ℓ) inst (hInv.no_ack i inst hInst)
          (partyToBool p) (s_ad.2.1 i) hlen
        cases p <;>
          (dsimp only [bhUnpackSmResp, partyToBool, e2eBhAdapterCodec, e2eAdapterCodec, smRdec] at hw ⊢;
           simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure, Bool.false_eq_true, ↓reduceIte] at hw ⊢;
           exact congrArg (fun wire => (pure ((some wire, cliAdapterStateToV (ℓ := ℓ) s_ad), σH') : ProbComp _)) hw)
  · simp only [mem_support_bind_iff] at h
    rcases h with ⟨⟨⟨optCt, r2, r3⟩, σH'⟩, hout, hEq⟩
    cases optCt <;>
      (dsimp only [bhUnpackSmResp] at hEq;
       simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hEq;
       subst hEq; exact hndlTrackInv_of_sm_step hInv hInv.no_ack rfl hInv.s_none_ge hout)

local macro "simp_arm" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
    env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    e2eBhAdapterIface, e2eAdapterIface, Bool.false_eq_true, ite_true, ite_false, $xs,*])

set_option linter.unusedSimpArgs false in
private theorem bhE2EHndl_step_tr (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (m : Plain ℓ) (optR : Option (BitVec 512)) :
    let drv := bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon drv (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, optR))))⟩)
        ((cliAdapterTrArm S ℓ decT encT).eval
          (.cons (partyToBool p, (m, optR))
            (.cons (i, smQBin (.inl (.inl (.inl (.inl (p, m, optR))))))
              (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                (.cons (.inr (i, smQBin (.inl (.inl (.inl (.inl (p, m, optR))))))) .nil))))) σH)
      (EvalArmHndlRef drv (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, optR))))⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, optR))))⟩) s_ad) σH) := by
  dsimp only [cliAdapterTrArm, cliQuery, bhShallowAdapterGameStep,
    Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  cases hInst : s_ad.1 i with
  | none =>
      have hV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by simp [cliAdapterStateToV, hInst]
      rw [hV]; exact leaf_hndl_ret_none hInv rfl
  | some inst =>
      have hV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
        simp [cliAdapterStateToV, hInst]
      rw [hV]
      have hS := leaf_hndl_send (T := T) (P := P) (ki := ki) (qep := qep) (decT := decT) (encT := encT)
        hInv false i p m m optR hInst
      cases p <;>
        (simp only [partyToBool, Bool.false_eq_true, ↓reduceIte] at hS;
         simp_arm [eval_adapterPureOp, adapterNoneSmRespExpr, partyToBool, boolToParty,
           SpecLemmas.Reductions.E2E.CompositionCostedTables.boolToParty, CryptoGames.SM.partyEnc,
           instMetaToV, cliAdapterStateToV, bind_map_left];
         convert hS using 2 <;> first | rfl | (congr 1; funext x; cases x <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem bhE2EHndl_step_ch (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (optR : Option (BitVec 512)) :
    let drv := bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon drv (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩)
        ((cliAdapterChArm S ℓ decT encT).eval
          (.cons (partyToBool p, (m0, (m1, optR)))
            (.cons (.inl (partyToBool p, (m0, (m1, optR))))
              (.cons (i, smQBin (.inl (.inl (.inl (.inr (p, m0, m1, optR))))))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inr (i, smQBin (.inl (.inl (.inl (.inr (p, m0, m1, optR))))))) .nil)))))) σH)
      (EvalArmHndlRef drv (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩) s_ad) σH) := by
  dsimp only [cliAdapterChArm, cliQuery, bhShallowAdapterGameStep,
    Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
  cases hInst : s_ad.1 i with
  | none =>
      have hV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by simp [cliAdapterStateToV, hInst]
      rw [hV]; exact leaf_hndl_ret_none hInv rfl
  | some inst =>
      have hV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
        simp [cliAdapterStateToV, hInst]
      rw [hV]
      have hS := leaf_hndl_send (T := T) (P := P) (ki := ki) (qep := qep) (decT := decT) (encT := encT)
        hInv true i p m0 m1 optR hInst
      cases p <;>
        (simp only [partyToBool, Bool.false_eq_true, ↓reduceIte] at hS;
         simp_arm [eval_adapterPureOp, adapterNoneSmRespExpr, partyToBool, boolToParty,
           SpecLemmas.Reductions.E2E.CompositionCostedTables.boolToParty, CryptoGames.SM.partyEnc,
           instMetaToV, cliAdapterStateToV, bind_map_left];
         convert hS using 2 <;> first | rfl | (congr 1; funext x; cases x <;> rfl))

set_option linter.unusedSimpArgs false in
private theorem bhE2EHndl_step_dl (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (c : Bytes) :
    let drv := bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon drv (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩)
        ((cliAdapterDlArm S ℓ decT encT).eval
          (.cons (partyToBool p, c) (.cons (.inl (partyToBool p, c)) (.cons (.inr (.inl (partyToBool p, c)))
            (.cons (i, smQBin (.inl (.inl (.inr (p, c)))))
              (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                (.cons (.inr (i, smQBin (.inl (.inl (.inr (p, c)))))) .nil))))))) σH)
      (EvalArmHndlRef drv (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩) s_ad) σH) := by
  have hWW := fun y => bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B y
  have hKeep := fun p' bF cQ (hb : boolToParty bF = p') =>
    leaf_hndl_recv (T := T) (P := P) (ki := ki) (qep := qep) (decT := decT) (encT := encT)
      hInv false i p' c bF cQ cQ hb (fun _ => cliAdapterStateToV (ℓ := ℓ) s_ad)
      (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩) rfl
  have hAck := fun body =>
    leaf_hndl_recv (T := T) (P := P) (ki := ki) (qep := qep) (decT := decT) (encT := encT)
      hInv false i .A c false body body rfl
      (fun v => aliceUpdV v (cliAdapterStateToV (ℓ := ℓ) s_ad) i) (bhShallowAliceUpdate s_ad i)
      (fun optR => by rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> rfl) (aliceUpdInv_loc hInv i) rfl
  cases p
  · simp_arm [cliAdapterDlArm, cliQuery, bhShallowAdapterGameStep, partyToBool, eval_adapterPureOp]
    rw [splitWhisperWire_eval_eq c]
    cases bhShallowSplitWhisper c with
    | none =>
        simp_arm [eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
        cases c.isEmpty
        · simp_arm [adapterNoneSmRespExpr]; exact leaf_hndl_ret_none hInv rfl
        · simp_arm []; exact hKeep .A false c rfl
    | some body =>
        simp_arm [eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
        cases body.isEmpty
        · simp_arm [eval_cliAliceUpdateStateExpr, boolToParty, pure_bind]; exact hAck body
        · simp_arm [adapterNoneSmRespExpr]; exact leaf_hndl_ret_none hInv rfl
  · simp_arm [cliAdapterDlArm, cliQuery, bhShallowAdapterGameStep, partyToBool]
    cases hInst : s_ad.1 i with
    | none =>
        have hV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by simp [cliAdapterStateToV, hInst]
        rw [hV]; exact leaf_hndl_ret_none hInv rfl
    | some inst =>
        have hV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
          simp [cliAdapterStateToV, hInst]
        rw [hV]; simp_arm [eval_adapterPureOp, bhShallowParsePreKey]; rw [parsePreKeyWire_eval_eq]
        cases hm : bhDecodePreKeyMsgE c with
        | none =>
            simp_arm [Option.map, eval_adapterPureOp]; rw [splitWhisperWire_eval_eq c]
            cases bhShallowSplitWhisper c with
            | none =>
                simp_arm [eval_adapterPureOp, adapterNoneSmRespExpr]
                exact leaf_hndl_ij_discard hInv rfl i true _ _ (hWW c)
            | some body =>
                simp_arm [eval_adapterPureOp, bhShallowParsePreKey]; rw [parsePreKeyWire_eval_eq]
                cases bhDecodePreKeyMsgE body with
                | none =>
                    simp_arm [Option.map, eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
                    cases body.isEmpty
                    · simp_arm []; exact hKeep .B true body rfl
                    · simp_arm [eval_adapterPureOp, adapterNoneSmRespExpr]
                      exact leaf_hndl_ij_discard hInv rfl i true _ _ (hWW body)
                | some _ =>
                    simp_arm [Option.map, adapterNoneSmRespExpr]
                    exact leaf_hndl_ij_discard hInv rfl i true c c rfl
        | some m =>
            simp_arm [Option.map, eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
            cases m.inner.isEmpty
            · simp_arm [eval_cliBobUpdateStateExpr, boolToParty, pure_bind]
              exact leaf_hndl_recv hInv false i .B c true c c rfl
                (fun v => bobUpdV v (cliAdapterStateToV (ℓ := ℓ) s_ad) i (instMetaToV (ℓ := ℓ) inst) m.regId)
                (bhShallowBobUpdate s_ad i inst c) (fun optR => bobUpd_stateToV optR s_ad i inst c m hm)
                (bobUpdInv_loc hInv i hInst c) rfl
            · simp_arm [eval_adapterPureOp, adapterNoneSmRespExpr]
              exact leaf_hndl_ij_discard hInv rfl i true _ _ (hWW m.inner)

local macro "step_parse" x:term : tactic =>
  `(tactic| rw [comp_eval_caseOpt_of_eq
      (v := (bhDecodePreKeyMsgE $x).map fun m => (m.regId, (hdrV (ℓ := _) (bhHdrOfPreKeyMsg m), m.inner)))
      (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0]; exact parsePreKeyWire_eval_eq _ ($x))] <;>
    dsimp (config := { failIfUnchanged := false }) only [bhShallowParsePreKey])

local macro "step_split" x:term : tactic =>
  `(tactic| rw [comp_eval_caseOpt_of_eq (v := bhShallowSplitWhisper $x)
    (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0]; exact splitWhisperWire_eval_eq $x)])

local macro "step_cap" x:term : tactic =>
  `(tactic| rw [comp_eval_ite_of_eq (v := decide (($x).length ≤ stdinCapBytes) && shortCiphertext $x)
    (by rw [eval_and_capOkBytesExpr_checkShort_none]; rfl)])

local macro "step_empty" x:term : tactic =>
  `(tactic| rw [comp_eval_ite_of_eq (v := ($x).isEmpty)
    (by simp only [eval_isEmptyBytesExpr, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1])])

set_option linter.unusedSimpArgs false in
private theorem bhE2EHndl_step_ij (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (c : Bytes) :
    let drv := bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon drv (.inr ⟨i, .inl (.inr (p, c))⟩)
        ((cliAdapterIjArm S ℓ decT encT).eval
          (.cons (partyToBool p, c) (.cons (.inl (partyToBool p, c))
            (.cons (.inr (.inl (partyToBool p, c))) (.cons (.inr (.inr (.inl (partyToBool p, c))))
              (.cons (i, smQBin (.inl (.inr (p, c))))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inr (i, smQBin (.inl (.inr (p, c))))) .nil)))))))) σH)
      (EvalArmHndlRef drv (.inr ⟨i, .inl (.inr (p, c))⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inr (p, c))⟩) s_ad) σH) := by
  have hWW := fun p' y => bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i p' y
  have hKeep := fun p' bF cH cR (hb : boolToParty bF = p') hEq =>
    leaf_hndl_recv (T := T) (P := P) (ki := ki) (qep := qep) (decT := decT) (encT := encT)
      hInv true i p' c bF cH cR hb (fun _ => cliAdapterStateToV (ℓ := ℓ) s_ad)
      (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩) hEq
  have hAck := fun cH cR hEq =>
    leaf_hndl_recv (T := T) (P := P) (ki := ki) (qep := qep) (decT := decT) (encT := encT)
      hInv true i .A c false cH cR rfl
      (fun v => aliceUpdV v (cliAdapterStateToV (ℓ := ℓ) s_ad) i) (bhShallowAliceUpdate s_ad i)
      (fun optR => by rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> rfl) (aliceUpdInv_loc hInv i) hEq
  cases p
  · dsimp only [cliAdapterIjArm, cliQuery, bhShallowAdapterGameStep, partyToBool]
    rw [comp_eval_ite_of_eq (v := false) (by dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v0])]
    simp only [Bool.false_eq_true, ite_false]; step_split c
    cases bhShallowSplitWhisper c with
    | none => simp_arm [adapterNoneSmRespExpr]; exact leaf_hndl_ret_none hInv rfl
    | some body =>
        dsimp only; step_cap c
        cases (decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
        · simp_arm [adapterNoneSmRespExpr]; exact leaf_hndl_ret_none hInv rfl
        · simp only [ite_true]; step_parse body
          cases bhDecodePreKeyMsgE body with
          | none =>
              dsimp (config := { failIfUnchanged := false }) only [Option.map]
              rw [bh_split_wrapWhisperWire]; step_empty body
              cases body.isEmpty
              · simp_arm [eval_cliAliceUpdateStateExpr, boolToParty, pure_bind]; exact hAck body body rfl
              · simp_arm [eval_adapterPureOp]; exact hKeep .A false _ _ rfl (hWW .A c)
          | some _ =>
              simp_arm [Option.map, eval_adapterPureOp, eval_cliAliceUpdateStateExpr, boolToParty, pure_bind]
              exact hAck _ _ (hWW .A body)
  · dsimp only [cliAdapterIjArm, cliQuery, bhShallowAdapterGameStep, partyToBool]
    rw [comp_eval_ite_of_eq (v := true) (by dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v0])]
    simp only [ite_true]; step_split c
    cases bhShallowSplitWhisper c with
    | none =>
        step_parse c
        cases hm : bhDecodePreKeyMsgE c with
        | none =>
            simp_arm [Option.map, eval_adapterPureOp, adapterNoneSmRespExpr]
            exact leaf_hndl_ij_discard hInv rfl i true _ _ (hWW .B c)
        | some m =>
            dsimp (config := { failIfUnchanged := false }) only [Option.map]
            rw [comp_eval_ite_of_eq
              (v := decide (c.length ≤ stdinCapBytes) && shortCiphertext c &&
                decide (m.inner.length + 2048 < 2 ^ 32))
              (by rw [eval_and_capOkBytesExpr_checkShort_some]; rfl)]
            cases (decide (c.length ≤ stdinCapBytes) && shortCiphertext c &&
                decide (m.inner.length + 2048 < 2 ^ 32))
            · simp_arm [eval_adapterPureOp, adapterNoneSmRespExpr]
              exact leaf_hndl_ij_discard hInv rfl i true _ _ (hWW .B c)
            · simp only [ite_true]
              cases hInst : s_ad.1 i with
              | none =>
                  rw [comp_eval_caseOpt_of_eq (v := none)
                    (by simp [Expr.eval, env_get_zero, env_get_succ, Expr.v5, Expr.v6, cliAdapterStateToV, hInst])]
                  simp_arm []; exact hKeep .B true c c rfl rfl
              | some inst =>
                  rw [comp_eval_caseOpt_of_eq (v := some (instMetaToV (ℓ := ℓ) inst))
                    (by simp [Expr.eval, env_get_zero, env_get_succ, Expr.v5, Expr.v6, cliAdapterStateToV, hInst])]
                  dsimp only; rw [bh_split_wrapWhisperWire]; step_empty m.inner
                  cases m.inner.isEmpty
                  · simp_arm []; exact hKeep .B true c c rfl rfl
                  · simp only [ite_true]
                    rw [comp_eval_ite_of_eq (v := (bhShallowUpdateInstMeta inst false false c).1)
                      (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ,
                            Expr.v0, Expr.v2, instMetaToV]
                          rw [← partneredInnerBytes_isSome_eq_updateInstMeta_fst (ℓ := ℓ) inst c m hm]
                          cases E2EPureOp.eval ℓ .partneredInnerBytes
                            (inst.bobAccepted, (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, c))) <;> rfl)]
                    cases (bhShallowUpdateInstMeta inst false false c).1
                    · simp_arm []; exact hKeep .B true c c rfl rfl
                    · simp_arm [eval_adapterPureOp]; exact hKeep .B true _ _ rfl (hWW .B c)
    | some body =>
        dsimp only; step_cap c
        cases (decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
        · simp_arm [eval_adapterPureOp, adapterNoneSmRespExpr]
          exact leaf_hndl_ij_discard hInv rfl i true _ _ (hWW .B c)
        · simp only [ite_true]; step_parse body
          cases bhDecodePreKeyMsgE body with
          | none =>
              dsimp (config := { failIfUnchanged := false }) only [Option.map]
              rw [bh_split_wrapWhisperWire]; step_empty body
              cases body.isEmpty
              · simp_arm []; exact hKeep .B true body body rfl rfl
              · simp_arm [eval_adapterPureOp]; exact hKeep .B true _ _ rfl (hWW .B c)
          | some _ =>
              simp_arm [Option.map, eval_adapterPureOp]; exact hKeep .B true _ _ rfl (hWW .B body)

private def bhIsNonRoQuery (q : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  match q with | .inr (.inl (.inl kq)) => !(kq matches .roQuery _) | _ => false

private def bhIsCtlQuery (q : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  match q with | .inr (.inl (.inr _)) => true | _ => false

private theorem run_hndlDrv_ki (σH : DrvStA S ℓ τ) (kq : KeyIndQuery S) :
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
      (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inl kq)))))).run σH =
    (if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then pure (.noneResp, σH)
    else if bhKiRefusedByInstMeta σH.1.instMeta kq then pure (.noneResp, σH)
    else (fun p => (p.1, (bhE2EMirror { σH.1 with st := p.2 } kq p.1, σH.2))) <$> ((ki kq).run σH.1.st)) := by
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    bhE2EHndlDrvImplWithSessionTracked, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp [StateT.run_pure]
  · simp [StateT.run_pure]
  · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

private theorem bhE2EHndl_step_cr (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) :
    let drv := bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon drv (.inr ⟨i, .inr p⟩)
        ((adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT
            (drvMirrorTy S ℓ)).eval
          (.cons (partyToBool p) (.cons (.inr (partyToBool p)) (.cons (.inr (.inr (partyToBool p)))
            (.cons (.inr (.inr (.inr (partyToBool p))))
              (.cons (i, smQBin (.inr p))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inr (i, smQBin (.inr p))) .nil)))))))) σH)
      (EvalArmHndlRef drv (.inr ⟨i, .inr p⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inr p⟩) s_ad) σH) := by
  dsimp only [adapterCrArm, bhShallowAdapterGameStep,
    Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5]
  cases hInst : s_ad.1 i with
  | none =>
      have hV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by simp [cliAdapterStateToV, hInst]
      rw [hV]; exact leaf_hndl_ret_none hInv rfl
  | some inst =>
      have hV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
        simp [cliAdapterStateToV, hInst]
      rw [hV]; unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
      dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2,
        Expr.v5, e2eBhAdapterIface, e2eAdapterIface]
      have hbp : SpecLemmas.Reductions.E2E.CompositionCostedTables.boolToParty (partyToBool p) = p := by
        cases p <;> rfl
      rw [hbp]; simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind,
        run_hndlDrv_sm, run_hndlDrv_sm_target]
      refine ⟨probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨_, _, optG⟩, σH'⟩ hout => ?_, ?_⟩
      · cases optG with
        | none =>
            dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr, env_get_zero,
              env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smRdec, Option.map]
            simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
        | some g =>
            have hEnc := encodeSessionRecord_instMetaToV_eq_loc (ℓ := ℓ) inst g
              (bhE2EStepLocalSmSessionTracked_cr_partyReachInv T C K qep decT encT hInv.reach i p hout)
            dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp, E2EPureOp.eval,
              env_get_zero, env_get_succ, Expr.v0, Expr.v2, e2eBhAdapterCodec, e2eAdapterCodec,
              smRdec, Option.map]
            simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]; rw [hEnc]; rfl
      · simp only [mem_support_bind_iff]
        rintro _ ⟨⟨⟨_, _, optG⟩, _⟩, hout, hEq⟩
        cases optG <;>
          (dsimp only [bhUnpackSmResp] at hEq;
           simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hEq;
           subst hEq; exact hndlTrackInv_of_sm_step hInv hInv.no_ack rfl hInv.s_none_ge hout)

end HndlStepCoupling

/-- Core inductive coupling of `cliAdapterHop1Prog` and `L_bh` under
`bhE2EHndlDrvImplWithSessionTracked` (with `.revealDhSecrets` and real `SM.corr` enabled). -/
private theorem simulateQ_hndl_hop1_eq_L_bh {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool) :
    ∀ {usedOn mOn usedStart mStart : ℕ} {s_ad : CliAdapterState S}
      {σH : DrvStA S ℓ τ},
      HndlTrackInv C K b qStart usedOn usedStart s_ad σH →
      usedOn + mOn ≤ M_on b →
      oa.IsQueryBoundP (fun q => bhIsNonRoQuery q = true) mOn →
      usedStart + mStart ≤ qStart →
      oa.IsQueryBoundP (fun q => bhIsCtlQuery q = true) mStart →
      (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
          ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ)
              (I := e2eBhAdapterIface S ℓ) (cliAdapterHop1Handle S ℓ b qStart decT encT)) oa).run
            (cliAdapterStateToV (ℓ := ℓ) s_ad))).run σH =
        (fun p => ((p.1.1, cliAdapterStateToV (ℓ := ℓ) p.1.2), p.2)) <$>
          (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
            ((simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512)) oa).run s_ad)).run σH := by
  let drvImpl := bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
  let adImpl := handlerImpl (C := e2eBhAdapterCodec S ℓ)
    (I := e2eBhAdapterIface S ℓ) (cliAdapterHop1Handle S ℓ b qStart decT encT)
  change ∀ {usedOn mOn usedStart mStart : ℕ} {s_ad : CliAdapterState S}
      {σH : DrvStA S ℓ τ},
      HndlTrackInv C K b qStart usedOn usedStart s_ad σH →
      usedOn + mOn ≤ M_on b → oa.IsQueryBoundP (fun q => bhIsNonRoQuery q = true) mOn →
      usedStart + mStart ≤ qStart → oa.IsQueryBoundP (fun q => bhIsCtlQuery q = true) mStart →
      (simulateQ drvImpl ((simulateQ adImpl oa).run (cliAdapterStateToV (ℓ := ℓ) s_ad))).run σH =
        (fun p => ((p.1.1, cliAdapterStateToV (ℓ := ℓ) p.1.2), p.2)) <$>
          (simulateQ drvImpl ((simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512)) oa).run s_ad)).run σH
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ _ _; simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
      intro usedOn mOn usedStart mStart s_ad σH hInv hOnLe hqOn hSLe hqCtl
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      rcases q with u | ((kq | cq) | ⟨i, sq⟩)
      · have hOn' := isQueryBoundP_step_of_false hqOn (by simp [bhIsNonRoQuery])
        have hCtl' := isQueryBoundP_step_of_false hqCtl (by simp [bhIsCtlQuery])
        have hU : (adImpl (.inl u)).run (cliAdapterStateToV (ℓ := ℓ) s_ad) =
            (bhFwdU u >>= fun v => pure (v, cliAdapterStateToV (ℓ := ℓ) s_ad)) := rfl
        have hUR : (bhShallowAdapterImpl S ℓ (BitVec 512) (.inl u)).run s_ad =
            (bhFwdU u >>= fun v => pure (v, s_ad)) := rfl
        rw [hU, hUR]
        simp only [bhFwdU, simulateQ_bind, StateT.run_bind, bind_assoc, map_bind]
        exact congrArg (query (spec := unifSpec) u >>= ·) (funext fun x =>
          ih x hInv hOnLe (hOn' x) hSLe (hCtl' x))
      · have hCtl' := isQueryBoundP_step_of_false hqCtl (by simp [bhIsCtlQuery])
        have hKiRun : (simulateQ drvImpl
            (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inl kq)))))).run σH = _ :=
          run_hndlDrv_ki (T := T) (P := P) (ki := ki) (C := C) (K := K)
            (qep := qep) (decT := decT) (encT := encT) σH kq
        have hKiHead : (adImpl (.inr (.inl (.inl kq)))).run (cliAdapterStateToV (ℓ := ℓ) s_ad) =
            ((cliAdapterKiOrCtlArmHop1 S ℓ b decT encT).eval
                (.cons (.inl (keyIndQenc kq))
                  (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                    (.cons (.inl (.inl (keyIndQenc kq))) .nil))) >>=
              fun rs => pure ((e2eBhAdapterCodec S ℓ).rdec (.inl (.inl kq)) rs.1, rs.2)) := rfl
        have hKiRef : (bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inl (.inl kq)))).run s_ad =
            bhShallowAdapterGameStep (.inl (.inl kq)) s_ad := rfl
        rw [hKiHead, hKiRef]
        dsimp only [cliAdapterKiOrCtlArmHop1, cliQuery, bhShallowAdapterGameStep, bhShallowQueryTarget,
          e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface, e2eAdapterIface,
          Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v3]
        rw [keyIndQdec_keyIndQenc]
        by_cases hRo : ∃ sec, kq = .roQuery sec
        · rcases hRo with ⟨sec, rfl⟩
          have hOn' := isQueryBoundP_step_of_false hqOn (by simp [bhIsNonRoQuery])
          have hIsRo : (isRoQueryExpr (O := e2eAdapterOps ℓ decT encT)
              (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
                (e2eBhAdapterCodec S ℓ).Q]) (.var .zero)).eval
              (.cons (keyIndQenc (.roQuery sec)) (.cons (.inl (keyIndQenc (.roQuery sec)))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inl (.inl (keyIndQenc (.roQuery sec)))) .nil)))) = true := rfl
          simp only [hIsRo, ↓reduceIte, bind_assoc, pure_bind, bind_map_left,
            simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, keyIndRdec_keyIndRenc, hKiRun]
          refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨kr, σH'⟩ hm => ?_
          have hSub : HndlTrackInv C K b qStart usedOn usedStart s_ad σH' := by
            split_ifs at hm
            · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact hInv
            · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact hInv
            · simp only [support_map, Set.mem_image] at hm
              obtain ⟨⟨kr2, st2⟩, hki, hEq⟩ := hm; cases hEq
              exact { hInv with mirror_ki := mirrorKiInv_bhBaseMirror hKi hInv.mirror_ki (.roQuery sec) kr2 hki }
          exact ih kr hSub hOnLe (hOn' kr) hSLe (hCtl' kr)
        · have hOn1 : bhIsNonRoQuery (S := S) (ℓ := ℓ) (.inr (.inl (.inl kq))) = true := by
            cases kq with | roQuery sec => exact absurd ⟨sec, rfl⟩ hRo | _ => rfl
          have hqOn' := hqOn; rw [OracleComp.isQueryBoundP_query_bind_iff] at hqOn'
          have hm1 : 1 ≤ mOn := hqOn'.1.resolve_left (not_not.mpr hOn1)
          have hOn' := isQueryBoundP_step_of_true hqOn hOn1
          have hRoF : (isRoQueryExpr (O := e2eAdapterOps ℓ decT encT)
              (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
                (e2eBhAdapterCodec S ℓ).Q]) (.var .zero)).eval
              (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inl (.inl (keyIndQenc kq))) .nil)))) = false := by
            cases kq with | roQuery sec => exact absurd ⟨sec, rfl⟩ hRo | _ => rfl
          simp only [hRoF, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
            bind_map_left, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            keyIndRdec_keyIndRenc, hKiRun]
          refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨kr, σH'⟩ hm => ?_
          have hSub : HndlTrackInv C K b qStart (usedOn + 1) usedStart
              (s_ad.1, (s_ad.2.1, bhBaseMirror s_ad.2.2 kq kr)) σH' := by
            have hNoneSame : bhBaseMirror s_ad.2.2 kq .noneResp = s_ad.2.2 := by cases kq <;> rfl
            have hLensSucc : σH.1.toModelDriverBase.prins.length ≤ usedOn + 1 ∧
                σH.1.toModelDriverBase.bundles.length ≤ usedOn + 1 ∧
                σH.1.toModelDriverBase.opks.length ≤ usedOn + 1 ∧
                σH.1.toModelDriverBase.sends.length ≤ usedOn + 1 :=
              ⟨by have := hInv.lens_le.1; omega, by have := hInv.lens_le.2.1; omega,
               by have := hInv.lens_le.2.2.1; omega, by have := hInv.lens_le.2.2.2; omega⟩
            split_ifs at hm
            · simp at hm; obtain ⟨rfl, rfl⟩ := hm; rw [hNoneSame]; exact { hInv with lens_le := hLensSucc }
            · simp at hm; obtain ⟨rfl, rfl⟩ := hm; rw [hNoneSame]; exact { hInv with lens_le := hLensSucc }
            · simp only [support_map, Set.mem_image] at hm
              obtain ⟨⟨kr2, st2⟩, hki, hEq⟩ := hm; cases hEq
              have hB : (bhBaseMirror σH.1.toModelDriverBase kq kr2).prins.length ≤ σH.1.toModelDriverBase.prins.length + 1 ∧
                  (bhBaseMirror σH.1.toModelDriverBase kq kr2).bundles.length ≤ σH.1.toModelDriverBase.bundles.length + 1 ∧
                  (bhBaseMirror σH.1.toModelDriverBase kq kr2).opks.length ≤ σH.1.toModelDriverBase.opks.length + 1 ∧
                  (bhBaseMirror σH.1.toModelDriverBase kq kr2).sends.length ≤ σH.1.toModelDriverBase.sends.length + 1 := by
                cases kq <;> cases kr2 <;> simp [bhBaseMirror]
              have hMirEq : (bhE2EMirror { σH.1 with st := st2 } kq kr2).toModelDriverBase =
                  bhBaseMirror σH.1.toModelDriverBase kq kr2 := by cases kq <;> cases kr2 <;> rfl
              have hInstEq : (bhE2EMirror { σH.1 with st := st2 } kq kr2).insts = σH.1.insts := by
                cases kq <;> cases kr2 <;> rfl
              have hStEq' : (bhE2EMirror { σH.1 with st := st2 } kq kr2).st = st2 := by
                cases kq <;> cases kr2 <;> rfl
              exact ⟨hInv.no_ack, by rw [hMirEq, hInv.drv_eq],
                by rw [hStEq']; exact mirrorKiInv_bhBaseMirror hKi hInv.mirror_ki kq kr2 hki,
                fun d hd => hInv.no_whisp d (hInstEq ▸ hd), fun d hd => hInv.reach d (hInstEq ▸ hd),
                ⟨by rw [hMirEq]; have := hInv.lens_le.1; omega,
                 by rw [hMirEq]; have := hInv.lens_le.2.1; omega,
                 by rw [hMirEq]; have := hInv.lens_le.2.2.1; omega,
                 by rw [hMirEq]; have := hInv.lens_le.2.2.2; omega⟩,
                by rw [hInstEq]; exact hInv.insts_le, fun j hj => hInv.s_none_ge j (hInstEq ▸ hj)⟩
          obtain ⟨hM1, hM2, hM3, hM4⟩ := hSub.mirror_bounds (by omega)
          have hSubEq := hSub.drv_eq; dsimp only at hSubEq
          rw [← hSubEq, hInv.drv_eq] at hM1 hM2 hM3 hM4
          have hStepM :
              (stepBaseMirrorHop1Expr S b (decT := decT) (encT := encT)
                (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S),
                  cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
                (.snd (.snd .v3)) .v1 .v0).eval
                (.cons (keyIndRenc kr) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
                  (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                    (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) =
              drvMirrorToV (ℓ := ℓ) (bhBaseMirror σH.1.toModelDriverBase kq kr) := by
            refine (eval_stepBaseMirrorHop1Expr_eq b _ _ _ σH.1.toModelDriverBase _
              (by dsimp [Expr.eval, env_get_zero, env_get_succ, Expr.v3, cliAdapterStateToV]; exact congrArg _ hInv.drv_eq)
              ?_ ?_ ?_ ?_).trans (by simp [Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1,
                keyIndQdec_keyIndQenc, keyIndRdec_keyIndRenc])
            all_goals simpa [Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1,
              keyIndQdec_keyIndQenc, keyIndRdec_keyIndRenc] using
              (by first | exact hM1 | exact hM2 | exact hM3 | exact hM4)
          have hStEq :
              ((cliAdapterStateToV (ℓ := ℓ) s_ad).1,
                ((cliAdapterStateToV (ℓ := ℓ) s_ad).2.1,
                  drvMirrorToV (ℓ := ℓ) (bhBaseMirror σH.1.toModelDriverBase kq kr))) =
              cliAdapterStateToV (ℓ := ℓ)
                (s_ad.1, (s_ad.2.1, (bhShallowStepMirrorGuard (.inl (s_ad.2.2, kq, kr))).1)) := by
            simp [cliAdapterStateToV, bhShallowStepMirrorGuard, hInv.drv_eq]
          dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v3] at hStepM ⊢
          rw [hStepM, hStEq]
          exact ih kr (usedOn := usedOn + 1) (mOn := mOn - 1) hSub (by omega) (hOn' kr) hSLe (hCtl' kr)
      · cases cq with
        | startDR sid =>
          have hOn' := isQueryBoundP_step_of_false hqOn (by simp [bhIsNonRoQuery])
          have hqCtl' := hqCtl; rw [OracleComp.isQueryBoundP_query_bind_iff] at hqCtl'
          have hmS : 1 ≤ mStart := hqCtl'.1.resolve_left (not_not.mpr rfl)
          have hCtl' := isQueryBoundP_step_of_true hqCtl rfl
          obtain ⟨hM1, hM2, hM3, hM4⟩ := hInv.mirror_bounds (by omega)
          have hCtlRun :
              (simulateQ drvImpl
                (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inr (.startDR sid))))))).run σH =
              bhE2ELocalStartSessionTracked T.init ki C K (some σH.1.b) σH sid := by
            simp only [drvImpl, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, bhE2EHndlDrvImplWithSessionTracked, StateT.run_bind, StateT.run_get,
              StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
          have hCtlHead : (adImpl (.inr (.inl (.inr (.startDR sid))))).run (cliAdapterStateToV (ℓ := ℓ) s_ad) =
              ((cliAdapterKiOrCtlArmHop1 S ℓ b decT encT).eval
                  (.cons (.inr (sidV sid))
                    (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                      (.cons (.inl (.inr (sidV sid))) .nil))) >>=
                fun rs => pure ((e2eBhAdapterCodec S ℓ).rdec (.inl (.inr (.startDR sid))) rs.1, rs.2)) := rfl
          have hCtlRef : (bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inl (.inr (.startDR sid))))).run s_ad =
              bhShallowAdapterGameStep (.inl (.inr (.startDR sid))) s_ad := rfl
          rw [hCtlHead, hCtlRef]
          dsimp only [cliAdapterKiOrCtlArmHop1, cliQuery, bhShallowAdapterGameStep, bhShallowQueryTarget,
            e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface, e2eAdapterIface, bhCtlUnStart,
            Comp.eval, Expr.eval, env_get_zero, env_get_succ,
            Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
          rw [sidOfV_sidV]
          simp only [bind_assoc, pure_bind, bind_map_left, simulateQ_bind,
            simulateQ_pure, StateT.run_bind, StateT.run_pure, hCtlRun]
          refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨optIdx, σH'⟩ hout => ?_
          obtain ⟨hBase', hNW', hReach', hNoneLen, hSomeLen, hStMono⟩ :=
            bhE2ELocalStartSessionTracked_props T.init hKi C K (some σH.1.b) hInv.no_whisp hInv.reach sid hout
          dsimp only at hBase' hNW' hReach' hNoneLen hSomeLen hStMono
          have hSameAd : ∀ (res : Option ℕ), σH'.1.insts.length ≤ σH.1.insts.length + 1 →
              σH.1.insts.length ≤ σH'.1.insts.length →
              HndlTrackInv C K b qStart usedOn (usedStart + 1) s_ad σH' := fun _ hle1 hge1 =>
            ⟨hInv.no_ack, by rw [hBase']; exact hInv.drv_eq,
             mirrorKiInv_mono hInv.mirror_ki hStMono, hNW', hReach',
             by rw [hBase']; exact hInv.lens_le,
             by have := hInv.insts_le; omega, fun j hj => hInv.s_none_ge j (by omega)⟩
          cases optIdx with
          | none =>
              dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v3]
              simp only [pure_bind, simulateQ_pure, StateT.run_pure]
              have hlen := hNoneLen rfl
              exact ih none (usedStart := usedStart + 1) (mStart := mStart - 1)
                (hSameAd none (by omega) (by omega)) hOnLe (hOn' none) (by omega) (hCtl' none)
          | some idx =>
              have hGrd :
                  (guardPromoteHop1Expr S b (decT := decT) (encT := encT)
                    (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S),
                      cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
                    (.snd (.snd .v4)) .v2).eval
                    (.cons idx (.cons (some idx) (.cons (sidV sid) (.cons (.inr (sidV sid))
                      (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                        (.cons (.inl (.inr (sidV sid))) .nil)))))) =
                  ((bhShallowStepMirrorGuard (.inr (s_ad.2.2, sid))).2).map (instMetaToV (ℓ := ℓ)) := by
                rw [eval_guardPromoteHop1Expr_eq b _ _ σH.1.toModelDriverBase _
                  (by dsimp [Expr.eval, env_get_zero, env_get_succ, Expr.v4, cliAdapterStateToV]; exact congrArg _ hInv.drv_eq)
                  hM1 hM2 hM3 hM4]
                dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v2]
                rw [sidOfV_sidV, hInv.drv_eq]
              dsimp only [Comp.eval, Expr.v4, Expr.v2] at hGrd ⊢; rw [hGrd]
              obtain ⟨hIdxEq, hLenEq⟩ := hSomeLen idx rfl
              cases hOpt : (bhShallowStepMirrorGuard (.inr (s_ad.2.2, sid))).2 with
              | none =>
                  dsimp only [Option.map, Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v4]
                  simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                  exact ih (some idx) (usedStart := usedStart + 1) (mStart := mStart - 1)
                    (hSameAd (some idx) (by omega) (by omega)) hOnLe (hOn' (some idx)) (by omega) (hCtl' (some idx))
              | some inst =>
                  dsimp only [Option.map, Comp.eval, Expr.eval, env_get_zero, env_get_succ,
                    Expr.v0, Expr.v1, Expr.v5]
                  simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                  have hInstAck : inst.aliceAcked = false := by
                    dsimp only [bhShallowStepMirrorGuard] at hOpt
                    split at hOpt; · cases hOpt
                    · split at hOpt; · cases hOpt
                      · split_ifs at hOpt; cases hOpt; rfl
                  have hSub : HndlTrackInv C K b qStart usedOn (usedStart + 1)
                      ((fun j => if j = idx then some inst else s_ad.1 j), s_ad.2) σH' :=
                    ⟨fun k inst0 hk => by
                       dsimp only at hk; split_ifs at hk
                       · cases hk; exact hInstAck
                       · exact hInv.no_ack k inst0 hk,
                     by rw [hBase']; exact hInv.drv_eq,
                     mirrorKiInv_mono hInv.mirror_ki hStMono, hNW', hReach',
                     by rw [hBase']; exact hInv.lens_le,
                     by rw [hLenEq]; have := hInv.insts_le; omega,
                     fun j hj => by
                       have hne : j ≠ idx := by omega
                       simp [hne, hInv.s_none_ge j (by omega)]⟩
                  refine (congrArg (fun st => (simulateQ drvImpl ((simulateQ adImpl (mx (some idx))).run st)).run σH') ?_).trans
                    (ih (some idx) (usedStart := usedStart + 1) (mStart := mStart - 1)
                      hSub hOnLe (hOn' (some idx)) (by omega) (hCtl' (some idx)))
                  simp only [cliAdapterStateToV]
                  apply congrArg (fun f => (f, s_ad.2.1, drvMirrorToV (ℓ := ℓ) s_ad.2.2))
                  funext j; by_cases hji : j = idx <;> simp [hji]
      · have hOn' := isQueryBoundP_step_of_false hqOn (by simp [bhIsNonRoQuery])
        have hCtl' := isQueryBoundP_step_of_false hqCtl (by simp [bhIsCtlQuery])
        have hRefEq :
            (simulateQ drvImpl ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i, sq⟩))).run s_ad)).run σH =
            EvalArmHndlRef drvImpl (.inr ⟨i, sq⟩) (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) s_ad) σH := rfl
        by_cases hlt : i < qStart
        · have hCoup :
              HndlStepCoupled C K b qStart usedOn usedStart
                (EvalArmHndlHon drvImpl (.inr ⟨i, sq⟩)
                  ((cliAdapterSmDispatch S ℓ decT encT).eval
                    (.cons (i, smQBin sq) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                      (.cons (.inr (i, smQBin sq)) .nil)))) σH)
                (EvalArmHndlRef drvImpl (.inr ⟨i, sq⟩)
                  (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) s_ad) σH) := by
            rcases sq with (((⟨p, m, optR⟩ | ⟨p, m0, m1, optR⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
            · exact bhE2EHndl_step_tr hInv i p m optR
            · exact bhE2EHndl_step_ch hInv i p m0 m1 optR
            · exact bhE2EHndl_step_dl hInv i p c
            · exact bhE2EHndl_step_ij hInv i p c
            · exact bhE2EHndl_step_cr hInv i p
          have hHonEq :
              (simulateQ drvImpl ((adImpl (.inr (.inr ⟨i, sq⟩))).run (cliAdapterStateToV (ℓ := ℓ) s_ad))).run σH =
              EvalArmHndlHon drvImpl (.inr ⟨i, sq⟩)
                ((cliAdapterSmDispatch S ℓ decT encT).eval
                  (.cons (i, smQBin sq) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                    (.cons (.inr (i, smQBin sq)) .nil)))) σH := by
            unfold EvalArmHndlHon
            dsimp only [adImpl, handlerImpl, cliAdapterHop1Handle, e2eBhAdapterCodec,
              e2eAdapterCodec, Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1]
            simp only [hlt, decide_true, ↓reduceIte, StateT.run_mk]
          rw [hHonEq, hRefEq, hCoup.1, bind_map_left]
          exact probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨u, s_ad'⟩, σH'⟩ hout =>
            ih u (hCoup.2 _ hout) hOnLe (hOn' u) hSLe (hCtl' u)
        · have hiGe : σH.1.insts.length ≤ i := by have := hInv.insts_le; omega
          have hRefOor := lbh_sm_out_of_range (T := T) (P := P) (ki := ki) (C := C) (K := K)
            (qep := qep) (decT := decT) (encT := encT)
            (hInv.s_none_ge i hiGe) (List.getElem?_eq_none hiGe) sq
          have hHonOor :
              (simulateQ drvImpl ((adImpl (.inr (.inr ⟨i, sq⟩))).run (cliAdapterStateToV (ℓ := ℓ) s_ad))).run σH =
              pure (((e2eBhAdapterCodec S ℓ).rdec (.inr ⟨i, sq⟩) (.inr (none, (none, none))),
                cliAdapterStateToV (ℓ := ℓ) s_ad), σH) := by
            dsimp only [adImpl, handlerImpl, cliAdapterHop1Handle, adapterNoneSmRespExpr,
              e2eBhAdapterCodec, e2eAdapterCodec, Comp.eval, Expr.eval,
              env_get_zero, env_get_succ, Expr.v0, Expr.v1]
            simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_mk,
              pure_bind, simulateQ_pure, StateT.run_pure]
          rw [hHonOor, hRefEq, hRefOor, pure_bind, pure_bind]
          simpa using ih _ hInv hOnLe (hOn' _) hSLe (hCtl' _)

/-- **Exact `bhE2EHndlExpWithKiSessionTracked` equality between `cliAdapterHop1Atomic` and `L_bh`**
on any `A` satisfying `CliGameAdversaryPerInstanceBounded A b qStart qs` (in particular
`guardPostCorrCli A`), for any `KiFreshKeys S ki`. -/
theorem bhE2EHndlExpWithKiSessionTracked_cliAdapterHop1Atomic_eq_L_bh {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : Setup) (P : Primitives)
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT
        ((cliAdapterHop1Atomic S ℓ b qStart decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) =
      bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) := by
  rw [cliAdapterHop1Atomic_eval_eq]
  let B := cliGameAdversaryReassoc A
  have hLift : ∀ {P1 : (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)).Domain → Prop}
      [DecidablePred P1] {P2 : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain → Prop}
      [DecidablePred P2] {k : ℕ}
      (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) Bool),
      (∀ q, P2 (match q with
        | .inl (.inl (.inl n)) => .inl n
        | .inl (.inl (.inr kq)) => .inr (.inl (.inl kq))
        | .inl (.inr cq) => .inr (.inl (.inr cq))
        | .inr dq => .inr (.inr dq)) → P1 q) →
      oa.IsQueryBoundP P1 k → (cliGameAdversaryReassoc ⟨oa⟩).IsQueryBoundP P2 k := by
    intro P1 _ P2 _ k oa hImp hB
    unfold cliGameAdversaryReassoc
    induction oa using OracleComp.inductionOn generalizing k with
    | pure _ => simp
    | query_bind q mx ih =>
        rw [OracleComp.isQueryBoundP_query_bind_iff] at hB
        have hStep : ∀ (q1 : (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)).Domain)
            (q2 : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain)
            (f : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Range q2 →
              OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool),
            (P2 q2 → P1 q1) → (¬ P1 q1 ∨ 0 < k) →
            (∀ r, (f r).IsQueryBoundP P2 (if P1 q1 then k - 1 else k)) →
            (query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) q2 >>= f).IsQueryBoundP P2 k := by
          intro q1 q2 f hI h1 h2; rw [isQueryBoundP_query_bind_iff']
          constructor
          · by_cases hp : P2 q2
            · exact Or.inr (h1.resolve_left (not_not.mpr (hI hp)))
            · exact Or.inl hp
          · intro r
            by_cases hp : P2 q2
            · simp only [hp, ↓reduceIte]; simpa [hI hp] using h2 r
            · simp only [hp, ↓reduceIte]
              by_cases hp1 : P1 q1
              · have hsub := h2 r; simp only [hp1, ↓reduceIte] at hsub
                exact hsub.mono (Nat.sub_le _ _)
              · simpa [hp1] using h2 r
        have hI := hImp q
        rcases q with ((n | kq) | cq) | dq <;>
          (simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
             OracleQuery.cont_query, id_map];
           exact hStep _ _ _ hI hB.1 (fun r => ih r (hB.2 r)))
  have hOnRe : B.IsQueryBoundP (fun q => bhIsNonRoQuery q = true) (M_on b) := by
    by_cases hle : b.q_on ≤ b.q_total
    · rw [show M_on b = b.q_on from Nat.min_eq_left hle]
      refine hLift A.run (fun q hq => ?_) hA.1.2.2.2.2.1
      rcases q with ((_ | kq) | _) | _ <;> simp [bhIsNonRoQuery] at hq ⊢; cases kq <;> simp at hq ⊢
    · rw [show M_on b = b.q_total from Nat.min_eq_right (Nat.le_of_not_ge hle)]
      refine hLift A.run (fun q hq => ?_) hA.1.2.2.2.1
      rcases q with ((_ | kq) | _) | _ <;> simp [bhIsNonRoQuery] at hq ⊢
  have hCtlRe : B.IsQueryBoundP (fun q => bhIsCtlQuery q = true) qStart :=
    hLift A.run (fun q hq => by rcases q with ((_ | _) | _) | _ <;> simp [bhIsCtlQuery] at hq ⊢) hA.2.1
  have hHopEval :
      (cliAdapterHop1Prog S ℓ b qStart decT encT).eval (fun _ => B) () =
        Prod.fst <$>
          ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ)
            (I := e2eBhAdapterIface S ℓ) (cliAdapterHop1Handle S ℓ b qStart decT encT)) B).run
            (cliAdapterStateToV (ℓ := ℓ) (cliAdapterInitState S))) := by
    dsimp [CostedReduction.eval, CostedReduction.impl, cliAdapterHop1Prog, cliToModelAdapterProg,
      Comp.eval, Expr.eval, Env.get, cliAdapterInitState, cliAdapterStateToV, drvMirrorToV]
    simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl
  have hRefEval :
      (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval (fun _ => B) () =
        Prod.fst <$> ((simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512)) B).run (cliAdapterInitState S)) := by
    dsimp [CryptoVerification.E2E.BhShallowRed.eval, L_bh]
    simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  unfold bhE2EHndlExpWithKiSessionTracked
  refine bind_congr fun bBit => ?_
  have hInitInv : HndlTrackInv (τ := τ) (ℓ := ℓ) C K b qStart 0 0 (cliAdapterInitState S)
      ({ b := bBit, st := KeyIndState.empty S secb }, []) :=
    ⟨(fun _ _ h => nomatch h), rfl, mirrorKiInv_empty _, (fun _ hd => nomatch hd),
     (fun _ hd => nomatch hd), ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl, (fun _ _ => rfl)⟩
  have hSim := simulateQ_hndl_hop1_eq_L_bh T P hKi C K qep b qStart decT encT B
    hInitInv (Nat.zero_add _).le hOnRe (Nat.zero_add _).le hCtlRe
  rw [hHopEval, hRefEval]
  simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, hSim, bind_assoc, pure_bind]

/-- Specialization of `bhE2EHndlExpWithKiSessionTracked_cliAdapterHop1Atomic_eq_L_bh` to
`cliDslBA_hop1` and `pqxdhKeyIndImpl1KeyHndl` on `guardPostCorrCli A`. -/
theorem bhE2EHndlExpWithKiSessionTracked_cliDslBA_hop1_eq_L_bh {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : Setup) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    bhE2EHndlExpWithKiSessionTracked T secb S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep
        x25519DecT x25519EncT (cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)) =
      bhE2EHndlExpWithKiSessionTracked T secb S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep
        x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()) :=
  bhE2EHndlExpWithKiSessionTracked_cliAdapterHop1Atomic_eq_L_bh T secb S P
    (kiFreshKeys_pqxdhKeyIndImpl1KeyHndl S P) C K qep x25519DecT x25519EncT b qStart qs
    (guardPostCorrCli A) (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA)

/-- **Direct Lemma-4 HNDL refinement at `cliDslBA_hop1` (with excused aborts and real FS):**
plugs `bhE2EHndlExpWithKiSessionTracked_cliDslBA_hop1_eq_L_bh` into
`AdapterRefinement.cliRun_hndl_refines_model_excused`. -/
theorem cliRun_hndl_refines_model_cliDslBA_hop1_excused
    (S : Setup) (ℓ : ℕ) (exc : Inputs → Prop) (run : CliRun) (X : UnreachedPqxdhPrimitives)
    (W : PEParams) (hCli : CliSpecPqxdhOrExcusedAbort exc run X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (Dh : DHFun (BitVec 256) X25519Pt) (encPt : X25519Pt → Bytes)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes)
    (hX : CryptoGames.Ratchet.LibsignalInst.X25519RealizesDh W.C Dh encPt x25519EncT)
    (hdec : ∀ T, x25519DecT (x25519EncT T) = some T)
    (hdum : ∀ T, x25519EncT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs) :
    let P := modelPrims X W
    let B_A := cliDslBA_hop1 S ℓ b_bud qStart (guardPostCorrCli A)
    CliPqxdhHndlAdvantage S run X W ℓ qep x25519DecT x25519EncT A ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep x25519DecT x25519EncT B_A].boolBias +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndl S run X W ℓ qep x25519DecT x25519EncT A +
        2 * CliPqxdhHndlFlagProb S run X W ℓ qep x25519DecT x25519EncT A
          (CliPqxdhExcusedAbort exc run W) := by
  intro P B_A
  have hRef := cliRun_hndl_refines_model_excused S ℓ exc run X W hCli hK_tot hP δ_kem hKemBin
    Dh encPt x25519EncT x25519DecT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs A hA
  have hEq := bhE2EHndlExpWithKiSessionTracked_cliDslBA_hop1_eq_L_bh
    (kemFailCoreTracker W.C.F W.Q.K) true S P W.C W.Q.K qep b_bud qStart qs A hA
  dsimp only [P, B_A] at hEq ⊢; rw [hEq]; exact hRef

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlAdapterEq
