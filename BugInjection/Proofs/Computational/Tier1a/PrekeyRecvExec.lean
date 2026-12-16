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
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionEncode1
public import LibsignalBinary.Proofs.Protocol.SessionRecord1
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.Stores1
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainDeps
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import BugInjection.Proofs.Computational.Tier1a.KyberFacts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Zero-Excuse Live-ELF PreKey Receive Driver (`PrekeyRecvExec`)

Image-free (`0` `GeneratedLean.BugInjectionMutant*`, `0` `Symbolic.*`, `0`
`SampleNttExcuseCtx`) whole-process `.gib2` `recv` PreKey execution driver
serving all 8 Tier 1a PreKey receive bugs: `Bug03`, `SmallSubgroup`, `Bug31`,
`Bug02`, `Bug19`, `Bug22`, `Bug33`, and `WeakState`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.Mallocng
open CryptoGames.HMAC CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SignalSession
open LibsignalBinary.Proofs.LinkBase LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Wire.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
open LibsignalBinary.Proofs.Cli.Coins LibsignalBinary.Proofs.Cli.ExtDepsPlacement
open LibsignalBinary.Proofs.Cli.ExtDepsTypes LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr LibsignalBinary.Proofs.Cli.StoresSpecs
open LibsignalBinary.Proofs.Cli.Stores1 LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
open LibsignalBinary.Proofs.Cli.RatchetDefs LibsignalBinary.Proofs.Cli.MainRunDefs
open LibsignalBinary.Proofs.Cli.MainExecDefs LibsignalBinary.Proofs.Cli.MainExecStartup2
open LibsignalBinary.Proofs.Cli.MainExecStartup LibsignalBinary.Proofs.Cli.MainDeps
open LibsignalBinary.Proofs.Cli.MainBridge2 LibsignalBinary.Proofs.Cli.MainBridge8
open LibsignalBinary.Proofs.Cli.AddressParamDefs LibsignalBinary.Proofs.Cli.LinkBudgets
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 LibsignalBinary.Proofs.Cli.LinkExtProtocol
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
open BugInjection.Proofs.Computational.Tier1b.MutantStartup
open BugInjection.Proofs.Computational.Tier1a.FastPEParams
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec
open BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem

/-! ## 1. Bundled Startup Environment & Certified `SpqrRecvNoHdrDom` Checker -/

/-- Bundled `.gib2` startup parameters shared by internal receive-driver and
`CliExtProtocol` helpers across `PrekeyRecv*`, `WhisperRecvExec`, and `WeakStateLeaf`. -/
structure RecvEnv where
  pl : LinkPlacement
  entryAddr : BitVec 64
  phdrAddr : BitVec 64
  tdataVaddr : BitVec 64
  sp0 : BitVec 64
  phnum : Nat
  phdrBytes : List (BitVec 8)
  tdataBytes : List (BitVec 8)
  LoadedCtx : SepProp
  inp : Inputs
  Q : Outcome → Prop
  γ : GName
  lseFlag : BitVec 8
  featWord : BitVec 64
  hfull : LibsignalCliFullPlacement pl entryAddr
  loadedPers : SepPersistent LoadedCtx := by infer_instance

instance (e : RecvEnv) : SepPersistent e.LoadedCtx := e.loadedPers

abbrev RecvEnv.hpl (e : RecvEnv) := cliStartupPlacement_of_full e.hfull
abbrev RecvEnv.onExit (e : RecvEnv) : ProcessOutcome → Prop :=
  fun out => ∃ o, e.Q o ∧ OutcomeMatchesProcess o out
abbrev RecvEnv.tp (e : RecvEnv) : BitVec 64 :=
  copyTlsTp8 (e.pl.atomAddr builtin_tlsAtom.id)
abbrev RecvEnv.m (e : RecvEnv) :=
  cliMkMallocngGib2 e.hpl e.sp0 e.inp e.Q e.phdrAddr e.phnum e.γ
abbrev RecvEnv.mRaw (e : RecvEnv) :=
  cliMkMallocngGib2Raw e.hpl e.sp0 e.inp e.Q e.phdrAddr e.phnum e.γ
abbrev RecvEnv.mainCtx (e : RecvEnv) : SepProp :=
  CliMainStartupCtx e.m (e.LoadedCtx ∗ emp) e.sp0 e.inp e.phdrAddr
    e.entryAddr e.tp e.phnum e.lseFlag e.featWord
abbrev RecvEnv.abortTidEnv (e : RecvEnv) :=
  CliAbortTidEnv e.pl e.Q e.tp e.tdataBytes
abbrev RecvEnv.abortPre (e : RecvEnv) : SepProp :=
  CliAbortPre e.abortTidEnv

theorem RecvEnv.toLoaded (e : RecvEnv) {P : SepProp} (h : e.LoadedCtx ⊢ P) :
    e.mainCtx ⊢ P :=
  Entails.trans (by unfold RecvEnv.mainCtx CliMainStartupCtx; sep_cancel) h

theorem RecvEnv.toMCtx (e : RecvEnv) : e.mainCtx ⊢ e.m.Ctx := by
  unfold RecvEnv.mainCtx CliMainStartupCtx; sep_cancel

theorem RecvEnv.toMaxLogOff (e : RecvEnv) : e.mainCtx ⊢ MaxLogOffCtx e.pl := by
  unfold RecvEnv.mainCtx CliMainStartupCtx; sep_cancel

theorem RecvEnv.toLse (e : RecvEnv) :
    e.mainCtx ⊢ ptsToU8 (e.pl.symAddr "__aarch64_have_lse_atomics") .discarded e.lseFlag :=
  LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.mainCtx_to_lse e.hfull

theorem RecvEnv.toMRawCtx (e : RecvEnv) : e.mainCtx ⊢ e.mRaw.Ctx := by
  dsimp only [RecvEnv.mainCtx, CliMainStartupCtx, RecvEnv.m, cliMkMallocngGib2,
    RecvEnv.mRaw, LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]
  sep_cancel

/-- Parameterized boolean decision procedure for `SpqrRecvNoHdrDom`. -/
noncomputable def spqrRecvNoHdrDomBoolAux (F : ShaCompress) (K : MlKem)
    (stBs msgBs : List (BitVec 8)) : Bool :=
  !(recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic &&
  match msgPreamble msgBs, decodeState (spqrDeps F K) stBs with
  | .ok mp, .ok pre =>
    let curVer : BitVec 8 := (stateVersion pre).toU8
    (mp.version == curVer) && (curVer != 0#8) &&
    (match pre.versionNegotiation with
     | some vn => !(mp.version < vn.minVersion.truncate 8)
     | none => true) &&
    (match pre.inner with
     | none => true
     | some pb =>
       match States.from_pb spqrPolyApi (spqrAuthApi F) pb with
       | .ok (.noHeaderReceived _) => true
       | .error _ => true
       | _ => false)
  | _, _ => true

/-- Fast boolean decision procedure for `SpqrRecvNoHdrDom`. -/
noncomputable def spqrRecvNoHdrDomBool (stBs msgBs : List (BitVec 8)) : Bool :=
  spqrRecvNoHdrDomBoolAux sha256CompressFast mlkem768Hybrid stBs msgBs

theorem spqrRecvNoHdrDom_of_bool_true {stBs msgBs : List (BitVec 8)}
    (h : spqrRecvNoHdrDomBool stBs msgBs = true) :
    SpqrRecvNoHdrDom stBs msgBs := by
  unfold spqrRecvNoHdrDomBool at h
  rw [sha256CompressFast_eq, mlkem768Hybrid_eq] at h
  change spqrRecvNoHdrDomBoolAux realCrypto.F realPqxdhPrims.K stBs msgBs = true at h
  unfold spqrRecvNoHdrDomBoolAux at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases hmp : msgPreamble msgBs with
  | error _ => trivial
  | ok mp =>
    cases hdec : decodeState (spqrDeps realCrypto.F realPqxdhPrims.K) stBs with
    | error _ => trivial
    | ok pre =>
      rw [hmp, hdec] at h2; dsimp only at h2 ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
      rcases h2 with ⟨⟨⟨hver, hnz⟩, hmin⟩, hinner⟩
      refine ⟨hver, hnz, ?_, ?_⟩
      · cases hvn : pre.versionNegotiation with
        | none => trivial
        | some vn => rw [hvn] at hmin; simpa using hmin
      · cases hin : pre.inner with
        | none => trivial
        | some pb =>
          rw [hin] at hinner; dsimp only at hinner ⊢
          cases hfp : States.from_pb spqrPolyApi (spqrAuthApi realCrypto.F) pb with
          | error _ => trivial
          | ok st0 =>
            rw [hfp] at hinner
            cases st0 with | noHeaderReceived _ => trivial | _ => cases hinner

/-! ## 2. Vacuous `otr_encrypt_coins` & Receive-Only Ops / Stores / Budgets -/

/-- `CliStoresSpqrOps` for receive-only drivers (`otrPqrValid := False`,
preserving identical numeric `.gib2` budgets to `cliStoresSpqrOps`). -/
noncomputable def recvMutStoresSpqrOps : CliStoresSpqrOps :=
  { cliStoresSpqrOps with
    otrPqrValid := fun _ => False
    spqrSendTerminates := fun _ _ => False }

/-- `CliHrmModelOps` with only `decPrekeyDom`/`decPrekeyEval` active. -/
noncomputable def recvPrekeyOnlyHrmOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
        DirChanges × DirChanges × DirChanges))
    (hrmStack : Nat) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := decDom
  decPrekeyEval := decEval
  encDom := fun _ _ _ _ _ _ _ _ _ _ => False
  encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False
  decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  initPhys := handshakeInitPhys pops sops
  initSlots := handshakeInitSlots pops sops
  hrmPhys := fun n => Nat.max (handshakeDecPrekeyPhys pops sops n) (ratchetPhys pops sops n)
  hrmSlots := fun n => Nat.max (handshakeDecPrekeySlots pops sops n) (ratchetSlots pops sops n)
  hrmStack := hrmStack

/-- Vacuous `otr_encrypt_coins_ok` when `sops.otrPqrValid := fun _ => False`. -/
theorem vacuous_otr_encrypt_coins_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sops : CliStoresSpqrOps)
    (hv : ∀ pqr, ¬ sops.otrPqrValid pqr)
    (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8))
    (ao : SepProp) (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl realCrypto.F realPqxdhPrims.K sops.otrPqrValid
        sops.spqrSendTerminates m.Heap m.Block sr sfp ptp lap rap np dqp dqt
        otr pt ao sa_opt tape pa sa (sops.otrPhys pt.length)
        (sops.otrSlots pt.length) sops.otrStack sops.otrEncryptEval
        sops.otrSendPre) :=
  fun _ _ _ _ => Reaches.assert_pure (φ := False)
    (by dsimp only [otrEncryptCoinsSpec]
        exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
          ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
            (pure_elim fun h => pure_intro (hv _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))))
    False.elim

/-- Parameterized receive-only `CliExtStoresSpqr` + `CliMainRunLeafDeps` builder
abstracted over `session_record_serialize_ok`. -/
theorem cli_recv_stores_spqr_gen (e : RecvEnv)
    (hplFmt : CliRuntimeFmtPlacement e.pl) (hsyms : CliStoresTraitSymPlacement e.pl)
    (hrt : RuntimeSatisfiesModule e.pl) (hwire : WireSatisfiesModule e.pl)
    (hloaded_np : e.LoadedCtx ⊢
      CliNonProtocolLoaded e.pl e.phdrAddr e.tdataVaddr e.phdrBytes e.tdataBytes)
    (hloaded_dirPut : e.LoadedCtx ⊢ CliStoresDirPutCtx e.pl)
    (hloaded_prot : ProtocolCoreSubCtxs e.pl e.LoadedCtx)
    (hloaded_fmt : e.LoadedCtx ⊢ CliRuntimeFmtCtx e.pl)
    (hser_ok : ∀ sr recP dq prev curr pa sa,
      AbiCallOk e.onExit (e.pl.symAddr sessionRecordSerializeSym) e.mainCtx
        (sessionRecordSerializeSpec e.m recvMutStoresSpqrOps.sessEnc
          recvMutStoresSpqrOps.sessSerBounded sr recP dq prev curr pa sa
          cliSessCodecPhys cliSessCodecSlots))
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl) :
    CliExtStoresSpqr e.onExit e.pl e.mainCtx e.m realCrypto.F realPqxdhPrims.K
      pops recvMutStoresSpqrOps abortPre ∧
    CliMainRunLeafDeps e.onExit e.pl e.mainCtx e.m := by
  have hnp_ctx := e.toLoaded hloaded_np
  have hcli_ctx : e.mainCtx ⊢ CliAllLoadedCtx e.pl :=
    Entails.trans hnp_ctx (by unfold CliNonProtocolLoaded; sep_cancel)
  have hrt_ctx := nonProtocol_to_runtime hnp_ctx
  have hw_ctx := nonProtocol_to_wire hnp_ctx
  have hm_ctx := e.toMCtx
  have hioCtx : e.mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx e.pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
      (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpExt : LibsignalBinary.Proofs.Cli.ParseDefs.CliParseExtDeps e.onExit e.pl e.mainCtx e.m :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      wire := cli_protocolExtWire_of_nonProtocol e.hpl hrt hwire hloaded_np hloaded_prot.core
      decode_varint_slow_ok :=
        cli_decode_varint_slow_of_nonProtocol e.hpl hrt hwire hloaded_np hloaded_prot.core
      kem_pub_key_len_ok :=
        cli_kem_pub_key_len_of_nonProtocol e.hpl hrt hwire hloaded_np hloaded_prot.core
      service_id_parse_ok :=
        cli_service_id_parse_of_nonProtocol e.hpl hrt hwire hloaded_np hloaded_prot.core
      read_file_missing_ok := fun sr pp df dp ent pb =>
        LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp ent pb
          e.hpl.cliAll.io hioCtx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok e.m sr pp df dp ent pb ct pa sa
          e.hpl.cliAll.io hioCtx hm_ctx }
  have hsExt : CliStoresExtDeps e.onExit e.pl e.mainCtx e.m recvMutStoresSpqrOps.sessDec
      recvMutStoresSpqrOps.sessEnc recvMutStoresSpqrOps.sessDeserBounded
      recvMutStoresSpqrOps.sessSerBounded cliSessCodecPhys cliSessCodecSlots
      cliKeyCodecPhys cliKeyCodecSlots :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      read_file_missing_ok := hpExt.read_file_missing_ok
      read_file_existing_ok := hpExt.read_file_existing_ok
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol e.hpl hloaded_prot.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol e.hpl hwire hloaded_np hloaded_prot.core
      public_key_serialize_ok :=
        cli_public_key_serialize_of_nonProtocol e.hpl hrt hloaded_np hloaded_prot.core
      identity_key_pair_try_from_ok :=
        cli_identity_key_pair_try_from_of_nonProtocol e.hpl hrt hwire hloaded_np hloaded_prot
      session_record_deserialize_ok :=
        cli_session_record_deserialize_of_nonProtocol e.hpl hrt hwire hloaded_np hloaded_prot
      session_record_serialize_ok := hser_ok
      pre_key_record_deserialize_ok :=
        cli_pre_key_record_deserialize_of_nonProtocol e.hpl hrt hwire hloaded_np hloaded_prot }
  have hpath := fun s dP nP dqD dqN d n pa sa =>
    LibsignalBinary.Proofs.Cli.Parse.path_stores_ok e.m s dP nP dqD dqN d n pa sa
      e.hpl.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hrt_ctx hm_ctx
  have hintra := cliStoresIntraDeps_mk e.hpl.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
    (e.toLoaded hloaded_dirPut) hsExt hpath
    (fun s sP dq bs pa sa hne =>
      decode_kyber_pre_key_ok e.m e.hpl.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx)
        hpExt s sP dq bs pa sa hne)
  have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
    e.hpl.cliAll.stores hsyms (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hintra
    (storesPollStack_le e.m) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨?_, cliMainRunLeafDeps_mk e.hpl.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    e.hpl.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt hpath⟩
  exact
    { runtime := hrt, runtimeCtx := hrt_ctx, wire := hwire, wireCtx := hw_ctx
      decode_varint_slow_ok := hpExt.decode_varint_slow_ok
      protocol_addr_fmt_ok := by
        rw [hp_phys, hp_slots, hp_stk]
        exact cli_protocol_addr_fmt_of_nonProtocol e.hpl hplFmt hrt hloaded_np
          hloaded_fmt hloaded_prot.fmtPrimary
      fut_drop_noop_ok := hstores.fut_drop_noop_ok
      vt_load_session := hstores.vt_load_session, vt_store_session := hstores.vt_store_session
      vt_get_id_kp := hstores.vt_get_id_kp, vt_get_local_reg := hstores.vt_get_local_reg
      vt_save_identity := hstores.vt_save_identity, vt_is_trusted_id := hstores.vt_is_trusted_id
      vt_get_identity := hstores.vt_get_identity, vt_get_spk := hstores.vt_get_spk
      vt_get_opk := hstores.vt_get_opk, vt_remove_opk := hstores.vt_remove_opk
      vt_get_kpk := hstores.vt_get_kpk, vt_mark_kpk := hstores.vt_mark_kpk
      load_session_ok := hstores.load_session_ok, store_session_ok := hstores.store_session_ok
      get_id_kp_ok := hstores.get_id_kp_ok, get_local_reg_ok := hstores.get_local_reg_ok
      save_identity_ok := hstores.save_identity_ok, is_trusted_id_ok := hstores.is_trusted_id_ok
      get_identity_ok := hstores.get_identity_ok, get_spk_ok := hstores.get_spk_ok
      get_opk_ok := hstores.get_opk_ok, remove_opk_ok := hstores.remove_opk_ok
      get_kpk_ok := hstores.get_kpk_ok, mark_kpk_ok := hstores.mark_kpk_ok
      poll_load_session_ok := hstores.poll_load_session_ok
      poll_store_session_ok := hstores.poll_store_session_ok trivial
      poll_get_id_kp_ok := hstores.poll_get_id_kp_ok
      poll_get_local_reg_ok := hstores.poll_get_local_reg_ok
      poll_save_identity_ok := hstores.poll_save_identity_ok trivial
      poll_is_trusted_id_ok := hstores.poll_is_trusted_id_ok
      poll_get_identity_ok := hstores.poll_get_identity_ok
      poll_get_spk_ok := hstores.poll_get_spk_ok
      poll_get_opk_ok := hstores.poll_get_opk_ok
      poll_remove_opk_ok := hstores.poll_remove_opk_ok trivial
      poll_get_kpk_ok := hstores.poll_get_kpk_ok
      poll_mark_kpk_ok := hstores.poll_mark_kpk_ok trivial
      otr_encrypt_coins_ok := fun sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa _ =>
        vacuous_otr_encrypt_coins_ok e.m recvMutStoresSpqrOps (fun _ h => h)
          sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa
      otr_encrypt_coins_stuck := fun hf => False.elim (hexc_f hf)
      otr_encrypt_coins_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ hval => False.elim hval
      spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpan hterm =>
        False.elim (spqr_recv_noHdr_not_panic (hspqr_term ▸ hterm) hpan) }

/-- Builds receive-only `CliExtStoresSpqr` + `CliMainRunLeafDeps` with standard
`ProtocolSessionSerializeCtx`. -/
theorem cli_recv_stores_spqr_of_nonProtocol (e : RecvEnv)
    (hplFmt : CliRuntimeFmtPlacement e.pl) (hsyms : CliStoresTraitSymPlacement e.pl)
    (hrt : RuntimeSatisfiesModule e.pl) (hwire : WireSatisfiesModule e.pl)
    (hloaded_np : e.LoadedCtx ⊢
      CliNonProtocolLoaded e.pl e.phdrAddr e.tdataVaddr e.phdrBytes e.tdataBytes)
    (hloaded_dirPut : e.LoadedCtx ⊢ CliStoresDirPutCtx e.pl)
    (hloaded_prot : ProtocolCoreSubCtxs e.pl e.LoadedCtx)
    (hloaded_ser : e.LoadedCtx ⊢ ProtocolSessionSerializeCtx e.pl)
    (hloaded_fmt : e.LoadedCtx ⊢ CliRuntimeFmtCtx e.pl)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl) :
    CliExtStoresSpqr e.onExit e.pl e.mainCtx e.m realCrypto.F realPqxdhPrims.K
      pops recvMutStoresSpqrOps abortPre ∧
    CliMainRunLeafDeps e.onExit e.pl e.mainCtx e.m :=
  cli_recv_stores_spqr_gen e hplFmt hsyms hrt hwire hloaded_np hloaded_dirPut
    hloaded_prot hloaded_fmt
    (cli_session_record_serialize_of_nonProtocol e.hpl hrt hwire hloaded_np
      hloaded_prot hloaded_ser)
    pops abortPre hexc_f hspqr_term hp_phys hp_slots hp_stk

/-- Shared `.gib2` phys/slots/stack budget obligations for standard receive `hops`. -/
theorem cli_recv_default_budgets (pops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (stdinLen : Nat)
    (hiP : hops.initPhys = handshakeInitPhys pops recvMutStoresSpqrOps)
    (hiS : hops.initSlots = handshakeInitSlots pops recvMutStoresSpqrOps)
    (hhP : hops.hrmPhys = fun n =>
      Nat.max (handshakeDecPrekeyPhys pops recvMutStoresSpqrOps n)
        (ratchetPhys pops recvMutStoresSpqrOps n))
    (hhS : hops.hrmSlots = fun n =>
      Nat.max (handshakeDecPrekeySlots pops recvMutStoresSpqrOps n)
        (ratchetSlots pops recvMutStoresSpqrOps n))
    (hhStk : hops.hrmStack = hrmStackMax pops recvMutStoresSpqrOps)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots)
    (hp_stk : pops.callStack = cliProtocolOps.callStack)
    (hp_cmP : pops.consumeMkPhys = cliProtocolOps.consumeMkPhys)
    (hp_cmS : pops.consumeMkSlots = cliProtocolOps.consumeMkSlots)
    (hp_srP : pops.spqrRecvPhys = cliProtocolOps.spqrRecvPhys)
    (hp_srS : pops.spqrRecvSlots = cliProtocolOps.spqrRecvSlots)
    (hp_tfP : pops.tryFromPhys = cliProtocolOps.tryFromPhys)
    (hp_tfS : pops.tryFromSlots = cliProtocolOps.tryFromSlots) :
    mainValidPhys (cliRunPhys pops hops) stdinLen ≤ 2 ^ 30 ∧
    mainValidSlots (cliRunSlots pops hops) stdinLen ≤ 130800 ∧
    143152 + pops.callStack + hops.hrmStack ≤ 6283264 := by
  have hphys_eq : cliRunPhys pops hops = cliRunPhys cliProtocolOps
      (defaultHrmModelOps cliProtocolOps cliStoresSpqrOps
        (hrmStackMax cliProtocolOps cliStoresSpqrOps)) := by
    funext n
    unfold cliRunPhys cliRunInitPhys cliRunSendPhys cliRunRecvPhys
    rw [hiP, hhP]
    unfold defaultHrmModelOps concreteHrmModelOps handshakeInitPhys
      handshakeDecPrekeyPhys ratchetPhys
    dsimp only [recvMutStoresSpqrOps]; rw [hp_phys, hp_cmP, hp_srP, hp_tfP]
  have hslots_eq : cliRunSlots pops hops = cliRunSlots cliProtocolOps
      (defaultHrmModelOps cliProtocolOps cliStoresSpqrOps
        (hrmStackMax cliProtocolOps cliStoresSpqrOps)) := by
    funext n
    unfold cliRunSlots cliRunInitSlots cliRunMsgSlots
    rw [hiS, hhS]
    unfold defaultHrmModelOps concreteHrmModelOps handshakeInitSlots
      handshakeDecPrekeySlots ratchetSlots
    dsimp only [recvMutStoresSpqrOps]; rw [hp_slots, hp_cmS, hp_srS, hp_tfS]
  refine ⟨?_, ?_, ?_⟩
  · rw [hphys_eq]
    exact mainValidPhys_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxPhys
      cli_otr_phys_le cli_phys_gib2_le stdinLen
  · rw [hslots_eq]
    exact mainValidSlots_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxSlots
      cli_otr_slots_le cli_slots_gib2_le stdinLen
  · rw [hhStk]; dsimp only [hrmStackMax, recvMutStoresSpqrOps]; rw [hp_stk]
    exact cli_stack_main_le

/-! ## 3. Generic Zero-Excuse Live-ELF Receive Drivers (`0-sorry`) -/

/-- Core zero-excuse whole-process `.gib2` `recv` driver shared by PreKey,
Whisper, and `WeakState`. -/
theorem cli_mutant_recv_core_runsTo {elf : ElfImage} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (st : PqParty) (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (wireByte : BitVec 8) (body : List (BitVec 8)) (rc : BitVec 256)
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (hpa_ok : mainValidPhys (cliRunPhys pops hops) (wireByte :: body).length ≤ 2 ^ 30)
    (hsa_ok : mainValidSlots (cliRunSlots pops hops) (wireByte :: body).length ≤ 130800)
    (hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264)
    (hpre :
      let inp := pqRecvInputs realPEParams st (wireByte :: body) rc
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        (initFsState (cliProcessInputs inp)).entries (keyToBytes32 rc) (wireByte :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqRecvInputs realPEParams st (wireByte :: body) rc)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hcb :
      let inp := pqRecvInputs realPEParams st (wireByte :: body) rc
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) (wireByte :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) (_hnz : featWord ≠ 0#64),
        let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, s0.sp, phnum,
          phdrBytes, tdataBytes, LoadedCtx, inp, (· = o), γ, lseFlag, featWord, hfull, inferInstance⟩
        CliExtProtocol e.onExit pl e.mainCtx e.m realCrypto.F realPqxdhPrims.K pops e.abortPre ∧
        CliExtStoresSpqr e.onExit pl e.mainCtx e.m realCrypto.F realPqxdhPrims.K
          pops recvMutStoresSpqrOps e.abortPre ∧
        CliMainRunLeafDeps e.onExit pl e.mainCtx e.m ∧
        CliHrmContracts e.onExit pl e.mainCtx e.m hops (CliAbortRunEnv e.abortTidEnv))
    (hp_tfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (hp_tfEval : pops.signalMsgTryFromEval =
      SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hp_pksm : pops.allowPksmTryFrom := by trivial) :
    let inp := pqRecvInputs realPEParams st (wireByte :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wireByte :: body)
    CliRunsTo elf inp o ∧ cliRun elf inp = some o := by
  intro inp fs0 o
  let cmd := Cmd.recv (partyAddress .A)
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hinp_raw : inp = pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      st cmd [] (keyToBytes32 rc) (wireByte :: body) := by
    have h1 := pqRecvInputsFor_partyAddress realPEParams st (wireByte :: body) rc
    have hA : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other =
        partyAddress .A := by rw [hparty]; rfl
    change pqRecvInputs realPEParams st (wireByte :: body) rc = _
    rw [← h1]; unfold pqRecvInputsFor; rw [hA]
  have hargv_ok := pqCmd_argv_valid_for (validCliAddress_of_pair hpair .A) cmd (Or.inr (Or.inr rfl))
  have hdirs_ok := pqInputs_dirs_loadable realPEParams st cmd [] (keyToBytes32 rc)
    (wireByte :: body) nil_dirs_bundle
  have hfiles_ok := by
    have hrc_len : (keyToBytes32 rc).length = 32 := by simp [keyToBytes32]
    have hf := pqInputsFor_files_loadable hpair hdom' (cmd := cmd) (extra := [])
      (coins := keyToBytes32 rc) (stdin := wireByte :: body)
      (by intro _ h; cases h) (by rw [hrc_len]; decide)
    rwa [← hinp_raw] at hf
  have hcoins_ok :
      (initFsState (cliProcessInputs inp)).entries
        (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file (keyToBytes32 rc)) := by
    rw [hinp_raw]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd bundleFlat_nil
      (keyToBytes32 rc) (wireByte :: body)
  have hstdin : inp.stdin = wireByte :: body := by rw [hinp_raw]; rfl
  have hargv : inp.argv = cmd.argv := by rw [hinp_raw]; rfl
  have hplStart := cliStartupPlacement_of_full hfull
  have hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl :=
    Entails.trans hloaded_np (by unfold CliNonProtocolLoaded; sep_cancel)
  have hruns := cli_mutant_single_call_runsTo_gib2 (i := inp)
    (mutantStartupPlacement_of_startup hplStart) htls hwf hentry hphdr hphent hphnum hbrk cmd
    (fun _ _ h => by dsimp only [cmd] at h; cases h)
    hargv (hargv ▸ hargv_ok.1) (hargv ▸ hargv_ok.2.1) hdirs_ok hfiles_ok hcoins_ok
    pops hops (hstdin ▸ hpa_ok) (hstdin ▸ hsa_ok) hstack_main (hstdin ▸ hpre) hcarve
    (nonProtocol_to_core hloaded_np) (Entails.trans hloaded_cli cliAllLoadedCtx_to_mutantStartupCli)
    hwritable fun s0 hload γ lseFlag featWord hnz => by
      dsimp only; rw [hstdin]
      let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, s0.sp, phnum,
        phdrBytes, tdataBytes, LoadedCtx, inp, (· = o), γ, lseFlag, featWord, hfull, inferInstance⟩
      obtain ⟨hproto, _, hleaf, hrm⟩ := hcb s0 hload γ lseFlag featWord hnz
      have hnp_ctx := e.toLoaded hloaded_np
      exact
        { placement := hplStart.cliAll, loadedCtx := e.toLoaded hloaded_cli
          mainCode := Entails.trans (nonProtocol_to_core hnp_ctx)
            (by unfold LibsignalCliCoreLoaded LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
          runtime := hrt, runtimeCtx := nonProtocol_to_runtime hnp_ctx, mallocCtx := e.toMCtx
          address_ok := hleaf.cli_address_ok
          run_ok := fun sr cp sp ip np di df dt ent c st_ inp_ tp_ pa sa =>
            LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok e.m pops hops hproto
              hleaf hrm hplStart.cliAll (e.toLoaded hloaded_cli) (nonProtocol_to_runtime hnp_ctx)
              e.toMCtx sr cp sp ip np di df dt ent c st_ inp_ tp_ pa sa hp_tfDom hp_tfEval hp_pksm }
  rwa [hstdin] at hruns

/-- General zero-excuse live-ELF PreKey `recv` execution driver over
`SingleCallExec.cli_mutant_single_call_runsTo_gib2`. -/
theorem cli_mutant_recv_prekey_runsTo {elf : ElfImage} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (st : PqParty) (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (pops : CliProtocolModelOps)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl)
    (hp_cmP : pops.consumeMkPhys = cliProtocolOps.consumeMkPhys := by rfl)
    (hp_cmS : pops.consumeMkSlots = cliProtocolOps.consumeMkSlots := by rfl)
    (hp_srP : pops.spqrRecvPhys = cliProtocolOps.spqrRecvPhys := by rfl)
    (hp_srS : pops.spqrRecvSlots = cliProtocolOps.spqrRecvSlots := by rfl)
    (hp_tfP : pops.tryFromPhys = cliProtocolOps.tryFromPhys := by rfl)
    (hp_tfS : pops.tryFromSlots = cliProtocolOps.tryFromSlots := by rfl)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
        DirChanges × DirChanges × DirChanges))
    (hpre :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
        (hrmStackMax pops recvMutStoresSpqrOps)
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        fs0.entries (keyToBytes32 rc) (wirePrekey :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqRecvInputs realPEParams st (wirePrekey :: body) rc)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_ser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hproto_cb :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wirePrekey :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops abortPre)
    (hdec_prekey_ok :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wirePrekey :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
        let abortPre := CliAbortPre abortTidEnv
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops abortPre →
        CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          recvMutStoresSpqrOps abortPre →
        ∀ sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk dqF dqT dqSp ent pm
          iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa,
          AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) mainCtx
            (handshakeDecryptPrekeySpec m hops (CliAbortRunEnv abortTidEnv)
              sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk dqF dqT dqSp ent
              pm iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa))
    (hp_tfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (hp_tfEval : pops.signalMsgTryFromEval =
      SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hp_pksm : pops.allowPksmTryFrom := by trivial) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
      (hrmStackMax pops recvMutStoresSpqrOps)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wirePrekey :: body)
    CliRunsTo elf inp o ∧ cliRun elf inp = some o := by
  have _ := hndef_mc; have _ := hcap
  let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
    (hrmStackMax pops recvMutStoresSpqrOps)
  obtain ⟨hpa_ok, hsa_ok, hstack_main⟩ := cli_recv_default_budgets pops hops
    (wirePrekey :: body).length rfl rfl rfl rfl rfl hp_phys hp_slots hp_stk
    hp_cmP hp_cmS hp_srP hp_srS hp_tfP hp_tfS
  exact cli_mutant_recv_core_runsTo hfull htls hrt hwf hentry hphdr hphent hphnum hbrk
    st hparty hdom wirePrekey body rc pops hops hpa_ok hsa_ok hstack_main hpre hcarve
    hloaded_np hwritable
    (fun s0 hload γ lseFlag featWord hnz =>
      let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, s0.sp, phnum, phdrBytes,
        tdataBytes, LoadedCtx, _, _, γ, lseFlag, featWord, hfull, inferInstance⟩
      let hproto := hproto_cb s0 hload γ lseFlag featWord hnz
      let ⟨hs, hleaf⟩ := cli_recv_stores_spqr_of_nonProtocol e hplFmt hsyms hrt hwire
        hloaded_np hloaded_dirPut hloaded_prot hloaded_ser hloaded_fmt pops e.abortPre
        hexc_f hspqr_term hp_phys hp_slots hp_stk
      ⟨hproto, hs, hleaf,
        { initiate_ok := vacuous_initiate_ok _ hops (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_prekey_ok := hdec_prekey_ok s0 hload γ lseFlag featWord hnz hproto hs
          encrypt_ok := vacuous_encrypt_ok _ hops (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_signal_ok := vacuous_decrypt_signal_ok _ hops (fun _ _ _ _ _ _ _ _ _ _ h => h) }⟩)
    hp_tfDom hp_tfEval hp_pksm

/-- Convenience wrapper around `cli_mutant_recv_prekey_runsTo` for mutants with
unmodified `libsignal_cli_handshake::decrypt_prekey`. -/
theorem cli_mutant_recv_prekey_cleanHrm_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (st : PqParty) (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (pops : CliProtocolModelOps)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl)
    (hp_cmP : pops.consumeMkPhys = cliProtocolOps.consumeMkPhys := by rfl)
    (hp_cmS : pops.consumeMkSlots = cliProtocolOps.consumeMkSlots := by rfl)
    (hp_srP : pops.spqrRecvPhys = cliProtocolOps.spqrRecvPhys := by rfl)
    (hp_srS : pops.spqrRecvSlots = cliProtocolOps.spqrRecvSlots := by rfl)
    (hp_tfP : pops.tryFromPhys = cliProtocolOps.tryFromPhys := by rfl)
    (hp_tfS : pops.tryFromSlots = cliProtocolOps.tryFromSlots := by rfl)
    (hpre :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
        (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (hrmStackMax pops recvMutStoresSpqrOps)
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        fs0.entries (keyToBytes32 rc) (wirePrekey :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqRecvInputs realPEParams st (wirePrekey :: body) rc)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hloaded_hrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (hloaded_try : LoadedCtx ⊢ CliTryDecryptCodeCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_ser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hproto_cb :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
        (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wirePrekey :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops abortPre)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hp_tfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (hp_tfEval : pops.signalMsgTryFromEval =
      SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hp_pksm : pops.allowPksmTryFrom := by trivial)
    (hmlkem : pops.allowMlKem := by trivial) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (hrmStackMax pops recvMutStoresSpqrOps)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wirePrekey :: body)
    CliRunsTo elf inp o ∧ cliRun elf inp = some o :=
  cli_mutant_recv_prekey_runsTo hfull hplFmt hsyms hndef_mc htls hrt hwire hwf hentry
    hphdr hphent hphnum hbrk st hparty hdom body rc hcap pops hexc_f
    hspqr_term hp_phys hp_slots hp_stk hp_cmP hp_cmS hp_srP hp_srS hp_tfP hp_tfS
    _ _ hpre hcarve hloaded_np hloaded_dirPut hloaded_prot hloaded_ser hloaded_fmt hwritable
    hproto_cb
    (fun s0 _ γ lseFlag featWord _ hproto hs sr ct r l s id opk spk kpk nx
        dqC dqR dqL dqSk dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3 c4 c5 c6
        c7 tp_ pa sa => by
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
        (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        (initFsState (cliProcessInputs inp)) (keyToBytes32 rc) (wirePrekey :: body)
      let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, s0.sp, phnum, phdrBytes,
        tdataBytes, LoadedCtx, inp, (· = o), γ, lseFlag, featWord, hfull, inferInstance⟩
      have hnp_ctx := e.toLoaded hloaded_np
      have hhrm_ctx := e.toLoaded hloaded_hrm
      have hw_ctx := nonProtocol_to_wire hnp_ctx
      have hrt_ctx := nonProtocol_to_runtime hnp_ctx
      have hpool_hs : HandshakeSmallPool _ pl e.mainCtx e.m :=
        handshakeSmallPool_withFrame
          (handshakeSmallPool_of_mkMallocngIface e.hpl.full.mallocng
            _ _ _ _ _ 0#8 γ e.hpl.cliAll.hrm hwire hhrm_ctx hw_ctx hrt_ctx e.toMCtx)
          (cliShaHwStorageInv pl) e.hpl.cliAll.hrm hwire hw_ctx hrt_ctx
      obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds e.m pops recvMutStoresSpqrOps
      exact LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey.handshake_decrypt_prekey_ok
        e.m hpool_hs realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps _
        (CliAbortRunEnv e.abortTidEnv) sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk dqF
        dqT dqSp ent pm iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa
        e.hpl.cliAll.hrm hndef_mc hhrm_ctx (e.toLoaded hloaded_try) e.toMCtx hproto hs
        rfl rfl (Nat.le_max_left _ _) (Nat.le_max_left _ _) hstk_dec
        ⟨emp, by rw [sepConj_emp]; exact cliAbortRunEnv_with_fsEntries _ ent⟩
        hevict hcommit hmlkem)
    hp_tfDom hp_tfEval hp_pksm

end BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
