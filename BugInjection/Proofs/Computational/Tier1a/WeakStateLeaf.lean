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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc4a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionBuild6a
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Spqr.PoolAlloc1
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeInitiate0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainExecDefs
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.Spec
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.StoresDefs
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
import BugInjection.Proofs.Computational.Tier1a.CryptoFast
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
import BugInjection.Proofs.Computational.Tier1a.KyberFacts
import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Image-Free Leaf Driver & Pure Bridge for `Historical/WeakState` (`WeakStateLeaf`)

Zero `GeneratedLean.BugInjectionMutant*`, zero `Symbolic.*`, zero `bv_decide`,
and zero `CliHrmLoadedCtx`: whole-process live-ELF driver `cli_ws_recv_prekey_runsTo`
and certified bridge `ws_prekey_bridge` on `bobStSkipped + splicedMsgWeak`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateLeaf

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure
open CryptoGames.HMAC CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoGames.MLKEM CryptoVerification.E2E
open CryptoVerification.LibsignalSpqrV1 (MlKem recv recvKeyToSalt? spqrDeps spqrHkdfWith)
open CryptoVerification.SignalSession
open LibsignalBinary.Proofs.LinkBase LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Wire.Spec LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
open LibsignalBinary.Proofs.Protocol.Placement LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ratchetConsumeMkPhysNeed ratchetConsumeMkSlotsNeed ratchetConsumeMkStackNeed
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i LibsignalBinary.Proofs.Protocol.PoolAlloc3
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc encodeRecordStructure)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 LibsignalBinary.Proofs.Protocol.TripleRatchet10a
open LibsignalBinary.Proofs.Spqr.PoolAlloc1
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.IoDefs LibsignalBinary.Proofs.Cli.StoresSpecs
open LibsignalBinary.Proofs.Cli.Stores1 LibsignalBinary.Proofs.Cli.MainRunDefs
open LibsignalBinary.Proofs.Cli.MainExecDefs LibsignalBinary.Proofs.Cli.MainExecStartup2
open LibsignalBinary.Proofs.Cli.MainExecStartup LibsignalBinary.Proofs.Cli.MainDeps
open LibsignalBinary.Proofs.Cli.MainBridge1 LibsignalBinary.Proofs.Cli.MainBridge2
open LibsignalBinary.Proofs.Cli.MainBridge3 LibsignalBinary.Proofs.Cli.MainBridge5
open LibsignalBinary.Proofs.Cli.MainBridge8 LibsignalBinary.Proofs.Cli.AddressParamDefs
open LibsignalBinary.Proofs.Cli.LinkBudgets LibsignalBinary.Proofs.Cli.LinkExtProtocol1
open LibsignalBinary.Proofs.Cli.LinkExtProtocol LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend LibsignalBinary.Proofs.Cli.LinkPureLaws
open BugInjection.Proofs.Computational.Tier1a.FastPEParams
open BugInjection.Proofs.Computational.Tier1a.KyberFacts
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey
open BugInjection.Proofs.Computational.Tier1a.Witnesses
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem

/-! ## 1. Tight `wsConsumeMkDom`, `recvWeakStateOps`, & `cliExtProtocol_recv_weakState` -/

/-- Tight `consume_message_key` domain for `Historical/WeakState`. -/
def wsConsumeMkDom (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (_msgType : MessageType) (rs : RatchetState) : Prop :=
  counter ≤ ck.index ∧ counter ≠ BitVec.allOnes 32 ∧ rs.findReceiverChainIndex theirEk ≠ none

/-- `CliProtocolModelOps` for `Historical/WeakState` (`12.5 MB / 512 slots` consumeMk). -/
noncomputable def recvWeakStateOps : CliProtocolModelOps :=
  { recvCleanOps with consumeMkDom := wsConsumeMkDom, consumeMkPhys := 12500000, consumeMkSlots := 512 }

private theorem wsConsumeMk_bounds {rs : RatchetState} {ek : PublicKey}
    {ck : ChainKey} {ctr : BitVec 32} {mt : MessageType}
    (hdom : wsConsumeMkDom ek ck ctr mt rs) :
    (RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs).1 ≠ .error .panic ∧
    ratchetConsumeMkPhysNeed rs ck ctr ≤ 12500000 ∧
    ratchetConsumeMkSlotsNeed rs ck ctr ≤ 512 := by
  have heq_of_not_lt : ¬ ctr < ck.index → ctr = ck.index := fun hlt => by
    apply BitVec.eq_of_toNat_eq
    have h1 := BitVec.le_def.mp hdom.1
    have h2 : ¬ (ctr.toNat < ck.index.toNat) := fun h => hlt (BitVec.lt_def.mpr h)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    obtain ⟨_, _, hbad⟩ :=
      (CryptoVerification.SessionModel.AdvanceAndFrame.consumeMessageKey_panic_iff_thm
        realCrypto.F rs ek ck ctr mt).mp hp
    exact hbad.elim hdom.2.1 hdom.2.2
  · unfold ratchetConsumeMkPhysNeed; split
    · exact Nat.zero_le _
    · rename_i hlt; have heq := heq_of_not_lt hlt; subst heq
      simp only [BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod]; split <;> decide
  · unfold ratchetConsumeMkSlotsNeed; split
    · exact Nat.zero_le _
    · rename_i hlt; have heq := heq_of_not_lt hlt; subst heq
      simp only [BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod]; split <;> decide

private theorem cliExtProtocol_recv_weakState (e : RecvEnv) {tlsIdx : Nat}
    (hplFmt : CliRuntimeFmtPlacement e.pl) (hrt : RuntimeSatisfiesModule e.pl)
    (hwire : WireSatisfiesModule e.pl)
    (htls : MuslRustTlsPhdrLayout e.phdrAddr e.phnum e.tdataVaddr tlsIdx e.phdrBytes e.tdataBytes)
    (hload : e.LoadedCtx ⊢ CliNonProtocolLoaded e.pl e.phdrAddr e.tdataVaddr e.phdrBytes e.tdataBytes)
    (hprot : ProtocolCoreSubCtxs e.pl e.LoadedCtx)
    (hrat_full : e.LoadedCtx ⊢ ProtocolRatchetPqxdhCtx e.pl)
    (hset_ctx : e.LoadedCtx ⊢ ProtocolSetSessionStateCtx e.pl)
    (hfind_ctx : e.LoadedCtx ⊢ ProtocolFindRecvChainCtx e.pl)
    (hroLoc : e.LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx e.pl)
    (hcodecs : e.LoadedCtx ⊢ ProtocolCodecsCtx e.pl)
    (hfmt_load : e.LoadedCtx ⊢ CliRuntimeFmtCtx e.pl)
    (hcanonCtx : e.LoadedCtx ⊢ ProtocolPqxdhCanonCtx e.pl)
    (htfCtx : e.LoadedCtx ⊢ EdwardsTorsionFreeCtx e.pl)
    (hplCanon : ProtocolPqxdhCanonPlacement e.pl) (hplTf : EdwardsTorsionFreePlacement e.pl) :
    CliExtProtocol e.onExit e.pl e.mainCtx e.m realCrypto.F realPqxdhPrims.K
      recvWeakStateOps e.abortPre := by
  have hclean := cliExtProtocol_recv_clean (sp0 := e.sp0) (i := e.inp) (P := e.Q) (γ := e.γ)
    (lseFlag := e.lseFlag) (featWord := e.featWord) e.hfull hplFmt hrt hwire htls hload hprot
    hrat_full hset_ctx hfind_ctx hroLoc hcodecs hfmt_load hcanonCtx htfCtx hplCanon hplTf
  have hnp := e.toLoaded hload
  have hcrypto := cliProtocolExtCrypto_of_nonProtocol e.hfull e.inp e.Q e.sp0 e.γ hnp e.toMCtx
  have hsupp := cliRecvProtocolExtSupp (onExit := e.onExit) e.hfull hwire hnp
  have hmemset := cli_memset_uninit_of_nonProtocol (onExit := e.onExit) e.hfull hnp
  have hmemmove : ∀ b bs d s, AbiCallOk e.onExit (e.pl.symAddr "memmove") e.mainCtx
      (memmoveInBufSpec b bs d s) := fun b bs d s =>
    LibsignalBinary.Proofs.Protocol.SessionBuild6a.memmove_in_buf_in_ctx b bs d s
      e.hfull.protocolFull.core (nonProtocol_to_runtime hnp)
      (Entails.trans (nonProtocol_to_memmove_memcpy hnp) (sepConj_elim_left _ _))
      e.hfull.protocolFull.sym_memmove e.hfull.ndef_memcpy
  have hstk : ratchetConsumeMkStackNeed e.m 0 ≤ recvWeakStateOps.callStack := by
    dsimp only [ratchetConsumeMkStackNeed, recvWeakStateOps, recvCleanOps, cliProtocolOpsWith,
      cliProtocolOps, RecvEnv.m, cliMkMallocngGib2, cliMkMallocngGib2Raw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame, mkMallocngIfaceGib2]
    decide
  exact
    { hclean with
      ratchet_consume_mk_ok := fun _ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk
          dqA rs ek ck ctr mt addr pa sa => by
        refine AbiCallOk.def_iff.mpr fun rb cap hsp hcap => ?_
        dsimp only [ratchetConsumeMessageKeySpec]
        refine LibsignalBinary.Proofs.Cli.HandshakeBase.reaches_pure_4th fun
            ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6, hsret_al, hsret_58, haddr63,
             haddr_bnd, hdqCk, hchains, hmfj, hdom, hpa, hsa⟩ => ?_
        obtain ⟨hvalid, hphys, hslots⟩ := wsConsumeMk_bounds hdom
        have hok := LibsignalBinary.Proofs.Protocol.DoubleRatchet2.ratchet_consume_message_key_valid_sym_ok
          e.m realCrypto.F sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr
          pa sa 12500000 512 recvWeakStateOps.callStack hdqCk hchains (by omega) hvalid hphys
          hslots hstk e.hfull.protocolFull.core (e.toLoaded hprot.allocDrop) (e.toLoaded hprot.core)
          (e.toLoaded hprot.crypto) (e.toLoaded hprot.session) (e.toLoaded hfind_ctx)
          (e.toLoaded (Entails.trans hrat_full protocolRatchetPqxdhCtx_to_consumeMk))
          (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
          (nonProtocol_to_runtime hnp) e.toMCtx e.toMaxLogOff hcrypto
          hsupp.subtle_black_box_dalek_ok hmemset hmemmove
          e.hfull.protocolFull.log_align e.hfull.protocolFull.log_bnd
        have hrun := AbiCallOk.def_iff.mp hok rb cap hsp hcap
        dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet2a.ratchetConsumeMessageKeySpec] at hrun
        have hres_eq : (recvWeakStateOps.consumeMkEval realCrypto.F ek ck ctr mt rs).1 ≠
            .error .panic := hvalid
        simp only [hres_eq, ↓reduceIte, sepConj_emp]
        refine Reaches.conseq ?_ (fun _ => ?_) hrun
        · exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_intro_left ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6, hsret_al, hsret_58,
              haddr63, haddr_bnd, hpa, hsa⟩ Entails.rfl)))
        · obtain ⟨res, rs', hres⟩ :
              ∃ res rs', RatchetState.consumeMessageKey realCrypto.F ek ck ctr mt rs = (res, rs') :=
            ⟨_, _, Prod.mk.eta.symm⟩
          have hown : LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.ConsumeMessageKeyResultOwn e.m.Block
                sretPtr .full (Except.map LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenVal.seed res) =
              ConsumeMessageKeyResultOwn e.m.Block sretPtr .full (Except.map MessageKeyGenVal.seed res) := by
            cases res <;> rfl
          have hres' : recvWeakStateOps.consumeMkEval realCrypto.F ek ck ctr mt rs = (res, rs') := hres
          simp only [hres, hres', hown, show recvWeakStateOps.consumeMkPhys = 12500000 from rfl,
            show recvWeakStateOps.consumeMkSlots = 512 from rfl]
          exact Entails.rfl }

/-! ## 2. `wsPrekeyOnlyHrmOps`, `.gib2` Budget Bounds, & Whole-Process Driver -/

/-- `CliHrmModelOps` tailored to `Historical/WeakState`'s two-attempt fallback budget. -/
noncomputable def wsPrekeyOnlyHrmOps (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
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
  hrmPhys := fun n => wsDecPrekeyPhys pops sops n
  hrmSlots := fun _ => wsDecPrekeySlots pops sops
  hrmStack := hrmStack

private theorem ws_mainValidBudgets_le {decDom decEval} (stdinLen : Nat) :
    let hops := wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps decDom decEval
      (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)
    mainValidPhys (cliRunPhys recvWeakStateOps hops) stdinLen ≤ 2 ^ 30 ∧
    mainValidSlots (cliRunSlots recvWeakStateOps hops) stdinLen ≤ 130800 := by
  refine ⟨?_, ?_⟩
  · have hk : Nat.min STDIN_CAP stdinLen ≤ 1048576 := Nat.le_trans (Nat.min_le_left _ _) (by decide)
    dsimp only [mainValidPhys, cliRunPhys, cliRunInitPhys, cliRunSendPhys, cliRunRecvPhys,
      wsPrekeyOnlyHrmOps, wsDecPrekeyPhys, handshakeInitPhys, recvWeakStateOps, recvCleanOps,
      cliProtocolOpsWith, cliProtocolOps, recvMutStoresSpqrOps, cliStoresSpqrOps,
      concreteStoresSpqrOps, IO_STEP_PHYS, IO_CALL_PHYS, COMMIT_PHYS, COMMIT_ENTRY_PHYS,
      CLI_RUN_FIXED_PHYS, LibsignalBinary.Proofs.Cli.StoresDefs.DIR_GET_PHYS,
      LibsignalBinary.Proofs.Cli.StoresDefs.PATH_PHYS, storesSessPollPhys, storesKeyPollPhys,
      STORES_POLL_FIXED_PHYS, STORES_SPK_POLL_PHYS, STORES_KPK_POLL_PHYS,
      cliSessCodecPhys, cliKeyCodecPhys, CODEC_POOL_PHYS, KEY_CODEC_POOL_PHYS,
      TRY_FROM_POOL_PHYS, SPQR_RECV_POOL_PHYS]
    simp only [show ∀ a b : Nat, Nat.max a b = max a b from fun _ _ => rfl]; omega
  · dsimp only [mainValidSlots, cliRunSlots, cliRunInitSlots, cliRunMsgSlots,
      wsPrekeyOnlyHrmOps, wsDecPrekeySlots, handshakeInitSlots, recvWeakStateOps, recvCleanOps,
      cliProtocolOpsWith, cliProtocolOps, recvMutStoresSpqrOps, cliStoresSpqrOps,
      concreteStoresSpqrOps, IO_STEP_SLOTS, IO_CALL_SLOTS, COMMIT_SLOTS, COMMIT_ENTRY_SLOTS,
      CLI_RUN_FIXED_SLOTS, LibsignalBinary.Proofs.Cli.StoresDefs.DIR_GET_SLOTS,
      LibsignalBinary.Proofs.Cli.StoresDefs.PATH_SLOTS, storesSessPollSlots, storesKeyPollSlots,
      STORES_POLL_FIXED_SLOTS, STORES_SPK_POLL_SLOTS, STORES_KPK_POLL_SLOTS,
      cliSessCodecSlots, cliKeyCodecSlots, CODEC_POOL_SLOTS, KEY_CODEC_POOL_SLOTS,
      TRY_FROM_POOL_SLOTS, SPQR_RECV_POOL_SLOTS]
    simp only [show ∀ a b : Nat, Nat.max a b = max a b from fun _ _ => rfl]; omega

/-- Whole-process `.gib2` live-ELF PreKey `recv` driver for `Historical/WeakState`. -/
theorem cli_ws_recv_prekey_runsTo {elf : ElfImage} {pl : LinkPlacement}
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
    (hpre :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps
        (wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps recvMutStoresSpqrOps)
        (wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps recvMutStoresSpqrOps)
        (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        fs0.entries (keyToBytes32 rc) (wirePrekey :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_ser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hloaded_rat : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hloaded_set : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hloaded_find : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hloaded_roLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hloaded_codecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hloaded_canon : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (hloaded_tf : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hloaded_ws : (LoadedCtx ∗ MaxLogOffCtx pl) ⊢ WeakStateDecryptLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps
      (wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps recvMutStoresSpqrOps)
      (wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps recvMutStoresSpqrOps)
      (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wirePrekey :: body)
    CliRunsTo elf inp o ∧ cliRun elf inp = some o := by
  intro inp fs0 hops o
  have hstack_main : 143152 + recvWeakStateOps.callStack + hops.hrmStack ≤ 6283264 := by
    dsimp only [hops, wsPrekeyOnlyHrmOps, hrmStackMax, recvWeakStateOps, recvCleanOps,
      cliProtocolOpsWith, recvMutStoresSpqrOps]
    exact cli_stack_main_le
  obtain ⟨hpa_ok, hsa_ok⟩ := ws_mainValidBudgets_le
    (decDom := wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps recvMutStoresSpqrOps)
    (decEval := wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps recvMutStoresSpqrOps)
    (wirePrekey :: body).length
  exact cli_mutant_recv_core_runsTo hfull htls hrt hwf hentry hphdr hphent hphnum hbrk
    st hparty hdom wirePrekey body rc recvWeakStateOps hops hpa_ok hsa_ok hstack_main
    hpre hcarve hloaded_np hwritable
    (fun s0 _ γ lseFlag featWord _ => by
      let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, s0.sp, phnum, phdrBytes,
        tdataBytes, LoadedCtx, inp, (· = o), γ, lseFlag, featWord, hfull, inferInstance⟩
      have hproto := cliExtProtocol_recv_weakState e hplFmt hrt hwire htls hloaded_np hloaded_prot
        hloaded_rat hloaded_set hloaded_find hloaded_roLoc hloaded_codecs hloaded_fmt hloaded_canon
        hloaded_tf hplCanon hplTf
      obtain ⟨hs, hleaf⟩ := cli_recv_stores_spqr_of_nonProtocol e hplFmt hsyms hrt hwire
        hloaded_np hloaded_dirPut hloaded_prot hloaded_ser hloaded_fmt recvWeakStateOps e.abortPre
        (fun hf => hf) rfl rfl rfl rfl
      have hnp_ctx := e.toLoaded hloaded_np
      have hrt_ctx := nonProtocol_to_runtime hnp_ctx
      have hw_ctx := nonProtocol_to_wire hnp_ctx
      have hws_ctx : e.mainCtx ⊢ WeakStateDecryptLoadedCtx pl :=
        Entails.trans (by dsimp only [RecvEnv.mainCtx, CliMainStartupCtx]; sep_cancel) hloaded_ws
      have hws_w : e.mainCtx ⊢
          BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms.WeakStateDecryptPrekeyCtx pl :=
        Entails.trans hws_ctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
      have hpool_ws : HandshakeSmallPool _ pl e.mainCtx e.m :=
        handshakeSmallPool_withFrame
          (ws_handshakeSmallPool_of_mkMallocngIface e.hpl.full.mallocng
            _ _ _ _ _ 0#8 γ (weakStatePlacement_of_hrm e.hpl.cliAll.hrm)
            hwire hws_w hw_ctx hrt_ctx e.toMCtx)
          (cliShaHwStorageInv pl) e.hpl.cliAll.hrm hwire hw_ctx hrt_ctx
      have hpwire := cli_protocolExtWire_of_nonProtocol (ExtraCtx := emp)
        (sp0 := s0.sp) (tp := e.tp) (i := inp) (P := (· = o)) (phnum := phnum)
        (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        e.hpl hrt hwire hloaded_np hloaded_prot.core
      have hpslow := cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp)
        (sp0 := s0.sp) (tp := e.tp) (i := inp) (P := (· = o)) (phnum := phnum)
        (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
        e.hpl hrt hwire hloaded_np hloaded_prot.core
      obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds e.m recvWeakStateOps recvMutStoresSpqrOps
      exact ⟨hproto, hs, hleaf,
        { initiate_ok := vacuous_initiate_ok e.m hops (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_prekey_ok := fun sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk
              dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa => by
            have hbase := ws_decrypt_prekey_ok e.m hpool_ws realCrypto.F realPqxdhPrims.K
              recvWeakStateOps recvMutStoresSpqrOps hops e.abortPre sr ct r l s id opk spk kpk nx
              dqC dqR dqL dqSk dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa
              e.hpl.cliAll.hrm hndef_mc hws_ctx hrt_ctx e.toMCtx hrt hpwire hproto hs hpslow
              rfl rfl (Nat.le_refl _) (Nat.le_refl _) hstk_dec rfl rfl
            refine AbiCallOk.conseq (by dsimp only [handshakeDecryptPrekeySpec]; exact Nat.le_refl _)
              (fun _ => ?_) (fun _ _ => by dsimp only [handshakeDecryptPrekeySpec]; exact Entails.rfl) hbase
            dsimp only [handshakeDecryptPrekeySpec]
            have hnp : (hops.decPrekeyEval ent pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_).isPanic = false :=
              wsDecPrekeyEval_isPanic_false (tape := tp_)
            simp only [hnp, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl
          encrypt_ok := vacuous_encrypt_ok e.m hops (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_signal_ok := vacuous_decrypt_signal_ok e.m hops (fun _ _ _ _ _ _ _ _ _ _ h => h) }⟩)
    (fun _ => trivial) rfl trivial

/-! ## 3. Pure Witness Checkers & Bridge for `bobStSkipped + splicedMsgWeak` -/

private theorem splicedPksmWeak_meta :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? splicedPksmWeak = some splicedMsgWeak ∧
    splicedPksmWeak.message.messageVersion = 4#8 ∧
    (wirePrekey :: splicedMsgWeak.bytes).length ≤ stdinCapBytes :=
  pkMeta_of_canonical splicedPksmWeak_eq (by decide) (by decide +kernel)
    (preKeyMsg_bytes_len_le splicedMsgWeak (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

private theorem splicedPksmWeak_ctr_zero : splicedPksmWeak.message.counter = 0#32 := by decide +kernel

/-- Fast certified boolean checker for `TryDecryptMacFailPath` on Attempt 1 (`bobSd`). -/
private noncomputable def wsMacFailCheckBoolAux (F : ShaCompress) (K : MlKem)
    (cc : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (xpub : List (BitVec 8) → List (BitVec 8))
    (sd : ProtoSessionData) (sm : SignalMessage) (tape : List (BitVec 8)) : Bool :=
  match trExtract sd false with
  | .error _ => false
  | .ok tr =>
    decide (tr.ratchet.receiverChains.length < 5) &&
    match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
    | some none =>
      match tr.ratchet.senderChain with
      | none => false
      | some oldSc =>
        match cc (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey with
        | .error _ => false
        | .ok (rk1, recvCk) =>
          if h32 : (tape.take 32).length = 32 then
            let clamped := CryptoGames.Ratchet.clampScalar ⟨tape.take 32, h32⟩
            match cc rk1 sm.senderRatchetKey ⟨clamped⟩ with
            | .error _ => false
            | .ok (rk2, sendCk) =>
              if hpub : (xpub clamped.toList).length = 32 then
                let prevCtr : BitVec 32 := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
                let appended := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
                let rs' : RatchetState :=
                  { tr.ratchet with
                    rootKey := CryptoGames.HKDF.bytesToKey32 rk2
                    senderChain := some ⟨⟨⟨⟨xpub clamped.toList, hpub⟩⟩, ⟨clamped⟩⟩, sendCk⟩
                    receiverChains := appended.drop (appended.length - 5)
                    previousCounter := prevCtr }
                match RatchetState.consumeMessageKey F sm.senderRatchetKey recvCk sm.counter .preKey rs' with
                | (.ok mkg, _) =>
                  match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
                  | .ok spqrOut =>
                    match recvKeyToSalt? spqrOut.key with
                    | some salt =>
                      !(sm.verifyMacWithAddresses F partyAddrsAB tr.remoteIdentityKey tr.localIdentityKey
                        (evalMkgGenerateKeys F (.seed mkg) salt).macKey)
                    | none => false
                  | .error _ => false
                | (.error _, _) => false
              else false
          else false
    | _ => false

private def x25519PubkeyFast (s : List (BitVec 8)) : List (BitVec 8) :=
  CryptoFast.x25519Fast s CryptoGames.RFC7748.x25519Basepoint

private abbrev encSess := LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure

/-- Combined single-evaluation kernel check for `bobSd` on `splicedMsgWeak`. -/
private theorem ws_bobSd_checks_bool :
    (match evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2) none with
     | .ok sd =>
       spqrRecvNoHdrDomBool sd.pqRatchetState splicedPksmWeak.message.pqRatchet &&
       decide (1 ≤ sd.pqRatchetState.length ∧ sd.pqRatchetState.length ≤ 262144) &&
       decide ((encSess (clearPending sd)).length ≤ 2097152) &&
       wsMacFailCheckBoolAux sha256CompressFast mlkem768Hybrid createChainEvalFast
         x25519PubkeyFast sd splicedPksmWeak.message (keyToBytes32 recvCoinsWeak)
     | .error _ => false) = true := by decide +kernel

private theorem ws_macFailPath_of_bool {sd : ProtoSessionData}
    (hlik : sd.localIdentityPublic = bobIk0.serialize)
    (hrik : sd.remoteIdentityPublic = aliceIk0.serialize)
    (hspqr : spqrRecvNoHdrDomBool sd.pqRatchetState splicedPksmWeak.message.pqRatchet = true)
    (hbool : wsMacFailCheckBoolAux sha256CompressFast mlkem768Hybrid createChainEvalFast
      x25519PubkeyFast sd splicedPksmWeak.message (keyToBytes32 recvCoinsWeak) = true)
    (rDev32 lDev32 : BitVec 32)
    (hr : rDev32.truncate 8 = aliceAddrDev) (hl : lDev32.truncate 8 = bobAddrDev) :
    TryDecryptMacFailPath realCrypto.F realPqxdhPrims.K recvWeakStateOps sd
      splicedPksmWeak.message .preKey aliceAddrName rDev32 bobAddrName lDev32
      (keyToBytes32 recvCoinsWeak) := by
  have hxpub : x25519PubkeyFast = CryptoGames.RFC7748.x25519Pubkey :=
    funext fun s => CryptoFast.x25519Fast_eq s _
  have hcc : createChainEvalFast = recvWeakStateOps.createChainEval := createChainEvalFast_eq
  have hbool' : wsMacFailCheckBoolAux realCrypto.F realPqxdhPrims.K
      recvWeakStateOps.createChainEval CryptoGames.RFC7748.x25519Pubkey sd
      splicedPksmWeak.message (keyToBytes32 recvCoinsWeak) = true := by
    have h1 := hbool; simp only [sha256CompressFast_eq, mlkem768Hybrid_eq, hcc, hxpub] at h1; exact h1
  unfold wsMacFailCheckBoolAux at hbool'
  have hself : evalIsSelfSend sd bobAddrName aliceAddrName = false :=
    (evalIsSelfSend_false_of_iks hlik hrik).symm
  have hlik_dec : decodeIdentityKey sd.localIdentityPublic = .ok bobIk0 := by
    rw [hlik]; exact LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize _
  have hrik_ne : sd.remoteIdentityPublic.isEmpty = false := by rw [hrik]; decide
  have hrik_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok aliceIk0 := by
    rw [hrik]; exact LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize _
  have haddrs : serializeProtocolAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
      aliceAddrName rDev32 bobAddrName lDev32 = partyAddrsAB := by
    rw [abSendAddrs_eq_partyAddrsAB]; unfold serializeProtocolAddresses
    rw [hr, hl, show (aliceAddrDev.zeroExtend 32).truncate 8 = aliceAddrDev by decide,
      show (bobAddrDev.zeroExtend 32).truncate 8 = bobAddrDev by decide]
  cases htr : trExtract sd false with
  | error _ => rw [htr] at hbool'; cases hbool'
  | ok tr =>
    rw [htr] at hbool'; dsimp only at hbool'
    rw [Bool.and_eq_true, decide_eq_true_eq] at hbool'; rcases hbool' with ⟨hlt5, hrest⟩
    cases hfind : (tr.ratchet.findReceiverChainKey splicedPksmWeak.message.senderRatchetKey).toOption with
    | none => rw [hfind] at hrest; cases hrest
    | some optCk =>
      rw [hfind] at hrest; cases optCk with
      | some _ => cases hrest
      | none =>
        dsimp only at hrest; cases hsc : tr.ratchet.senderChain with
        | none => rw [hsc] at hrest; cases hrest
        | some oldSc =>
          rw [hsc] at hrest; dsimp only at hrest
          cases hcc1 : recvWeakStateOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
              splicedPksmWeak.message.senderRatchetKey oldSc.ratchetKey.privateKey with
          | error _ => rw [hcc1] at hrest; cases hrest
          | ok p1 =>
            rcases p1 with ⟨rk1, recvCk⟩; rw [hcc1] at hrest; dsimp only at hrest
            have h32 : ((keyToBytes32 recvCoinsWeak).take 32).length = 32 := by simp [keyToBytes32]
            simp only [h32, ↓reduceDIte] at hrest
            cases hcc2 : recvWeakStateOps.createChainEval rk1 splicedPksmWeak.message.senderRatchetKey
                ⟨CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩⟩ with
            | error _ => rw [hcc2] at hrest; cases hrest
            | ok p2 =>
              rcases p2 with ⟨rk2, sendCk⟩; rw [hcc2] at hrest; dsimp only at hrest
              have hpub : (CryptoGames.RFC7748.x25519Pubkey
                  (CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩).toList).length = 32 :=
                hs_x25519Pubkey_len _
              simp only [hpub, ↓reduceDIte] at hrest
              set rs' : RatchetState :=
                { tr.ratchet with
                  rootKey := CryptoGames.HKDF.bytesToKey32 rk2
                  senderChain := some ⟨⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey
                        (CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩).toList, hpub⟩⟩,
                      ⟨CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩⟩⟩, sendCk⟩
                  receiverChains := (tr.ratchet.receiverChains ++
                    [ReceiverChain.mk splicedPksmWeak.message.senderRatchetKey (some recvCk) []]).drop
                    ((tr.ratchet.receiverChains ++
                      [ReceiverChain.mk splicedPksmWeak.message.senderRatchetKey (some recvCk) []]).length - 5)
                  previousCounter := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 }
              cases hcmk : RatchetState.consumeMessageKey realCrypto.F
                  splicedPksmWeak.message.senderRatchetKey recvCk splicedPksmWeak.message.counter .preKey rs' with
              | mk res rs2 =>
                rw [hcmk] at hrest; cases res with
                | error _ => cases hrest
                | ok mkg =>
                  dsimp only at hrest
                  cases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
                      tr.pqrState splicedPksmWeak.message.pqRatchet with
                  | error _ => rw [hrv] at hrest; cases hrest
                  | ok spqrOut =>
                    rw [hrv] at hrest; dsimp only at hrest
                    cases hsalt : recvKeyToSalt? spqrOut.key with
                    | none => rw [hsalt] at hrest; cases hrest
                    | some salt =>
                      rw [hsalt] at hrest; simp only [Bool.not_eq_true'] at hrest
                      have hdh : evalDhRatchetStep recvWeakStateOps tr.ratchet
                          splicedPksmWeak.message.senderRatchetKey (keyToBytes32 recvCoinsWeak) =
                          some (rs', recvCk) := by
                        unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
                        simp only [h32, ↓reduceDIte]; rw [hcc2]; dsimp only
                        rw [show recvWeakStateOps.dhRatchetEvict = true from rfl]; rfl
                      exact ⟨bobIk0, aliceIk0, tr, oldSc, rk1, recvCk, h32, rk2, sendCk, rs', mkg,
                        rs2, spqrOut, salt, hlik_dec, hrik_ne, hrik_dec, by rw [hself]; exact htr,
                        hlt5, hfind, hsc, hcc1, hcc2, hdh, hcmk, hrv,
                        spqrRecvNoHdrDom_of_bobSd hspqr false tr htr, hsalt, by rw [haddrs]; exact hrest⟩

private def wsOldCmkCheckBool (rcs : List ReceiverChain) (ek : PublicKey) (ctr : BitVec 32) : Bool :=
  let rs : RatchetState := ⟨0#256, none, rcs, 0#32, 25000⟩
  match rs.findReceiverChainKey ek with
  | .ok (some ck) => decide (ctr ≤ ck.index) && (ctr != BitVec.allOnes 32) && (rs.findReceiverChainIndex ek).isSome
  | _ => false

private def chainSmall64Check (ch : ProtoChainData) (maxMks : Nat) : Bool :=
  decide (ch.senderRatchetKey.length ≤ 64) && decide (ch.senderRatchetKeyPrivate.length ≤ 64) &&
  (match ch.chainKey with | none => true | some ck => decide (ck.key.length ≤ 64)) &&
  decide (ch.messageKeys.length ≤ maxMks) &&
  ch.messageKeys.all fun mk =>
    mk.cipherKey.isEmpty && mk.macKey.isEmpty && mk.iv.isEmpty && decide (mk.seed.length ≤ 64)

private def wsArchiveCheckBool (sd : ProtoSessionData) : Bool :=
  sd.pendingPreKey.isNone && sd.pendingKyberPreKey.isNone &&
  decide (sd.localIdentityPublic.length ≤ 64) && decide (sd.remoteIdentityPublic.length ≤ 64) &&
  decide (sd.rootKey.length ≤ 64) && decide (sd.aliceBaseKey.length ≤ 64) &&
  decide (sd.pqRatchetState.length ≤ 300000) && decide (sd.receiverChains.length ≤ 1) &&
  (match sd.senderChain with | none => true | some ch => chainSmall64Check ch 0) &&
  sd.receiverChains.all (fun ch => chainSmall64Check ch 4) &&
  decide ((encodeSessionStructure sd).length ≤ 2 ^ 21)

private theorem ws_oldSd_spqr_bool :
    spqrRecvNoHdrDomBool bobSkippedSd0.pqRatchetState splicedPksmWeak.message.pqRatchet = true := by
  decide +kernel

private theorem ws_oldSd_checks :
    wsOldCmkCheckBool (bobSkippedSd0.receiverChains.filterMap protoReceiverChainDecode?)
      splicedPksmWeak.message.senderRatchetKey splicedPksmWeak.message.counter = true ∧
    bobSkippedSd0.localIdentityPublic = bobIk0.serialize ∧
    bobSkippedSd0.remoteIdentityPublic = aliceIk0.serialize ∧
    bobSkippedSd0.sessionVersion = 4#32 ∧ bobSkippedSd0.pendingPreKey = none ∧
    bobSkippedSd0.pendingKyberPreKey = none ∧ wsArchiveCheckBool bobSkippedSd0 = true := by
  decide +kernel

private theorem bobSkippedSd0_clearPending : clearPending bobSkippedSd0 = bobSkippedSd0 := by
  cases hsd : bobSkippedSd0 with
  | mk _ _ _ _ _ _ _ ppk pkp _ _ _ _ =>
    have ⟨h1, h2⟩ : ppk = none ∧ pkp = none := by
      have := ws_oldSd_checks.2.2.2.2; rw [hsd] at this; exact ⟨this.1, this.2.1⟩
    subst h1; subst h2; rfl

private theorem chainSmall64_of_check {ch : ProtoChainData} {maxMks : Nat}
    (hmax : maxMks ≤ 2000) (h : chainSmall64Check ch maxMks = true) :
    ProtoChainSmall64Bounded ch ∧ ch.messageKeys.length ≤ maxMks := by
  unfold chainSmall64Check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, hck⟩, hlen⟩, hall⟩
  refine ⟨⟨h1, h2, fun ck hsome => by rw [hsome] at hck; exact of_decide_eq_true hck,
    Nat.le_trans hlen hmax, fun mk hmem => ?_⟩, hlen⟩
  have hm := hall mk hmem; simp only [List.isEmpty_iff] at hm
  exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩

private theorem ws_archiveBounded_and_decode_le (pops : CliProtocolModelOps)
    {sd : ProtoSessionData} (h : wsArchiveCheckBool sd = true) :
    SessionStructureArchiveBounded sd ∧
    sessionDecodePhys pops sd ≤ 10000000 + 6 * pops.callPhys ∧
    sessionDecodeSlots pops sd ≤ 8000 + 6 * pops.callSlots := by
  unfold wsArchiveCheckBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.isNone_iff_eq_none] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hppk, hpkp⟩, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hpq⟩, hrc1⟩, hsc⟩, hrcs⟩, henc⟩
  have hsc_ok : ∀ ch, sd.senderChain = some ch → ProtoChainSmall64Bounded ch ∧ ch.messageKeys = [] := by
    intro ch hch; rw [hch] at hsc; obtain ⟨hb, hl0⟩ := chainSmall64_of_check (by decide) hsc
    exact ⟨hb, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl0)⟩
  have hrc_ok : ∀ ch ∈ sd.receiverChains, ProtoChainSmall64Bounded ch ∧ ch.messageKeys.length ≤ 4 :=
    fun ch hmem => chainSmall64_of_check (by decide) (hrcs ch hmem)
  have harch : SessionStructureArchiveBounded sd :=
    ⟨hppk, hpkp, hl1, hl2, hl3, hl4, hpq, by omega, hsc_ok, fun ch hm => (hrc_ok ch hm).1, henc⟩
  have hp3b : ∀ {bound capP : Nat} (_ : 8 ≤ bound)
      (hmp : ∀ {r : Nat}, r ≤ bound → mallocPhysCost r ≤ capP ∧ mallocSlotsCost r ≤ 32)
      {bs : List (BitVec 8)}, bs.length ≤ bound →
      proto3BytesDecodePhys bs ≤ 2 * capP ∧ proto3BytesDecodeSlots bs ≤ 64 := by
    intro bound capP h8 hmp bs hbs; unfold proto3BytesDecodePhys proto3BytesDecodeSlots; split
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · unfold bytesMergeFreshPhys bytesMergeFreshSlots
      have hcap : VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 bs.length ≤ bound := by
        unfold VerifiedLibraries.RustStd.Pure.rawVecGrowCap VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
        simp only [Nat.max_def]; split <;> split <;> omega
      obtain ⟨p1, s1⟩ := hmp hbs; obtain ⟨p2, s2⟩ := hmp hcap; exact ⟨by omega, by omega⟩
  have hmp300 : ∀ {r : Nat}, r ≤ 300000 → mallocPhysCost r ≤ 1081344 ∧ mallocSlotsCost r ≤ 32 := by
    intro r hr; refine ⟨?_, by unfold mallocSlotsCost; split <;> omega⟩
    unfold mallocPhysCost; by_cases hlt : r < MMAP_THRESHOLD
    · simp only [hlt, ↓reduceIte]; exact Nat.min_le_left _ _
    · simp only [hlt, ↓reduceIte]; unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hmp64 : ∀ {r : Nat}, r ≤ 64 → mallocPhysCost r ≤ 135000 ∧ mallocSlotsCost r ≤ 32 := by
    intro r hr; refine ⟨?_, by unfold mallocSlotsCost; split <;> omega⟩
    unfold mallocPhysCost MMAP_THRESHOLD
    simp only [show r < 131052 by omega, ↓reduceIte, show ∀ a b : Nat, Nat.min a b = min a b from fun _ _ => rfl]; omega
  have hs64 : ∀ bs, small64BytesDecodePhys bs ≤ 4424 ∧ small64BytesDecodeSlots bs ≤ 4 := by
    intro bs; unfold small64BytesDecodePhys small64BytesDecodeSlots; split <;> exact ⟨by omega, by omega⟩
  have hmk_le : ∀ {mks : List ProtoMessageKeyData}, mks.length ≤ 4 →
      messageKeyListDecodePhys mks ≤ 70784 ∧ messageKeyListDecodeSlots mks ≤ 64 := by
    intro mks hm
    have hall : ∀ (xs : List ProtoMessageKeyData),
        messageKeyListDecodePhys xs ≤ 17696 * xs.length ∧
        messageKeyListDecodeSlots xs ≤ 16 * xs.length := by
      intro xs; induction xs with
      | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | cons x rest ih =>
        obtain ⟨p1, s1⟩ := hs64 x.cipherKey; obtain ⟨p2, s2⟩ := hs64 x.macKey
        obtain ⟨p3, s3⟩ := hs64 x.iv; obtain ⟨p4, s4⟩ := hs64 x.seed
        simp only [messageKeyListDecodePhys, messageKeyListDecodeSlots, messageKeyDecodePhys,
          messageKeyDecodeSlots, List.length_cons]
        exact ⟨by omega, by omega⟩
    obtain ⟨hp1, hs1⟩ := hall mks; exact ⟨by omega, by omega⟩
  have hgrow4 : ∀ {n : Nat}, n ≤ 4 → mkListGrowPhys n 0 0 ≤ 200000 ∧ mkListGrowSlots n 0 0 ≤ 64 := by
    intro n hn; have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hch_le : ∀ {ch : ProtoChainData}, ch.messageKeys.length ≤ 4 →
      chainDecodePhys pops ch ≤ 600000 ∧ chainDecodeSlots pops ch ≤ 300 := by
    intro ch hcl; obtain ⟨mp, ms⟩ := hmk_le hcl; obtain ⟨gp, gs⟩ := hgrow4 hcl
    have hck : optChainKeyDecodePhys ch.chainKey ≤ 4424 ∧ optChainKeyDecodeSlots ch.chainKey ≤ 4 := by
      cases ch.chainKey with | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩ | some ck => exact hs64 ck.key
    obtain ⟨p1, s1⟩ := hs64 ch.senderRatchetKey; obtain ⟨p2, s2⟩ := hs64 ch.senderRatchetKeyPrivate
    unfold chainDecodePhys chainDecodeSlots chainInnerDecodePhys chainInnerDecodeSlots
    exact ⟨by omega, by omega⟩
  have hsc_b : optChainDecodePhys pops sd.senderChain ≤ 600000 ∧ optChainDecodeSlots pops sd.senderChain ≤ 300 := by
    cases hsc0 : sd.senderChain with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some ch => exact hch_le (by rw [(hsc_ok ch hsc0).2]; decide)
  have hrcs_b : chainListDecodePhys pops sd.receiverChains ≤ 600000 ∧ chainListDecodeSlots pops sd.receiverChains ≤ 300 := by
    cases hr : sd.receiverChains with
    | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | cons ch rest =>
      have hrest : rest = [] := by rw [hr] at hrc1; simp at hrc1; exact hrc1
      subst hrest; obtain ⟨cp, cs⟩ := hch_le (hrc_ok ch (by rw [hr]; exact List.mem_cons_self ..)).2
      simp only [chainListDecodePhys, chainListDecodeSlots]; exact ⟨by omega, by omega⟩
  obtain ⟨b1p, b1s⟩ := hp3b (by decide) hmp64 hl1; obtain ⟨b2p, b2s⟩ := hp3b (by decide) hmp64 hl2
  obtain ⟨b3p, b3s⟩ := hp3b (by decide) hmp64 hl3; obtain ⟨b4p, b4s⟩ := hp3b (by decide) hmp64 hl4
  obtain ⟨bpqp, bpqs⟩ := hp3b (by decide) hmp300 hpq
  have h72 : mallocPhysCost 72 ≤ 135168 ∧ mallocSlotsCost 72 ≤ 32 := by decide
  have hmul_p : sd.receiverChains.length * pops.callPhys ≤ 6 * pops.callPhys := Nat.mul_le_mul_right _ (by omega)
  have hmul_s : sd.receiverChains.length * pops.callSlots ≤ 6 * pops.callSlots := Nat.mul_le_mul_right _ (by omega)
  unfold sessionDecodePhys sessionDecodeSlots; exact ⟨harch, by omega, by omega⟩

private theorem ws_oldCmkDom_of_check {rs : RatchetState} {ek : PublicKey} {ctr : BitVec 32}
    (hb : wsOldCmkCheckBool rs.receiverChains ek ctr = true) :
    (∀ ck mt, (rs.findReceiverChainKey ek).toOption = some (some ck) → wsConsumeMkDom ek ck ctr mt rs) ∧
    (rs.findReceiverChainKey ek).toOption ≠ some none := by
  unfold wsOldCmkCheckBool at hb; dsimp only at hb
  have hfeq : (RatchetState.mk 0#256 none rs.receiverChains 0#32 25000).findReceiverChainKey ek =
      rs.findReceiverChainKey ek := rfl
  have hidx_eq : (RatchetState.mk 0#256 none rs.receiverChains 0#32 25000).findReceiverChainIndex ek =
      rs.findReceiverChainIndex ek := rfl
  rw [hfeq, hidx_eq] at hb
  cases hf : rs.findReceiverChainKey ek with
  | error _ => rw [hf] at hb; cases hb
  | ok optCk =>
    rw [hf] at hb; cases optCk with
    | none => cases hb
    | some ck0 =>
      dsimp only at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Option.isSome_iff_ne_none] at hb
      rcases hb with ⟨⟨hle, hne⟩, hidx⟩
      refine ⟨fun ck _ hhit => ?_, by simp [Except.toOption]⟩
      simp only [Except.toOption, Option.some.injEq] at hhit; subst hhit; exact ⟨hle, hne, hidx⟩

private theorem evalTryDecryptWithState_tape_indep
    {sd : ProtoSessionData} {sm : SignalMessage} {mt : MessageType}
    {sN rN : List (BitVec 8)} {sD rD : BitVec 32} (tp1 tp2 : List (BitVec 8))
    (hhit : ∀ selfS tr, trExtract sd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption ≠ some none) :
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K recvWeakStateOps sd sm mt sN sD rN rD tp1 =
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K recvWeakStateOps sd sm mt sN sD rN rD tp2 := by
  unfold evalTryDecryptWithState
  rw [show recvWeakStateOps.trExtract = trExtract from rfl]; dsimp only
  cases htr : trExtract sd (evalIsSelfSend sd rN sN) with
  | error _ => rfl
  | ok tr =>
    dsimp only; have hne := hhit _ tr htr
    cases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
    | none => rfl
    | some optCk => cases optCk with | none => exact absurd hf hne | some _ => rfl

private theorem ws_oldSd_tryDecrypt_ok :
    ∃ pt oldSd', ∀ tp',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K recvWeakStateOps bobSkippedSd0
        splicedPksmWeak.message .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
        bobAddrName (bobAddrDev.zeroExtend 32) tp' = .ok (pt, oldSd') := by
  have h2 := wsOldTryFast_isOk; unfold wsOldTryFast at h2; rw [bobSkippedSd0_clearPending] at h2
  obtain ⟨pt, oldSd', hbase⟩ := tryDecryptHs_ok_of_fast (pops := recvWeakStateOps) {}
    createChainEvalFast_eq rfl ws_oldSd_checks.2.1 ws_oldSd_checks.2.2.1 h2
  refine ⟨pt, oldSd', fun tp' => ?_⟩
  rw [evalTryDecryptWithState_tape_indep tp' (keyToBytes32 recvCoinsWeak)
    (fun _ tr htr => (ws_oldCmkDom_of_check (trExtract_rcs_eq htr ▸ ws_oldSd_checks.1)).2)]
  exact hbase

private theorem ws_bobSd_tryDecryptBounded {bobSd : ProtoSessionData}
    (hp : SessionDataParts bobSd)
    (ht : TopStateTight realCrypto.F realPqxdhPrims.K bobSd.pqRatchetState)
    (hrc : bobSd.receiverChains = [])
    (hspqr : spqrRecvNoHdrDomBool bobSd.pqRatchetState splicedPksmWeak.message.pqRatchet = true) :
    TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K recvWeakStateOps bobSd
      splicedPksmWeak.message aliceAddrName bobAddrName (keyToBytes32 recvCoinsWeak) :=
  tryDecryptWithStateBounded_of_parts (pops := recvWeakStateOps) bobSd (keyToBytes32 recvCoinsWeak)
    hp splicedPksmWeak_meta.2.2 splicedPksmWeak_eq {}
    (trExtract_inv_of_bobParts (pops := recvWeakStateOps) rfl ht hrc)
    (fun _ _ _ _ => by simp [keyToBytes32])
    (spqrRecvNoHdrDom_of_pops recvWeakStateOps rfl rfl hspqr)
    (fun _ tr htr ck _ hhit => by
      have hrcs_tr : tr.ratchet.receiverChains = [] := by rw [(trExtract_fields htr).2.1, hrc]; rfl
      have hnone : (tr.ratchet.findReceiverChainKey splicedPksmWeak.message.senderRatchetKey).toOption =
          some none := by unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex; rw [hrcs_tr]; rfl
      rw [hnone] at hhit; cases hhit)
    (fun _ tr htr _ rs1 ck _ hstep => by
      have hrcs_tr : tr.ratchet.receiverChains = [] := by rw [(trExtract_fields htr).2.1, hrc]; rfl
      unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep at hstep
      cases hsc : tr.ratchet.senderChain with
      | none => rw [hsc] at hstep; cases hstep
      | some oldSc =>
        rw [hsc] at hstep; dsimp only at hstep
        cases hcc1 : recvWeakStateOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
            splicedPksmWeak.message.senderRatchetKey oldSc.ratchetKey.privateKey with
        | error _ => rw [hcc1] at hstep; cases hstep
        | ok p1 =>
          rcases p1 with ⟨rk1, recvCk⟩; rw [hcc1] at hstep; dsimp only at hstep
          have h32 : ((keyToBytes32 recvCoinsWeak).take 32).length = 32 := by simp [keyToBytes32]
          simp only [h32, ↓reduceDIte] at hstep
          cases hcc2 : recvWeakStateOps.createChainEval rk1 splicedPksmWeak.message.senderRatchetKey
              ⟨CryptoGames.Ratchet.clampScalar ⟨(keyToBytes32 recvCoinsWeak).take 32, h32⟩⟩ with
          | error _ => rw [hcc2] at hstep; cases hstep
          | ok p2 =>
            rw [hcc2] at hstep; injection hstep with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
            have hck0 : recvCk.index = 0#32 := by
              change LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval realCrypto.F _ _ _ = _ at hcc1
              unfold LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval at hcc1
              dsimp only at hcc1; injection ite_err_eq_ok hcc1 with h'; rw [← (Prod.mk.inj h').2]
            refine ⟨by rw [splicedPksmWeak_ctr_zero, hck0]; decide,
              by rw [splicedPksmWeak_ctr_zero]; decide, ?_⟩
            unfold RatchetState.findReceiverChainIndex; dsimp only
            rw [show recvWeakStateOps.dhRatchetEvict = true from rfl, hrcs_tr]
            simp [List.findIdx?, List.findIdx?.go])

private theorem ws_oldSd_tryDecryptBounded (st : PqParty) (x : RecordExtras)
    (g : CryptoGames.LibsignalSession.GhostState (List (BitVec 8))) (oldSd : ProtoSessionData)
    (_hst_p : st.party = .B) (hsess_st : st.session = some (x, g))
    (hsd : oldSd = ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g))
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hspqr : spqrRecvNoHdrDomBool oldSd.pqRatchetState splicedPksmWeak.message.pqRatchet = true)
    (hcmk : wsOldCmkCheckBool (oldSd.receiverChains.filterMap protoReceiverChainDecode?)
      splicedPksmWeak.message.senderRatchetKey splicedPksmWeak.message.counter = true)
    (tp' : List (BitVec 8)) :
    TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K recvWeakStateOps oldSd
      splicedPksmWeak.message aliceAddrName bobAddrName tp' ∧
    (∀ pt oldSd',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K recvWeakStateOps oldSd
        splicedPksmWeak.message .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
        bobAddrName (bobAddrDev.zeroExtend 32) tp' = .ok (pt, oldSd') →
      SessionDataBounded oldSd') := by
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  obtain ⟨⟨_, hR, _, hsess⟩, _, _⟩ := hdom'.1 x g hsess_st
  have inv := reachPqFor_invCli hR
  have hp_old : SessionDataParts oldSd := hsd.symm ▸ sessionDataParts_reachPqFor hR hsess
  have hlaws := cliProtocolFullLawsFor_holds
  have htr_inv : ∀ selfS tr, recvWeakStateOps.trExtract oldSd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000) := fun selfS tr htr => by
    obtain ⟨_, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr (hsd ▸ htr)
    exact ⟨⟨hrcs_tr ▸ hsess ▸ inv.receiverChains_len, fun rc_c hrc_c => by
        rw [hrcs_tr, ← hsess] at hrc_c
        exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
      hpqr_tr ▸ hsess ▸ reachPqFor_topStateTight hR, hmfj⟩
  exact ⟨tryDecryptWithStateBounded_of_parts (pops := recvWeakStateOps) oldSd tp' hp_old
      splicedPksmWeak_meta.2.2 splicedPksmWeak_eq {} htr_inv
      (fun _ _ htr h => absurd h (ws_oldCmkDom_of_check (trExtract_rcs_eq htr ▸ hcmk)).2)
      (spqrRecvNoHdrDom_of_pops recvWeakStateOps rfl rfl hspqr)
      (fun _ _ htr => (ws_oldCmkDom_of_check (trExtract_rcs_eq htr ▸ hcmk)).1)
      (fun _ _ htr h => absurd h (ws_oldCmkDom_of_check (trExtract_rcs_eq htr ▸ hcmk)).2),
    fun pt oldSd' hev => sessionDataBounded_of_parts
      (sessionDataParts_hsTryDecrypt hp_old (fun s tr htr => ⟨(htr_inv s tr htr).1, (htr_inv s tr htr).2.1⟩)
        (fun tr' => applyTrProto_trSessionAfter_of (pops := recvWeakStateOps) rfl tr' oldSd) rfl hev rfl)⟩

/-- `Historical/WeakState`: certifies `cliExecPre` and that the mutant accepts
`splicedMsgWeak` (`exit 0`) on `bobStSkipped` via old-session fallback. -/
theorem ws_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobStSkipped (wirePrekey :: splicedMsgWeak.bytes) recvCoinsWeak
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := wsPrekeyOnlyHrmOps recvWeakStateOps recvMutStoresSpqrOps
      (wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps recvMutStoresSpqrOps)
      (wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps recvMutStoresSpqrOps)
      (hrmStackMax recvWeakStateOps recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoinsWeak) (wirePrekey :: splicedMsgWeak.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoinsWeak) (wirePrekey :: splicedMsgWeak.bytes) = .exited 0 out fs := by
  intro inp fs0 hops
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bobStSkipped_inSpecDomain
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      bobStSkipped (wirePrekey :: splicedMsgWeak.bytes) recvCoinsWeak :=
    (pqRecvInputsFor_partyAddress realPEParams bobStSkipped (wirePrekey :: splicedMsgWeak.bytes) recvCoinsWeak).symm
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨hmv4, hreg_eq, hopk_eq, hspk_eq, hkyb_eq, hbk_eq, hik_eq, _⟩ := pkToE?_inv splicedPksmWeak_meta.1
  obtain ⟨hpm_ser, _, _, _, _, _, _, _⟩ := pksmParse_bounds splicedPksmWeak_eq
  have hspqr_chk : (match evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2) none with
    | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState splicedPksmWeak.message.pqRatchet
    | .error _ => false) = true := by
    have hb := ws_bobSd_checks_bool
    cases h : evalBobFast pqxdhAcceptEvalFast ⟨baseKeyWeak⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2) none with
    | error _ => rw [h] at hb; cases hb
    | ok sd => rw [h] at hb; simp only [Bool.and_eq_true] at hb; exact hb.1.1.1
  obtain ⟨bobSd0, bobSd, hbob_sd0, hmk_bobSd, hbob_parts, hlik, hrik, hsc, hpp, hpkp, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool pqxdhAcceptEvalFast_eq (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhAcceptEval_lengths h)
      ⟨baseKeyWeak⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
      none splicedPksmWeak.message.pqRatchet hspqr_chk
  have hchk := ws_bobSd_checks_bool; rw [hbob_fast] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨_, hpq_bnd⟩, hprev_len_le⟩, hmac_b⟩ := hchk
  have hfresh : Bug33FreshBobSd bobSd splicedPksmWeak.message.messageVersion := by
    rw [splicedPksmWeak_meta.2.1]; rcases hbob_parts.1 with ⟨hl1, hl2, hl3, hl4, _⟩
    rcases hsc with ⟨sc, hsc1, hsc2, hsc3, hsc4, hsc5⟩
    exact ⟨⟨sc, hsc1, by omega, by omega, fun ck hck => by have := hsc4 ck hck; omega, hsc5⟩,
      hbob_parts.2.2.2, hpp, hpkp, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, hpq_bnd.1, hpq_bnd.2, by rw [hbob_parts.2.2.1]; decide⟩
  have hmac_fail : ∀ rDev32 lDev32, rDev32.truncate 8 = aliceAddrDev → lDev32.truncate 8 = bobAddrDev →
      TryDecryptMacFailPath realCrypto.F realPqxdhPrims.K recvWeakStateOps bobSd
        splicedPksmWeak.message .preKey aliceAddrName rDev32 bobAddrName lDev32 (keyToBytes32 recvCoinsWeak) :=
    ws_macFailPath_of_bool hlik hrik hspqr_b hmac_b
  have htry1_bnd := ws_bobSd_tryDecryptBounded hbob_parts.1 hbob_parts.2.1 hbob_parts.2.2.2 hspqr_b
  obtain ⟨harch_old, hdec_p, hdec_s⟩ := ws_archiveBounded_and_decode_le recvWeakStateOps ws_oldSd_checks.2.2.2.2.2.2
  obtain ⟨pt, oldSd', htry2_ok⟩ := ws_oldSd_tryDecrypt_ok
  have htry2_all := fun tp' => ws_oldSd_tryDecryptBounded bobStSkipped bobSkippedTriple.1
    bobSkippedTriple.2.1 bobSkippedSd0 rfl rfl rfl bobStSkipped_inSpecDomain ws_oldSd_spqr_bool
    ws_oldSd_checks.1 tp'
  have holdSd'_bnd := (htry2_all []).2 pt oldSd' (htry2_ok [])
  have hbobSd_bnd := sessionDataBounded_of_parts hbob_parts.1
  have hprev_after_eq : recvWeakStateOps.promoteOld [encSess bobSkippedSd0] (some bobSd) 0 =
      [encSess (clearPending bobSd)] := rfl
  have hser_bnd : recvMutStoresSpqrOps.sessSerBounded
      (recvWeakStateOps.promoteOld [encSess bobSkippedSd0] (some bobSd) 0) (some oldSd') := by
    rw [hprev_after_eq]
    exact hlaws.sessSerBounded_of_bounded _ oldSd' (Nat.le_refl 1)
      (fun v hv => by rw [List.mem_singleton] at hv; subst hv; exact hprev_len_le) holdSd'_bnd
  set prevAfter := recvWeakStateOps.promoteOld [encSess bobSkippedSd0] (some bobSd) 0
  set serBs := encodeRecordStructure prevAfter (some oldSd')
  have hser_eq : recvMutStoresSpqrOps.sessEnc prevAfter (some oldSd') = some serBs := rfl
  have hser_le : serBs.length ≤ FS_SAFE_MAX_FILESIZE :=
    Nat.le_trans hser_bnd.2.2.2.1 (by unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP FS_SAFE_MAX_FILESIZE; decide)
  obtain ⟨hfs_own, hfs_idKp, hfs_reg, hfs_peer, hfs_spk, hfs_kpk, hds_sess⟩ :=
    pqRecv_bobFs_basic (st := bobStSkipped) rfl rfl bobStSkipped_inSpecDomain rfl rfl rfl
      splicedMsgWeak.bytes recvCoinsWeak
  obtain ⟨hdvr_addr, hdvr_s, hdvr_p, hdvr_id, hdvr_reg, hdvr_spk, _, hdvr_kpk⟩ :=
    pqRecv_bobFs_valid (st := bobStSkipped) rfl bobStSkipped_inSpecDomain
      splicedMsgWeak.bytes recvCoinsWeak
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoinsWeak) (stdin := wirePrekey :: splicedMsgWeak.bytes)
    nil_dirs_bundle bundleFlat_nil
  have hload_some : evalLoadSession recvMutStoresSpqrOps.sessDec fs0.entries []
      aliceAddrName aliceAddrDev = some (some ([], some bobSkippedSd0)) := by
    have h1 : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries []
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).name)
        (BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).device) =
        some (Option.map (fun p => ([], some (ProtoSessionData.ofSession
          (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf p.1 p.2)))) bobStSkipped.session) := by
      dsimp only [fs0]; rw [hinp_eq]; exact hload
    rw [show bobStSkipped.session = some (bobSkippedTriple.1, bobSkippedTriple.2.1) from rfl,
      show bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).name = aliceAddrName from rfl,
      show BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).device = aliceAddrDev from rfl] at h1
    dsimp only [Option.map] at h1
    rw [show ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf
        bobSkippedTriple.1 bobSkippedTriple.2.1) = bobSkippedSd0 from rfl] at h1
    exact h1
  set klrBytesNew : List (BitVec 8) :=
    baseKeysBytes [(7#32, baseKey1)] ++ (leBytes32 7#32 ++ splicedPksmWeak.baseKey.serialize)
  have hk_mark := pqRecv_markKyberUsed_ok (st := bobStSkipped) rfl bobStSkipped_inSpecDomain rfl rfl
    splicedMsgWeak.bytes recvCoinsWeak splicedPksmWeak.baseKey (by decide) (by decide)
    (by rw [hbk_eq]; decide +kernel)
  have hbob_eval_ok : recvWeakStateOps.bobEval bobIk0 bobIdSk0 bobSpkKp0 splicedPksmWeak.identityKey
      splicedPksmWeak.baseKey kpk9.pub.toList kpk9.sec.toList (8#8 :: splicedMsgWeak.kyberCt.toList) none
      (isSameAccountBool bobIk0 bobAddrName splicedPksmWeak.identityKey aliceAddrName) bobSpkKp0 = .ok bobSd0 := by
    rw [hik_eq, hbk_eq]
    have hsf : isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName = false :=
      isSameAccountBool_validPair hpair .B bobIk0 aliceIk0
    change recvWeakStateOps.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨baseKeyWeak⟩ kpk9.pub.toList
      kpk9.sec.toList (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt2)
      none (isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName) bobSpkKp0 = .ok bobSd0
    rw [hsf]; exact hbob_sd0
  have harch_old_bnd : recvWeakStateOps.archiveCurrBounded (some bobSkippedSd0) := by
    obtain ⟨⟨_, hR, _, hsess⟩, _, _⟩ := hdom'.1 bobSkippedTriple.1 bobSkippedTriple.2.1 rfl
    exact hlaws.archiveCurrBounded_of_bounded bobSkippedSd0
      (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess))
  have harch_bob_bnd : recvWeakStateOps.archiveCurrBounded (some bobSd) :=
    hlaws.archiveCurrBounded_of_bounded bobSd hbobSd_bnd
  have hprom_prev_old : recvWeakStateOps.promotePrev [] (some bobSkippedSd0) =
      [encSess bobSkippedSd0] := by
    change promotePrev [] (some bobSkippedSd0) = _
    unfold promotePrev; dsimp only; rw [bobSkippedSd0_clearPending]; rfl
  have hmk_eq : ({ bobSd0 with
      remoteRegistrationId := splicedPksmWeak.registrationId
      localRegistrationId := 2222#32 } : ProtoSessionData) = bobSd := by
    rw [hreg_eq]; exact hmk_bobSd
  have hprom_match : recvWeakStateOps.promoteMatch [] (some bobSkippedSd0)
      splicedPksmWeak.messageVersion.toNat splicedPksmWeak.baseKey.serialize =
      some (false, [], some bobSkippedSd0) := by
    rw [show recvWeakStateOps.promoteMatch = LibsignalBinary.Proofs.Protocol.SessionRecord1.promoteMatch from rfl,
      hmv4]
    exact wsPromoteMatch_eq
  have hdom_ws : wsDecPrekeyDom realCrypto.F realPqxdhPrims.K recvWeakStateOps
      recvMutStoresSpqrOps fs0.entries splicedPksmWeak aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoinsWeak) :=
    ⟨by decide, by rw [hpm_ser]; omega, by decide, by decide, by decide, by decide,
      hdvr_s, hds_sess, bobSkippedSd0, hload_some, hdvr_p,
      ⟨some aliceIk0, (show bobStSkipped.peerId = some aliceIk0 from rfl) ▸ hfs_peer, by rw [hik_eq]; decide⟩,
      hlaws.promoteMatchingBounded_nil (some bobSkippedSd0) harch_old_bnd,
      hprom_match, by rw [hmv4]; decide,
      ⟨9#32, 8#8 :: splicedMsgWeak.kyberCt.toList⟩,
      ⟨7#32, djbKey (keyPairOf realCrypto spk7Priv).publicKey.bytes, spk7Priv.toList, spk7Sig.toList, 0#64⟩,
      bobSpkKp0,
      ⟨9#32, kyberKey kpk9.pub, 0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩,
      kpk9.pub.toList, kpk9.sec.toList, bobIk0, bobIdSk0, bobSd0, 2222#32, pt, oldSd', [],
      [(decimalBytes 9 ++ baseKeysSuffixBytes, klrBytesNew)], serBs,
      hkyb_eq, hopk_eq, by rw [hspk_eq]; exact (hdvr_spk 7#32).1,
      by rw [hspk_eq]; exact (hdvr_spk 7#32).2, by rw [hspk_eq]; exact hfs_spk,
      by rw [curveKeyPairDecode_keyPairOf, keyPairOf_spk7Priv],
      (hdvr_kpk 9#32).1, (hdvr_kpk 9#32).2.2.1, (hdvr_kpk 9#32).2.1, (hdvr_kpk 9#32).2.2.2.1,
      hfs_kpk, kemKeyPairOpt_kyberKey _ _, hdvr_id, hfs_idKp, kyber1024DecapsTerminates_compSk,
      trivial, hbob_eval_ok, harch_old_bnd, hprom_prev_old, hdvr_reg, hfs_reg,
      by rw [hmk_eq]; exact hfresh, ws_oldSd_checks.2.2.2.1, by rw [splicedPksmWeak_meta.2.1]; decide,
      harch_old, hdec_p, hdec_s, by rw [hmk_eq]; exact htry1_bnd,
      by intro rD lD hr hl; rw [hmk_eq]; exact hmac_fail rD lD hr hl,
      fun tp' => (htry2_all tp').1, fun _ => trivial, htry2_ok, by rw [hmk_eq]; exact harch_bob_bnd,
      by rw [hmk_eq]; change 1 ≤ prevAfter.length; rw [hprev_after_eq]; exact Nat.le_refl 1,
      (hdvr_kpk 9#32).2.2.2.2, by rw [hspk_eq]; exact hk_mark,
      by rw [hmk_eq]; exact hser_bnd, by rw [hmk_eq]; exact hser_eq⟩
  have heval_ws : wsDecPrekeyEval realCrypto.F realPqxdhPrims.K recvWeakStateOps
      recvMutStoresSpqrOps fs0.entries splicedPksmWeak aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoinsWeak) =
      .ok (pt, [], [(aliceAddrName, aliceIk0.publicKey.serialize)], [],
        [(decimalBytes 9 ++ baseKeysSuffixBytes, klrBytesNew)], [],
        [(addressTextBytes aliceAddrName aliceAddrDev, serBs)]) := by
    unfold wsDecPrekeyEval
    rw [hload_some, hkyb_eq, hopk_eq, show splicedMsgWeak.opkId = none from rfl]; dsimp only
    rw [hspk_eq, show splicedMsgWeak.spkId = 7#32 from rfl, hfs_spk]; dsimp only
    rw [curveKeyPairDecode_keyPairOf, keyPairOf_spk7Priv]; dsimp only
    rw [show splicedMsgWeak.kpkId = 9#32 from rfl, hfs_kpk]; dsimp only
    rw [kemKeyPairOpt_kyberKey]; dsimp only; rw [hfs_idKp]; dsimp only
    rw [hbob_eval_ok]; dsimp only; rw [hfs_reg, hreg_eq]; dsimp only
    rw [htry2_ok []]; dsimp only; rw [hk_mark]; simp only [↓reduceIte]
    change (match recvMutStoresSpqrOps.sessEnc
        (recvWeakStateOps.promoteOld [encSess bobSkippedSd0] (some (mkBobSd bobSd0)) 0)
        (some oldSd') with
      | some bs => HrmEval.ok (pt, [], dirUpsert [] aliceAddrName splicedPksmWeak.identityKey.publicKey.serialize,
          [], [(decimalBytes 9 ++ baseKeysSuffixBytes, klrBytesNew)], [],
          dirUpsert [] (addressTextBytes aliceAddrName aliceAddrDev) bs)
      | none => .err) = _
    rw [hmk_bobSd, hser_eq, hik_eq]; rfl
  let stStores : StoresState :=
    { identityOwn := [], signed := [], kyberOneTime := [], oneTime := [], pubDir := [],
      identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)],
      kyberLastResort := [(decimalBytes 9 ++ baseKeysSuffixBytes, klrBytesNew)],
      sessions := [(addressTextBytes aliceAddrName aliceAddrDev, serBs)] }
  have hflat : FlatTwoTierFiles (cliProcessInputs inp).files := by
    rw [hinp_eq]; unfold pqRecvInputsFor
    exact flatTwoTierFiles_pqInputsFor realPEParams hpair bobStSkipped (.recv (partyAddress .A))
      bundleFlat_nil (keyToBytes32 recvCoinsWeak) (wirePrekey :: splicedMsgWeak.bytes)
  have hklr_len : klrBytesNew.length ≤ FS_SAFE_MAX_FILESIZE := by
    have h1 : klrBytesNew.length = 74 := by dsimp only [klrBytesNew]; rw [hbk_eq]; decide
    unfold FS_SAFE_MAX_FILESIZE; omega
  have hst_bnd : StoresCommitBounded stStores := by
    refine ⟨rfl, rfl, rfl, by simp [stStores, totalStoresEntries],
      fun kv hkv => ?_, nofun, fun kv hkv => ?_, nofun, fun kv hkv => ?_⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨validStoreKey_validCliName (validCliAddress_of_pair hpair .A),
        by simp [PublicKey.serialize, FS_SAFE_MAX_FILESIZE]⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨validStoreKey_baseKeys_u32 9#32, hklr_len⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨validStoreKey_validCliAddr (validCliAddress_of_pair hpair .A), hser_le⟩
  obtain ⟨hcv, _, _⟩ := commitStoresValid_and_fsView (extraDirs := [])
    (by rw [hinp_eq]; rfl) nofun hflat hst_bnd
  obtain ⟨hpre, hev⟩ := cliExec_recv_prekey_ok (hops := hops) (fs0 := fs0) splicedPksmWeak_meta.2.2
    splicedPksmWeak_eq hfs_own hdvr_addr hdom_ws heval_ws hcv
  exact ⟨hpre, pt, _, hev⟩

end BugInjection.Proofs.Computational.Tier1a.WeakStateLeaf
