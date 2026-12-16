/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.ModelB2 -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
public import Symbolic.Proofs.Refinement.Composed.Cli.Transfer -- proof-setup: allow-public-import

/-!
# Real-Hooks Domain-Guard Transfer for `PqModelPostB2`

Machine-free transfer of `PqModelPostB2` and `TraceInv` from `realCliHooks` (`P₀`) back to
arbitrary `(interp, P)` along `PqTurnSim1A` and the per-call domain guard
`ElfGuard.DirsAgreeOnInput P P₀ i ∧ ElfGuard.ModelAgreesOnInput P P₀ i` (`RealHooksAgreeOnInput`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Refinement.Composed.Cli.ElfRealGuardBridge

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PreKeyFields ProtocolSetup ProtocolSetupWF)
open DY.Libsignal.Composed.Refinement.Cli (
  BundleFilesFlat CliTurn ExternContractsHoldCli FilesVisible InputsEquiv ModelAgree PqModelPostB2
  PqModelRelB2 TraceInv bundleFilesFlat_publicBundleOf initDirs pqInitInputsF
  pqRecvMatchingFieldsModel pqTurnSim1A_step_b2
)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (DirsAgreeOnInput ModelAgreesOnInput)
open DY.Libsignal.Composed.Refinement.Cli.ParD3 (
  PqTurnSim1A pqTurnSim1A_clearSession pqTurnSim1A_init
)
open CryptoGames.LibsignalSession (Crypto GhostState)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives djbKey
  encodeRecordUnderExtras initiateTapeLen keyPairOf partyAddressName wirePrekey
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesModelExceptPath PqParty PqxdhPartyInSpecDomain addressFile
  baseKeysBytes baseKeysFile bundleDir encodeDir filesOf identityFile identityKeyPairFile
  kyberRecordBytes lastResortKyberPreKeyFile le32 markKyberUsed oneTimeKyberPreKeyFile
  oneTimePreKeyFile oneTimeRecordBytes partyAddress pqInitInputs pqInitModel pqInputs pqRecvInputs
  pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome
  publicBundleOf registrationIdFile removeOpk sessionFile signedPreKeyFile signedRecordBytes
  stdinCapBytes textBytes
)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open Symbolic.Swarm.CREF.Cli (
  initDirs_interpOfParams interpOfParams modelAgree_interpOfParams
)

/-! ## Long-term secret-key preservation and `encodeDir` agreement across model transitions -/

/-- States `st'` reachable in one step from `st` keep `st.me` and `st.signed`, and either keep
`st.oneTime` or erase one consumed one-time pre-key slot to `none` (`removeOpk`). -/
def PreservesLongTermKeys (st st' : PqParty) : Prop :=
  st'.me = st.me ∧
  st'.signed = st.signed ∧
  (st'.oneTime = st.oneTime ∨
    ∃ j, st'.oneTime = st.oneTime.map (fun (i, k) => if i = j then (i, none) else (i, k)))

private def idPairEntry (C : Crypto) (st : PqParty) : String × HwBytes :=
  (identityKeyPairFile, IdentityKeyPairStructure.encode
    ⟨djbKey (keyPairOf C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩)

private def oneTimeEntry (C : Crypto) :
    BitVec 32 × Option (List.Vector (BitVec 8) 32) → String × HwBytes :=
  fun (i, k) =>
    (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes C i sk | none => [])

private theorem map_oneTimeEntry_erase_congr {C C₀ : Crypto}
    {l : List (BitVec 32 × Option (List.Vector (BitVec 8) 32))} (j : BitVec 32)
    (h : l.map (oneTimeEntry C) = l.map (oneTimeEntry C₀)) :
    (l.map (fun (i, k) => if i = j then (i, none) else (i, k))).map (oneTimeEntry C) =
      (l.map (fun (i, k) => if i = j then (i, none) else (i, k))).map (oneTimeEntry C₀) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, k⟩
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨if hij : i = j then by simp [hij, oneTimeEntry]
           else by simpa only [hij, ↓reduceIte] using h.1, ih h.2⟩

/-- Key-subset persistence: if `encodeDir P st = encodeDir P₀ st`
and `st'` preserves `st`'s long-term private keys (possibly erasing one consumed OPK), then
`encodeDir P st' = encodeDir P₀ st'`. -/
theorem encodeDir_eq_of_preservesLongTermKeys {P P₀ : PEParams} {st st' : PqParty}
    (henc : encodeDir P st = encodeDir P₀ st) (hpres : PreservesLongTermKeys st st') :
    encodeDir P st' = encodeDir P₀ st' := by
  let hdr (C : Crypto) (s : PqParty) : List (String × HwBytes) :=
    [(addressFile, textBytes (partyAddress s.party).text),
     idPairEntry C s, (registrationIdFile, le32 s.me.regId)]
  let peerL (s : PqParty) : List (String × HwBytes) :=
    match s.peerId with
    | some k => [(identityFile (partyAddressName s.party.other), k.serialize)]
    | none => []
  let sessL (s : PqParty) : List (String × HwBytes) :=
    match s.session with
    | some (x, g) =>
      [(sessionFile (partyAddress s.party.other), encodeRecordUnderExtras (fun _ => x) g)]
    | none => []
  let sigL (C : Crypto) (s : PqParty) :=
    s.signed.map fun (i, k) => (signedPreKeyFile i, signedRecordBytes C i k)
  let otL (C : Crypto) (s : PqParty) := s.oneTime.map (oneTimeEntry C)
  let tailL (s : PqParty) : List (String × HwBytes) :=
    s.kyberOneTime.map (fun (i, k) =>
      (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
    (s.kyberLastResort.map fun (i, k, seen) =>
      [(lastResortKyberPreKeyFile i, kyberRecordBytes i k),
       (baseKeysFile i, baseKeysBytes seen)]).flatten
  have henc_fold : ∀ (Q : PEParams) (s : PqParty),
      encodeDir Q s = hdr Q.C s ++
        (peerL s ++ (sessL s ++ (sigL Q.C s ++ (otL Q.C s ++ tailL s)))) :=
    fun Q s => by
      simp only [encodeDir, hdr, idPairEntry, peerL, sessL, sigL, otL, tailL, List.append_assoc]
      rfl
  rw [henc_fold P st, henc_fold P₀ st] at henc
  obtain ⟨hhdr, h1⟩ := List.append_inj henc rfl
  have hid : idPairEntry P.C st = idPairEntry P₀.C st := (List.cons.inj (List.cons.inj hhdr).2).1
  obtain ⟨hsig, h3⟩ :=
    List.append_inj (List.append_cancel_left (List.append_cancel_left h1)) (by simp [sigL])
  obtain ⟨hot, _⟩ := List.append_inj h3 (by simp [otL])
  obtain ⟨hme, hsigned, honetime⟩ := hpres
  have hid' : idPairEntry P.C st' = idPairEntry P₀.C st' := by
    simpa only [idPairEntry, hme] using hid
  have hsig' : sigL P.C st' = sigL P₀.C st' := by simpa only [sigL, hsigned] using hsig
  have hot' : otL P.C st' = otL P₀.C st' := by
    rcases honetime with hot_eq | ⟨j, hot_map⟩
    · simpa only [otL, hot_eq] using hot
    · simp only [otL, hot_map]; exact map_oneTimeEntry_erase_congr j hot
  rw [henc_fold P st', henc_fold P₀ st']; simp only [hdr, hid', hsig', hot']

private theorem pqxdhExpectedOutcome_congr_of_pres {P P₀ : PEParams} {st : PqParty} (i : Inputs)
    {res : Option (Option (PqParty × HwBytes))}
    (henc : encodeDir P st = encodeDir P₀ st)
    (hpres : ∀ st' out, res = some (some (st', out)) → PreservesLongTermKeys st st') :
    pqxdhExpectedOutcome P₀ i res = pqxdhExpectedOutcome P i res := by
  rcases res with _ | _ | ⟨st', out⟩ <;>
    simp [pqxdhExpectedOutcome, fun h => encodeDir_eq_of_preservesLongTermKeys henc (hpres _ _ h)]

private theorem preserves_with_session {st st' : PqParty} {pid} {sess} {out out' : HwBytes}
    (h : some (some (({ st with peerId := pid, session := sess } : PqParty), out)) =
      some (some (st', out'))) :
    PreservesLongTermKeys st st' :=
  (Prod.mk.inj (Option.some.inj (Option.some.inj h))).1 ▸ ⟨rfl, rfl, Or.inl rfl⟩

private theorem preserves_pqInitModel {X : UnreachedPqxdhPrimitives} {P : PEParams}
    {st st' : PqParty} {b : PreKeyBundleFields} {t : List.Vector (BitVec 8) initiateTapeLen}
    {out : HwBytes} (h : pqInitModel X P st b t = some (some (st', out))) :
    PreservesLongTermKeys st st' := by
  unfold pqInitModel at h; split_ifs at h; · simp at h
  rcases hi : CryptoVerification.E2E.initiateState X P st.party st.me b t with _ | ⟨_, _⟩ <;>
    simp only [hi] at h <;> [cases h; exact preserves_with_session h]

private theorem preserves_pqSendModel {P : PEParams} {st st' : PqParty} {m r : HwBytes}
    {out : HwBytes} (h : pqSendModel P st m r = some (some (st', out))) :
    PreservesLongTermKeys st st' := by
  unfold pqSendModel at h
  rcases hs : st.session with _ | ⟨_, g⟩ <;> simp only [hs] at h; · cases h
  split at h <;> try (simp at h; done)
  rcases hr : g.session.remoteIdentity with _ | _ <;> simp only [hr] at h; · cases h
  split_ifs at h <;> first | exact preserves_with_session h | cases h

private theorem preserves_pqRecvWhisperModel {P : PEParams} {st st' : PqParty}
    {body : HwBytes} {rc : BitVec 256} {out : HwBytes}
    (h : pqRecvWhisperModel P st body rc = some (some (st', out))) :
    PreservesLongTermKeys st st' := by
  unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel at h
  rcases hs : st.session with _ | ⟨_, _⟩ <;> simp only [hs] at h; · cases h
  split at h; · cases h
  split at h <;> try (simp at h; done)
  next _ s _ =>
  rcases hr : s.remoteIdentity with _ | _ <;> simp only [hr] at h; · cases h
  split_ifs at h <;> [cases h; exact preserves_with_session h]

private theorem preserves_pqRecvPrekeyModel {X : UnreachedPqxdhPrimitives} {P : PEParams}
    {st st' : PqParty} {m : PreKeyMessageFields} {rc : BitVec 256} {out : HwBytes}
    (h : pqRecvPrekeyModel X P st m rc = some (some (st', out))) :
    PreservesLongTermKeys st st' := by
  unfold pqRecvPrekeyModel at h; split at h; · simp at h
  dsimp only at h; split_ifs at h; · simp at h
  rcases hs : st.session with _ | ⟨_, _⟩ <;> simp only [hs] at h
  · rcases hp : CryptoVerification.SignalSession.preKeysNamedBy st m with _ | k <;>
      simp only [hp] at h; · cases h
    rcases hr : CryptoVerification.E2E.recvPrekeyState X P st.party st.me k m rc with
      _ | _ | ⟨_, _, _⟩ <;> simp only [hr] at h <;> try (cases h; done)
    rcases hm : markKyberUsed st m with _ | st1 <;> simp only [hm] at h; · cases h
    rcases Prod.mk.inj (Option.some.inj (Option.some.inj h)) with ⟨rfl, _⟩
    have hmk : st1.me = st.me ∧ st1.signed = st.signed ∧ st1.oneTime = st.oneTime := by
      unfold markKyberUsed at hm
      rcases hk : List.lookup m.kpkId st.kyberOneTime with _ | _ | _ <;> simp only [hk] at hm
      case some.some => cases Option.some.inj hm; exact ⟨rfl, rfl, rfl⟩
      all_goals
        rcases hl : List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩ <;>
          simp only [hl] at hm; · cases hm
        split_ifs at hm; cases Option.some.inj hm; exact ⟨rfl, rfl, rfl⟩
    unfold removeOpk; cases m.opkId with
    | none => exact ⟨hmk.1, hmk.2.1, Or.inl hmk.2.2⟩
    | some j => exact ⟨hmk.1, hmk.2.1, Or.inr ⟨j, by rw [hmk.2.2]⟩⟩
  · split_ifs at h <;> try (simp at h; done)
    split at h <;> first | exact preserves_with_session h | (simp at h; done)

private theorem preserves_pqRecvMatchingFieldsModel {P : PEParams} {st st' : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes} {q : PreKeyFields} {rc : BitVec 256}
    {out : HwBytes} (h : pqRecvMatchingFieldsModel P st x g q rc = some (some (st', out))) :
    PreservesLongTermKeys st st' := by
  unfold pqRecvMatchingFieldsModel at h; dsimp only at h
  split_ifs at h <;> try (simp at h; done)
  split at h <;> first | exact preserves_with_session h | (simp at h; done)

/-! ## Transferring `PqModelPostB2`, `PqTurnSim1A`, and `TraceInv` -/

/-- Transfers `PqModelPostB2` from `P₀` (`realCliHooks`) back to `P` using
`ElfGuard.DirsAgreeOnInput P P₀ i` and `ElfGuard.ModelAgreesOnInput P P₀ i`. -/
theorem pqModelPostB2_of_dirs_and_model_guard {interp : ExternInterpretation}
    {P P₀ : PEParams} {i : Inputs} {o : Outcome}
    (hdirs : DirsAgreeOnInput P P₀ i) (hmod : ModelAgreesOnInput P P₀ i)
    (hpost₀ : PqModelPostB2 interp P₀ i o) : PqModelPostB2 interp P i o := by
  have hrecv_d : ∀ {st : PqParty} {s : HwBytes} {rc : BitVec 256},
      PqxdhPartyInSpecDomain P st → InputsEquiv i (pqRecvInputs P st s rc) →
      encodeDir P st = encodeDir P₀ st ∧ PqxdhPartyInSpecDomain P₀ st ∧
        pqRecvInputs P st s rc = pqRecvInputs P₀ st s rc := fun hwf heq =>
    let ⟨henc, hwf₀⟩ := hdirs _ _ _ _ _ hwf rfl heq
    ⟨henc, hwf₀, by unfold pqRecvInputs pqInputs; rw [henc]⟩
  have hinitF_d : ∀ {st : PqParty} {files : List (String × HwBytes)}
      {tVec : List.Vector (BitVec 8) initiateTapeLen},
      PqxdhPartyInSpecDomain P st → BundleFilesFlat files →
      InputsEquiv i (pqInitInputsF P st files tVec) →
      encodeDir P st = encodeDir P₀ st ∧ PqxdhPartyInSpecDomain P₀ st ∧
        pqInitInputsF P st files tVec = pqInitInputsF P₀ st files tVec := fun hwf hflat heq =>
    let ⟨henc, hwf₀⟩ := hdirs _ (.init _ bundleDir) _ _ _ hwf ⟨rfl, hflat⟩ heq
    ⟨henc, hwf₀, by unfold pqInitInputsF pqInputs; rw [henc]⟩
  have hnm_om : ∀ {X st body m rc}, encodeDir P st = encodeDir P₀ st →
      pqRecvPrekeyModel X P { st with session := none } m rc =
        pqRecvPrekeyModel X P₀ { st with session := none } m rc →
      pqRecvInputs P st (wirePrekey :: body) rc = pqRecvInputs P₀ st (wirePrekey :: body) rc →
      OutcomeMatchesModelExceptPath P₀ (pqRecvInputs P₀ st (wirePrekey :: body) rc)
        (sessionFile (partyAddress st.party.other))
        (pqRecvPrekeyModel X P₀ { st with session := none } m rc) o →
      OutcomeMatchesModelExceptPath P (pqRecvInputs P st (wirePrekey :: body) rc)
        (sessionFile (partyAddress st.party.other))
        (pqRecvPrekeyModel X P { st with session := none } m rc) o :=
    fun {_} {st} {_ _ _} henc hm hinp ho => by
      have hencN := encodeDir_eq_of_preservesLongTermKeys henc
        (st' := { st with session := none }) ⟨rfl, rfl, Or.inl rfl⟩
      unfold OutcomeMatchesModelExceptPath at ho ⊢; rw [← hinp, ← hm] at ho
      rwa [pqxdhExpectedOutcome_congr_of_pres _ hencN (fun _ _ => preserves_pqRecvPrekeyModel)] at ho
  have hcongr_eq : ∀ {st : PqParty} {inp inp₀ : Inputs}
      {res res₀ : Option (Option (PqParty × HwBytes))},
      encodeDir P st = encodeDir P₀ st → inp = inp₀ → res = res₀ →
      (∀ st' out, res = some (some (st', out)) → PreservesLongTermKeys st st') →
      o = pqxdhExpectedOutcome P₀ inp₀ res₀ → o = pqxdhExpectedOutcome P inp res :=
    fun henc hinp hres hpres ho => by
      rw [ho, ← hinp, ← hres, pqxdhExpectedOutcome_congr_of_pres _ henc hpres]
  have hcongr_ite : ∀ {c : Prop} [Decidable c] {st : PqParty} {inp inp₀ : Inputs}
      {res res₀ : Option (Option (PqParty × HwBytes))},
      encodeDir P st = encodeDir P₀ st → inp = inp₀ → res = res₀ →
      (∀ st' out, res = some (some (st', out)) → PreservesLongTermKeys st st') →
      o = (if c then .exited 2 [] (filesOf inp₀.files) else pqxdhExpectedOutcome P₀ inp₀ res₀) →
      o = (if c then .exited 2 [] (filesOf inp.files) else pqxdhExpectedOutcome P inp res) :=
    fun henc hinp hres hpres ho => by
      rw [ho, ← hinp, ← hres, pqxdhExpectedOutcome_congr_of_pres _ henc hpres]
  exact
    { init := fun X st b tVec hwf hsess heq => by
        obtain ⟨henc, hwf₀⟩ :=
          hdirs st (.init _ bundleDir) _ _ _ hwf ⟨rfl, bundleFilesFlat_publicBundleOf b⟩ heq
        have hinp : pqInitInputs P st b tVec = pqInitInputs P₀ st b tVec := by
          unfold pqInitInputs pqInputs; rw [henc]
        exact hcongr_eq henc hinp
          (hmod.1 X st ((publicBundleOf b).files bundleDir) b tVec hwf hsess (Or.inl rfl) heq)
          (fun _ _ => preserves_pqInitModel) (hpost₀.init X st b tVec hwf₀ hsess (hinp ▸ heq))
      send := fun st m coins hwf hlen heq => by
        obtain ⟨henc, hwf₀⟩ := hdirs st _ _ _ _ hwf rfl heq
        have hinp : pqSendInputs P st m coins = pqSendInputs P₀ st m coins := by
          unfold pqSendInputs pqInputs; rw [henc]
        rw [hpost₀.send st m coins hwf₀ hlen (hinp ▸ heq), ← hinp,
          ← hmod.2.1 st m coins hwf hlen heq,
          pqxdhExpectedOutcome_congr_of_pres _ henc (fun _ _ => preserves_pqSendModel)]
      recvWhisper := fun st body rc hwf hlen heq =>
        let ⟨henc, hwf₀, hinp⟩ := hrecv_d hwf heq
        hcongr_ite henc hinp (hmod.2.2.1 st body rc hwf hlen heq)
          (fun _ _ => preserves_pqRecvWhisperModel)
          (hpost₀.recvWhisper st body rc hwf₀ hlen (hinp ▸ heq))
      recvPrekey := fun X st m rc hwf hlen hmatch heq =>
        let ⟨henc, hwf₀, hinp⟩ := hrecv_d hwf heq
        hcongr_ite henc hinp ((hmod.2.2.2.1 X st m.bytes m rc hwf hlen (Or.inl rfl) heq).1 hmatch)
          (fun _ _ => preserves_pqRecvPrekeyModel)
          (hpost₀.recvPrekey X st m rc hwf₀ hlen hmatch (hinp ▸ heq))
      recvPrekeyNoMatch := fun X st x g m rc hwf hsess hlen hnm heq => by
        obtain ⟨henc, hwf₀, hinp⟩ := hrecv_d hwf heq
        have ho := hpost₀.recvPrekeyNoMatch X st x g m rc hwf₀ hsess hlen hnm (hinp ▸ heq)
        have hm := (hmod.2.2.2.1 X st m.bytes m rc hwf hlen (Or.inl rfl) heq).2 x g hsess hnm
        by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
        · simp only [hgt, ↓reduceIte] at ho ⊢; rwa [hinp]
        · simp only [hgt, ↓reduceIte] at ho ⊢; exact hnm_om henc hm hinp ho
      recvOther := fun _ _ _ hwf hlen hw hp heq =>
        let ⟨_, hwf₀, hinp⟩ := hrecv_d hwf heq
        hinp ▸ hpost₀.recvOther _ _ _ hwf₀ hlen hw hp (hinp ▸ heq)
      recvPrekeyNoMatchSession := fun X st x g m rc hwf hsess hlen hcap hnm heq =>
        let ⟨_, hwf₀, hinp⟩ := hrecv_d hwf heq
        let hm := (hmod.2.2.2.1 X st m.bytes m rc hwf hlen (Or.inl rfl) heq).2 x g hsess hnm
        fun st' out x' g' hok =>
          hpost₀.recvPrekeyNoMatchSession X st x g m rc hwf₀ hsess hlen hcap hnm (hinp ▸ heq)
            st' out x' g' (hm ▸ hok)
      recvOverStdinCap := fun _ _ _ hwf hlen hgt heq =>
        let ⟨_, hwf₀, hinp⟩ := hrecv_d hwf heq
        hinp ▸ hpost₀.recvOverStdinCap _ _ _ hwf₀ hlen hgt (hinp ▸ heq)
      recvPrekeyReject := fun _ _ _ hwf hlen hcap hnone heq =>
        let ⟨_, hwf₀, hinp⟩ := hrecv_d hwf heq
        hinp ▸ hpost₀.recvPrekeyReject _ _ _ hwf₀ hlen hcap hnone (hinp ▸ heq)
      recvPrekeyUntyped := fun _ _ _ _ hwf hlen hcap hq hnone hnm heq =>
        let ⟨_, hwf₀, hinp⟩ := hrecv_d hwf heq
        hinp ▸ hpost₀.recvPrekeyUntyped _ _ _ _ hwf₀ hlen hcap hq hnone hnm (hinp ▸ heq)
      recvPrekeyMatching := fun st x g body q rc hwf hsess hlen hcap hq hfm heq =>
        let ⟨henc, hwf₀, hinp⟩ := hrecv_d hwf heq
        hcongr_eq henc hinp (hmod.2.2.2.2 st x g body q rc hwf hsess hlen hq hfm heq)
          (fun _ _ => preserves_pqRecvMatchingFieldsModel)
          (hpost₀.recvPrekeyMatching st x g body q rc hwf₀ hsess hlen hcap hq hfm (hinp ▸ heq))
      recvPrekeyParsed := fun X st body m rc hwf hlen hcap hm_p hinner hmatch heq =>
        let ⟨henc, hwf₀, hinp⟩ := hrecv_d hwf heq
        hcongr_eq henc hinp
          ((hmod.2.2.2.1 X st body m rc hwf hinner (Or.inr ⟨hlen, hm_p⟩) heq).1 hmatch)
          (fun _ _ => preserves_pqRecvPrekeyModel)
          (hpost₀.recvPrekeyParsed X st body m rc hwf₀ hlen hcap hm_p hinner hmatch (hinp ▸ heq))
      recvPrekeyParsedNoMatch := fun X st x g body m rc hwf hsess hlen hcap hm_p hinner hnm heq => by
        obtain ⟨henc, hwf₀, hinp⟩ := hrecv_d hwf heq
        obtain ⟨ho_om, ho_nm⟩ := hpost₀.recvPrekeyParsedNoMatch X st x g body m rc hwf₀ hsess hlen
          hcap hm_p hinner hnm (hinp ▸ heq)
        have hm :=
          (hmod.2.2.2.1 X st body m rc hwf hinner (Or.inr ⟨hlen, hm_p⟩) heq).2 x g hsess hnm
        exact ⟨hnm_om henc hm hinp ho_om, fun st' out x' g' hok => ho_nm st' out x' g' (hm ▸ hok)⟩
      initFiles := fun X st files b tVec hwf hsess hflat hcap hparse heq => by
        obtain ⟨henc, hwf₀, hinp⟩ := hinitF_d hwf hflat heq
        have ho := hpost₀.initFiles X st files b tVec hwf₀ hsess hflat hcap hparse (hinp ▸ heq)
        have hm := hmod.1 X st files b tVec hwf hsess (Or.inr ⟨hflat, hparse⟩) heq
        rwa [← hinp, ← hm,
          pqxdhExpectedOutcome_congr_of_pres _ henc (fun _ _ => preserves_pqInitModel)] at ho
      initOverFileCap := fun _ _ _ hwf hsess hflat hover heq =>
        let ⟨_, hwf₀, hinp⟩ := hinitF_d hwf hflat heq
        hinp ▸ hpost₀.initOverFileCap _ _ _ hwf₀ hsess hflat hover (hinp ▸ heq)
      initReject := fun _ _ _ hwf hsess hflat hparse heq =>
        let ⟨_, hwf₀, hinp⟩ := hinitF_d hwf hflat heq
        hinp ▸ hpost₀.initReject _ _ _ hwf₀ hsess hflat hparse (hinp ▸ heq) }

/-- Constructs a `TraceInv` from any guarded run relation
`(fun i o => Rel₀ i o ∧ (ElfGuard.DirsAgreeOnInput P P₀ i ∧ ElfGuard.ModelAgreesOnInput P P₀ i))`
to `PqModelRelB2 interp P`, maintaining `PqTurnSim1A` directly at `(interpOfParams interp P, P)`. -/
theorem traceInv_of_real_postB2
    {Rel₀ : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {P P₀ : PEParams} {r : ProtocolSetup}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hr : ProtocolSetupWF r)
    (hpost_real : ∀ {i code out files},
      FilesVisible i.files → Rel₀ i (some (.exited code out files)) →
      PqModelPostB2 interp P₀ i (.exited code out files)) :
    ∃ I : CliTurn → Prop,
      I (CliTurn.init (initDirs interp r)) ∧
      TraceInv
        (fun i o => Rel₀ i o ∧ (DirsAgreeOnInput P P₀ i ∧ ModelAgreesOnInput P P₀ i))
        (PqModelRelB2 interp P) interp r I := by
  let I : CliTurn → Prop := fun t =>
    ∃ t_clean accepted, PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted
  refine ⟨I, ⟨CliTurn.init (initDirs (interpOfParams interp P) r), [], ?_⟩, ?_⟩
  · rw [congrFun (initDirs_interpOfParams interp P).symm r]
    exact pqTurnSim1A_init hr ((modelAgree_interpOfParams interp P).mpr hagree)
  · exact
      { clear := fun _ p ⟨t_clean, accepted, hsim⟩ =>
          ⟨t_clean.clearSession r p, accepted, pqTurnSim1A_clearSession p hr hsim⟩
        step := fun _ _ _ _ _ _ ⟨_, _, hsim⟩ hval hin ⟨hRel₀, hdirs, hmod⟩ =>
          let hpostP := pqModelPostB2_of_dirs_and_model_guard hdirs hmod (hpost_real hin.2.2.2.2 hRel₀)
          ⟨Or.inr ⟨_, rfl, hpostP⟩, pqTurnSim1A_step_b2 hext hagree hr hsim hval hin hpostP⟩
        stop := fun _ _ _ o _ _ _ _ habort => ⟨o, Or.inl (Or.inl habort), habort⟩ }

end Symbolic.Proofs.Refinement.Composed.Cli.ElfRealGuardBridge
