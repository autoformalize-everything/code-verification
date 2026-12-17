/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel -- proof-setup: allow-public-import
import all Init.Data.Repr
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
import Symbolic.Proofs.Swarm.CREF.Cli.DirCodecBridge
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux

/-!
# Concrete CLI Trace Builders and 3-Call Handshake `CliTraces` Derivation

Provides shared turn-state helpers (`mkTurn`, `initTurn_eq`, `records_some_of_session`,
`stdinBounded_recv_of_len`, `after_alice`, `after_bob`) and per-command `CliTraces.step` builders
(`step_init`, `step_send`, `step_recv_prekey_bob`, `step_recv_whisper`) parameterized by
`withOpk : Bool`, and derives `cliTraces_handshake` for the 3-call handshake execution.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCliTraces

set_option maxRecDepth 200000

open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyProto)
open DY.Libsignal.Composed.Refinement
  (secretBytes pubBytes parsePreKeyWire preKeyWire sentBody PqFromHonest)
open DY.Libsignal.Composed.Refinement.ProtocolSetup
  (ikASecBytes ikBSecBytes spkSecBytes spkSigTerm pqpkPubTerm pqpkSigTerm opkSecBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot CliCall CliTurn initDirs commonFiles bobPreKeyFiles idSecret peerIdSecret peerOf
   sessionPathOf bundleBlob ValidCall StdinBounded FilesBounded InputsFor PreKeyNoMatch LeaksFrom
   HonestBundleFiles runInput runEventOf CliTraces runFnToRelation scrub ModelAgree
   bundleFilesFlat_publicBundleOf parseBundleFiles_publicBundleOf)
open CryptoVerification.LibsignalProtoCodec (encodeBytesField)
open CryptoVerification.E2E
  (UnreachedPqxdhPrimitives RecordExtras PreKeyMessageFields wirePrekey wireWhisper
   encodeRecordUnderExtras)
open CryptoVerification.SignalSession
  (CliRun CliSpecPqxdh PqParty PqxdhPartyInSpecDomain Address PqSessionMatches publicBundleOf pqInputs
   pqInitInputs pqSendInputs pqRecvInputs pqSendModel pqRecvPrekeyModel pqRecvWhisperModel filesOf
   encodeDir signedRecordBytes oneTimeRecordBytes sessionFile bundleDir partyAddress stdinCapBytes
   maxPlaintextBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (myParams myInterp myHooks_agree pt0 mkRecords mkRecords_wf mkRecords_opaqueBytes_6)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel
  (tapeInitBytes tapeInit cSend0 cSend0Vec rcBytes keyToBytes32_rcVal stA0_cli stB0_cli bE_cli
   mkRecords_opaque5 mkRecords_opaque7 keyPair_idA keyPair_idB keyPair_spkB keyPair_opkB stA1_cli
   stA2_cli pkMsg0 wire0 stB1_cli wire0_eq initStep_eq_any sendStep_eq recvStep_eq_any wfPq_stA0
   wfPq_stB0 wfPq_stA1)
open Symbolic.Proofs.Tests.Refinement.Cli (honestBundleDir_to_flat_and_honest)
open Symbolic.Swarm.CREF (b1_setupRandomsAt_eq)
open Symbolic.Swarm.CREF.Cli
  (RegularFileList regularFile_root regularFileList_encodeDir regularFileList_bundle_files
   filesOf_append_of_regular mem_of_filesOf_eq_some filesOf_eq_none_of_forall_ne
   filesOf_eq_some_of_mem_nodup isScrubbedPath_bundle_files scrub_filesOf_pqInputs_accept
   pubBytes_eq_keyPairOf_of_modelAgree encodeDir_norm_nodup encodeRecordX_ne_nil
   bundleTyped_iff_exists_bundleE)

/-! ## Concrete 3-Call Handshake Events -/

@[expose] def call0 (withOpk : Bool) : CliCall where
  party := "alice"
  cmd := .init (peerOf (mkRecords withOpk) "alice") bundleDir
  bundle := (publicBundleOf (bE_cli withOpk)).files bundleDir
  stdin := []
  coins := tapeInitBytes withOpk

@[expose] def call1 (withOpk : Bool) : CliCall where
  party := "alice"
  cmd := .send (peerOf (mkRecords withOpk) "alice")
  bundle := []
  stdin := pt0
  coins := cSend0

@[expose] def call2 (withOpk : Bool) : CliCall where
  party := "bob"
  cmd := .recv (peerOf (mkRecords withOpk) "bob")
  bundle := []
  stdin := wire0 withOpk
  coins := rcBytes withOpk

@[expose] def ev0 (withOpk : Bool) : RunEvent := runEventOf (call0 withOpk) (some (0, []))
@[expose] def ev1 (withOpk : Bool) : RunEvent := runEventOf (call1 withOpk) (some (0, wire0 withOpk))
@[expose] def ev2 (withOpk : Bool) : RunEvent := runEventOf (call2 withOpk) (some (0, pt0))

@[expose] def evsOf (withOpk : Bool) : List CliEvent :=
  [.run (ev0 withOpk), .run (ev1 withOpk), .run (ev2 withOpk)]

theorem call0_runInput (withOpk : Bool) :
    runInput (call0 withOpk) = bundleBlob (publicBundleOf (bE_cli withOpk)) := by
  dsimp only [runInput, call0]
  rw [parseBundleFiles_publicBundleOf (bE_cli withOpk)]
  rfl

/-! ## Turn Representation, Provisioned Directories, and Honest Bundle -/

@[expose] def mkTurn (stA stB : PqParty) (sent : List HwBytes) : CliTurn where
  dirs p :=
    if p = "alice" then filesOf (encodeDir myParams stA)
    else if p = "bob" then filesOf (encodeDir myParams stB)
    else fun _ => none
  sent := sent
  bobOff := false

private theorem mkRecords_secretBytes_eq (withOpk : Bool) (k : Nat) :
    secretBytes (mkRecords withOpk) k =
      ((([(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        if (mkRecords withOpk).withOpk then [(22, 32)] else [])[k]?).map fun p =>
          (mkRecords withOpk).fresh p.1 p.2).getD [] := by
  unfold secretBytes; rw [b1_setupRandomsAt_eq (mkRecords withOpk) (mkRecords_wf withOpk).1]

private theorem mkRecords_sec0 (withOpk : Bool) : secretBytes (mkRecords withOpk) 0 = List.replicate 32 1#8 := by
  rw [mkRecords_secretBytes_eq]; cases withOpk <;> rfl
private theorem mkRecords_sec1 (withOpk : Bool) : secretBytes (mkRecords withOpk) 1 = List.replicate 32 9#8 := by
  rw [mkRecords_secretBytes_eq]; cases withOpk <;> rfl
private theorem mkRecords_sec2 (withOpk : Bool) : secretBytes (mkRecords withOpk) 2 = List.replicate 32 11#8 := by
  rw [mkRecords_secretBytes_eq]; cases withOpk <;> rfl
private theorem mkRecords_sec6 : secretBytes (mkRecords true) 6 = List.replicate 32 23#8 := by
  rw [mkRecords_secretBytes_eq]; rfl

private theorem honestBundleFiles_bE_cli (withOpk : Bool) :
    HonestBundleFiles myInterp (mkRecords withOpk) ((publicBundleOf (bE_cli withOpk)).files bundleDir) :=
  (honestBundleDir_to_flat_and_honest ⟨(bundleTyped_iff_exists_bundleE _).mpr ⟨bE_cli withOpk, rfl⟩, fun _ => by
    dsimp only [spkSecBytes, ikBSecBytes, spkSigTerm, pqpkPubTerm, pqpkSigTerm]
    rw [mkRecords_sec1, mkRecords_sec2, mkRecords_opaque5, mkRecords_opaqueBytes_6, mkRecords_opaque7]
    cases withOpk <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩).2

private theorem pubBytes_rep_eq (b : BitVec 8) {v : List.Vector (BitVec 8) 32}
    (h : (CryptoVerification.E2E.keyPairOf myParams.C (List.Vector.replicate 32 b)).publicKey.bytes = v) :
    pubBytes myInterp (List.replicate 32 b) = v.toList := by
  have hag : ModelAgree myInterp myParams := myHooks_agree
  change pubBytes myInterp (List.Vector.replicate 32 b).toList = v.toList
  rw [pubBytes_eq_keyPairOf_of_modelAgree hag, h]

private theorem initDirs_alice_eq (withOpk : Bool) :
    initDirs myInterp (mkRecords withOpk) "alice" = filesOf (encodeDir myParams (stA0_cli withOpk)) := by
  have ha : ("alice" : String) = (mkRecords withOpk).alice := by cases withOpk <;> rfl
  unfold initDirs commonFiles idSecret peerIdSecret ikASecBytes ikBSecBytes
  simp only [ha, ↓reduceIte, mkRecords_sec0, mkRecords_sec1,
    pubBytes_rep_eq 1#8 keyPair_idA, pubBytes_rep_eq 9#8 keyPair_idB]
  apply congrArg filesOf; unfold encodeDir stA0_cli; dsimp only; rw [keyPair_idA]
  cases withOpk <;> decide +kernel

private theorem filesOf_eq_of_mem_iff {l₁ l₂ : List (String × HwBytes)}
    (hreg₁ : RegularFileList l₁) (hreg₂ : RegularFileList l₂)
    (hnd₁ : (l₁.map fun f => Arm64.normalizePath f.1).Nodup)
    (hnd₂ : (l₂.map fun f => Arm64.normalizePath f.1).Nodup)
    (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : filesOf l₁ = filesOf l₂ := by
  funext p; cases h₁ : filesOf l₁ p with
  | some b =>
    obtain ⟨f, hf, hnp, rfl⟩ := mem_of_filesOf_eq_some hreg₁ h₁
    exact (filesOf_eq_some_of_mem_nodup hreg₂ hnd₂ ((hiff f).mp hf) hnp.symm).symm
  | none =>
    symm; apply filesOf_eq_none_of_forall_ne hreg₂; intro f hf heq
    have hs := filesOf_eq_some_of_mem_nodup hreg₁ hnd₁ ((hiff f).mpr hf) heq; rw [h₁] at hs; cases hs

private theorem initDirs_bob_eq (withOpk : Bool) :
    initDirs myInterp (mkRecords withOpk) "bob" = filesOf (encodeDir myParams (stB0_cli withOpk)) := by
  have hne : ("bob" : String) ≠ (mkRecords withOpk).alice := by cases withOpk <;> (show "bob" ≠ "alice"; decide)
  have hb : (("bob" : String) = (mkRecords withOpk).bob) = True := eq_true (by cases withOpk <;> rfl)
  unfold initDirs commonFiles bobPreKeyFiles idSecret peerIdSecret
    ikASecBytes ikBSecBytes spkSecBytes spkSigTerm pqpkPubTerm pqpkSigTerm opkSecBytes
  simp only [hne, hb, ↓reduceIte, mkRecords_sec0, mkRecords_sec1, mkRecords_sec2,
    mkRecords_opaque5, mkRecords_opaqueBytes_6, mkRecords_opaque7,
    pubBytes_rep_eq 1#8 keyPair_idA, pubBytes_rep_eq 9#8 keyPair_idB, pubBytes_rep_eq 11#8 keyPair_spkB]
  cases withOpk
  · apply congrArg filesOf; unfold encodeDir signedRecordBytes stB0_cli
    simp only [Bool.false_eq_true, ↓reduceIte, List.map]; rw [keyPair_idB, keyPair_spkB]; decide +kernel
  · rw [mkRecords_sec6, pubBytes_rep_eq 23#8 keyPair_opkB]
    have hnd2 := encodeDir_norm_nodup myParams (stB0_cli true) (by decide) (by decide) rfl (by decide)
    have hreg2 := regularFileList_encodeDir myParams (stB0_cli true)
    have hperm : ∀ l₁, (l₁.all fun x => (encodeDir myParams (stB0_cli true)).contains x) = true →
        ((encodeDir myParams (stB0_cli true)).all fun x => l₁.contains x) = true →
        (l₁.map fun f => Arm64.normalizePath f.1).Nodup →
        filesOf l₁ = filesOf (encodeDir myParams (stB0_cli true)) := fun l₁ h12 h21 hnd1 => by
      have hiff : ∀ x, x ∈ l₁ ↔ x ∈ encodeDir myParams (stB0_cli true) := fun x =>
        ⟨fun hx => by simpa [List.contains_eq_mem] using List.all_eq_true.mp h12 x hx,
         fun hx => by simpa [List.contains_eq_mem] using List.all_eq_true.mp h21 x hx⟩
      exact filesOf_eq_of_mem_iff (fun f hf => hreg2 f ((hiff f).mp hf)) hreg2 hnd1 hnd2 hiff
    refine hperm _ ?_ ?_ (by decide +kernel) <;>
      (unfold encodeDir signedRecordBytes oneTimeRecordBytes stB0_cli
       simp only [↓reduceIte, List.map]; rw [keyPair_idB, keyPair_spkB, keyPair_opkB]; decide +kernel)

theorem initTurn_eq (withOpk : Bool) :
    CliTurn.init (initDirs myInterp (mkRecords withOpk)) = mkTurn (stA0_cli withOpk) (stB0_cli withOpk) [] := by
  unfold CliTurn.init mkTurn; apply congrArg (CliTurn.mk · [] false); funext p
  by_cases ha : p = "alice"
  · subst ha; simp [initDirs_alice_eq]
  · by_cases hb : p = "bob"
    · subst hb; simp [ha, initDirs_bob_eq]
    · simp only [ha, hb, ↓reduceIte]; unfold initDirs
      rw [show (mkRecords withOpk).alice = "alice" by cases withOpk <;> rfl,
        show (mkRecords withOpk).bob = "bob" by cases withOpk <;> rfl]; simp [ha, hb]

/-! ## Shared Guard, `InputsFor`, `scrub`, Record, and Turn Helpers -/

abbrev EncPathsOk (st : PqParty) : Prop :=
  ∀ p ∈ (encodeDir myParams st).map Prod.fst, (Arm64.hasLeadingSlash p || Arm64.hasDotDot p) = false

abbrev EncPathsSub (st st' : PqParty) : Prop :=
  ∀ p ∈ (encodeDir myParams st).map Prod.fst, p ∈ (encodeDir myParams st').map Prod.fst

abbrev HTrace (withOpk : Bool) (run : CliRun) (stA stB : PqParty)
    (sent : List HwBytes) (evs : List CliEvent) : Prop :=
  CliTraces (runFnToRelation run) myInterp (mkRecords withOpk) (mkTurn stA stB sent) evs

private theorem inputsFor_pqInputs {c : CliCall} {st : PqParty}
    (hwf : PqxdhPartyInSpecDomain myParams st) (hload_enc : EncPathsOk st)
    (hreg_bun : RegularFileList c.bundle)
    (hload_bun : ∀ f ∈ c.bundle, (Arm64.hasLeadingSlash f.1 || Arm64.hasDotDot f.1) = false ∧ f.2.length < 2 ^ 31)
    (hco_lt : c.coins.length < 2 ^ 31) :
    InputsFor c (filesOf (encodeDir myParams st)) (pqInputs myParams st c.cmd c.bundle c.coins c.stdin) := by
  have hreg_enc := regularFileList_encodeDir myParams st
  have hreg_ex : RegularFileList c.extra := hreg_bun.append (regularFile_root (by decide) (by decide) (by decide) (by decide))
  have hfiles_eq : (pqInputs myParams st c.cmd c.bundle c.coins c.stdin).files = encodeDir myParams st ++ c.extra :=
    List.append_assoc _ _ _
  refine ⟨rfl, rfl, rfl, fun p _ => by rw [hfiles_eq, filesOf_append_of_regular hreg_enc hreg_ex p], fun f hf => ?_⟩
  rw [hfiles_eq] at hf; obtain ⟨h1, h2, _, _⟩ := (hreg_enc.append hreg_ex) f hf
  have ⟨hl, hsz⟩ : (Arm64.hasLeadingSlash f.1 || Arm64.hasDotDot f.1) = false ∧ f.2.length < 2 ^ 31 := by
    rcases List.mem_append.mp hf with hfe | hfx
    · exact ⟨hload_enc f.1 (List.mem_map_of_mem hfe), (hwf.2.1 f hfe).1⟩
    · rcases List.mem_append.mp hfx with hfb | hfc
      · exact hload_bun f hfb
      · rcases List.mem_singleton.mp hfc with rfl; exact ⟨by dsimp only; decide, hco_lt⟩
  rw [Bool.or_eq_false_iff] at hl; exact ⟨h1, h2, hl.1, hl.2, Nat.le_trans (Nat.le_of_lt hsz) (by decide)⟩

private theorem filesBounded_of_wfPq {st : PqParty} (hwf : PqxdhPartyInSpecDomain myParams st) :
    FilesBounded (filesOf (encodeDir myParams st)) := fun _ _ h =>
  let ⟨f, hf, _, hfb⟩ := mem_of_filesOf_eq_some (regularFileList_encodeDir myParams st) h; hfb ▸ (hwf.2.1 f hf).1

private theorem sub_of_fst_sub {l₁ l₂ : List (String × HwBytes)} (h : ∀ p ∈ l₁.map Prod.fst, p ∈ l₂.map Prod.fst) :
    ∀ f ∈ l₁, ∃ g ∈ l₂, f.1 = g.1 := fun f hf =>
  let ⟨g, hg, heq⟩ := List.mem_map.mp (h f.1 (List.mem_map_of_mem hf)); ⟨g, hg, heq.symm⟩

theorem records_none_of_dir {withOpk : Bool} {stA stB st : PqParty} {sent : List HwBytes} {p : Participant}
    (hdir : (mkTurn stA stB sent).dirs p = filesOf (encodeDir myParams st))
    (hall : ((encodeDir myParams st).all fun f =>
      Arm64.normalizePath (sessionPathOf (mkRecords withOpk) p) != Arm64.normalizePath f.1) = true) :
    (mkTurn stA stB sent).records (mkRecords withOpk) p = none := by
  unfold CliTurn.records
  rw [hdir, filesOf_eq_none_of_forall_ne (regularFileList_encodeDir myParams st)
    (fun f hf => bne_iff_ne.mp (List.all_eq_true.mp hall f hf))]

@[expose] def PqDirOk (st : PqParty) : Prop :=
  st.signed.length ≤ 1 ∧ st.oneTime.length ≤ 1 ∧ st.kyberOneTime = [] ∧ st.kyberLastResort.length ≤ 1

theorem records_some_of_session {withOpk : Bool} {stA stB st : PqParty} {sent : List HwBytes}
    {p : Participant} {x : RecordExtras} {g : GhostState HwBytes}
    (hdir : (mkTurn stA stB sent).dirs p = filesOf (encodeDir myParams st)) (hsess : st.session = some (x, g))
    (hpath : sessionPathOf (mkRecords withOpk) p = sessionFile (partyAddress st.party.other))
    (hok : PqDirOk st) :
    (mkTurn stA stB sent).records (mkRecords withOpk) p = some (encodeRecordUnderExtras (fun _ => x) g) := by
  unfold CliTurn.records
  rw [hdir, hpath, filesOf_eq_some_of_mem_nodup (regularFileList_encodeDir myParams st)
    (encodeDir_norm_nodup myParams st hok.1 hok.2.1 hok.2.2.1 hok.2.2.2)
    (b := encodeRecordUnderExtras (fun _ => x) g) (by unfold encodeDir; simp [hsess]) rfl]
  simp only [encodeRecordX_ne_nil x g, ↓reduceIte]

theorem stdinBounded_recv_of_len {c : CliCall} {peer : Address} (hcmd : c.cmd = .recv peer)
    (hlen : c.stdin.length ≤ 2500)
    (hpkw : ((parsePreKeyWire c.stdin).map fun q => decide (q.message.length + 2048 < 2 ^ 32)).getD true = true) :
    StdinBounded c := by
  unfold StdinBounded; rw [hcmd]
  refine ⟨fun body hb => by have hl := congrArg List.length hb; rw [List.length_cons] at hl; omega,
    fun _ => by omega, fun q hq => by rw [hq] at hpkw; exact of_decide_eq_true hpkw, ?_⟩
  intro preKeyId spkId kpkId regId ik ek ct msg _ _ _ heq
  have hl := congrArg List.length heq; unfold preKeyWire PreKeyProto.encode at hl; dsimp only at hl
  have hm : msg.length ≤ (encodeBytesField 4 (some msg)).length := by unfold encodeBytesField; simp only [List.length_append]; omega
  simp only [List.length_cons, List.length_append] at hl; omega

theorem pqFromHonest_of_mem {sent : List HwBytes} {msg : HwBytes} (hmem : msg ∈ sent) : PqFromHonest sent msg :=
  fun m hm => ⟨msg, hmem, m, hm, rfl⟩

theorem not_preKeyNoMatch_whisper {withOpk : Bool} {t : CliTurn} {c : CliCall} {body : HwBytes}
    (hs : c.stdin = wireWhisper :: body) : ¬ PreKeyNoMatch (mkRecords withOpk) t c := by
  rintro ⟨_, _, htag, _⟩; apply htag; rw [hs]; rfl

theorem after_alice {withOpk : Bool} {stA stA' stB : PqParty} {sent sent' : List HwBytes}
    {c : CliCall} {out : HwBytes} {files : DirectorySnapshot}
    (hp : c.party = "alice") (hscr : scrub files = filesOf (encodeDir myParams stA'))
    (hsent : sent ++ (match 0, c.cmd with | 0, .send _ => (sentBody out).toList | _, _ => []) = sent') :
    (mkTurn stA stB sent).after (mkRecords withOpk) c 0 out files = mkTurn stA' stB sent' := by
  unfold CliTurn.after mkTurn; simp only [CliTurn.mk.injEq]
  refine ⟨by funext q; by_cases hq : q = "alice" <;> simp [hp, hq, hscr], hsent,
    by simp only [Bool.false_or, decide_eq_false_iff_not]; rintro ⟨_, hb, _⟩; rw [hp] at hb; cases withOpk <;> exact absurd hb (by decide)⟩

theorem after_bob {withOpk : Bool} {stA stB stB' : PqParty} {sent sent' : List HwBytes}
    {c : CliCall} {out : HwBytes} {files : DirectorySnapshot}
    (hp : c.party = "bob") (hnm : ¬ PreKeyNoMatch (mkRecords withOpk) (mkTurn stA stB sent) c)
    (hscr : scrub files = filesOf (encodeDir myParams stB'))
    (hsent : sent ++ (match 0, c.cmd with | 0, .send _ => (sentBody out).toList | _, _ => []) = sent') :
    (mkTurn stA stB sent).after (mkRecords withOpk) c 0 out files = mkTurn stA stB' sent' := by
  unfold CliTurn.after mkTurn; simp only [CliTurn.mk.injEq]
  refine ⟨?_, hsent, by simp only [Bool.false_or, decide_eq_false_iff_not]; rintro ⟨_, h⟩; exact hnm h⟩
  funext q
  by_cases hqa : q = "alice"
  · subst hqa; simp [hp, show ("alice" : String) ≠ "bob" by decide]
  · by_cases hqb : q = "bob" <;> simp [hp, hqa, hqb, hscr]

/-! ## Per-Command `CliTraces.step` Builders -/

theorem step_init {withOpk : Bool} {X : UnreachedPqxdhPrimitives} {run : CliRun}
    (hSpec : CliSpecPqxdh run X myParams) {evs : List CliEvent}
    (hnext : HTrace withOpk run (stA1_cli withOpk) (stB0_cli withOpk) [] evs) :
    HTrace withOpk run (stA0_cli withOpk) (stB0_cli withOpk) [] (.run (ev0 withOpk) :: evs) := by
  let r := mkRecords withOpk
  let i0 := pqInitInputs myParams (stA0_cli withOpk) (bE_cli withOpk) (tapeInit withOpk)
  have hi0 : i0 = pqInputs myParams (stA0_cli withOpk) (call0 withOpk).cmd
      (call0 withOpk).bundle (call0 withOpk).coins (call0 withOpk).stdin := by
    unfold i0 pqInitInputs; rw [show (tapeInit withOpk).toList = tapeInitBytes withOpk by cases withOpk <;> rfl]
    cases withOpk <;> rfl
  have hrec0 : (mkTurn (stA0_cli withOpk) (stB0_cli withOpk) []).records r "alice" = none :=
    records_none_of_dir (st := stA0_cli withOpk) (by simp [mkTurn]) (by cases withOpk <;> decide)
  have hval : ValidCall myInterp r (mkTurn (stA0_cli withOpk) (stB0_cli withOpk) []) (call0 withOpk) :=
    ⟨by cases withOpk <;> decide, trivial, by simpa [mkTurn, call0] using filesBounded_of_wfPq (wfPq_stA0 withOpk),
      (fun h => nomatch h), by cases withOpk <;> rfl, by cases withOpk <;> rfl, rfl, rfl, hrec0,
      bundleFilesFlat_publicBundleOf (bE_cli withOpk), honestBundleFiles_bE_cli withOpk⟩
  have hinp : InputsFor (call0 withOpk) ((mkTurn (stA0_cli withOpk) (stB0_cli withOpk) []).dirs (call0 withOpk).party) i0 := by
    rw [hi0]
    simpa [mkTurn, call0] using inputsFor_pqInputs (wfPq_stA0 withOpk)
      (by cases withOpk <;> (dsimp only [encodeDir, stA0_cli, List.map, List.flatten]; decide))
      (regularFileList_bundle_files _)
      (fun f hf => ⟨by
        have hp : f.1 ∈ ((publicBundleOf (bE_cli withOpk)).files bundleDir).map Prod.fst := List.mem_map_of_mem hf
        generalize f.1 = p at hp ⊢; clear f hf
        cases hopk : (bE_cli withOpk).opk <;>
          simp only [CryptoVerification.SignalSession.PublicBundle.files, publicBundleOf, hopk,
            Option.map, List.map_append, List.map_cons, List.map_nil] at hp <;> revert p hp <;> decide,
        (bundleFilesFlat_publicBundleOf (bE_cli withOpk) f hf).2⟩)
      (by cases withOpk <;> decide +kernel)
  have hrun : runFnToRelation run i0 (some (.exited 0 [] (filesOf (i0.files ++ encodeDir myParams (stA1_cli withOpk))))) := by
    show run i0 = _; rw [(hSpec (stA0_cli withOpk) (wfPq_stA0 withOpk)).1 (bE_cli withOpk) (tapeInit withOpk) rfl, initStep_eq_any X withOpk]; rfl
  have hscr : scrub (filesOf (i0.files ++ encodeDir myParams (stA1_cli withOpk))) = filesOf (encodeDir myParams (stA1_cli withOpk)) := by
    rw [hi0]
    exact scrub_filesOf_pqInputs_accept myParams (stA0_cli withOpk) (stA1_cli withOpk)
      (call0 withOpk).cmd (call0 withOpk).bundle (call0 withOpk).coins (call0 withOpk).stdin
      (regularFileList_bundle_files _) (isScrubbedPath_bundle_files _)
      (sub_of_fst_sub (by cases withOpk <;> (dsimp only [encodeDir, stA0_cli, stA1_cli, List.map, List.flatten]; decide)))
  exact CliTraces.step (leaks := []) (fun _ h => nomatch h) hval hinp hrun
    ((after_alice (withOpk := withOpk) (stA := stA0_cli withOpk) (stA' := stA1_cli withOpk)
      (stB := stB0_cli withOpk) (sent := []) (sent' := []) (c := call0 withOpk) (out := []) rfl hscr rfl).symm ▸ hnext)

private theorem step_noBundle {withOpk : Bool} {run : CliRun}
    {stA stB st st' stA' stB' : PqParty} {sent sent' : List HwBytes}
    {c : CliCall} {inp : CryptoVerification.SignalSession.Inputs} {out : HwBytes}
    {leaks evs : List CliEvent} (hwf : PqxdhPartyInSpecDomain myParams st)
    (hdir : (mkTurn stA stB sent).dirs c.party = filesOf (encodeDir myParams st))
    (hbun : c.bundle = []) (hco_lt : c.coins.length < 2 ^ 31)
    (hinp_eq : inp = pqInputs myParams st c.cmd c.bundle c.coins c.stdin)
    (hval : ValidCall myInterp (mkRecords withOpk) (mkTurn stA stB sent) c)
    (hrun : runFnToRelation run inp
      (some (.exited 0 out (filesOf (inp.files ++ encodeDir myParams st')))))
    (hload_enc : EncPathsOk st) (hsub : EncPathsSub st st')
    (hafter : ∀ files, scrub files = filesOf (encodeDir myParams st') →
      (mkTurn stA stB sent).after (mkRecords withOpk) c 0 out files = mkTurn stA' stB' sent')
    (hleaks : LeaksFrom (mkRecords withOpk) (mkTurn stA stB sent) leaks)
    (hnext : HTrace withOpk run stA' stB' sent' evs) :
    HTrace withOpk run stA stB sent (leaks ++ .run (runEventOf c (some (0, out))) :: evs) := by
  have hnil : ∀ f ∈ c.bundle, False := by rw [hbun]; intro _ h; nomatch h
  have hinp : InputsFor c ((mkTurn stA stB sent).dirs c.party) inp := by
    rw [hinp_eq, hdir]
    exact inputsFor_pqInputs hwf hload_enc
      (fun f hf => (hnil f hf).elim) (fun f hf => (hnil f hf).elim) hco_lt
  have hscr : scrub (filesOf (inp.files ++ encodeDir myParams st')) =
      filesOf (encodeDir myParams st') := by
    rw [hinp_eq]
    exact scrub_filesOf_pqInputs_accept myParams st st' c.cmd c.bundle c.coins c.stdin
      (fun f hf => (hnil f hf).elim) (fun f hf => (hnil f hf).elim) (sub_of_fst_sub hsub)
  exact CliTraces.step hleaks hval hinp hrun ((hafter _ hscr).symm ▸ hnext)

theorem step_send {withOpk : Bool} {X : UnreachedPqxdhPrimitives} {run : CliRun}
    (hSpec : CliSpecPqxdh run X myParams)
    {stA stB st st' stA' stB' : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {sent : List HwBytes} {c : CliCall} {coinsVec : List.Vector (BitVec 8) 64} {out body : HwBytes}
    {leaks evs : List CliEvent} (hwf : PqxdhPartyInSpecDomain myParams st)
    (hsess : st.session = some (x, g)) (hok : PqDirOk st)
    (hp_or : c.party = (mkRecords withOpk).alice ∨ c.party = (mkRecords withOpk).bob)
    (hdir : (mkTurn stA stB sent).dirs c.party = filesOf (encodeDir myParams st))
    (hpe : partyAddress st.party.other = peerOf (mkRecords withOpk) c.party)
    (hpath : sessionPathOf (mkRecords withOpk) c.party = sessionFile (partyAddress st.party.other))
    (hcmd : c.cmd = .send (peerOf (mkRecords withOpk) c.party)) (hbun : c.bundle = [])
    (hcoins : coinsVec.toList = c.coins) (hco_len : c.coins.length = 64)
    (hin_len : c.stdin.length ≤ maxPlaintextBytes) (hsent_len : sent.length < 2 ^ 32 - 1)
    (hmod : pqSendModel myParams st c.stdin c.coins = some (some (st', out)))
    (hload_enc : EncPathsOk st) (hsub : EncPathsSub st st')
    (hafter : ∀ files, scrub files = filesOf (encodeDir myParams st') →
      (mkTurn stA stB sent).after (mkRecords withOpk) c 0 out files = mkTurn stA' stB' (sent ++ [body]))
    (hleaks : LeaksFrom (mkRecords withOpk) (mkTurn stA stB sent) leaks)
    (hnext : HTrace withOpk run stA' stB' (sent ++ [body]) evs) :
    HTrace withOpk run stA stB sent (leaks ++ .run (runEventOf c (some (0, out))) :: evs) := by
  have hrec : (mkTurn stA stB sent).records (mkRecords withOpk) c.party ≠ none := by
    rw [records_some_of_session hdir hsess hpath hok]; simp
  have hin_lt : c.stdin.length < 2 ^ 32 := Nat.lt_of_le_of_lt hin_len (by decide)
  refine step_noBundle (inp := pqSendInputs myParams st c.stdin coinsVec) hwf hdir hbun (by omega)
    (by unfold pqSendInputs; rw [hpe, ← hcmd, hbun, hcoins])
    ⟨by rw [hcmd]; exact hco_len, by unfold StdinBounded; rw [hcmd]; exact hin_lt,
      hdir ▸ filesBounded_of_wfPq hwf, (fun h => nomatch h),
      by rw [hcmd]; exact ⟨hp_or, rfl, hbun, hsent_len, hrec⟩⟩
    ?_ hload_enc hsub hafter hleaks hnext
  have hsc : ¬ List.length c.stdin > stdinCapBytes := Nat.not_lt.mpr (Nat.le_trans hin_len (by decide))
  show run _ = _
  rw [(hSpec st hwf).2.1 c.stdin coinsVec hin_lt, ite_eq_right hsc, ite_eq_right (Nat.not_lt.mpr hin_len), hcoins, hmod]; rfl

theorem step_recv_prekey_bob {withOpk : Bool} {X : UnreachedPqxdhPrimitives} {run : CliRun}
    (hSpec : CliSpecPqxdh run X myParams) {stA stB stB' : PqParty} {sent : List HwBytes}
    {c : CliCall} {m : PreKeyMessageFields} {rc : BitVec 256} {pt : HwBytes} {evs : List CliEvent}
    (hwf : PqxdhPartyInSpecDomain myParams stB) (hpty : stB.party = Party.B)
    (hp : c.party = "bob") (hcmd : c.cmd = .recv (peerOf (mkRecords withOpk) "bob"))
    (hbun : c.bundle = []) (hstdin : c.stdin = wirePrekey :: m.bytes)
    (hcoins : keyToBytes32 rc = c.coins) (hco_len : c.coins.length = 32) (hsb_in : StdinBounded c)
    (hin_len : m.inner.length + 2048 < 2 ^ 32 ∧ (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hmatch : ∀ x g, stB.session = some (x, g) → PqSessionMatches x g m)
    (hfrom : ∀ q, parsePreKeyWire c.stdin = some q → PqFromHonest sent q.message)
    (hmod : pqRecvPrekeyModel X myParams stB m rc = some (some (stB', pt)))
    (hnm : ¬ PreKeyNoMatch (mkRecords withOpk) (mkTurn stA stB sent) c)
    (hload_enc : EncPathsOk stB) (hsub : EncPathsSub stB stB')
    (hnext : HTrace withOpk run stA stB' sent evs) :
    HTrace withOpk run stA stB sent (.run (runEventOf c (some (0, pt))) :: evs) := by
  have hrb : (mkRecords withOpk).bob = "bob" := by cases withOpk <;> rfl
  have hdir : (mkTurn stA stB sent).dirs c.party = filesOf (encodeDir myParams stB) := by
    simp [mkTurn, hp, show ("bob" : String) ≠ "alice" by decide]
  refine step_noBundle (inp := pqRecvInputs myParams stB (wirePrekey :: m.bytes) rc) (leaks := []) hwf hdir hbun (by omega)
    (by unfold pqRecvInputs
        have hpe : partyAddress stB.party.other = peerOf (mkRecords withOpk) "bob" := by rw [hpty]; cases withOpk <;> rfl
        rw [hpe, ← hcmd, hbun, hcoins, ← hstdin])
    ⟨by rw [hcmd]; exact hco_len, hsb_in, hdir ▸ filesBounded_of_wfPq hwf, (fun h => nomatch h),
      by rw [hcmd]; exact ⟨.inr (hp.trans hrb.symm), by rw [hp], hbun,
        .inr ⟨hp.trans hrb.symm, .inl (by rw [hstdin, List.head?_cons]; decide), hfrom⟩⟩⟩
    ?_ hload_enc hsub (fun _ hscr => after_bob hp hnm hscr (by simp [hcmd])) (fun _ h => nomatch h) hnext
  show run _ = _; rw [(hSpec stB hwf).2.2.2.1 m rc hin_len.1 hmatch, ite_eq_right (Nat.not_lt.mpr hin_len.2), hmod]; rfl

theorem step_recv_whisper {withOpk : Bool} {X : UnreachedPqxdhPrimitives} {run : CliRun}
    (hSpec : CliSpecPqxdh run X myParams)
    {stA stB st st' stA' stB' : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {sent : List HwBytes} {c : CliCall} {body : HwBytes} {rc : BitVec 256} {pt : HwBytes}
    {evs : List CliEvent} (hwf : PqxdhPartyInSpecDomain myParams st)
    (hsess : st.session = some (x, g)) (hok : PqDirOk st)
    (hp_or : c.party = (mkRecords withOpk).alice ∨ c.party = (mkRecords withOpk).bob)
    (hdir : (mkTurn stA stB sent).dirs c.party = filesOf (encodeDir myParams st))
    (hpe : partyAddress st.party.other = peerOf (mkRecords withOpk) c.party)
    (hpath : sessionPathOf (mkRecords withOpk) c.party = sessionFile (partyAddress st.party.other))
    (hcmd : c.cmd = .recv (peerOf (mkRecords withOpk) c.party)) (hbun : c.bundle = [])
    (hstdin : c.stdin = wireWhisper :: body) (hcoins : keyToBytes32 rc = c.coins)
    (hco_len : c.coins.length = 32) (hsb_in : StdinBounded c)
    (hbody_len : (wireWhisper :: body).length ≤ stdinCapBytes) (hmem : body ∈ sent)
    (hmod : pqRecvWhisperModel myParams st body rc = some (some (st', pt)))
    (hload_enc : EncPathsOk st) (hsub : EncPathsSub st st')
    (hafter : ∀ files, scrub files = filesOf (encodeDir myParams st') →
      (mkTurn stA stB sent).after (mkRecords withOpk) c 0 pt files = mkTurn stA' stB' sent)
    (hnext : HTrace withOpk run stA' stB' sent evs) :
    HTrace withOpk run stA stB sent (.run (runEventOf c (some (0, pt))) :: evs) := by
  have hrec : (mkTurn stA stB sent).records (mkRecords withOpk) c.party ≠ none := by
    rw [records_some_of_session hdir hsess hpath hok]; simp
  refine step_noBundle (inp := pqRecvInputs myParams st (wireWhisper :: body) rc) (leaks := []) hwf hdir hbun (by omega)
    (by unfold pqRecvInputs; rw [hpe, ← hcmd, hbun, hcoins, ← hstdin])
    ⟨by rw [hcmd]; exact hco_len, hsb_in, hdir ▸ filesBounded_of_wfPq hwf, (fun h => nomatch h),
      by rw [hcmd]; exact ⟨hp_or, rfl, hbun, .inl ⟨hrec, body, hstdin, pqFromHonest_of_mem hmem⟩⟩⟩
    ?_ hload_enc hsub hafter (fun _ h => nomatch h) hnext
  have hblt : body.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hbody_len) (by decide)
  show run _ = _; rw [(hSpec st hwf).2.2.1 body rc hblt, ite_eq_right (Nat.not_lt.mpr hbody_len), hmod]; rfl

/-! ## Assembled 3-Call Handshake `CliTraces` -/

theorem cliTraces_handshake (withOpk : Bool) (X : UnreachedPqxdhPrimitives) (run : CliRun)
    (hSpec : CliSpecPqxdh run X myParams) :
    CliTraces (runFnToRelation run) myInterp (mkRecords withOpk)
      (CliTurn.init (initDirs myInterp (mkRecords withOpk))) (evsOf withOpk) := by
  rw [initTurn_eq withOpk]; unfold evsOf
  have hsent0 : (sentBody (wire0 withOpk)).toList = [(pkMsg0 withOpk).inner] := by cases withOpk <;> decide +kernel
  have hmsg0 : ∀ q, parsePreKeyWire (wire0 withOpk) = some q → q.message = (pkMsg0 withOpk).inner := fun q hq => by
    have hp : (parsePreKeyWire (wire0 withOpk)).map (·.message) = some (pkMsg0 withOpk).inner := by cases withOpk <;> decide +kernel
    rw [hq] at hp; exact Option.some.inj hp
  have hnm2 : ¬ PreKeyNoMatch (mkRecords withOpk)
      (mkTurn (stA2_cli withOpk) (stB0_cli withOpk) [(pkMsg0 withOpk).inner]) (call2 withOpk) := by
    rintro ⟨_, _, _, rec_, hrec, _⟩
    have hrec0 : (mkTurn (stA2_cli withOpk) (stB0_cli withOpk) [(pkMsg0 withOpk).inner]).records (mkRecords withOpk) "bob" = none :=
      records_none_of_dir (st := stB0_cli withOpk) (by simp [mkTurn, show ("bob" : String) ≠ "alice" by decide]) (by cases withOpk <;> decide)
    change (mkTurn _ _ _).records (mkRecords withOpk) "bob" = some rec_ at hrec; rw [hrec0] at hrec; cases hrec
  refine step_init hSpec (step_send hSpec (wfPq_stA1 withOpk) rfl
    ⟨by cases withOpk <;> decide, by cases withOpk <;> decide, rfl, by cases withOpk <;> decide⟩
    (c := call1 withOpk) (coinsVec := cSend0Vec) (body := (pkMsg0 withOpk).inner) (leaks := [])
    (.inl (by cases withOpk <;> rfl)) (by simp [mkTurn, call1])
    (by cases withOpk <;> rfl) (by cases withOpk <;> rfl) rfl rfl rfl
    (by cases withOpk <;> decide) (by cases withOpk <;> decide) (by decide) (sendStep_eq withOpk)
    (by cases withOpk <;> (dsimp only [encodeDir, stA1_cli, stA0_cli, List.map, List.flatten]; decide))
    (by cases withOpk <;> (dsimp only [encodeDir, stA1_cli, stA2_cli, stA0_cli, List.map, List.flatten]; decide))
    (fun _ hscr => after_alice rfl hscr (by simp [call1, hsent0])) (fun _ h => nomatch h)
    (step_recv_prekey_bob hSpec (wfPq_stB0 withOpk) (by cases withOpk <;> rfl)
      (c := call2 withOpk) rfl rfl rfl (wire0_eq withOpk) (keyToBytes32_rcVal withOpk)
      (by cases withOpk <;> decide)
      (stdinBounded_recv_of_len rfl (by cases withOpk <;> decide +kernel) (by cases withOpk <;> decide +kernel))
      (by cases withOpk <;> decide +kernel) (fun _ _ hs => by cases withOpk <;> cases hs)
      (fun q hq => pqFromHonest_of_mem (by rw [hmsg0 q hq]; simp)) (recvStep_eq_any X withOpk) hnm2
      (by cases withOpk <;> (dsimp only [encodeDir, stB0_cli, List.map, List.flatten]; decide))
      (by cases withOpk <;> (dsimp only [encodeDir, stB0_cli, stB1_cli, List.map, List.flatten]; decide))
      (CliTraces.done _)))

end Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCliTraces
