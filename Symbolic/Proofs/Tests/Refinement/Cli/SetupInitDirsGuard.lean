/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg
import Symbolic.Proofs.Tests.Refinement.Cli.ParStdinIff -- shake: keep
public import LibsignalBinary.UntrustedSpecs.SignalSession.FsFoldDefs
import LibsignalBinary.UntrustedSpecs.SignalSession.FsFold
import LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs

/-!
# Guard Lemmas for Bob's Initial Last-Resort Kyber Pre-Key Record in `initDirs`

Proves that for every `interp` and well-formed `ProtocolSetupWF r`, Bob's initial
`last-resort-kyber-pre-keys/<kpkId>` file in `initDirs` decodes under
`SignedPreKeyRecordStructure.decode` to the record written by `bobPreKeyFiles`, whose `privateKey`
has length `3169` and leading type byte `0x08`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Refinement.Cli

open Arm64 Arm64.Process
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.SignalSession (filesOf fsView stdioPaths oneTimePreKeyFile
  lastResortKyberPreKeyFile baseKeysFile filesFold)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  norm_baseKeysFile norm_lastResortKyberPreKeyFile norm_oneTimePreKeyFile
)
open LibsignalBinary.UntrustedSpecs.SignalSession (initFsState_entries)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)

private theorem step_entries_two {d0 s0 : String} (fs : FsState) (p : String) (bs : HwBytes)
    (d s : String) (hn : normalizePath p = [d, s]) :
    ((((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))).entries [d0, s0] =
      if [d0, s0] == [d, s] then some (.file bs) else fs.entries [d0, s0] := by
  simp only [FsState.setFile, hn, FsPath.nonEmptyPrefixes, List.map_cons, List.map_nil,
    List.dropLast, List.foldl_cons, List.foldl_nil, FsState.setEntry]
  cases ([d0, s0] == [d, s]) with
  | true => rfl
  | false => rw [beq_false_of_ne (by simp)]; rfl

/-- Bob's initial `last-resort-kyber-pre-keys/<kpkId>` file in `initDirs` decodes under
`SignedPreKeyRecordStructure.decode` to the exact `SignedPreKeyRecordStructure` written by
`bobPreKeyFiles`. -/
theorem initDirs_bob_lastResortKyber_decode
    (interp : ExternInterpretation) (r : ProtocolSetup) (hr : ProtocolSetupWF r) :
    ∃ bs : HwBytes, initDirs interp r r.bob (lastResortKyberPreKeyFile r.kpkId) = some bs ∧
      SignedPreKeyRecordStructure.decode bs = some ⟨r.kpkId, kyberKey (r.opaqueBytes (setupPublic r 6)),
          kyberKey (r.kyberSecB.drop 1), r.opaqueBytes (setupPublic r 7), 0⟩ := by
  obtain ⟨hne, _, _, _, hk6, hs7, hsecB, _⟩ := hr
  let m : SignedPreKeyRecordStructure :=
    ⟨r.kpkId, kyberKey (r.opaqueBytes (setupPublic r 6)),
      kyberKey (r.kyberSecB.drop 1), r.opaqueBytes (setupPublic r 7), 0⟩
  let d0 := "last-resort-kyber-pre-keys"; let s0 := toString r.kpkId.toNat
  have hnk : normalizePath (lastResortKyberPreKeyFile r.kpkId) = [d0, s0] :=
    norm_lastResortKyberPreKeyFile r.kpkId
  have hnbk : normalizePath (baseKeysFile r.kpkId) = [d0, s0 ++ ".base-keys"] :=
    norm_baseKeysFile r.kpkId
  have hstd : [d0, s0] ∉ stdioPaths.map normalizePath := fun hm =>
    nomatch (show ∀ q ∈ stdioPaths.map normalizePath, q.length = 1 by decide) [d0, s0] hm
  have hbk_ne : ([d0, s0] == [d0, s0 ++ ".base-keys"]) = false := beq_false_of_ne fun heq => by
    injection heq with _ hs; injection hs with hs _
    have hl := congrArg (fun x => x.toList.length) hs; rw [String.toList_append, List.length_append] at hl
    have h10 : ".base-keys".toList.length = 10 := by decide
    omega
  let kpkPair : String × HwBytes := (lastResortKyberPreKeyFile r.kpkId, m.encode)
  let bkPair : String × HwBytes := (baseKeysFile r.kpkId, [])
  let opkList : List (String × HwBytes) := if r.withOpk then
    [(oneTimePreKeyFile r.opkId, CryptoVerification.RecordCodecs.PreKeyRecordStructure.encode
        ⟨r.opkId, ecKey (pubBytes interp (secretBytes r 6)), secretBytes r 6⟩)] else []
  let L := commonFiles interp r r.bob ++ bobPreKeyFiles interp r
  have hL : L = (commonFiles interp r r.bob ++
      [(CryptoVerification.SignalSession.signedPreKeyFile r.spkId, SignedPreKeyRecordStructure.encode
          ⟨r.spkId, ecKey (pubBytes interp (secretBytes r 2)), secretBytes r 2,
            r.opaqueBytes (setupPublic r 5), 0⟩)]) ++ [kpkPair] ++ ([bkPair] ++ opkList) := by
    simp [L, bobPreKeyFiles, kpkPair, bkPair, opkList, m, List.append_assoc,
      ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm,
      ProtocolSetup.pqpkSigTerm, ProtocolSetup.opkSecBytes]
  have hfold_opk : ∀ fs : FsState, (filesFold opkList fs).entries [d0, s0] = fs.entries [d0, s0] := fun fs => by
    dsimp only [opkList]; cases r.withOpk with
    | false => rfl
    | true =>
      simp only [↓reduceIte, filesFold, List.foldl_cons, List.foldl_nil]
      rw [step_entries_two fs _ _ _ _ (norm_oneTimePreKeyFile r.opkId),
        beq_false_of_ne (fun h => by injection h with hd _; exact absurd hd (by decide))]
      rfl
  have hentries : (filesFold L {}).entries [d0, s0] = some (.file m.encode) := by
    rw [hL]; simp only [filesFold, List.foldl_append]
    change (filesFold opkList (filesFold [bkPair] (filesFold [kpkPair] _))).entries [d0, s0] = _
    rw [hfold_opk]; simp only [filesFold, List.foldl_cons, List.foldl_nil]
    rw [step_entries_two _ _ _ _ _ hnbk, hbk_ne, step_entries_two _ _ _ _ _ hnk, beq_self_eq_true]; rfl
  have hlookup : initDirs interp r r.bob (lastResortKyberPreKeyFile r.kpkId) = some m.encode := by
    simp only [initDirs, hne.symm, ↓reduceIte, filesOf, fsView,
      ite_eq_right_iff.mpr (fun hm => absurd (hnk ▸ hm) hstd)]
    have hget : (Process.initFsState { files := L }).files (lastResortKyberPreKeyFile r.kpkId) = some (.file m.encode) := by
      simp only [FsState.files, FsState.getEntry, hnk, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [initFsState_entries { files := L } [d0, s0] hstd]; exact hentries
    rw [hget]
  exact ⟨m.encode, hlookup, LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.SignedPreKeyRecordStructure.decode_encode m
    (by simp [m, kyberKey, ProtocolSetup.pqpkPubTerm] at hk6 ⊢; omega)
    (by simp [m, kyberKey, hsecB])
    (by simp [m, ProtocolSetup.pqpkSigTerm] at hs7 ⊢; omega)⟩

/-- Under `ProtocolSetupWF r`, Bob's `lastResortKyberPreKeyFile r.kpkId` entry in `initDirs`
decodes to a `SignedPreKeyRecordStructure` whose `privateKey` has length `3169` and leading type
byte `0x08`. -/
theorem initDirs_bob_lastResortKyber_privateKey
    (interp : ExternInterpretation) (r : ProtocolSetup) (hr : ProtocolSetupWF r) :
    ∃ (bs : HwBytes) (rec : SignedPreKeyRecordStructure),
      initDirs interp r r.bob (lastResortKyberPreKeyFile r.kpkId) = some bs ∧
      SignedPreKeyRecordStructure.decode bs = some rec ∧
      rec.privateKey.length = 3169 ∧ rec.privateKey[0]? = some 0x08#8 := by
  obtain ⟨bs, hbs, hdec⟩ := initDirs_bob_lastResortKyber_decode interp r hr
  exact ⟨bs, _, hbs, hdec, by simp [kyberKey, hr.2.2.2.2.2.2.1], rfl⟩

end Symbolic.Proofs.Tests.Refinement.Cli
