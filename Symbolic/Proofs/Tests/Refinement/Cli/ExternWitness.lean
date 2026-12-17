/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ByteSpecs
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
import Init.Data.Repr
import Init.Data.String.Defs
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import DY.ALaCarte.Basic
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg
import Symbolic.Proofs.Swarm.CREF.Cli.DirCodecBridge
import Symbolic.Proofs.Tests.Refinement.Cli.FilesVisibleTest -- shake: keep
public import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ExternWitness -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Swarm.CREF.Cli.RetiredAsmLevelSecurity
public import LibsignalBinary.UntrustedSpecs.SignalSession.FsFoldDefs
import LibsignalBinary.UntrustedSpecs.Cli.AddressParams
import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec

/-!
# Non-Vacuity and Witness Tests for `Composed/Cli/`

Constructs concrete witness interpretation `cliWitnessInterp` and hooks `cliWitnessHooks`
proving `CompExternsSatisfiableCli`, provides directory/bundle helpers (`CliFilePath`,
`filesOf_append_or`, `inputsFor_of_cliFilePaths`, `filesBounded_of_cliFilePaths`,
`honestPublicBundle`), and proves satisfiability of `ValidCall` and `CliTracesMoves`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Refinement.Cli

open DY
open Arm64 (FsPath normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.SignalSession (Inputs Outcome PublicBundle CliHooks filesOf
  stdioPaths partyDirs bundleDir coinsFile sessionFile signedPreKeyFile
  lastResortKyberPreKeyFile baseKeysFile)
open CryptoVerification.SignalSession.Address (text)
open CryptoGames.CBC (AesKey)
open CryptoGames.LibsignalSession (aesCbcDecrypt aesCbcEncrypt)
open CryptoVerification.LibsignalProtoCodec (encodeVarintAux)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli
  (aesWitnessInterp_total aesWitnessInterp_cryptoEquationsHold aesWitnessInterp_contracts aesWitnessHooks
   aesWitnessHooks_agree)
open Symbolic.Swarm.CREF (b1_setupRandomsAt_eq)

/-! ## AES-256-CBC over the Identity Block Cipher -/

section AesCbcIdentity

@[expose] def idBlock : AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block := fun _ b => b

private theorem cbcEncrypt_eq (f : ByteSpecs.Block → ByteSpecs.Block) :
    ∀ (iv : ByteSpecs.Block) {n : Nat} (P : List.Vector ByteSpecs.Block n),
      CryptoGames.CBC.cbcEncrypt f iv P = ByteSpecs.cbcEncrypt f iv P
  | _, 0, _ => rfl
  | iv, _ + 1, P => by
    simp only [CryptoGames.CBC.cbcEncrypt, ByteSpecs.cbcEncrypt, cbcEncrypt_eq f _ P.tail]

private theorem cbcDecryptBlocks_eq (g : ByteSpecs.Block → ByteSpecs.Block) (iv : ByteSpecs.Block) :
    ∀ (cs : List ByteSpecs.Block),
      CryptoGames.CBC.cbcDecryptBlocks g iv cs = ByteSpecs.cbcDecryptBlocks g iv cs
  | [] => rfl
  | c :: cs => by
    simp only [CryptoGames.CBC.cbcDecryptBlocks, ByteSpecs.cbcDecryptBlocks,
      cbcDecryptBlocks_eq g c cs]

theorem aesCbcEncrypt_eq_byteSpecs (E : AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : AesKey) (iv : CryptoGames.CBC.Block) (p : List (BitVec 8)) :
    aesCbcEncrypt E k iv p = (ByteSpecs.cbcEncrypt (E k) iv
        (ByteSpecs.pkcs7Blocks (⟨p, rfl⟩ : ByteSpecs.Plain p.length))).toList.flatMap
        ByteSpecs.blockToBytesLE :=
  congrArg (fun v => v.toList.flatMap ByteSpecs.blockToBytesLE)
    (cbcEncrypt_eq (E k) iv (ByteSpecs.pkcs7Blocks (⟨p, rfl⟩ : ByteSpecs.Plain p.length)))

theorem aesCbcDecrypt_eq_byteSpecs (D : AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : AesKey) (iv : CryptoGames.CBC.Block) (c : List (BitVec 8)) :
    aesCbcDecrypt D k iv c = ByteSpecs.cbcDecRaw D k iv c := by
  unfold aesCbcDecrypt CryptoGames.CBC.cbcDecRaw ByteSpecs.cbcDecRaw
  have hch : CryptoGames.CBC.chunks16 c = ByteSpecs.chunks16 c := rfl
  rw [hch, cbcDecryptBlocks_eq]; rfl

private theorem eq_replicate_of_all_beq : ∀ (l : List (BitVec 8)) (x : BitVec 8),
      l.all (· == x) = true → l = List.replicate l.length x
  | [], _, _ => rfl
  | _ :: ys, x, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [h.1, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact eq_replicate_of_all_beq ys x h.2

private theorem length_cbcDecryptBlocks (g : ByteSpecs.Block → ByteSpecs.Block) :
    ∀ (iv : ByteSpecs.Block) (cs : List ByteSpecs.Block),
      (ByteSpecs.cbcDecryptBlocks g iv cs).length = cs.length
  | _, [] => rfl
  | _, c :: cs => by simp [ByteSpecs.cbcDecryptBlocks, length_cbcDecryptBlocks g c cs]

private def cbcEncryptListF (f : ByteSpecs.Block → ByteSpecs.Block) (iv : ByteSpecs.Block) :
    List ByteSpecs.Block → List ByteSpecs.Block
  | [] => []
  | b :: bs => f (b ^^^ iv) :: cbcEncryptListF f (f (b ^^^ iv)) bs

private theorem toList_cbcEncrypt_f (f : ByteSpecs.Block → ByteSpecs.Block) :
    ∀ (iv : ByteSpecs.Block) {n : Nat} (P : List.Vector ByteSpecs.Block n),
      (ByteSpecs.cbcEncrypt f iv P).toList = cbcEncryptListF f iv P.toList
  | _, 0, ⟨[], _⟩ => rfl
  | iv, _ + 1, ⟨b :: bs, h⟩ => by
    simp only [ByteSpecs.cbcEncrypt, List.Vector.toList_cons]
    exact congrArg (f (b ^^^ iv) :: ·) (toList_cbcEncrypt_f f (f (b ^^^ iv)) ⟨bs, by simpa using h⟩)

private theorem cbcEncryptListF_cbcDecryptBlocks (f : ByteSpecs.Block → ByteSpecs.Block)
    (hf : ∀ x, f (f x) = x) :
    ∀ (iv : ByteSpecs.Block) (cs : List ByteSpecs.Block),
      cbcEncryptListF f iv (ByteSpecs.cbcDecryptBlocks f iv cs) = cs
  | _, [] => rfl
  | iv, c :: cs => by
    have hxor : f ((f c ^^^ iv) ^^^ iv) = c := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, hf]
    simp only [ByteSpecs.cbcDecryptBlocks, cbcEncryptListF, hxor,
      cbcEncryptListF_cbcDecryptBlocks f hf c cs]

private theorem chunks16_pkcs7Bytes (p : List (BitVec 8)) :
    ByteSpecs.chunks16 (ByteSpecs.pkcs7Bytes (⟨p, rfl⟩ : ByteSpecs.Plain p.length)) =
      (ByteSpecs.pkcs7Blocks (⟨p, rfl⟩ : ByteSpecs.Plain p.length)).toList := by
  unfold ByteSpecs.chunks16 ByteSpecs.pkcs7Blocks
  rw [List.Vector.toList_ofFn]
  have hlen : (ByteSpecs.pkcs7Bytes (⟨p, rfl⟩ : ByteSpecs.Plain p.length)).length / 16 =
      ByteSpecs.nBlocks p.length := by
    simp only [ByteSpecs.pkcs7Bytes, List.length_append, List.Vector.toList_mk,
      List.length_replicate, ByteSpecs.padLen, ByteSpecs.nBlocks]; omega
  refine List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp

theorem aesCbcEncrypt_of_decrypt_involutive
    (B : AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (hinv : ∀ k b, B k (B k b) = b) (c p : List (BitVec 8)) (k : AesKey)
    (iv : CryptoGames.CBC.Block) (hdec : aesCbcDecrypt B k iv c = some p) :
    aesCbcEncrypt B k iv p = c := by
  rw [aesCbcDecrypt_eq_byteSpecs] at hdec; rw [aesCbcEncrypt_eq_byteSpecs]
  unfold ByteSpecs.cbcDecRaw at hdec
  split at hdec; · cases hdec
  rename_i hct; push Not at hct; obtain ⟨_, hmod⟩ := hct
  set P := ByteSpecs.cbcDecryptBlocks (B k) iv (ByteSpecs.chunks16 c)
  set bs := P.flatMap ByteSpecs.blockToBytesLE
  have hbslen : bs.length = 16 * (c.length / 16) := by
    rw [ByteSpecs.length_flatMap_blockToBytesLE, length_cbcDecryptBlocks]; simp [ByteSpecs.chunks16]
  unfold ByteSpecs.pkcs7Unpad at hdec
  cases hlast : bs.getLast? with
  | none => simp [hlast] at hdec
  | some last =>
    simp only [hlast] at hdec
    split at hdec; · cases hdec
    rename_i hbounds; push Not at hbounds; obtain ⟨hn0, hn16, hnlen⟩ := hbounds
    split at hdec; swap; · cases hdec
    rename_i hall; injection hdec with hp
    have hdrop : bs.drop (bs.length - last.toNat) = List.replicate last.toNat last := by
      have h := eq_replicate_of_all_beq _ _ hall
      rwa [show (bs.drop (bs.length - last.toNat)).length = last.toNat by rw [List.length_drop]; omega] at h
    have hpad : ByteSpecs.padLen p.length = last.toNat := by
      unfold ByteSpecs.padLen; rw [← hp, List.length_take, hbslen]; omega
    have hlast_eq : BitVec.ofNat 8 (ByteSpecs.padLen p.length) = last := by rw [hpad]; simp
    have hbs_eq : bs = ByteSpecs.pkcs7Bytes (⟨p, rfl⟩ : ByteSpecs.Plain p.length) := by
      rw [← List.take_append_drop (bs.length - last.toNat) bs, hp, hdrop, ← hpad, ← hlast_eq]; rfl
    have hP_eq : P = (ByteSpecs.pkcs7Blocks (⟨p, rfl⟩ : ByteSpecs.Plain p.length)).toList := by
      simpa [bs, ByteSpecs.chunks16_flatMap, chunks16_pkcs7Bytes] using congrArg ByteSpecs.chunks16 hbs_eq
    rw [toList_cbcEncrypt_f (B k), ← hP_eq,
      cbcEncryptListF_cbcDecryptBlocks (B k) (hinv k) iv (ByteSpecs.chunks16 c)]
    exact ByteSpecs.flatMap_ofFn_chunks16 (c.length / 16) c (by omega)

theorem le_length_aesCbcEncrypt (E : AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : AesKey) (iv : CryptoGames.CBC.Block) (p : List (BitVec 8)) :
    16 ≤ (aesCbcEncrypt E k iv p).length := by
  rw [aesCbcEncrypt_eq_byteSpecs, ByteSpecs.length_flatMap_blockToBytesLE, List.Vector.toList_length]
  simp only [ByteSpecs.nBlocks]; omega

end AesCbcIdentity

/-! ## Witness Interpretation and Hooks (`CompExternsSatisfiableCli`) -/

@[expose] def cliWitnessInterp : ExternInterpretation := fun s args =>
  if s = DY.Libsignal.Refinement.aesCbcEncryptSymbol then
    match args with
    | [p, k, iv] =>
      some (aesCbcEncrypt idBlock (CryptoGames.HKDF.bytesToKey32 k)
        (CryptoGames.CBC.bytesToBlock iv) p)
    | _ => none
  else if s = DY.Libsignal.Refinement.aesCbcDecryptSymbol then
    match args with
    | [c, k, iv] =>
      aesCbcDecrypt idBlock (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) c
    | _ => none
  else Symbolic.Proofs.Swarm.WIT.Pure.witnessInterpretation s args

theorem cliWitnessInterp_total : ExternInterpretationTotalOnUsedSymbols cliWitnessInterp :=
  aesWitnessInterp_total idBlock idBlock

theorem cliWitnessInterp_cryptoEquationsHold : ExternCryptoLawsHold cliWitnessInterp :=
  aesWitnessInterp_cryptoEquationsHold
    (fun k iv pt => by
      rw [aesCbcEncrypt_eq_byteSpecs, aesCbcDecrypt_eq_byteSpecs]
      exact ByteSpecs.cbcDecRaw_correct (fun _ _ => rfl) k iv (⟨pt, rfl⟩ : ByteSpecs.Plain pt.length))
    (fun c k iv p h => aesCbcEncrypt_of_decrypt_involutive idBlock (fun _ _ => rfl) c p k iv h)

theorem cliWitnessInterp_contracts : ExternContractsHoldCli cliWitnessInterp :=
  aesWitnessInterp_contracts cliWitnessInterp_cryptoEquationsHold

@[expose] def cliWitnessMlKem : CryptoVerification.LibsignalSpqrV1.MlKem :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessMlKem

@[expose] def cliWitnessBcmp (a b : List (BitVec 8)) : BitVec 64 :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessBcmp a b

theorem cliWitnessBcmp_ok (a b : List (BitVec 8)) (hlen : a.length = b.length) :
    (cliWitnessBcmp a b).setWidth 32 = 0#32 ↔ a = b :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.cliWitnessBcmp_ok a b hlen

@[expose] def cliWitnessHooks : CliHooks := aesWitnessHooks idBlock idBlock

theorem cliWitnessHooks_agree : HooksMatchInterpretation cliWitnessInterp cliWitnessHooks :=
  aesWitnessHooks_agree idBlock idBlock

/-- `CompExternsSatisfiableCli` holds, witnessed by `cliWitnessInterp` and `cliWitnessHooks`. -/
theorem comp_externsSatisfiable_cli_test : CompExternsSatisfiableCli :=
  ⟨cliWitnessInterp, cliWitnessHooks, cliWitnessInterp_total, cliWitnessInterp_contracts,
   cliWitnessHooks_agree⟩

/-! ## Pointwise `filesOf` Overlay and Boundedness Helpers -/

@[expose] def cliParentDirs : List String :=
  ["bundle", "identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
   "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]

@[expose] def CliFilePath (p : String) : Prop := (normalizePath p).isEmpty = false ∧
  (∀ d ∈ cliParentDirs, normalizePath p ≠ [d]) ∧
  (∀ pref ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast,
    ∃ d ∈ cliParentDirs, pref = [d]) ∧
  normalizePath p ∉ stdioPaths.map normalizePath ∧
  Arm64.hasLeadingSlash p = false ∧
  Arm64.hasDotDot p = false

instance (p : String) : Decidable (CliFilePath p) := by unfold CliFilePath; infer_instance

@[expose] def cliStepAt (q : FsPath) (v : Option HwBytes) (x : String × HwBytes) : Option HwBytes :=
  if q = normalizePath x.1 then some x.2 else v

@[expose] def cliEvalAt (q : FsPath) (v : Option HwBytes) (l : List (String × HwBytes)) :
    Option HwBytes :=
  l.foldl (cliStepAt q) v

private theorem mem_topFileDirs_iff (d : String) : d ∈ SDet.topFileDirs ↔ d ∈ cliParentDirs := by
  simp only [SDet.topFileDirs, cliParentDirs, List.mem_cons, List.not_mem_nil, or_false]; tauto

private theorem regularFileList_of_cliFilePaths {l : List (String × HwBytes)}
    (hl : ∀ x ∈ l, CliFilePath x.1) : SDet.RegularFileList l := fun f hf => by
  obtain ⟨hne, hnd, hpref, hstd, _, _⟩ := hl f hf
  refine ⟨fun h => by simp [h] at hne, hstd, fun d hd => hnd d ((mem_topFileDirs_iff d).mp hd),
    fun pref hp => let ⟨d, hd, heq⟩ := hpref pref hp; ⟨d, (mem_topFileDirs_iff d).mpr hd, heq⟩⟩

private theorem cliEvalAt_eq_pFold (q : FsPath) :
    ∀ (l : List (String × HwBytes)) (v : Option HwBytes), cliEvalAt q v l = SDet.pFold q l v
  | [], _ => rfl
  | x :: xs, v => by
    have ih := cliEvalAt_eq_pFold q xs (if q = normalizePath x.1 then some x.2 else v)
    simpa only [cliEvalAt, SDet.pFold, List.foldl_cons, cliStepAt, beq_iff_eq] using ih

theorem cliFilesOf_eq_evalAt {l : List (String × HwBytes)} (hl : ∀ x ∈ l, CliFilePath x.1)
    (p : String) :
    filesOf l p =
      if normalizePath p ∈ stdioPaths.map normalizePath then none
      else if (normalizePath p).isEmpty then none
      else cliEvalAt (normalizePath p) none l := by
  have hreg := regularFileList_of_cliFilePaths hl
  rw [SDet.filesOf_eq_optFold hreg p]
  change SDet.pFold (normalizePath p) l none = _
  split
  · next hstd => exact SDet.pFold_eq_none_of_forall_ne fun f hf he => (hreg f hf).2.1 (he ▸ hstd)
  · split
    · next hemp =>
      exact SDet.pFold_eq_none_of_forall_ne fun f hf he => (hreg f hf).1 (he ▸ List.isEmpty_iff.mp hemp)
    · rw [cliEvalAt_eq_pFold]

theorem cliEvalAt_or (q : FsPath) (l2 : List (String × HwBytes)) (v1 : Option HwBytes) :
    cliEvalAt q v1 l2 = (cliEvalAt q none l2).or v1 := by
  rw [cliEvalAt_eq_pFold, cliEvalAt_eq_pFold]; exact SDet.pFold_or q l2 v1

theorem filesOf_append_or {l1 l2 : List (String × HwBytes)}
    (hl1 : ∀ x ∈ l1, CliFilePath x.1) (hl2 : ∀ x ∈ l2, CliFilePath x.1) (p : String) :
    filesOf (l1 ++ l2) p = (filesOf l2 p).or (filesOf l1 p) :=
  SDet.filesOf_append_of_regular (regularFileList_of_cliFilePaths hl1)
    (regularFileList_of_cliFilePaths hl2) p

theorem cliEvalAt_idle {q : FsPath} {l : List (String × HwBytes)}
    (h : ∀ x ∈ l, normalizePath x.1 ≠ q) (v : Option HwBytes) : cliEvalAt q v l = v := by
  rw [cliEvalAt_eq_pFold, SDet.pFold_or,
    SDet.pFold_eq_none_of_forall_ne fun f hf he => h f hf he.symm]; rfl

private theorem filesOf_eq_none_of_idle {l : List (String × HwBytes)}
    (hl : ∀ x ∈ l, CliFilePath x.1) {p : String}
    (h : ∀ x ∈ l, normalizePath x.1 ≠ normalizePath p) : filesOf l p = none := by
  rw [SDet.filesOf_eq_optFold (regularFileList_of_cliFilePaths hl)]
  exact SDet.pFold_eq_none_of_forall_ne fun f hf he => h f hf he.symm

theorem filesBounded_of_cliFilePaths {l : List (String × HwBytes)}
    (hl : ∀ x ∈ l, CliFilePath x.1) (hb : ∀ x ∈ l, x.2.length < 2 ^ 31) :
    FilesBounded (filesOf l) := fun _ _ hp =>
  let ⟨x, hx, _, heq⟩ := SDet.mem_of_filesOf_eq_some (regularFileList_of_cliFilePaths hl) hp
  heq ▸ hb x hx

theorem bundleFiles_cliFilePath (b : PublicBundle) :
    ∀ x ∈ b.files bundleDir, CliFilePath x.1 := fun x hx => by
  simp only [PublicBundle.files, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl) | hot
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · cases hot' : b.oneTime with
    | none => simp [hot'] at hot
    | some _ => simp only [hot', List.mem_singleton] at hot; subst hot; dsimp only; decide

theorem extra_cliFilePath (c : CliCall) (hb : ∀ x ∈ c.bundle, CliFilePath x.1) :
    ∀ x ∈ c.extra, CliFilePath x.1 := fun x hx => by
  simp only [CliCall.extra, List.mem_append, List.mem_singleton] at hx
  rcases hx with h1 | rfl
  · exact hb x h1
  · dsimp only; decide

theorem filesVisible_of_cliFilePaths {l : List (String × HwBytes)}
    (hl : ∀ x ∈ l, CliFilePath x.1) (hlen : ∀ x ∈ l, x.2.length ≤ Arm64.MAX_LFS_FILESIZE) :
    FilesVisible l := fun f hf => by
  obtain ⟨hne, _, _, hstdio, hsl, hdd⟩ := hl f hf
  exact ⟨fun hempty => by simp [hempty] at hne, hstdio, hsl, hdd, hlen f hf⟩

theorem inputsFor_of_cliFilePaths (c : CliCall) (base : List (String × HwBytes))
    (hbase : ∀ x ∈ base, CliFilePath x.1) (hbundle : ∀ x ∈ c.bundle, CliFilePath x.1)
    (hbase_len : ∀ x ∈ base, x.2.length < 2 ^ 31)
    (hbundle_len : ∀ x ∈ c.bundle, x.2.length < 2 ^ 31) (hcoins_len : c.coins.length < 2 ^ 31) :
    InputsFor c (filesOf base)
      { argv := c.cmd.argv
        dirs := partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => [])
        files := base ++ c.extra
        stdin := c.stdin } := by
  have hextra := extra_cliFilePath c hbundle
  exact ⟨rfl, rfl, rfl, fun p _ => filesOf_append_or hbase hextra p,
    filesVisible_of_cliFilePaths (fun x hx => (List.mem_append.mp hx).elim (hbase x) (hextra x))
      fun x hx => Nat.le_trans (Nat.le_of_lt ((List.mem_append.mp hx).elim (hbase_len x) fun h2 => by
        simp only [CliCall.extra, List.mem_append, List.mem_singleton] at h2
        rcases h2 with hb | rfl
        · exact hbundle_len x hb
        · exact hcoins_len)) (by decide)⟩

/-! ## `SamePath`, `scrub`, and `clearSession` Lemmas -/

theorem scrub_dot_coins (d : DirectorySnapshot) : scrub d "./coins" = none := rfl
theorem scrub_dot_bundle (d : DirectorySnapshot) : scrub d "./bundle/identity-key" = none := rfl

private theorem filesOf_mask_eq {base extra : List (String × HwBytes)} (P : FsPath → Bool)
    (hbase : ∀ x ∈ base, CliFilePath x.1) (hextra : ∀ x ∈ extra, CliFilePath x.1)
    (hno : ∀ x ∈ base, P (normalizePath x.1) = false)
    (honly : ∀ x ∈ extra, P (normalizePath x.1) = true) (p : String) :
    (if P (normalizePath p) then none else filesOf (base ++ extra) p) = filesOf base p := by
  by_cases hc : P (normalizePath p) = true
  · simp only [hc, ↓reduceIte]
    exact (filesOf_eq_none_of_idle hbase fun x hx heq => by
      have := hno x hx; rw [heq, hc] at this; cases this).symm
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte, filesOf_append_or hbase hextra p]
    rw [filesOf_eq_none_of_idle hextra fun x hx heq => by
      have := honly x hx; rw [heq, hc] at this; cases this]; rfl

theorem scrub_filesOf_eq {base extra : List (String × HwBytes)}
    (hbase : ∀ x ∈ base, CliFilePath x.1) (hextra : ∀ x ∈ extra, CliFilePath x.1)
    (hno : ∀ x ∈ base, normalizePath x.1 ≠ [coinsFile] ∧ (normalizePath x.1).head? ≠ some bundleDir)
    (honly : ∀ x ∈ extra, normalizePath x.1 = [coinsFile] ∨ (normalizePath x.1).head? = some bundleDir) :
    scrub (filesOf (base ++ extra)) = filesOf base :=
  funext fun p => by
    have hcoins : normalizePath coinsFile = [coinsFile] := by decide
    simpa only [scrub, SamePath, hcoins] using filesOf_mask_eq
      (fun q => (q == [coinsFile]) || (q.head? == some bundleDir)) hbase hextra
      (fun x hx => by simp [hno x hx])
      (fun x hx => by simp only [Bool.or_eq_true, beq_iff_eq]; exact honly x hx) p

theorem clearSession_filesOf_eq {r : ProtocolSetup} {p : Participant}
    {base : List (String × HwBytes)} {sPath : String} {recBytes : HwBytes}
    (hbase : ∀ x ∈ base, CliFilePath x.1) (hs_fp : CliFilePath sPath)
    (hno : ∀ x ∈ base, normalizePath x.1 ≠ normalizePath (sessionPathOf r p))
    (hs : SamePath sPath (sessionPathOf r p) = true)
    (other : Participant → DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (({ dirs := fun q => if q = p then filesOf (base ++ [(sPath, recBytes)]) else other q
        sent := sent, bobOff := bobOff } : CliTurn).clearSession r p).dirs p = filesOf base :=
  funext fun path => by
    simpa only [CliTurn.clearSession, ↓reduceIte, SamePath] using filesOf_mask_eq
      (fun q => q == normalizePath (sessionPathOf r p)) hbase
      (fun x hx => List.mem_singleton.mp hx ▸ hs_fp)
      (fun x hx => beq_false_of_ne (hno x hx))
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hs) path

/-! ## `HonestBundleDir` Builder and `CliTracesMoves` Satisfiability -/

@[expose] def honestPublicBundle (interp : ExternInterpretation) (r : ProtocolSetup) :
    PublicBundle where
  registrationId := r.regIdB
  identityKey := ecKey (pubBytes interp (secretBytes r 1))
  signedId := r.spkId
  signedKey := ecKey (pubBytes interp (secretBytes r 2))
  signedSig := r.opaqueBytes (setupPublic r 5)
  kyberId := r.kpkId
  kyberKey := kyberKey (r.opaqueBytes (setupPublic r 6))
  kyberSig := r.opaqueBytes (setupPublic r 7)
  oneTime := none

private theorem slice_mid {a b c : HwBytes} {off len : Nat}
    (ha : a.length = off) (hb : b.length = len) : slice (a ++ b ++ c) off len = b := by
  unfold slice; rw [List.append_assoc, List.drop_left' ha, List.take_left' hb]

theorem honestBundleDir_honestPublicBundle {interp : ExternInterpretation} {r : ProtocolSetup}
    (hEq : ExternCryptoLawsHold interp) (hr : ProtocolSetupWF r) :
    HonestBundleDir interp r (honestPublicBundle interp r) := by
  obtain ⟨_, _, _, hs5, hk6, hs7, _, _⟩ := hr
  let sk := ecKey (pubBytes interp r.spkSecBytes)
  let ss := r.opaqueBytes r.spkSigTerm
  let kk := kyberKey (r.opaqueBytes r.pqpkPubTerm)
  let ks := r.opaqueBytes r.pqpkSigTerm
  let ik := ecKey (pubBytes interp r.ikBSecBytes)
  have hss : ss.length = 64 := hs5
  have hks : ks.length = 64 := hs7
  have hid : ik.length = 33 := by simp [ik, ecKey, pubBytes, hEq.x25519_public_key_length]
  have hspk : sk.length = 33 := by simp [sk, ecKey, pubBytes, hEq.x25519_public_key_length]
  have hkpk : kk.length = 1569 := by simp [kk, kyberKey, hk6]
  have hle4 : ∀ v : BitVec 32, (le32 v).length = 4 := fun _ => by simp [le32]
  refine ⟨⟨hid, rfl, hspk, rfl, hs5, hkpk, rfl, hs7, fun _ _ h => nomatch h⟩, fun _ => ?_⟩
  let p0 := le32 r.regIdB ++ List.replicate 38 0#8 ++ le32 r.spkId
  have hp0 : p0.length = 46 := by simp [p0, hle4]
  have hblob : bundleBlob (honestPublicBundle interp r) =
      p0 ++ sk ++ ss ++ le32 r.kpkId ++ kk ++ ks ++ ik := by
    simp [bundleBlob, honestPublicBundle, p0, sk, ss, kk, ks, ik, List.append_assoc,
      ProtocolSetup.ikBSecBytes, ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm,
      ProtocolSetup.pqpkPubTerm, ProtocolSetup.pqpkSigTerm]
  rw [hblob]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using slice_mid (a := p0) (b := sk)
      (c := ss ++ le32 r.kpkId ++ kk ++ ks ++ ik) hp0 hspk
  · simpa only [List.append_assoc] using slice_mid (a := p0 ++ sk) (b := ss)
      (c := le32 r.kpkId ++ kk ++ ks ++ ik) (by rw [List.length_append, hp0, hspk]) hss
  · simpa only [List.append_assoc] using slice_mid (a := p0 ++ sk ++ ss ++ le32 r.kpkId) (b := kk)
      (c := ks ++ ik) (by simp only [List.length_append, hp0, hspk, hss, hle4]) hkpk
  · simpa only [List.append_assoc] using slice_mid (a := p0 ++ sk ++ ss ++ le32 r.kpkId ++ kk)
      (b := ks) (c := ik) (by simp only [List.length_append, hp0, hspk, hss, hle4, hkpk]) hks
  · rw [show p0 ++ sk ++ ss ++ le32 r.kpkId ++ kk ++ ks ++ ik =
        (p0 ++ sk ++ ss ++ le32 r.kpkId ++ kk ++ ks) ++ ik ++ [] by simp [List.append_assoc]]
    exact slice_mid (by simp only [List.length_append, hp0, hspk, hss, hle4, hkpk, hks]) hid

/-! ## `textBytes`, `RecordCodecs`, `compFits`, and `filesOf` Helpers -/

private theorem drop_getElem_cons {α : Type} :
    ∀ (xs : List α) (i : Nat) (h : i < xs.length), xs[i]'h :: xs.drop (i + 1) = xs.drop i
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => drop_getElem_cons xs i (Nat.lt_of_succ_lt_succ h)

private theorem byteArray_loop_eq (arr : Array UInt8) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i r = r.reverse ++ arr.toList.drop i := by
  unfold ByteArray.toList.loop; split
  · next h =>
    have hi : i < arr.size := h
    have his : i < arr.toList.length := by simpa using hi
    have hget : (ByteArray.mk arr).get! i = arr.toList[i]'his := by
      simp [ByteArray.get!, getElem!_pos arr i hi]
    rw [byteArray_loop_eq arr (i + 1) ((ByteArray.mk arr).get! i :: r), hget,
      List.reverse_cons, List.append_assoc, List.singleton_append, drop_getElem_cons arr.toList i his]
  · next h =>
    have hi : arr.toList.length ≤ i := by have : ¬ i < arr.size := h; simp at *; omega
    rw [List.drop_eq_nil_of_le hi, List.append_nil]
termination_by arr.size - i
decreasing_by have : i < arr.size := ‹_›; omega

private theorem toList_toByteArray_eq (l : List UInt8) : l.toByteArray.toList = l := by
  unfold ByteArray.toList
  have h1 : l.toByteArray = ⟨l.toArray⟩ := by ext1; exact List.data_toByteArray
  rw [h1, byteArray_loop_eq]; simp

theorem textBytes_eq_flatMap (s : String) : textBytes s =
      (s.toList.flatMap String.utf8EncodeChar).map fun b => BitVec.ofNat 8 b.toNat := by
  conv_lhs => rw [← show String.ofList s.toList = s by simp]
  unfold textBytes CryptoVerification.Wire.utf8
  simp only [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    toList_toByteArray_eq]

private theorem toString_one : toString (1 : Nat) = "1" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

theorem length_textBytes_alice : (textBytes
      ({ name := aliceUuid, device := 1 } : CryptoVerification.SignalSession.Address).text).length =
      38 := by
  rw [textBytes_eq_flatMap]; simp only [text, aliceUuid, toString_one, String.toList_append]; rfl

theorem length_textBytes_bob : (textBytes
      ({ name := bobUuid, device := 1 } : CryptoVerification.SignalSession.Address).text).length =
      38 := by
  rw [textBytes_eq_flatMap]; simp only [text, bobUuid, toString_one, String.toList_append]; rfl

theorem length_encodeVarintAux : ∀ (k : Nat) (v : BitVec 64), (encodeVarintAux k v).length ≤ k
  | 0, _ => by simp [encodeVarintAux]
  | k + 1, v => by
    unfold encodeVarintAux; split
    · simp
    · simp only [List.length_cons]; exact Nat.succ_le_succ (length_encodeVarintAux k _)

theorem length_encodeVarint (v : BitVec 64) :
    (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
  length_encodeVarintAux 10 v

theorem length_encodeBytes3 (tag : Nat) (v : List (BitVec 8)) :
    (CryptoVerification.RecordCodecs.encodeProto3BytesField tag v).length ≤ 20 + v.length := by
  unfold CryptoVerification.RecordCodecs.encodeProto3BytesField; split
  · simp
  · simp only [CryptoVerification.LibsignalProtoCodec.encodeBytesField,
      CryptoVerification.LibsignalProtoCodec.encodeKey, List.length_append]
    have := length_encodeVarint
      (BitVec.ofNat 64 (tag * 8 + CryptoVerification.LibsignalProtoCodec.WireType.lengthDelimited.toNat))
    have := length_encodeVarint (BitVec.ofNat 64 v.length); omega

theorem length_encodeUint32_3 (tag : Nat) (v : BitVec 32) :
    (CryptoVerification.RecordCodecs.encodeProto3Uint32Field tag v).length ≤ 20 := by
  unfold CryptoVerification.RecordCodecs.encodeProto3Uint32Field; split
  · simp
  · simp only [CryptoVerification.LibsignalProtoCodec.encodeUint32Field,
      CryptoVerification.LibsignalProtoCodec.encodeKey, List.length_append]
    have := length_encodeVarint
      (BitVec.ofNat 64 (tag * 8 + CryptoVerification.LibsignalProtoCodec.WireType.varint.toNat))
    have := length_encodeVarint (v.zeroExtend 64); omega

theorem commonFiles_alice_cliFilePath (interp : ExternInterpretation) (r : ProtocolSetup) :
    ∀ x ∈ commonFiles interp r r.alice, CliFilePath x.1 := fun x hx => by
  have hpeer : peerNameOf r r.alice = bobUuid := by simp [peerNameOf]
  simp only [commonFiles, hpeer, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem commonFiles_bob_cliFilePath {interp : ExternInterpretation} {r : ProtocolSetup}
    (hne : r.alice ≠ r.bob) :
    ∀ x ∈ commonFiles interp r r.bob, CliFilePath x.1 := fun x hx => by
  have hpeer : peerNameOf r r.bob = aliceUuid := by simp [peerNameOf, hne.symm]
  simp only [commonFiles, hpeer, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; decide)

theorem bobPreKeyFiles_cliFilePath {interp : ExternInterpretation} {r : ProtocolSetup}
    (hopk : r.withOpk = false) (hspk : r.spkId = 7) (hkpk : r.kpkId = 9) :
    ∀ x ∈ bobPreKeyFiles interp r, CliFilePath x.1 := fun x hx => by
  have h7 : toString (7 : BitVec 32).toNat = "7" := by
    change toString (7 : Nat) = "7"
    rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_seven.mpr rfl]; rfl
  have h9 : toString (9 : BitVec 32).toNat = "9" := by
    change toString (9 : Nat) = "9"
    rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_nine.mpr rfl]; rfl
  simp only [bobPreKeyFiles, hopk, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    hspk, hkpk, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · dsimp only [signedPreKeyFile]; rw [h7]; decide
  · dsimp only [lastResortKyberPreKeyFile]; rw [h9]; decide
  · dsimp only [baseKeysFile]; rw [h9]; decide

private theorem commonFiles_bounded_aux {interp : ExternInterpretation} {r : ProtocolSetup}
    {p : Participant} (hEq : ExternCryptoLawsHold interp)
    (htext : (textBytes (addrOf r p).text).length = 38) (hsec : (idSecret r p).length = 32) :
    ∀ x ∈ commonFiles interp r p, x.2.length < 2 ^ 31 := fun x hx => by
  have hec : (ecKey (pubBytes interp (idSecret r p))).length = 33 := by
    simp [ecKey, pubBytes, hEq.x25519_public_key_length]
  have hpub : (pubBytes interp (peerIdSecret r p)).length = 32 := by
    simp [pubBytes, hEq.x25519_public_key_length]
  simp only [commonFiles, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · dsimp only; rw [htext]; decide
  · dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode]
    rw [List.length_append]
    have := length_encodeBytes3 1 (ecKey (pubBytes interp (idSecret r p)))
    have := length_encodeBytes3 2 (idSecret r p); omega
  · dsimp only; simp [CryptoVerification.SignalSession.le32]
  · dsimp only; simp [ecKey, hpub]

private theorem setupSecret_length {r : ProtocolSetup} (hr : ProtocolSetupWF r) (idx ts : Nat)
    (hmem : (ts, 32) ∈ setupRandomsAt r) (heq : secretBytes r idx = r.fresh ts 32) :
    (secretBytes r idx).length = 32 := heq ▸ hr.2.1 (ts, 32) hmem

theorem commonFiles_alice_bounded {interp : ExternInterpretation} {r : ProtocolSetup}
    (hEq : ExternCryptoLawsHold interp) (hr : ProtocolSetupWF r) :
    ∀ x ∈ commonFiles interp r r.alice, x.2.length < 2 ^ 31 :=
  commonFiles_bounded_aux hEq
    (by simp only [addrOf, nameOf, ↓reduceIte]; exact length_textBytes_alice)
    (by simp only [idSecret, ProtocolSetup.ikASecBytes, ↓reduceIte]
        exact setupSecret_length hr 0 0 (by rw [b1_setupRandomsAt_eq r hr.1]; simp)
          (by simp [secretBytes, b1_setupRandomsAt_eq r hr.1]))

theorem commonFiles_bob_bounded {interp : ExternInterpretation} {r : ProtocolSetup}
    (hEq : ExternCryptoLawsHold interp) (hr : ProtocolSetupWF r) :
    ∀ x ∈ commonFiles interp r r.bob, x.2.length < 2 ^ 31 :=
  commonFiles_bounded_aux hEq
    (by simp only [addrOf, nameOf, hr.1.symm, ↓reduceIte]; exact length_textBytes_bob)
    (by simp only [idSecret, ProtocolSetup.ikBSecBytes, hr.1.symm, ↓reduceIte]
        exact setupSecret_length hr 1 5 (by rw [b1_setupRandomsAt_eq r hr.1]; simp)
          (by simp [secretBytes, b1_setupRandomsAt_eq r hr.1]))

private theorem signedPreKeyRecord_encode_lt (id : BitVec 32) (pub sec sig : HwBytes)
    (hpub : pub.length < 2 ^ 20) (hsec : sec.length < 2 ^ 20) (hsig : sig.length < 2 ^ 20) :
    (CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
      ⟨id, pub, sec, sig, 0⟩).length < 2 ^ 31 := by
  dsimp only [CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode]
  rw [show CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0 = [] from rfl,
    List.append_nil]
  simp only [List.length_append]
  have := length_encodeUint32_3 1 id; have := length_encodeBytes3 2 pub
  have := length_encodeBytes3 3 sec; have := length_encodeBytes3 4 sig; omega

theorem bobPreKeyFiles_bounded {interp : ExternInterpretation} {r : ProtocolSetup}
    (hEq : ExternCryptoLawsHold interp) (hr : ProtocolSetupWF r) (hopk : r.withOpk = false) :
    ∀ x ∈ bobPreKeyFiles interp r, x.2.length < 2 ^ 31 := fun x hx => by
  have hsec2 : r.spkSecBytes.length = 32 :=
    setupSecret_length hr 2 10 (by rw [b1_setupRandomsAt_eq r hr.1]; simp)
      (by simp [secretBytes, b1_setupRandomsAt_eq r hr.1])
  obtain ⟨_, _, _, hs5, hk6, hs7, hsecB, _⟩ := hr
  simp only [bobPreKeyFiles, hopk, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact signedPreKeyRecord_encode_lt _ _ _ _
      (by simp [ecKey, pubBytes, hEq.x25519_public_key_length]) (by omega) (by omega)
  · exact signedPreKeyRecord_encode_lt _ _ _ _
      (by simp [kyberKey, hk6]) (by simp [kyberKey, hsecB]) (by omega)
  · dsimp only; decide

theorem initDirs_alice_no_session (interp : ExternInterpretation) (r : ProtocolSetup) :
    (CliTurn.init (initDirs interp r)).records r r.alice = none := by
  have hfiles : initDirs interp r r.alice (sessionPathOf r r.alice) = none := by
    simp only [initDirs, ↓reduceIte, show sessionPathOf r r.alice = sessionFile ⟨bobUuid, 1⟩ by
      simp [sessionPathOf, peerOf, peerNameOf]]
    refine filesOf_eq_none_of_idle (commonFiles_alice_cliFilePath interp r) fun x hx => ?_
    have hpeer : peerNameOf r r.alice = bobUuid := by simp [peerNameOf]
    rw [show sessionFile ⟨bobUuid, 1⟩ = "sessions/" ++ (bobUuid ++ "." ++ "1") by
      simp only [sessionFile, text, toString_one]]
    simp only [commonFiles, hpeer, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  simp [CliTurn.records, CliTurn.init, hfiles]

theorem filesOf_last_session {base : List (String × HwBytes)} {sPath : String} {recBytes : HwBytes}
    (hbase : ∀ x ∈ base, CliFilePath x.1) (hs_fp : CliFilePath sPath)
    (hnst : normalizePath sPath ∉ stdioPaths.map normalizePath) :
    filesOf (base ++ [(sPath, recBytes)]) sPath = some recBytes := by
  have hsingle : ∀ x ∈ [(sPath, recBytes)], CliFilePath x.1 := fun x hx =>
    List.mem_singleton.mp hx ▸ hs_fp
  rw [filesOf_append_or hbase hsingle sPath, cliFilesOf_eq_evalAt hsingle sPath]
  simp [hnst, hs_fp.1, cliEvalAt, cliStepAt]

theorem pqFromHonest_of_mem {sent : List HwBytes} {body : HwBytes} (h : body ∈ sent) :
    PqFromHonest sent body :=
  fun m hm => ⟨body, h, m, hm, rfl⟩

section TestRecordsWF
open DY.Libsignal.Composed

@[expose] def testSem : OpaqueSymbolSemantics where
  init _ _ := []; chainKey _ _ _ := []; sendState _ _ := []; sendKey _ _ := []; sendMsg _ _ := []
  recvState _ _ := []; recvKey _ _ := []; kemPk _ := List.replicate 1568 0#8
  kemDecap _ _ := []; vk _ := []; sign _ _ _ := List.replicate 64 0#8

@[expose] def testFresh (i n : Nat) : HwBytes :=
  if n = 0 then [] else BitVec.ofNat 8 i :: List.replicate (n - 1) 0#8

@[expose] def testGhost : Ghost where σ := testFresh; addr _ := []

@[expose] def testRecords : ProtocolSetup where
  alice := "alice"; bob := "bob"; withOpk := false; regIdA := 1; regIdB := 2
  spkId := 7; kpkId := 9; opkId := 0; kyberSecB := List.replicate 3169 0#8
  fresh := testFresh; opaqueBytes := gamma cliWitnessInterp testSem testGhost

theorem testRecords_wf : ProtocolSetupWF testRecords := by
  have hNe : testRecords.alice ≠ testRecords.bob := by decide
  have hR : setupRandomsAt testRecords = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] :=
    b1_setupRandomsAt_eq testRecords hNe
  have hkpk : ∀ sk, gamma cliWitnessInterp testSem testGhost (DY.PQKem.kemPk sk) =
      List.replicate 1568 0#8 := fun sk => by
    unfold gamma gamma'
    change ((({sk} : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
      (concretizeAll cliWitnessInterp testSem testGhost)).bytes = _
    rw [DY.Bytes.rec_eq (concretizeKemPk testSem) (concretizeAll cliWitnessInterp testSem testGhost)]; rfl
  have hsig : ∀ sk n m, gamma cliWitnessInterp testSem testGhost (DY.Signature.sign sk n m) =
      List.replicate 64 0#8 := fun sk n m => by
    unfold gamma gamma'
    change ((({sk, nonce := n, msg := m} : DY.Signature.Sign.SubF DY.Bytes).pack).rec
      (concretizeAll cliWitnessInterp testSem testGhost)).bytes = _
    rw [DY.Bytes.rec_eq (concretizeSign testSem) (concretizeAll cliWitnessInterp testSem testGhost)]; rfl
  have o5 : testRecords.opaqueBytes (setupPublic testRecords 5) = List.replicate 64 0#8 := by
    rw [Symbolic.Swarm.CREF.b1_setupPublic_5 testRecords hNe]; exact hsig _ _ _
  have o6 : testRecords.opaqueBytes (setupPublic testRecords 6) = List.replicate 1568 0#8 := by
    rw [Symbolic.Swarm.CREF.b1_setupPublic_6 testRecords hNe]; exact hkpk _
  have o7 : testRecords.opaqueBytes (setupPublic testRecords 7) = List.replicate 64 0#8 := by
    rw [Symbolic.Swarm.CREF.b1_setupPublic_7 testRecords hNe]; exact hsig _ _ _
  refine ⟨hNe, fun p hp => ?_, by rw [hR]; decide,
    by dsimp only [ProtocolSetup.spkSigTerm]; rw [o5]; exact List.length_replicate,
    by dsimp only [ProtocolSetup.pqpkPubTerm]; rw [o6]; exact List.length_replicate,
    by dsimp only [ProtocolSetup.pqpkSigTerm]; rw [o7]; exact List.length_replicate,
    List.length_replicate, ?_⟩
  · rw [hR] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · show ((List.replicate 3169 0#8).drop 1537).take 1568 = _
    dsimp only [ProtocolSetup.pqpkPubTerm]; rw [o6, List.drop_replicate, List.take_replicate]; rfl

end TestRecordsWF

theorem parseBundleFiles_of_honestBundleDir {interp : ExternInterpretation} {r : ProtocolSetup}
    {pb : PublicBundle} (h : HonestBundleDir interp r pb) :
    parseBundleFiles (filesOf (pb.files bundleDir)) = some pb :=
  let ⟨bE, hb⟩ := (Symbolic.Swarm.CREF.Cli.bundleTyped_iff_exists_bundleE pb).mp h.1
  hb ▸ parseBundleFiles_publicBundleOf bE

theorem honestBundleDir_to_flat_and_honest {interp : ExternInterpretation} {r : ProtocolSetup}
    {pb : PublicBundle} (h : HonestBundleDir interp r pb) :
    BundleFilesFlat (pb.files bundleDir) ∧ HonestBundleFiles interp r (pb.files bundleDir) := by
  obtain ⟨bE, rfl⟩ := (Symbolic.Swarm.CREF.Cli.bundleTyped_iff_exists_bundleE pb).mp h.1
  exact ⟨bundleFilesFlat_publicBundleOf bE, fun b' hb' =>
    Option.some.inj ((parseBundleFiles_publicBundleOf bE).symm.trans hb') ▸ h.2⟩

@[expose] def testInitCall : CliCall where
  party := testRecords.alice
  cmd := .init (peerOf testRecords testRecords.alice) bundleDir
  bundle := (honestPublicBundle cliWitnessInterp testRecords).files bundleDir
  stdin := []
  coins := List.replicate 192 0#8

@[expose] def testInitInputs : Inputs where
  argv := testInitCall.cmd.argv
  dirs := partyDirs ++ [bundleDir]
  files := commonFiles cliWitnessInterp testRecords testRecords.alice ++ testInitCall.extra
  stdin := []

theorem testInitCall_inputsFor :
    InputsFor testInitCall
      (filesOf (commonFiles cliWitnessInterp testRecords testRecords.alice)) testInitInputs :=
  inputsFor_of_cliFilePaths testInitCall _
    (commonFiles_alice_cliFilePath cliWitnessInterp testRecords) (bundleFiles_cliFilePath _)
    (commonFiles_alice_bounded cliWitnessInterp_cryptoEquationsHold testRecords_wf)
    (fun x hx => ((honestBundleDir_to_flat_and_honest
      (honestBundleDir_honestPublicBundle cliWitnessInterp_cryptoEquationsHold testRecords_wf)).1 x hx).2)
    (by dsimp only [testInitCall]; rw [List.length_replicate]; decide)

private theorem cliNextCall_testInitCall : ValidCall cliWitnessInterp testRecords
      (CliTurn.init (initDirs cliWitnessInterp testRecords)) testInitCall := by
  have hEq := cliWitnessInterp_cryptoEquationsHold; have hr := testRecords_wf
  dsimp only [ValidCall, StdinBounded, BobCallAllowed, testInitCall]
  refine ⟨List.length_replicate, trivial, ?_, (fun h => nomatch h), rfl, rfl, rfl, rfl,
    initDirs_alice_no_session cliWitnessInterp testRecords,
    honestBundleDir_to_flat_and_honest (honestBundleDir_honestPublicBundle hEq hr)⟩
  simpa [CliTurn.init, initDirs] using filesBounded_of_cliFilePaths
    (commonFiles_alice_cliFilePath cliWitnessInterp testRecords) (commonFiles_alice_bounded hEq hr)

/-- `ValidCall` is satisfiable at the initial turn `CliTurn.init (initDirs ...)`. -/
theorem cliNextCall_alice_init_satisfiable : ∃ c : CliCall, ValidCall cliWitnessInterp testRecords
        (CliTurn.init (initDirs cliWitnessInterp testRecords)) c :=
  ⟨testInitCall, cliNextCall_testInitCall⟩

/-- `CliTracesMoves` admits a non-empty 1-step trace from `CliTurn.init (initDirs ...)`. -/
theorem cliTraces_one_step_satisfiable : ∃ (Rel : Inputs → Option Outcome → Prop)
      (τ : List MachineEvent) (calls : List (DY.Participant × Bool)),
      τ ≠ [] ∧ calls ≠ [] ∧
      CliTracesMoves Rel cliWitnessInterp testRecords
        (CliTurn.init (initDirs cliWitnessInterp testRecords)) τ calls :=
  ⟨fun _ _ => True, cliEntryEvents testInitCall ++ cliExitEvents testInitCall 0 [],
    [(testInitCall.party, true)], by simp [cliEntryEvents, testInitCall], by simp, by
    simpa using CliTracesMoves.step (Rel := fun _ _ => True)
      (t := CliTurn.init (initDirs cliWitnessInterp testRecords)) (leaks := []) (c := testInitCall)
      (i := testInitInputs) (code := 0) (out := [])
      (files := (CliTurn.init (initDirs cliWitnessInterp testRecords)).dirs testInitCall.party)
      (fun _ h => nomatch h) cliNextCall_testInitCall
      (by simpa [CliTurn.init, initDirs, testInitCall] using testInitCall_inputsFor)
      trivial (CliTracesMoves.done _)⟩

/-- Regression witness (`SamePath` / `scrub`): after a call leaves `./`-prefixed `coins` and
`bundle/` entries in `filesOf`, `InputsFor` is satisfiable on `scrub` of that output. -/
theorem inputsFor_after_scrub_dot_paths : ∃ i : Inputs, InputsFor testInitCall
        (scrub (filesOf (commonFiles cliWitnessInterp testRecords testRecords.alice ++
          [("./coins", [1#8]), ("./bundle/identity-key", [5#8])]))) i := by
  rw [scrub_filesOf_eq (commonFiles_alice_cliFilePath cliWitnessInterp testRecords)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> (dsimp only; decide))
    (fun x hx => by
      have hpeer : peerNameOf testRecords testRecords.alice = bobUuid := rfl
      simp only [commonFiles, hpeer, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; decide))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [left; right] <;> decide)]
  exact ⟨testInitInputs, testInitCall_inputsFor⟩

/-- `CliTracesMoves.stop` admits an aborting run (`some .aborted`) from `initDirs`. -/
theorem cliTraces_oom_stop_satisfiable :
    ∃ (τ : List MachineEvent) (calls : List (DY.Participant × Bool)),
      τ ≠ [] ∧ calls = [(testRecords.alice, false)] ∧
      CliTracesMoves (fun _ o => o = some .aborted) cliWitnessInterp testRecords
        (CliTurn.init (initDirs cliWitnessInterp testRecords)) τ calls :=
  ⟨cliEntryEvents testInitCall, [(testRecords.alice, false)],
    by simp [cliEntryEvents, testInitCall], rfl, by
    simpa [testInitCall] using CliTracesMoves.stop (Rel := fun _ o => o = some .aborted)
      (t := CliTurn.init (initDirs cliWitnessInterp testRecords)) (leaks := []) (c := testInitCall)
      (i := testInitInputs) (o := some .aborted) (fun _ h => nomatch h) cliNextCall_testInitCall
      (by simpa [CliTurn.init, initDirs, testInitCall] using testInitCall_inputsFor) rfl (.inl rfl)⟩

/-- Monotonicity of `CliTracesMoves` in the run relation `Rel`. -/
theorem cliTraces_mono {Rel Rel' : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    {r : ProtocolSetup} {t : CliTurn} {τ : List MachineEvent}
    {calls : List (DY.Participant × Bool)} (hrel : ∀ i o, Rel i o → Rel' i o)
    (htr : CliTracesMoves Rel interp r t τ calls) :
    CliTracesMoves Rel' interp r t τ calls := by
  induction htr with
  | done t => exact .done t
  | clear p _ ih => exact .clear p ih
  | step hleaks hnext hinp hstep _ ih => exact .step hleaks hnext hinp (hrel _ _ hstep) ih
  | stop hleaks hnext hinp hstop habort => exact .stop hleaks hnext hinp (hrel _ _ hstop) habort

/-! ## Dependency Checks on `Composed/Cli/` Definitions and Witnesses -/

#print axioms DY.Libsignal.Composed.Refinement.Cli.initDirs
#print axioms DY.Libsignal.Composed.Refinement.Cli.FilesVisible
#print axioms DY.Libsignal.Composed.Refinement.Cli.InputsFor
#print axioms DY.Libsignal.Composed.Refinement.Cli.SamePath
#print axioms DY.Libsignal.Composed.Refinement.Cli.scrub
#print axioms DY.Libsignal.Composed.Refinement.Cli.CliTurn.after
#print axioms DY.Libsignal.Composed.Refinement.Cli.CliTurn.clearSession
#print axioms DY.Libsignal.Composed.Refinement.Cli.CoinSplit
#print axioms DY.Libsignal.Composed.Refinement.Cli.ValidCall
#print axioms DY.Libsignal.Composed.Refinement.Cli.CliTracesMoves
#print axioms DY.Libsignal.Composed.Refinement.Cli.CallsMatchSchedules
#print axioms DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli
#print axioms DY.Libsignal.Composed.Refinement.Cli.CompRefinesCliMoves
#print axioms DY.Libsignal.Composed.Refinement.Cli.CompAsmSecurityCliMoves
#print axioms DY.Libsignal.Composed.Refinement.Cli.HooksMatchInterpretation
#print axioms DY.Libsignal.Composed.Refinement.Cli.elfRel
#print axioms DY.Libsignal.Composed.Refinement.Cli.CliElfProgressLegacy
#print axioms DY.Libsignal.Composed.Refinement.Cli.CompRefinesCliBinaryLegacy
#print axioms DY.Libsignal.Composed.Refinement.Cli.CompExternsSatisfiableCli
#print axioms comp_externsSatisfiable_cli_test
#print axioms cliNextCall_alice_init_satisfiable
#print axioms cliTraces_one_step_satisfiable
#print axioms cliTraces_oom_stop_satisfiable
#print axioms cliTraces_mono

end Symbolic.Proofs.Tests.Refinement.Cli
