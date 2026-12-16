/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Logic.Core
public import ProofLib.Object.StaticTypes
public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import ProofLib.Arm64.FastExec.Runner
public import ProofLib.Arm64.FastExec.Chunked
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1HookRules -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage1PartialBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2aEdwardsSeq -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2aPartialBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastMlKem -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.Stage2bPartialBridge -- proof-setup: allow-public-import

/-!
# Call-Level Partial + Hoare-Hook Execution Combinators (`Stage1CallBridge`)

Cycle-free top-level bridge imported by generated `Call<k>.lean` aggregators, combining
`PlacedExecSpec`, `ElfFullSpecDirect`, `Stage1PartialBridge`, `Stage2aPartialBridge`, and
`Stage2bPartialBridge` into `ElfPartialExecReachable` and turnkey `cliRunElf_of_partialFinal*`
adequacy theorems.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage1CallBridge

open Arm64 Arm64.Mem Arm64.Process
open AtomSep (Entails SepProp codeAt memPool)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (edBasepoint edSmul encodeEd leBytesToNat)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState FastOutcomeAgrees FrozenRange NoSvcInMem PartialReachableGuarded
  fastRunChunkPartial fastRunExactPartial inFrozenRanges isTerminatedStatus maskMem
  stepReaches_bind stepReaches_mono
)
open CryptoVerification.SignalSession (
  CliElfAddrs Inputs Outcome OutcomeMatchesProcess cliProcessInputs cliRunElf filesOf
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ed25519BasepointTableInnerSym edwardsCompressSym edwardsScalarMulBasepointTableSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsLoadedCtx EdwardsPlacement)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519DiffieHellmanSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Curve25519LoadedCtx Curve25519Placement)
open LibsignalBinary.Proofs.Crypto.Spec (
  kyberDecapsSym kyberEncapsSym kyberKeyGenSym
  mlkemDecapsSym mlkemEncaps1Sym mlkemFromSeedSym
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  KyberKeyGenLoadedCtx KyberKeyGenPlacement
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024LoadedCtx Kyber1024Placement
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  FromSeedLoadedCtx FromSeedPlacement
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  Encaps1LoadedCtx Encaps1Placement
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  Decaps768LoadedCtx Decaps768Placement
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx ProtocolPlacementExtra derivePublicKeyBytesSym
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (publicKeyVerifySigPure publicKeyVerifySigSym)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  checkCliPartialAborted_sound checkCliPartialExited_sound cliRunElf_of_stepReaches_terminated
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (
  ElfFullSpecPlaced ElfFullValidElf MkPartialCkpt
  checkPartialFinalAborted checkPartialFinalExactAborted checkPartialFinalExactExited
  checkPartialFinalExactExited0 checkPartialFinalExited checkPartialFinalExited0
  initPartialStateForElf partialCkptInit runPartialChunkLHS runPartialChunkRHS runPartialExactLHS
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules (
  VerifySigLoadedCtx VerifySigPlacement sha512HwStorageAddr
)
open Symbolic.BugInjection.Proofs.CliExec.Stage1PartialBridge (
  PartialExecInv applyVerifySigHook checkHookPre_derivePk checkHookPre_dh checkHookPre_verifySig
  loadMem_eq_of_elfFullValidElf partialExecInv_init partialExecInv_step_chunk
  partialExecInv_step_derivePk partialExecInv_step_dh partialExecInv_step_exact
  partialExecInv_step_fastChunk partialExecInv_step_fastExact partialExecInv_step_reachableGuarded
  partialExecInv_step_verifySig runElfHookDerivePkLHS runElfHookDhLHS runElfHookLHS
  runElfHookVerifySigLHS
)
open Symbolic.BugInjection.Proofs.CliExec.Stage2aEdwardsSeq (checkEdwardsMulCompressSeq16)
open Symbolic.BugInjection.Proofs.CliExec.Stage2aPartialBridge (
  applyEdwardsMulCompressHook checkHookPre_edwardsMulCompress
  partialExecInv_step_edwardsMulCompress runElfHookEdwardsMulCompressLHS
)
open Symbolic.BugInjection.Proofs.CliExec.FastCrypto.FastMlKem (
  fastKyber1024Decaps fastKyber1024Encaps fastKyber1024KeyPair
  fastMlkem768Decaps fastMlkem768Encaps1 fastMlkem768FromSeed
)
open Symbolic.BugInjection.Proofs.CliExec.Stage2bPartialBridge (
  checkHookPre_kyber1024Decaps checkHookPre_kyber1024Encaps checkHookPre_kyber1024Keygen
  checkHookPre_mlkem768Decaps checkHookPre_mlkem768Encaps1 checkHookPre_mlkem768FromSeed
  partialExecInv_step_kyber1024Decaps partialExecInv_step_kyber1024Encaps
  partialExecInv_step_kyber1024Keygen partialExecInv_step_mlkem768Decaps
  partialExecInv_step_mlkem768Encaps1 partialExecInv_step_mlkem768FromSeed
  runElfHookKyber1024DecapsLHS runElfHookKyber1024EncapsLHS runElfHookKyber1024KeygenLHS
  runElfHookMlkem768DecapsLHS runElfHookMlkem768Encaps1LHS runElfHookMlkem768FromSeedLHS
)

/-! ## 1. Composable `ElfPartialExecReachable` Chain -/

@[expose] def ElfPartialExecReachable
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (storageAddr? : Option (BitVec 64)) (dst : MkPartialCkpt) : Prop :=
  ∀ (addrs : CliElfAddrs) (elf : ElfImage) (ps0 : Arm64PartialFastState) (s0 : State),
    ElfFullValidElf addrs elf fs →
    initPartialStateForElf fs pinputs = some ps0 →
    elf.loadState pinputs = .ok s0 →
    PartialExecInv s0 storageAddr? ps0 s0 →
    StepReaches Program.pureMem (PartialExecInv s0 storageAddr? (dst ps0)) s0

theorem ElfPartialExecReachable.init
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    (storageAddr? : Option (BitVec 64) := none) :
    ElfPartialExecReachable fs pinputs storageAddr? partialCkptInit :=
  fun _ _ _ _ _ _ _ hinv0 => .here hinv0

theorem ElfPartialExecReachable.step_of_partialExecInv
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hstep : ∀ (addrs : CliElfAddrs) (elf : ElfImage) (ps0 : Arm64PartialFastState) (s0 s1 : State),
      ElfFullValidElf addrs elf fs →
      initPartialStateForElf fs pinputs = some ps0 →
      elf.loadState pinputs = .ok s0 →
      PartialExecInv s0 storageAddr? (src ps0) s1 →
      StepReaches Program.pureMem (PartialExecInv s0 storageAddr? (dst ps0)) s1) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  fun addrs elf ps0 s0 hv hinit hload hinv0 =>
    stepReaches_bind (hprev addrs elf ps0 s0 hv hinit hload hinv0) fun s1 hinv1 =>
      hstep addrs elf ps0 s0 s1 hv hinit hload hinv1

theorem ElfPartialExecReachable.step_of_elfMut_partialExecInv
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hstep : ∀ (ps0 : Arm64PartialFastState) (s0 s0Mut s1 : State),
      initPartialStateForElf fs pinputs = some ps0 →
      elfMut.loadState pinputs = .ok s0Mut →
      s0Mut.mem = s0.mem →
      PartialExecInv s0 storageAddr? (src ps0) s1 →
      StepReaches Program.pureMem (PartialExecInv s0 storageAddr? (dst ps0)) s1) :
    ElfPartialExecReachable fs pinputs storageAddr? dst := by
  intro addrs elf ps0 s0 hv hinit hload hinv0
  obtain ⟨s0Mut, hloadMut, hmem_eq⟩ := loadMem_eq_of_elfFullValidElf hv hvMut hload
  exact stepReaches_bind (hprev addrs elf ps0 s0 hv hinit hload hinv0) fun s1 hinv1 =>
    hstep ps0 s0 s0Mut s1 hinit hloadMut hmem_eq hinv1

theorem ElfPartialExecReachable.step_reachableGuarded
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hstep : ∀ ps0, initPartialStateForElf fs pinputs = some ps0 →
      PartialReachableGuarded (src ps0) (dst ps0)) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  fun addrs elf ps0 s0 hv hinit hload hinv0 =>
    stepReaches_bind (hprev addrs elf ps0 s0 hv hinit hload hinv0) fun _ hinv1 =>
      partialExecInv_step_reachableGuarded hinv1 (hstep ps0 hinit)

theorem ElfPartialExecReachable.step_chunk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  fun addrs elf ps0 s0 hv hinit hload hinv0 =>
    partialExecInv_step_chunk hinit (hprev addrs elf ps0 s0 hv hinit hload hinv0) hchunk

theorem ElfPartialExecReachable.step_exact
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src dst : MkPartialCkpt}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  fun addrs elf ps0 s0 hv hinit hload hinv0 =>
    partialExecInv_step_exact hinit (hprev addrs elf ps0 s0 hv hinit hload hinv0) hchunk

private theorem ElfPartialExecReachable.step_of_hookLHS
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage}
    {chk : Arm64PartialFastState → Bool}
    {app : Arm64PartialFastState → Option Arm64PartialFastState}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hstate : runElfHookLHS fs pinputs src chk app = runPartialChunkRHS fs pinputs dst)
    (hstep : ∀ (ps0 : Arm64PartialFastState) (s0 s0Mut s1 : State),
      elfMut.loadState pinputs = .ok s0Mut →
      s0Mut.mem = s0.mem →
      PartialExecInv s0 storageAddr? (src ps0) s1 →
      chk (src ps0) = true →
      app (src ps0) = some (dst ps0) →
      StepReaches Program.pureMem (PartialExecInv s0 storageAddr? (dst ps0)) s1) :
    ElfPartialExecReachable fs pinputs storageAddr? dst := by
  refine hprev.step_of_elfMut_partialExecInv hvMut fun ps0 s0 s0Mut s1 hinit hloadMut hmem_eq hinv1 => ?_
  unfold runElfHookLHS runPartialChunkRHS at hstate
  rw [hinit] at hstate; dsimp only at hstate
  cases hpre : chk (src ps0) with
  | false => rw [hpre] at hstate; nomatch hstate
  | true =>
    rw [hpre] at hstate; simp only [↓reduceIte] at hstate
    exact hstep ps0 s0 s0Mut s1 hloadMut hmem_eq hinv1 hpre hstate

/-! ## 2. Verified Stage-1, Stage-2a, & Stage-2b Hoare-Hook Step Combinators -/

theorem ElfPartialExecReachable.step_dh
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs pkBs outBs : List (BitVec 8)}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr x25519DiffieHellmanSym = entryPc)
    (hpl : Curve25519Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Curve25519LoadedCtx pl))
    (hstate : runElfHookDhLHS fs pinputs src entryPc frozenRanges skBs pkBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hspec : CryptoGames.RFC7748.x25519 skBs pkBs = outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_dh hinv1 hpre happly hspec hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_derivePk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {skBs outBs : List (BitVec 8)}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr derivePublicKeyBytesSym = entryPc)
    (hpl : Curve25519Placement pl) (hplExtra : ProtocolPlacementExtra pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)))
    (hstate : runElfHookDerivePkLHS fs pinputs src entryPc frozenRanges skBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hspec : CryptoGames.RFC7748.x25519Pubkey skBs = outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_derivePk hinv1 hpre happly hspec hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hplExtra

theorem ElfPartialExecReachable.step_verifySig
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc storageAddr libcAddr auxvPtr : BitVec 64}
    {pkBs msgBs sigBs : List (BitVec 8)} {hpk_len : pkBs.length = 32}
    {pairs : List (BitVec 64 × BitVec 64)}
    {retBool needStorageConc : Bool}
    (hprev : ElfPartialExecReachable fs pinputs (some storageAddr) src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr publicKeyVerifySigSym = entryPc)
    (hstorage_eq : sha512HwStorageAddr pl = storageAddr)
    (hlibc_eq : pl.symAddr "__libc" = libcAddr)
    (hpl : VerifySigPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> VerifySigLoadedCtx pl))
    (hstate : runElfHookVerifySigLHS fs pinputs src entryPc storageAddr libcAddr auxvPtr
      frozenRanges pkBs msgBs sigBs pairs retBool needStorageConc =
      runPartialChunkRHS fs pinputs dst)
    (hspec : publicKeyVerifySigPure ⟨⟨pkBs, hpk_len⟩⟩ msgBs sigBs = retBool) :
    ElfPartialExecReachable fs pinputs (some storageAddr) dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_verifySig hinv1 hpre (Option.some.inj happly) hpk_len hspec hentry
      hstorage_eq hlibc_eq (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_edwards_mul_compress
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc tableInnerVa : BitVec 64} {tmpOff outOff : Nat}
    {slice scalarBs outBs : List (BitVec 8)}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (htable : pl.symAddr ed25519BasepointTableInnerSym = tableInnerVa)
    (hseq : checkEdwardsMulCompressSeq16
      (pl.symAddr edwardsScalarMulBasepointTableSym)
      (pl.symAddr edwardsCompressSym) entryPc tmpOff outOff slice = true)
    (hpl : EdwardsPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> (EdwardsLoadedCtx pl ∗ codeAt entryPc slice)))
    (hstate : runElfHookEdwardsMulCompressLHS fs pinputs src entryPc tableInnerVa tmpOff outOff
      frozenRanges scalarBs outBs = runPartialChunkRHS fs pinputs dst)
    (hspec : encodeEd (edSmul (leBytesToNat scalarBs) edBasepoint) = outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_edwardsMulCompress hinv1 hpre (Option.some.inj happly) hspec htable hseq
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_kyber1024_keygen
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs pkBs skBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberKeyGenSym = entryPc)
    (hpl : KyberKeyGenPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> KyberKeyGenLoadedCtx pl))
    (hstate : runElfHookKyber1024KeygenLHS fs pinputs src entryPc frozenRanges seedBs (skBs ++ pkBs) =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024KeyPair seedBs maxBlocks = some (pkBs, skBs)) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Keygen hinv1 hpre happly hfast rfl hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_kyber1024_encaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {pkBs coinsBs ctBs ssBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberEncapsSym = entryPc)
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl))
    (hstate : runElfHookKyber1024EncapsLHS fs pinputs src entryPc frozenRanges pkBs coinsBs (ctBs ++ ssBs) =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024Encaps pkBs coinsBs maxBlocks = some (ctBs, ssBs)) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Encaps hinv1 hpre happly hfast rfl hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hkeccak

theorem ElfPartialExecReachable.step_kyber1024_decaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ctBs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr kyberDecapsSym = entryPc)
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Kyber1024LoadedCtx pl))
    (hstate : runElfHookKyber1024DecapsLHS fs pinputs src entryPc frozenRanges dkBs ctBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastKyber1024Decaps dkBs ctBs maxBlocks = some outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_kyber1024Decaps hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl hkeccak

theorem ElfPartialExecReachable.step_mlkem768_from_seed
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {seedBs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemFromSeedSym = entryPc)
    (hpl : FromSeedPlacement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> FromSeedLoadedCtx pl))
    (hstate : runElfHookMlkem768FromSeedLHS fs pinputs src entryPc frozenRanges seedBs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768FromSeed seedBs maxBlocks = some outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768FromSeed hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_mlkem768_encaps1
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {hdrBs randBs : List (BitVec 8)}
    {expectedRes : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8))}
    {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemEncaps1Sym = entryPc)
    (hpl : Encaps1Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Encaps1LoadedCtx pl))
    (hstate : runElfHookMlkem768Encaps1LHS fs pinputs src entryPc frozenRanges hdrBs randBs expectedRes =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768Encaps1 hdrBs randBs maxBlocks = some expectedRes) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768Encaps1 hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

theorem ElfPartialExecReachable.step_mlkem768_decaps
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {src dst : MkPartialCkpt}
    {addrsMut : CliElfAddrs} {elfMut : ElfImage} {rawBytes : List (BitVec 8)}
    {pl : LinkPlacement} {frozenRanges : List FrozenRange}
    {entryPc : BitVec 64} {dkBs ct1Bs ct2Bs outBs : List (BitVec 8)} {maxBlocks : Nat}
    (hprev : ElfPartialExecReachable fs pinputs storageAddr? src)
    (hvMut : ElfFullValidElf addrsMut elfMut fs)
    (hparse : ElfImage.parse rawBytes = .ok elfMut)
    (hentry : pl.symAddr mlkemDecapsSym = entryPc)
    (hpl : Decaps768Placement pl)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 s : State},
      ElfImage.parse rawBytes = .ok img → img.loadState inputs = .ok s0 →
      s0.mem.KeepsFrozen s.mem →
      (∀ a, inFrozenRanges frozenRanges a = true →
        (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
        s.mem.isLazyFree a = false) ∧
      NoSvcInMem (maskMem s.mem (inFrozenRanges frozenRanges)) ∧
      (∀ m : Memory,
        (∀ a, inFrozenRanges frozenRanges a = true → m.cells a = s.mem.cells a) →
        memPool m (inFrozenRanges frozenRanges) ⊢ |==> Decaps768LoadedCtx pl))
    (hstate : runElfHookMlkem768DecapsLHS fs pinputs src entryPc frozenRanges dkBs ct1Bs ct2Bs outBs =
      runPartialChunkRHS fs pinputs dst)
    (hfast : fastMlkem768Decaps dkBs ct1Bs ct2Bs maxBlocks = some outBs) :
    ElfPartialExecReachable fs pinputs storageAddr? dst :=
  hprev.step_of_hookLHS hvMut hstate fun _ _ _ s1 hloadMut hmem_eq hinv1 hpre happly =>
    partialExecInv_step_mlkem768Decaps hinv1 hpre happly hfast hentry
      (fun hkf => hcarve (s := s1) hparse hloadMut (by rw [hmem_eq]; exact hkf)) hpl

/-! ## 3. Turnkey `cliRunElf` Adequacy Bridges (Chunk & Exact × Exited0 / Exited / Aborted) -/

theorem cliRunElf_of_partialExecInv_terminated
    {elf : ElfImage} {addrs : CliElfAddrs} {realInp : Inputs} {s0 : State}
    {storageAddr? : Option (BitVec 64)} {psFinal : Arm64PartialFastState} {o : Outcome}
    (hload : elf.loadState (cliProcessInputs realInp) = .ok s0)
    (hreach : StepReaches Program.pureMem (PartialExecInv s0 storageAddr? psFinal) s0)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → OutcomeMatchesProcess o out) :
    cliRunElf elf addrs realInp = some o :=
  cliRunElf_of_stepReaches_terminated hload (stepReaches_mono (fun _ hinv => hinv.1) hreach) hterm hpost

private theorem cliRunElf_of_partialFinal_aux
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {storageAddr? : Option (BitVec 64)} {src : MkPartialCkpt} {o : Outcome}
    {stepFn : Arm64PartialFastState → Option Arm64PartialFastState}
    {chkFn : Arm64PartialFastState → Bool}
    (hv : ElfFullValidElf addrs elf fs)
    (hreach : ElfPartialExecReachable fs (cliProcessInputs realInp) storageAddr? src)
    (hstep_sound : ∀ {s0 s1 ps1 psf}, PartialExecInv s0 storageAddr? ps1 s1 → stepFn ps1 = some psf →
      StepReaches Program.pureMem (PartialExecInv s0 storageAddr? psf) s1)
    (hchk_sound : ∀ {psf}, chkFn psf = true →
      isTerminatedStatus psf.fs.status = true ∧
      (∀ out, FastOutcomeAgrees psf out → OutcomeMatchesProcess o out))
    (hok : (match initPartialStateForElf fs (cliProcessInputs realInp) with
      | none => false
      | some ps0 => match stepFn (src ps0) with | none => false | some psf => chkFn psf) = true) :
    cliRunElf elf addrs realInp = some o := by
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok; dsimp only at hok
    cases hrun : stepFn (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok; dsimp only at hok
      obtain ⟨s0, hload, hinv0⟩ := partialExecInv_init (storageAddr? := storageAddr?) hv hinit
      have hfinal := stepReaches_bind (hreach addrs elf ps0 s0 hv hinit hload hinv0) fun _ hinv =>
        hstep_sound hinv hrun
      obtain ⟨hterm, hpost⟩ := hchk_sound hok
      exact cliRunElf_of_partialExecInv_terminated hload hfinal hterm hpost

theorem cliRunElf_of_partialFinalChunk_exited
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExited fs fastInp k src code fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  subst hinp hstd
  exact cliRunElf_of_partialFinal_aux hv hreach partialExecInv_step_fastChunk
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem cliRunElf_of_partialFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalChunk_exited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalChunk_aborted
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {k : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalAborted fs fastInp k src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  exact cliRunElf_of_partialFinal_aux hv hreach partialExecInv_step_fastChunk
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

theorem cliRunElf_of_partialFinalExact_exited
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExactExited fs fastInp n src code fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  subst hinp hstd
  exact cliRunElf_of_partialFinal_aux hv hreach partialExecInv_step_fastExact
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem cliRunElf_of_partialFinalExact
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExactExited0 fs fastInp n src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalExact_exited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalExact_aborted
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {storageAddr? : Option (BitVec 64)} {n : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs) (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialExecReachable fs fastInp storageAddr? src)
    (hok : checkPartialFinalExactAborted fs fastInp n src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  exact cliRunElf_of_partialFinal_aux hv hreach partialExecInv_step_fastExact
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

end Symbolic.BugInjection.Proofs.CliExec.Stage1CallBridge

end
