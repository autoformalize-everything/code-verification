/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003KyberLits -- proof-setup: allow-public-import

/-!
# Ground Polynomial & Byte Literals for Seed-7003 Kyber-1024 (`SignalMsgCanonicalMacCli`)

Reuses the concrete seed-7003 Kyber-1024 matrix `Aᵀ`, decoded key vectors `tHat` / `sHat`, and
row-0 encapsulation/decapsulation literals from `SyntheticRecvCommon.Real7003KyberLits`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits

open CryptoGames.MLKEM (Poly)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberLits (
  compKyber7003ATLit compKyber7003Ct0 compKyber7003E0 compKyber7003Pk compKyber7003SHatLit
  compKyber7003Sk compKyber7003Ss0 compKyber7003THatLit
)

public section
set_option autoImplicit false

@[expose] def kyber7003RhoLit : List (BitVec 8) :=
  [0xfe#8, 0x75#8, 0x20#8, 0xc1#8, 0xa5#8, 0xda#8, 0xec#8, 0x19#8,
   0x75#8, 0x5e#8, 0x4e#8, 0xbe#8, 0xb8#8, 0x7a#8, 0xb8#8, 0xa2#8,
   0xc9#8, 0x90#8, 0x50#8, 0x3a#8, 0x57#8, 0x66#8, 0x3f#8, 0x1a#8,
   0x56#8, 0xfa#8, 0x45#8, 0xb7#8, 0xce#8, 0x46#8, 0x14#8, 0x54#8]

@[expose] def kyberRow0Lit : Array Poly := compKyber7003ATLit[0]!
@[expose] def kyberRow1Lit : Array Poly := compKyber7003ATLit[1]!
@[expose] def kyberRow2Lit : Array Poly := compKyber7003ATLit[2]!
@[expose] def kyberRow3Lit : Array Poly := compKyber7003ATLit[3]!

@[expose] def kyberP_0_0 : Poly := kyberRow0Lit[0]!
@[expose] def kyberP_0_1 : Poly := kyberRow0Lit[1]!
@[expose] def kyberP_0_2 : Poly := kyberRow0Lit[2]!
@[expose] def kyberP_0_3 : Poly := kyberRow0Lit[3]!
@[expose] def kyberP_1_0 : Poly := kyberRow1Lit[0]!
@[expose] def kyberP_1_1 : Poly := kyberRow1Lit[1]!
@[expose] def kyberP_1_2 : Poly := kyberRow1Lit[2]!
@[expose] def kyberP_1_3 : Poly := kyberRow1Lit[3]!
@[expose] def kyberP_2_0 : Poly := kyberRow2Lit[0]!
@[expose] def kyberP_2_1 : Poly := kyberRow2Lit[1]!
@[expose] def kyberP_2_2 : Poly := kyberRow2Lit[2]!
@[expose] def kyberP_2_3 : Poly := kyberRow2Lit[3]!
@[expose] def kyberP_3_0 : Poly := kyberRow3Lit[0]!
@[expose] def kyberP_3_1 : Poly := kyberRow3Lit[1]!
@[expose] def kyberP_3_2 : Poly := kyberRow3Lit[2]!
@[expose] def kyberP_3_3 : Poly := kyberRow3Lit[3]!

abbrev kyber7003ATLit : Array (Array Poly) := compKyber7003ATLit
abbrev kyber7003THatLit : Array Poly := compKyber7003THatLit
abbrev kyber7003SHatLit : Array Poly := compKyber7003SHatLit
abbrev kyber7003Pk : List (BitVec 8) := compKyber7003Pk
abbrev kyber7003Sk : List (BitVec 8) := compKyber7003Sk
abbrev kyber7003E0 : List (BitVec 8) := compKyber7003E0
abbrev kyber7003Ct0 : List (BitVec 8) := compKyber7003Ct0
abbrev kyber7003Ss0 : List (BitVec 8) := compKyber7003Ss0

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits
