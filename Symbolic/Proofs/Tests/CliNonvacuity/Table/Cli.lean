/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.Table.CliDefs
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07
import DyLeanLemmas.DY.Bytes.Basic

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli

open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (gamma)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp myParams)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs (S0 myGhost msg0WireTerm msg1WireTerm)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (S0Comp S0_eq_comp myGhostComp myGhost_eq_comp)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
  (CertTable IdTreeSound checkSubBytes checkSubBytesWith
   checkSubBytesWith_branch checkSubBytes_of_with
   trWLeaves idTreeSound_of_cert tableGamma gamma_eq_tableGamma)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
  (bPqxdhInfo bRatchetInfo bMsgKeysInfo bZ32 bFF32)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tTrW tDhPk tRnd)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07
  (dh_10_0 dh_5_22 dh_10_22 dh_10_24)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.CliDefs
  (cliAddrOf cli_idTree cli_t_142 cli_t_158 cli_t_174 cli_t_191 cli_t_66 cli_t_65
   cli_t_31 cli_t_51
   cli_sub_0000 cli_sub_0001 cli_sub_0010 cli_sub_0011
   cli_sub_0100 cli_sub_0101 cli_sub_0110 cli_sub_0111
   cli_sub_1000 cli_sub_1001 cli_sub_1010 cli_sub_1011
   cli_sub_1100 cli_sub_1101 cli_sub_1110 cli_sub_1111)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSig encSt aliceSt)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (stA0 stA1 o1 dhsA t4_length ikA ikB spkB key0 key1)
open Symbolic.Proofs.DyWP.ComposedWP (normalizeX25519Key_dhPk)

noncomputable abbrev cliTable : CertTable := CliDefs.cliTable

private theorem toUTF8_eq (s : String) (bs : List (BitVec 8))
    (h : (String.ofList s.toList).toByteArray = ⟨(bs.map UInt8.ofBitVec).toArray⟩) :
    s.toUTF8 = ⟨(bs.map UInt8.ofBitVec).toArray⟩ := by
  rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := s), h]

private theorem hPqxdh : "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 =
    ⟨(bPqxdhInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by rw [String.toByteArray_ofList]; decide)

private theorem hRatchet : "WhisperRatchet".toUTF8 =
    ⟨(bRatchetInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by rw [String.toByteArray_ofList]; decide)

private theorem hMsgKeys : "WhisperMessageKeys".toUTF8 =
    ⟨(bMsgKeysInfo.map UInt8.ofBitVec).toArray⟩ :=
  toUTF8_eq _ _ (by rw [String.toByteArray_ofList]; decide)

private theorem hZ32 : ByteArray.mk (Array.replicate 32 0) =
    ⟨(bZ32.map UInt8.ofBitVec).toArray⟩ := by decide

private theorem hFF32 : ByteArray.mk (Array.replicate 32 0xFF) =
    ⟨(bFF32.map UInt8.ofBitVec).toArray⟩ := by decide

private theorem agree_dhPk (a b : DY.Bytes) :
    DY.X25519.agree (DY.DiffieHellman.dhPk a) b = DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) b := by
  unfold DY.X25519.agree; rw [normalizeX25519Key_dhPk]

private theorem hSpqrSendNotInit (st coins : DY.Bytes) :
    ({ st := st, coins := coins } : DY.Spqr.SendState.SubF DY.Bytes).pack.view?
      DY.Spqr.InitState.SubF = none :=
  DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF _

private theorem cli_t_31_51_eq : cli_t_31 = o1.keys.rk ∧ cli_t_51 = o1.keys.pqr := by
  have h10 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk spkB) ikA =
      Table.MkTerm.tDh (tDhPk (tRnd 10 32)) (tRnd 0 32) := dh_10_0
  have h522 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk ikB)
      (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 22 32) =
      Table.MkTerm.tDh (tDhPk (tRnd 22 32)) (tRnd 5 32) := dh_5_22
  have h1022 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk spkB)
      (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd 22 32) =
      Table.MkTerm.tDh (tDhPk (tRnd 22 32)) (tRnd 10 32) := dh_10_22
  constructor <;> (
    simp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement, DY.Libsignal.PQXDH.pqxdhKdf,
      DY.Libsignal.PQXDH.pqxdhIkm, DY.Libsignal.PQXDH.pqxdhLabel,
      DY.Libsignal.PQXDH.discontinuity,
      DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
      DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac,
      DY.Libsignal.TripleRatchet.zeroSalt, DY.Libsignal.TripleRatchet.lit,
      DY.Libsignal.TripleRatchet.litByte,
      agree_dhPk, t4_length, Option.map, hPqxdh, hZ32, hFF32]
    rw [h10, h522, h1022]; rfl)

private theorem cli_t_142_158_eq : cli_t_142 = msg0WireTerm ∧ cli_t_158 = msg1WireTerm := by
  have h1024 : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk spkB) dhsA =
      Table.MkTerm.tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := dh_10_24
  constructor <;> (
    dsimp only [msg0WireTerm, msg1WireTerm, encSig, stA1, encSt, stA0, aliceSt, key0, key1]
    rw [← cli_t_31_51_eq.2, ← cli_t_31_51_eq.1]
    simp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.TripleRatchet.trHonestWireMsg, DY.Libsignal.TripleRatchet.trMsgKeys,
      DY.Libsignal.TripleRatchet.kdfCk, DY.Libsignal.TripleRatchet.kdfRk,
      DY.Libsignal.TripleRatchet.createChain,
      DY.Libsignal.TripleRatchet.hkdfBlock1, DY.Libsignal.TripleRatchet.hkdfBlock2,
      DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hmac,
      DY.Libsignal.TripleRatchet.lit, DY.Libsignal.TripleRatchet.litByte,
      DY.Libsignal.TripleRatchet.messageVersion, DY.Libsignal.TripleRatchet.spqrA2B,
      DY.Spqr.spqrSend, DY.Spqr.spqrInit, DY.BytesView.view_pack, hSpqrSendNotInit,
      agree_dhPk, hRatchet, hMsgKeys]
    rw [h1024]; rfl)

private theorem cli_t_191_ne : cli_t_191 ≠ msg0WireTerm ∧ cli_t_191 ≠ msg1WireTerm := by
  constructor <;> (
    intro h
    have hv := congrArg (Option.map DY.TrWire.TrWireMsg.SubF.previousCounter ∘
      fun b : DY.Bytes => b.view? DY.TrWire.TrWireMsg.SubF) h
    simp [cli_t_191, msg0WireTerm, msg1WireTerm, tTrW, encSig, stA1, stA0, encSt, aliceSt,
      DY.Libsignal.TripleRatchet.trHonestWireMsg, DY.TrWire.trWireMsg,
      DY.BytesView.view_pack] at hv)

private theorem cli_t_174_ne : cli_t_174 ≠ msg0WireTerm ∧ cli_t_174 ≠ msg1WireTerm := by
  constructor <;> (
    intro h
    have hv := congrArg (Option.map (fun s =>
      (s.senderRatchetKey.view? DY.DiffieHellman.DhPk.SubF).bind
        (fun d => d.sk.view? DY.Random.Random)) ∘
      fun b : DY.Bytes => b.view? DY.TrWire.TrWireMsg.SubF) h
    simp [cli_t_174, cli_t_66, cli_t_65, msg0WireTerm, msg1WireTerm, tTrW, tDhPk, tRnd, encSig,
      stA1, stA0, encSt, aliceSt, dhsA, Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd,
      DY.Libsignal.TripleRatchet.trHonestWireMsg, DY.TrWire.trWireMsg,
      DY.DiffieHellman.dhPk, DY.BytesView.view_pack] at hv)

private theorem cliAddrOf_eq_trW :
    ∀ n ∈ trWLeaves cli_idTree, cliAddrOf n.rank = myGhostComp.addr n.term := by
  have haddr := Symbolic.Swarm.CREF.Cli.Slots.sendAddrs_A_getD_eq_serializeAddresses myParams
  have hne : ∀ {t : DY.Bytes}, t ≠ msg0WireTerm → t ≠ msg1WireTerm →
      myGhostComp.addr t = [] := fun {t} h0 h1 => by
    simp only [myGhostComp]
    cases SessionEval.decEqBytesFast t msg0WireTerm with
    | isTrue h => exact absurd h h0
    | isFalse _ =>
      cases SessionEval.decEqBytesFast t msg1WireTerm with
      | isTrue h => exact absurd h h1
      | isFalse _ => rfl
  intro n hn
  dsimp only [trWLeaves, cli_idTree,
    CliDefs.cli_sub_0000, CliDefs.cli_sub_0001, CliDefs.cli_sub_0010, CliDefs.cli_sub_0011,
    CliDefs.cli_sub_0100, CliDefs.cli_sub_0101, CliDefs.cli_sub_0110, CliDefs.cli_sub_0111,
    CliDefs.cli_sub_1000, CliDefs.cli_sub_1001, CliDefs.cli_sub_1010, CliDefs.cli_sub_1011,
    CliDefs.cli_sub_1100, CliDefs.cli_sub_1101, CliDefs.cli_sub_1110, CliDefs.cli_sub_1111,
    List.append_nil, List.nil_append, List.cons_append] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · simp only [cliAddrOf, myGhostComp, haddr]
    cases SessionEval.decEqBytesFast cli_t_142 msg0WireTerm with
    | isTrue _ => rfl | isFalse h => exact absurd cli_t_142_158_eq.1 h
  · exact (hne cli_t_174_ne.1 cli_t_174_ne.2).symm
  · simp only [cliAddrOf, myGhostComp, haddr]
    cases SessionEval.decEqBytesFast cli_t_158 msg0WireTerm with
    | isTrue _ => rfl
    | isFalse _ =>
      cases SessionEval.decEqBytesFast cli_t_158 msg1WireTerm with
      | isTrue _ => rfl | isFalse h => exact absurd cli_t_142_158_eq.2 h
  · exact (hne cli_t_191_ne.1 cli_t_191_ne.2).symm

set_option maxRecDepth 200000

local macro "cli_quad " nm:ident s0:ident s1:ident s2:ident s3:ident : command =>
  `(private theorem b0 :
      checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree $s0 = true := by
      decide +kernel
    private theorem b1 :
      checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree $s1 = true := by
      decide +kernel
    private theorem b2 :
      checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree $s2 = true := by
      decide +kernel
    private theorem b3 :
      checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree $s3 = true := by
      decide +kernel
    private theorem $nm :
      checkSubBytesWith myInterp S0Comp myGhostComp.σ cliAddrOf 10 cli_idTree
        (.branch (.branch $s0 $s1) (.branch $s2 $s3)) = true :=
      checkSubBytesWith_branch (checkSubBytesWith_branch b0 b1) (checkSubBytesWith_branch b2 b3))

cli_quad cliQuad0 cli_sub_0000 cli_sub_0001 cli_sub_0010 cli_sub_0011
cli_quad cliQuad1 cli_sub_0100 cli_sub_0101 cli_sub_0110 cli_sub_0111
cli_quad cliQuad2 cli_sub_1000 cli_sub_1001 cli_sub_1010 cli_sub_1011
cli_quad cliQuad3 cli_sub_1100 cli_sub_1101 cli_sub_1110 cli_sub_1111

theorem cliTable_bytes :
    checkSubBytes myInterp S0Comp myGhostComp 10 cli_idTree cli_idTree = true :=
  checkSubBytes_of_with
    (checkSubBytesWith_branch
      (checkSubBytesWith_branch cliQuad0 cliQuad1)
      (checkSubBytesWith_branch cliQuad2 cliQuad3))
    cliAddrOf_eq_trW

theorem cliTable_sound :
    IdTreeSound myInterp S0Comp myGhostComp cliTable.depth cliTable.idTree :=
  idTreeSound_of_cert CliDefs.cli_wire cliTable_bytes

@[expose] noncomputable def cliGamma : DY.Bytes → HwBytes :=
  tableGamma myInterp S0Comp myGhostComp cliTable

theorem gamma_comp_eq_cliGamma : gamma myInterp S0Comp myGhostComp = cliGamma :=
  gamma_eq_tableGamma cliTable_sound

theorem gamma_eq_cliGamma : gamma myInterp S0 myGhost = cliGamma := by
  rw [S0_eq_comp, myGhost_eq_comp]
  exact gamma_comp_eq_cliGamma

end Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli
