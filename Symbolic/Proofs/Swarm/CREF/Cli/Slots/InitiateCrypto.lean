/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDefs
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateShaHmac
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPure

/-!
# CLI `init` Cryptographic Handshake and Honest Bundle Bridge

Connects `SignalPqxdh.Model.initiateKeys` under `ModelAgree`,
`ExternCryptoLawsHold`, `ProtocolSetupWF`, `AlicePqParty`, and `HonestBundle` to
the symbolic handshake byte terms (`IniOkBin`, `kemEncapCtBytes`,
`aliceLitIkmBytes`, and `pqxdhKdfBytes`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction)
open DY.Libsignal.TripleRatchet (x25519LowOrder)
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification.E2E
open CryptoVerification.LibsignalAesCbc (toLEBytes)
open CryptoVerification.SignalSession
open Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarLit (x25519LowOrder_false_of_gamma_eq_notLow)
open Symbolic.Swarm.CREF (IniOkBin BundleOpkAccepted entropyBytes kemEncapCtBytes kemEncapSSBytes
  aliceLitIkmBytes clamp_clamp gamma_compHwLit)
open Symbolic.Swarm.CREF.TR (dhAgreeBytes pqxdhIkmBytes pqxdhKdfBytes)

/-! ## `HonestBundle` slice extraction on `PreKeyBundleFields` -/

private theorem slice_mid {xs pre mid suf : HwBytes} {off n : Nat}
    (heq : xs = pre ++ mid ++ suf) (hpre : pre.length = off) (hmid : mid.length = n) :
    slice xs off n = mid := by
  subst heq hpre hmid
  unfold slice
  rw [List.append_assoc, List.drop_left,
    List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]

private def bE_opkBytes (bE : PreKeyBundleFields) : HwBytes :=
  match bE.opk with
  | some (i, k) => 1#8 :: toLEBytes 4 i ++ djbKey k
  | none => 0#8 :: List.replicate 37 0#8

private theorem bE_bytes_split (bE : PreKeyBundleFields) :
    (bE_opkBytes bE).length = 38 ∧
    bE.bytes = toLEBytes 4 bE.regId ++ bE_opkBytes bE ++ toLEBytes 4 bE.spkId ++
      djbKey bE.spkPub ++ bE.spkSig.toList ++ toLEBytes 4 bE.kpkId ++
      kyberKey bE.kpkPub ++ bE.kpkSig.toList ++ djbKey bE.idPub := by
  unfold PreKeyBundleFields.bytes bE_opkBytes
  cases bE.opk <;> simp [djbKey, toLEBytes, List.append_assoc]

theorem bE_bytes_opk_slices (bE : PreKeyBundleFields) :
    (match bE.opk with
     | none => (bundleBlob (publicBundleOf bE))[4]? = some 0#8
     | some (_, k) =>
       (bundleBlob (publicBundleOf bE))[4]? = some 1#8 ∧
       (bundleBlob (publicBundleOf bE))[9]? = some 0x05#8 ∧
       slice (bundleBlob (publicBundleOf bE)) 10 32 = k.toList) := by
  rw [bundleBlob_publicBundleOf, (bE_bytes_split bE).2]
  cases hopk : bE.opk with
  | none => simp [bE_opkBytes, hopk, toLEBytes]
  | some ik =>
    rcases ik with ⟨oid, k⟩
    refine ⟨by simp [bE_opkBytes, hopk, toLEBytes, List.append_assoc],
      by simp [bE_opkBytes, hopk, djbKey, toLEBytes, List.append_assoc],
      slice_mid (pre := toLEBytes 4 bE.regId ++ (1#8 :: toLEBytes 4 oid) ++ [0x05#8])
        (by simp [bE_opkBytes, hopk, djbKey, List.append_assoc]; rfl)
        (by simp [toLEBytes]) k.toList_length⟩

theorem honestBundle_publicBundleOf_fields {interp : ExternInterpretation} {r : ProtocolSetup}
    {bE : PreKeyBundleFields} (hhon : HonestBundle interp r (bundleBlob (publicBundleOf bE))) :
    bE.spkPub.toList = pubBytes interp (secretBytes r 2) ∧
    bE.kpkPub.toList = r.opaqueBytes (setupPublic r 6) ∧
    bE.idPub.toList = pubBytes interp (secretBytes r 1) := by
  obtain ⟨hspk, _, hkpk, _, hid⟩ := hhon (bundleBlob_publicBundleOf_length bE)
  obtain ⟨hlen, hsplit⟩ := bE_bytes_split bE
  let p1 := toLEBytes 4 bE.regId ++ bE_opkBytes bE ++ toLEBytes 4 bE.spkId
  let p2 := p1 ++ djbKey bE.spkPub ++ bE.spkSig.toList ++ toLEBytes 4 bE.kpkId
  let p3 := p2 ++ kyberKey bE.kpkPub ++ bE.kpkSig.toList
  have hspk_sl : slice bE.bytes 46 33 = djbKey bE.spkPub :=
    slice_mid (pre := p1) (by rw [hsplit]; simp [p1, List.append_assoc]; rfl)
      (by simp [p1, hlen, toLEBytes]) (by simp [djbKey])
  have hkpk_sl : slice bE.bytes 147 1569 = CryptoVerification.E2E.kyberKey bE.kpkPub :=
    slice_mid (pre := p2) (by rw [hsplit]; simp [p2, p1, List.append_assoc]; rfl)
      (by simp [p2, p1, hlen, djbKey, toLEBytes]) (by simp [CryptoVerification.E2E.kyberKey])
  have hid_sl : slice bE.bytes 1780 33 = djbKey bE.idPub :=
    slice_mid (pre := p3) (suf := []) (by rw [hsplit]; simp [p3, p2, p1, List.append_assoc])
      (by simp [p3, p2, p1, hlen, djbKey, CryptoVerification.E2E.kyberKey, toLEBytes])
      (by simp [djbKey])
  simp only [bundleBlob_publicBundleOf, DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub,
    DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub,
    DY.Libsignal.PQXDH.Refinement.BundleBlob.ikPub, hspk_sl, hkpk_sl, hid_sl] at hspk hkpk hid
  exact ⟨(List.cons.inj hspk).2, (List.cons.inj hkpk).2, (List.cons.inj hid).2⟩

/-! ## `Model.initiateKeys` bridge to symbolic handshake bytes -/

private theorem option_guard_eq_some {p : Prop} [Decidable p] {u : Unit} :
    (_root_.guard p : Option Unit) = some u ↔ p := by
  cases u
  by_cases hp : p <;> simp [_root_.guard, pure, hp]

private theorem ofU8_modelPrims_x25519 {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (X : UnreachedPqxdhPrimitives)
    {sk pk : SignalPqxdh.Bytes} (hsk : sk.length = 32) (hpk : pk.length = 32) :
    ofU8 ((modelPrims X P).x25519 sk pk) = dhAgreeBytes interp (ofU8 sk) (ofU8 pk) := by
  change ofU8 (vecU8 (P.C.X (Ratchet.clampScalar (u8Vec 32 sk)) (u8Vec 32 pk))) = _
  have hag := hagree.2.2.2.1 (Ratchet.clampScalar (u8Vec 32 sk)) (u8Vec 32 pk)
  rw [clampScalar_toList_eq_composedClamp, u8Vec_toList_of_len hsk, u8Vec_toList_of_len hpk] at hag
  simp [ofU8_vecU8, dhAgreeBytes, hag]

theorem initiateKeys_ok_bridge {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (hEq : ExternCryptoLawsHold interp)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {st : PqParty} (hal : AlicePqParty interp r st)
    {bE : PreKeyBundleFields} (hhon : HonestBundle interp r (bundleBlob (publicBundleOf bE)))
    (X : UnreachedPqxdhPrimitives) (tVec : List.Vector (BitVec 8) initiateTapeLen)
    {dk : SignalPqxdh.DRKey} {hdr : SignalPqxdh.HandshakeHdr}
    (hinit : SignalPqxdh.Model.initiateKeys (modelPrims X P)
      (initiateInput P st.me bE tVec) = some (dk, hdr)) :
    let bundle := bundleBlob (publicBundleOf bE)
    let ds := initiateDrawsOfCoins tVec.toList
    IniOkBin bundle ds ∧
    (u8Vec 32 hdr.ekAPk).toList = pubBytes interp (ds.getD 0 []) ∧
    (u8Vec 1568 hdr.kemCt).toList =
      kemEncapCtBytes interp (r.opaqueBytes (setupPublic r 6)) (entropyBytes ds) ∧
    (ofU8 dk.rootKey, ofU8 dk.chainKey, ofU8 dk.pqrKey) =
      pqxdhKdfBytes (sha256CompressFunction interp) (aliceLitIkmBytes interp r bundle ds) ∧
    (ofU8 dk.rootKey).length = 32 ∧
    (ofU8 dk.chainKey).length = 32 ∧
    (ofU8 dk.pqrKey).length = 32 := by
  intro bundle ds
  obtain ⟨hspk_eq, hkpk_eq, hid_eq⟩ := honestBundle_publicBundleOf_fields hhon
  have ht_len : tVec.toList.length = 192 := tVec.toList_length
  unfold SignalPqxdh.Model.initiateKeys at hinit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, option_guard_eq_some] at hinit
  obtain ⟨⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟨ss, kemCt⟩, hkem, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, hopt4, hdr_eq⟩⟩ := hinit
  obtain ⟨hdk_eq, hhdr_eq⟩ := Prod.mk.inj (Option.some.inj hdr_eq)
  let M := modelPrims X P
  let inp := initiateInput P st.me bE tVec
  have hpkLen : ((vecU8 bE.kpkPub).length == 1568) = true := by
    simp [vecU8, toU8]
  dsimp only [modelPrims, blockLevelPrims, initiateInput] at hkem
  simp only [SignalPqxdh.kyberPkLen, hpkLen, ↓reduceIte, u8Vec_vecU8, Option.some.injEq,
    Prod.mk.injEq] at hkem
  obtain ⟨hss_eq, hct_eq⟩ := hkem
  have henc_ag := hagree.2.2.2.2.2.1 bE.kpkPub (initiateKemCoins tVec)
  have hent_eq := entropyBytes_initiateDrawsOfCoins tVec
  have hent_len : (entropyBytes ds).length = 32 := by simp [entropyBytes]
  have hss_sym : kemEncapSSBytes interp r (r.opaqueBytes (setupPublic r 6)) (entropyBytes ds) =
      (P.Q.encaps bE.kpkPub (initiateKemCoins tVec)).2.toList := by
    unfold kemEncapSSBytes; simp only [hent_len, ↓reduceIte]
    rw [← hkpk_eq, hent_eq, henc_ag, Option.getD_some, List.drop_left' (by simp)]
  have hkemCt_out : (u8Vec 1568 hdr.kemCt).toList =
      kemEncapCtBytes interp (r.opaqueBytes (setupPublic r 6)) (entropyBytes ds) := by
    rw [← hhdr_eq]; dsimp only; rw [← hct_eq, u8Vec_vecU8]
    unfold kemEncapCtBytes; simp only [hent_len, ↓reduceIte]
    rw [← hkpk_eq, hent_eq, henc_ag, Option.getD_some,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hek_out : (u8Vec 32 hdr.ekAPk).toList = pubBytes interp (ds.getD 0 []) := by
    rw [← hhdr_eq]; dsimp only
    change (u8Vec 32 (vecU8 (P.C.pubKey
      (Ratchet.clampScalar (u8Vec 32 (toU8 (tVec.toList.take 32))))))).toList = _
    have hpub := hagree.2.2.2.2.1 (Ratchet.clampScalar (u8Vec 32 (toU8 (tVec.toList.take 32))))
    rw [clampScalar_toList_eq_composedClamp, u8Vec_toList_of_len (by simp [ht_len]),
      ofU8_toU8] at hpub
    unfold pubBytes; rw [u8Vec_vecU8, show ds.getD 0 [] = tVec.toList.take 32 from rfl, hpub]
    rfl
  have hdh_ek : ∀ k : List.Vector (BitVec 8) 32,
      ofU8 (M.x25519 inp.ekASk (vecU8 k)) = dhAgreeBytes interp (ds.getD 0 []) k.toList := fun k => by
    dsimp only [M, inp, initiateInput]
    rw [ofU8_modelPrims_x25519 hagree X (by simp [ht_len]) (by simp [vecU8]), ofU8_toU8, ofU8_vecU8]
    rfl
  have hdh1 : ofU8 (M.x25519 inp.ikASk inp.bundle.spkB) =
      dhAgreeBytes interp (secretBytes r 0) (pubBytes interp (secretBytes r 2)) := by
    dsimp only [M, inp, initiateInput]
    rw [hal.me_eq, ofU8_modelPrims_x25519 hagree X (by simp [vecU8]) (by simp [vecU8]),
      ofU8_vecU8, ofU8_vecU8, hspk_eq]
    have hvec0 := Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ (secretBytes_0_length hwf)
    simp [keyPairOf, dhAgreeBytes, clampScalar_toList_eq_composedClamp, hvec0, clamp_clamp]
  let sec := SignalPqxdh.buildSecrets (M.x25519 inp.ikASk inp.bundle.spkB)
    (M.x25519 inp.ekASk inp.bundle.ikB) (M.x25519 inp.ekASk inp.bundle.spkB)
    (inp.bundle.opkB?.map fun (_, opkPk) => M.x25519 inp.ekASk opkPk) ss
  have hopk_sl := bE_bytes_opk_slices bE
  have hopkB : inp.bundle.opkB? = bE.opk.map fun (i, k) => (u32 i, vecU8 k) := rfl
  have ⟨hopk_acc, hsec_eq⟩ : BundleOpkAccepted bundle ∧ ofU8 sec = aliceLitIkmBytes interp r bundle ds := by
    cases hopk : bE.opk with
    | none =>
      rw [hopk] at hopk_sl hopkB
      have hb4 : bundle[4]? ≠ some 1#8 := by rw [hopk_sl]; decide
      refine ⟨Or.inl hopk_sl, ?_⟩
      dsimp only [sec]; rw [hopkB]
      unfold SignalPqxdh.buildSecrets aliceLitIkmBytes pqxdhIkmBytes
      simp only [Option.map_none, hb4, ↓reduceIte, ofU8_append, ofU8_f_x25519_eq, hdh1,
        show ofU8 (M.x25519 inp.ekASk inp.bundle.ikB) = _ from hid_eq ▸ hdh_ek bE.idPub,
        show ofU8 (M.x25519 inp.ekASk inp.bundle.spkB) = _ from hspk_eq ▸ hdh_ek bE.spkPub,
        ← hss_eq, ofU8_vecU8, hss_sym, List.append_assoc]
    | some ik =>
      rcases ik with ⟨oid, okVec⟩
      rw [hopk] at hopk_sl hopkB
      obtain ⟨hb4, hb9, hsl10⟩ := hopk_sl
      have hopt4' : M.x25519 inp.ekASk (vecU8 okVec) ≠ List.replicate 32 0 := by
        have h : SignalPqxdh.dhOptNonZero
            (inp.bundle.opkB?.map fun (_, opkPk) => M.x25519 inp.ekASk opkPk) = true := hopt4
        rw [hopkB] at h; simpa [SignalPqxdh.dhOptNonZero, bne_iff_ne] using h
      have hdh4_nz : dhAgreeBytes interp (ds.getD 0 []) okVec.toList ≠ List.replicate 32 0#8 := fun h0 =>
        hopt4' (by have h := congrArg toU8 ((hdh_ek okVec).trans h0); rw [toU8_ofU8] at h; simpa [toU8] using h)
      have hcl_len : (clamp (ds.getD 0 [])).length = 32 := by
        unfold clamp; dsimp only [ds]; rw [initiateDrawsOfCoins_getD_0]; simp [ht_len]
      have hnot_low_key : DY.X25519.isLowOrderKey (okVec.toList.map BitVec.toNat) = false := by
        cases hlow : DY.X25519.isLowOrderKey (okVec.toList.map BitVec.toNat)
        · rfl
        · exact absurd ((hEq.x25519_agreement_zero_iff_low_order _ _ hcl_len okVec.toList_length).mpr
            hlow) hdh4_nz
      let S0 := compSemOf interp r
      let g0 : Ghost := ⟨fun _ _ => [], fun _ => []⟩
      have hnot_low : x25519LowOrder (litOf (slice bundle 10 32)) = false :=
        hsl10 ▸ x25519LowOrder_false_of_gamma_eq_notLow interp S0 g0 hEq rfl
          (by rw [gamma_compHwLit interp S0 g0 okVec.toList]; exact hnot_low_key)
      refine ⟨Or.inr ⟨hb4, hb9, hnot_low⟩, ?_⟩
      dsimp only [sec, bundle]; rw [hopkB]
      unfold SignalPqxdh.buildSecrets aliceLitIkmBytes pqxdhIkmBytes
      simp only [Option.map_some, hb4, ↓reduceIte, hsl10, ofU8_append, ofU8_f_x25519_eq, hdh1,
        show ofU8 (M.x25519 inp.ekASk inp.bundle.ikB) = _ from hid_eq ▸ hdh_ek bE.idPub,
        show ofU8 (M.x25519 inp.ekASk inp.bundle.spkB) = _ from hspk_eq ▸ hdh_ek bE.spkPub,
        hdh_ek okVec, ← hss_eq, ofU8_vecU8, hss_sym, List.append_assoc]
  obtain ⟨hkdf_eq, hrk_l, hck_l, hpqr_l⟩ := ofU8_hkdfDerive96_modelPrims X P sec
  rw [hdk_eq] at hkdf_eq hrk_l hck_l hpqr_l
  rw [hsec_eq, hagree.1] at hkdf_eq
  exact ⟨⟨initiateDrawsOfCoins_lengths ht_len, bundleBlob_publicBundleOf_length bE, hopk_acc⟩,
    hek_out, hkemCt_out, hkdf_eq, hrk_l, hck_l, hpqr_l⟩

end Symbolic.Swarm.CREF.Cli.Slots
