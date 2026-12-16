/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLen

/-!
# SPQR `prost::Message::encoded_len` Clone Transfers (`Cli.SpqrSendEncodedLenLeaf`)

Transfers `0-sorry` `AbiCallOk` contracts (`prostEncodedLenSpec`) for all 16 SPQR
`Message::encoded_len` atoms in `GeneratedLean.CliAtoms` from `LibsignalBinary.Proofs.Spqr.ProtoEncodedLen*`
via a single `rebindPlAtoms` placement bijection (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
  maskDeadSyms noDeadSymRelocs codeAtomLoaded_maskDeadSyms dataAtomRealizesSlice
  dataAtomRealizesBytes)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder ProtoPolynomialEncoder
  ProtoPolynomialDecoder ChainEpochPB ChainPB V1State)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  encLenPolyEncoderAtom encLenPolyDecoderAtom encLenKeysUnsampledAtom encLenHeaderSentAtom
  encLenEkSentAtom encLenEkSentCt1ReceivedAtom encLenNoHeaderReceivedAtom encLenHeaderReceivedAtom
  encLenCt1SentAtom encLenCt1SentEkReceivedAtom encLenCt2SentAtom encLenChunkedHeaderSentAtom
  encLenChunkedCt1SampledAtom encLenChainEpochAtom encLenChainAtom encLenV1StateAtom
  encLenV1StateJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  ChainEpochPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt2SentPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec
  protoPolyEncoderEncodedLen protoPolyDecoderEncodedLen
  polyEncoder_encodedLen_eq polyDecoder_encodedLen_eq)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (remapAtomId remapReloc remapTargetInj
  rebindPlAtoms codeAtomLoaded_rebindAtoms)

/-! ## 1. Unified `rebindPlAtoms` Placement Transfer & Ownership Bridges -/

private def setSymPl (pl : LinkPlacement) (s : String) (addr : BitVec 64) : LinkPlacement :=
  { pl with symAddr := fun x => if x == s then addr else pl.symAddr x }

private theorem codeAtomLoaded_setSymPl {a : CodeAtom} {pl : LinkPlacement}
    {s : String} {addr : BitVec 64} (hno : noDeadSymRelocs [s] a.relocs = true := by decide) :
    CodeAtomLoaded a pl = CodeAtomLoaded a (setSymPl pl s addr) := by
  have hmask : maskDeadSyms pl [s] = maskDeadSyms (setSymPl pl s addr) [s] := by
    cases pl
    simp only [maskDeadSyms, setSymPl, List.contains_cons, List.contains_nil, Bool.or_false]
    congr 1; funext x; by_cases hx : x = s <;> simp [hx]
  rw [codeAtomLoaded_maskDeadSyms hno, hmask, ← codeAtomLoaded_maskDeadSyms hno]

private def collectRelocPairs (c s : CodeAtom) : List (AtomId × AtomId) :=
  (c.relocs.zip s.relocs).filterMap fun (rc, rs) =>
    match rc.target, rs.target with
    | .atom idC _, .atom idS _ => some (idS, idC)
    | _, _ => none

private def encLenAtomPairs : List (CodeAtom × CodeAtom) := [
  (encLenChainAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenChainAtom),
  (encLenChainEpochAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenEpochAtom),
  (encLenPolyEncoderAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenPolyEncoderAtom),
  (encLenPolyDecoderAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenPolyDecoderAtom),
  (encLenKeysUnsampledAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcKeysUnsampledAtom),
  (encLenHeaderSentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcHeaderSentAtom),
  (encLenEkSentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcEkSentAtom),
  (encLenEkSentCt1ReceivedAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcEkSentCt1RecvAtom),
  (encLenNoHeaderReceivedAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcNoHeaderRecvAtom),
  (encLenHeaderReceivedAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcHeaderRecvAtom),
  (encLenCt1SentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcCt1SentAtom),
  (encLenCt1SentEkReceivedAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcCt1SentEkRecvAtom),
  (encLenCt2SentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcCt2SentAtom),
  (encLenChunkedHeaderSentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenChHeaderSentAtom),
  (encLenChunkedCt1SampledAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenChCt1SampledAtom),
  (encLenV1StateAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateAtom)
]

private def encLenPairs : List (AtomId × AtomId) :=
  (encLenAtomPairs.map fun p => (p.2.id, p.1.id)) ++
  [(LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom.id, encLenV1StateJtAtom.id)] ++
  (encLenAtomPairs.flatMap fun p => collectRelocPairs p.1 p.2)

private def encLenPl (pl : LinkPlacement) : LinkPlacement :=
  rebindPlAtoms
    (setSymPl pl LibsignalBinary.Proofs.Spqr.Defs.spqrDecodeVarintSlowSym
      (pl.atomAddr LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowAtom.id))
    encLenPairs

private theorem encLenPl_atomAddr (pl : LinkPlacement) (id : AtomId) :
    (encLenPl pl).atomAddr id = pl.atomAddr (remapAtomId encLenPairs id) := rfl

private theorem codeAtomLoaded_encLen (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (hno : noDeadSymRelocs [LibsignalBinary.Proofs.Spqr.Defs.spqrDecodeVarintSlowSym]
      a1.relocs = true := by decide)
    (hself : remapAtomId encLenPairs a2.id = a1.id := by decide)
    (hbytes : a1.bytes = a2.bytes := by rfl)
    (hrelocs : a1.relocs = a2.relocs.map (remapReloc encLenPairs) := by decide)
    (halign : Nat.max a1.align 4 % Nat.max a2.align 4 = 0 := by decide)
    (hinj : remapTargetInj encLenPairs a2.relocs = true := by decide) :
    CodeAtomLoaded a1 pl ⊢ CodeAtomLoaded a2 (encLenPl pl) := by
  rw [codeAtomLoaded_setSymPl (s := LibsignalBinary.Proofs.Spqr.Defs.spqrDecodeVarintSlowSym)
    (addr := pl.atomAddr LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowAtom.id) hno]
  exact codeAtomLoaded_rebindAtoms a1 a2 _ encLenPairs hself hbytes hrelocs halign hinj

private theorem dataAtomRealizesBytes_noReloc (a1 a2 : ObjDataAtom) (pl1 pl2 : LinkPlacement)
    (base : BitVec 64) (hsz : a1.size = a2.size) (hr1 : a1.relocs = []) (hr2 : a2.relocs = []) :
    ∀ (n off : Nat) (r s : List (BitVec 8)),
      dataAtomRealizesBytes a1 pl1 base n off r s = dataAtomRealizesBytes a2 pl2 base n off r s := by
  intro n; induction n with
  | zero => intro _ _ _; simp only [dataAtomRealizesBytes, hsz]
  | succ _ ih =>
    intro _ r s
    simp only [dataAtomRealizesBytes, hsz, hr1, hr2, AtomSep.ObjLink.relocSiteAt, List.find?_nil]
    split; · rfl
    · cases r <;> cases s <;> simp [ih]

private theorem roDataAtomLoaded_jt_encLen (pl : LinkPlacement) :
    RODataAtomLoaded encLenV1StateJtAtom pl ⊢
      RODataAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom (encLenPl pl) := by
  have haddr : (encLenPl pl).atomAddr LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom.id =
      pl.atomAddr encLenV1StateJtAtom.id := by
    rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenV1StateJtAtom.id by decide]
  unfold RODataAtomLoaded
  refine sepExists_mono fun slice => ?_
  rw [haddr]
  refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ?_ Entails.rfl
  simp only [dataAtomRealizesSlice, haddr] at h ⊢
  rw [← dataAtomRealizesBytes_noReloc encLenV1StateJtAtom
    LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom pl (encLenPl pl) _ rfl rfl rfl]
  exact h

set_option hygiene false in
local macro "proj_enc" a:ident : tactic =>
  `(tactic| refine hsplit (hproj $a _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_)

private theorem cliCtx_to_spqrEncLenCtx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.ProtoEncodedLenCodeCtx (encLenPl pl) := by
  have hsplit : ∀ {A B : SepProp}, (ctx ⊢ A) → (ctx ⊢ B) → (ctx ⊢ A ∗ B) := fun hA hB =>
    Entails.trans (Entails.of_eq (pers_dup ctx)) (AtomSep.sepConj_mono hA hB)
  have hproj : ∀ (a1 a2 : CodeAtom), (CliSpqrSendLoadedCtx pl ⊢ CodeAtomLoaded a1 pl) →
      (hno : noDeadSymRelocs [LibsignalBinary.Proofs.Spqr.Defs.spqrDecodeVarintSlowSym] a1.relocs = true := by decide) →
      (hself : remapAtomId encLenPairs a2.id = a1.id := by decide) →
      (hbytes : a1.bytes = a2.bytes := by rfl) →
      (hrel : a1.relocs = a2.relocs.map (remapReloc encLenPairs) := by decide) →
      (halign : Nat.max a1.align 4 % Nat.max a2.align 4 = 0 := by decide) →
      (hinj : remapTargetInj encLenPairs a2.relocs = true := by decide) →
      ctx ⊢ CodeAtomLoaded a2 (encLenPl pl) := fun a1 a2 hp hno hself hbytes hrel halign hinj =>
    Entails.trans hctx (Entails.trans hp (codeAtomLoaded_encLen a1 a2 pl hno hself hbytes hrel halign hinj))
  unfold LibsignalBinary.Proofs.Spqr.ProtoVarintBase.ProtoEncodedLenCodeCtx
  proj_enc encLenChainAtom; proj_enc encLenChainEpochAtom
  proj_enc encLenPolyEncoderAtom; proj_enc encLenPolyDecoderAtom
  proj_enc encLenKeysUnsampledAtom; proj_enc encLenHeaderSentAtom
  proj_enc encLenEkSentAtom; proj_enc encLenEkSentCt1ReceivedAtom
  proj_enc encLenNoHeaderReceivedAtom; proj_enc encLenHeaderReceivedAtom
  proj_enc encLenCt1SentAtom; proj_enc encLenCt1SentEkReceivedAtom
  proj_enc encLenCt2SentAtom; proj_enc encLenChunkedHeaderSentAtom
  proj_enc encLenChunkedCt1SampledAtom; proj_enc encLenV1StateAtom
  exact Entails.trans hctx (Entails.trans (by unfold CliSpqrSendLoadedCtx; sep_cancel) (roDataAtomLoaded_jt_encLen pl))

private theorem cliPl_to_spqrEncLenPl {pl : LinkPlacement} (hpl : CliSpqrSendPlacement pl) :
    LibsignalBinary.Proofs.Spqr.ProtoVarintBase.ProtoEncodePlacement (encLenPl pl) := by
  have hven : ∀ id off, (encLenPl pl).veneerAt id off = none := fun id off =>
    hpl.no_veneers (remapAtomId encLenPairs id) off
  have hvn : ∀ id offs, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.veneersNone (encLenPl pl) id offs = true := by
    intro id offs; unfold LibsignalBinary.Proofs.Spqr.ProtoVarintBase.veneersNone
    rw [List.all_eq_true]; intro off _; simp [hven]
  have hdec : remapAtomId encLenPairs LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowAtom.id =
      LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowAtom.id := by decide
  exact {
    sym_decode_varint_slow := by simp only [encLenPl, rebindPlAtoms, setSymPl, beq_self_eq_true, ↓reduceIte, hdec]
    ven_varint_slow := hven _ _, ven_do_reserve_fg := hven _ _, ven_fg_realloc := hven _ _,
    ven_fg_shim := hven _ _, ven_fg_alloc := hven _ _, ven_decode_varint := hvn _ _,
    ven_encode_varint := hvn _ _, ven_skip_field := hvn _ _, ven_bytes_enc_rep := hvn _ _,
    ven_bytes_merge := hvn _ _, ven_enc_len_chain := hven _ _, ven_enc_len_ch_hdr := hvn _ _,
    ven_enc_len_ch_ct1 := hvn _ _, ven_enc_len_v1 := hvn _ _, ven_msg_enc_cp := hvn _ _,
    ven_msg_enc_auth := hvn _ _, ven_msg_enc_dec := hvn _ _, ven_msg_enc_enc := hvn _ _,
    ven_msg_enc_dir := hvn _ _, ven_msg_enc_uc_ekct1 := hvn _ _, ven_msg_enc_uc_ct1 := hvn _ _,
    ven_encode_to_vec := hvn _ _ }

private theorem spqrByteVecSliceOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn =
      LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn := by
  funext block ptr dq vss
  induction vss generalizing ptr with
  | nil => rfl
  | cons v rest ih =>
    change (LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block ptr dq v ∗
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn block (ptr + 24#64) dq rest) = _
    rw [ih]; rfl

private theorem chainEpochPBSliceOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBSliceOwn =
      LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn := by
  funext block ptr dq es
  induction es generalizing ptr with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBSliceOwn,
      LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn]
    rw [ih]; rfl

private theorem polyEncoderPBOwn_eq :
    PolynomialEncoderPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialEncoderPBOwn := by
  funext _ _ _ _
  simp only [PolynomialEncoderPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialEncoderPBOwn,
    ProtoPolyEncoderOwn, LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyEncoderOwn,
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrNestedByteVecOwn,
    LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn, spqrByteVecSliceOwn_eq]

private theorem polyDecoderPBOwn_eq :
    PolynomialDecoderPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialDecoderPBOwn := by
  funext _ _ _ _
  simp only [PolynomialDecoderPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialDecoderPBOwn,
    ProtoPolyDecoderOwn, LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyDecoderOwn,
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrNestedByteVecOwn,
    LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn, spqrByteVecSliceOwn_eq]

private theorem optPolyEncoderPBOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyEncoderPBOwn =
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyEncoderPBOwn := by
  funext _ _ _ opt; cases opt <;> simp only [LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyEncoderPBOwn,
    LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyEncoderPBOwn, polyEncoderPBOwn_eq]; rfl

private theorem optPolyDecoderPBOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyDecoderPBOwn =
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyDecoderPBOwn := by
  funext _ _ _ opt; cases opt <;> simp only [LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyDecoderPBOwn,
    LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyDecoderPBOwn, polyDecoderPBOwn_eq]; rfl

private theorem chainPBOwn_eq : ChainPBOwn = LibsignalBinary.Proofs.Spqr.Defs.ChainPBOwn := by
  funext _ _ _ _; simp only [ChainPBOwn, LibsignalBinary.Proofs.Spqr.Defs.ChainPBOwn, chainEpochPBSliceOwn_eq]; rfl

private theorem chunkedHeaderSentPBOwn_eq :
    ChunkedHeaderSentPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedHeaderSentPBOwn := by
  funext _ _ _ _; simp only [ChunkedHeaderSentPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedHeaderSentPBOwn,
    optPolyEncoderPBOwn_eq, optPolyDecoderPBOwn_eq]; rfl

private theorem chunkedCt1SampledPBOwn_eq :
    ChunkedCt1SampledPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn := by
  funext _ _ _ _; simp only [ChunkedCt1SampledPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn,
    optPolyEncoderPBOwn_eq, optPolyDecoderPBOwn_eq]; rfl

private theorem v1StatePBOwn_eq : V1StatePBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.V1StatePBOwn := by
  funext _ _ _ ⟨inner⟩
  cases inner with
  | none => rfl
  | some is =>
    cases is <;> simp only [V1StatePBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.V1StatePBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedKeysUnsampledPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedKeysUnsampledPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedKeysSampledPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedKeysSampledPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt1ReceivedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1ReceivedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedEkSentCt1ReceivedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedEkSentCt1ReceivedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedNoHeaderReceivedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedNoHeaderReceivedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedHeaderReceivedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedHeaderReceivedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedEkReceivedCt1SampledPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedEkReceivedCt1SampledPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt1AcknowledgedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1AcknowledgedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt2SampledPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt2SampledPBOwn,
      chunkedHeaderSentPBOwn_eq, chunkedCt1SampledPBOwn_eq,
      optPolyEncoderPBOwn_eq, optPolyDecoderPBOwn_eq] <;> rfl

/-! ## 2. Transferred Leaf & Composite `encoded_len` Contracts -/

private theorem encLen_rebind {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {idS idC : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit ((encLenPl pl).atomAddr idS) ctx spec)
    (hmap : remapAtomId encLenPairs idS = idC := by decide) :
    AbiCallOk onExit (pl.atomAddr idC) ctx spec := by
  rwa [encLenPl_atomAddr, hmap] at h

local macro "def_enc_len_leaf" nm:ident "," ty:term "," atom:ident "," own:ident ","
    encLen:term "," srcThm:ident : command =>
  `(theorem $nm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
      [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
      (m : $ty) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
      AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
        (prostEncodedLenSpec selfPtr ($own block selfPtr dq m) ($encLen m) 16) :=
    encLen_rebind ($srcThm (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)))

local macro "def_enc_len_rw" nm:ident "," ty:term "," atom:ident "," own:ident ","
    encLen:term "," rwLem:term "," srcThm:ident : command =>
  `(theorem $nm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
      [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
      (m : $ty) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
      AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
        (prostEncodedLenSpec selfPtr ($own block selfPtr dq m) ($encLen m) 16) := by
    rw [$rwLem:term]
    exact encLen_rebind ($srcThm (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)))

local macro "def_enc_len_pl" nm:ident "," ty:term "," atom:ident "," own:ident ","
    encLen:term "," stk:term "," rwLem:term "," srcThm:ident : command =>
  `(theorem $nm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
      [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
      (v : $ty) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
      AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
        (prostEncodedLenSpec selfPtr ($own block selfPtr dq v) ($encLen v) $stk) := by
    rw [$rwLem:term]
    exact encLen_rebind ($srcThm (pl := encLenPl pl) block selfPtr dq v
      (cliPl_to_spqrEncLenPl hpl) (cliCtx_to_spqrEncLenCtx hctx)))

def_enc_len_rw enc_len_poly_encoder_ok, PolynomialEncoder, encLenPolyEncoderAtom,
  PolynomialEncoderPBOwn, PolynomialEncoder.encodedLen, polyEncoderPBOwn_eq,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_poly_encoder_ok

theorem enc_len_proto_poly_encoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (dq : Dfrac) (pb : ProtoPolynomialEncoder) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ProtoPolyEncoderOwn block selfPtr dq pb)
        (protoPolyEncoderEncodedLen pb) 16) := by
  cases pb with | mk idx pts polys =>
    unfold protoPolyEncoderEncodedLen; rw [← polyEncoder_encodedLen_eq ⟨idx, pts, polys⟩]
    exact enc_len_poly_encoder_ok block selfPtr dq ⟨idx, pts, polys⟩ hctx

def_enc_len_rw enc_len_poly_decoder_ok, PolynomialDecoder, encLenPolyDecoderAtom,
  PolynomialDecoderPBOwn, PolynomialDecoder.encodedLen, polyDecoderPBOwn_eq,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_poly_decoder_ok

theorem enc_len_proto_poly_decoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (dq : Dfrac) (pb : ProtoPolynomialDecoder) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ProtoPolyDecoderOwn block selfPtr dq pb)
        (protoPolyDecoderEncodedLen pb) 16) := by
  cases pb with | mk ptsNeeded polys pts isComplete =>
    unfold protoPolyDecoderEncodedLen; rw [← polyDecoder_encodedLen_eq ⟨ptsNeeded, polys, pts, isComplete⟩]
    exact enc_len_poly_decoder_ok block selfPtr dq ⟨ptsNeeded, polys, pts, isComplete⟩ hctx

def_enc_len_leaf enc_len_uc_keys_unsampled_ok, V1State.Unchunked.KeysUnsampled,
  encLenKeysUnsampledAtom, UnchunkedKeysUnsampledPBOwn, V1State.Unchunked.KeysUnsampled.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_keys_unsampled_ok
def_enc_len_leaf enc_len_uc_no_header_recv_ok, V1State.Unchunked.NoHeaderReceived,
  encLenNoHeaderReceivedAtom, UnchunkedNoHeaderReceivedPBOwn, V1State.Unchunked.NoHeaderReceived.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_no_header_recv_ok
def_enc_len_leaf enc_len_uc_ct2_sent_ok, V1State.Unchunked.Ct2Sent,
  encLenCt2SentAtom, UnchunkedCt2SentPBOwn, V1State.Unchunked.Ct2Sent.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ct2_sent_ok
def_enc_len_leaf enc_len_uc_ek_sent_ok, V1State.Unchunked.EkSent,
  encLenEkSentAtom, UnchunkedEkSentPBOwn, V1State.Unchunked.EkSent.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ek_sent_ok
def_enc_len_leaf enc_len_uc_header_recv_ok, V1State.Unchunked.HeaderReceived,
  encLenHeaderReceivedAtom, UnchunkedHeaderReceivedPBOwn, V1State.Unchunked.HeaderReceived.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_header_recv_ok
def_enc_len_leaf enc_len_uc_header_sent_ok, V1State.Unchunked.HeaderSent,
  encLenHeaderSentAtom, UnchunkedHeaderSentPBOwn, V1State.Unchunked.HeaderSent.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_header_sent_ok
def_enc_len_leaf enc_len_uc_ek_sent_ct1_recv_ok, V1State.Unchunked.EkSentCt1Received,
  encLenEkSentCt1ReceivedAtom, UnchunkedEkSentCt1ReceivedPBOwn, V1State.Unchunked.EkSentCt1Received.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ek_sent_ct1_recv_ok
def_enc_len_leaf enc_len_uc_ct1_sent_ok, V1State.Unchunked.Ct1Sent,
  encLenCt1SentAtom, UnchunkedCt1SentPBOwn, V1State.Unchunked.Ct1Sent.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ct1_sent_ok
def_enc_len_leaf enc_len_uc_ct1_sent_ek_recv_ok, V1State.Unchunked.Ct1SentEkReceived,
  encLenCt1SentEkReceivedAtom, UnchunkedCt1SentEkReceivedPBOwn, V1State.Unchunked.Ct1SentEkReceived.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ct1_sent_ek_recv_ok
def_enc_len_leaf enc_len_epoch_ok, ChainEpochPB,
  encLenChainEpochAtom, ChainEpochPBOwn, ChainEpochPB.encodedLen,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop.enc_len_epoch_ok

def_enc_len_pl enc_len_chain_ok, ChainPB, encLenChainAtom, ChainPBOwn,
  ChainPB.encodedLen, 96, chainPBOwn_eq,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop.enc_len_chain_ok
def_enc_len_pl enc_len_ch_header_sent_ok, V1State.Chunked.HeaderSent, encLenChunkedHeaderSentAtom,
  ChunkedHeaderSentPBOwn, V1State.Chunked.HeaderSent.encodedLen, 48, chunkedHeaderSentPBOwn_eq,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base.enc_len_ch_header_sent_ok
def_enc_len_pl enc_len_ch_ct1_sampled_ok, V1State.Chunked.Ct1Sampled, encLenChunkedCt1SampledAtom,
  ChunkedCt1SampledPBOwn, V1State.Chunked.Ct1Sampled.encodedLen, 48, chunkedCt1SampledPBOwn_eq,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base.enc_len_ch_ct1_sampled_ok
def_enc_len_pl enc_len_v1_state_ok, V1State, encLenV1StateAtom, V1StatePBOwn,
  V1State.encodedLen, 80, v1StatePBOwn_eq,
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLen.enc_len_v1_state_ok

end LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf
