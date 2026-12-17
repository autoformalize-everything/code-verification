/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Block 4 General Lift: `swap16` Bridge, Extra-Setup Disjointness, and Recv-Collision Refutation

Bridges legacy real-primitive clean-prefix `ListCovers` / `noCandCollisionHsBool` / `KyberMismatch`
/ `MacTagForgery` proofs (which use legacy `fillFresh 16 64` at timestamp 16) directly to
`keygen`-bootstrapped `realOpaqueSem interp`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields kyberDecapsSymbol kyberEncapsSymbol)
open DY.Libsignal.TripleRatchet (TRState computeMac kdfCk kdfRk trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost OpaqueSymbolSemantics VisEntry concretizeAll concretizeConcat concretizeDh
   concretizeDhPk concretizeKdf concretizeKemEncap concretizeKemPk concretizeKemRej concretizeKemSS
   concretizeLit concretizeRandom concretizeSign concretizeSpqrChainKey concretizeSpqrInit
   concretizeSpqrRecvKey concretizeSpqrRecvState concretizeSpqrSendKey concretizeSpqrSendMsg
   concretizeSpqrSendState concretizeSym concretizeTrWire concretizeTrunc concretizeVariant
   concretizeVk gamma gamma' litOf node opaqueNode randTerm spqrKeyNode)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup KyberMismatchOnKeygen MacTagForgeryOrCollisionKg MemoCollisionOnKeygen PreKeyRepKg
   RealPrimsMatchKg TrialCtxKg assumedInjectiveKg keygenKyberSeed? keygenLrKyberSeed keygenOpkSec
   keygenOtKyberSeed keygenSpkSec plaintextTermsKg prefixTermsKeygen principalTermsKeygen
   realKemDecap realKemPk realOpaqueSem storedSecretsKg storedStatesN)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSk
   compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered ListCovers candPairSafe_sound kemEncap_fst_inj noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (alice_utf8_sizes bob_utf8_sizes bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil
   serialize_local_pqxdh_eq_bridge slowNat_serialize_succ slowNat_serialize_zero
   slowString_serialize_eq uint32_serialize_singleton)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit (AlgPredCore)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd (rec_eq_concretizeAll)

/-! ## 1. Contract & Semantics Bridges (`Keygen` → Legacy Real-Prim Predicates) -/

/-- `swap16Ghost g` replaces only timestamp 16 (size 64) with legacy `fillFresh 16 64`, leaving
every other `(ts, sz)` and `addr` untouched. -/
@[expose] def swap16Ghost (g : Ghost) : Ghost where
  σ ts sz := if ts = 16 ∧ sz = 64 then fillFresh 16 64 else g.σ ts sz
  addr := g.addr

/-- `swap16Sem interp ks` agrees with `realOpaqueSem interp` everywhere except `kemPk`/`kemDecap` on
`fillFresh 16 64`, where it redirects to `keygenLrKyberSeed ks.coinsB`. -/
@[expose] noncomputable def swap16Sem (interp : ExternInterpretation)
    (ks : KeygenSetup) : OpaqueSymbolSemantics where
  vk := (realOpaqueSem interp).vk
  sign := (realOpaqueSem interp).sign
  kemPk x := realKemPk (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x)
  kemDecap x ct :=
    realKemDecap (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x) ct
  init := (realOpaqueSem interp).init
  chainKey := (realOpaqueSem interp).chainKey
  sendState := (realOpaqueSem interp).sendState
  sendKey := (realOpaqueSem interp).sendKey
  sendMsg := (realOpaqueSem interp).sendMsg
  recvState := (realOpaqueSem interp).recvState
  recvKey := (realOpaqueSem interp).recvKey

theorem realSpqrSemantics_swap16Sem (interp : ExternInterpretation)
    (ks : KeygenSetup) : RealSpqrSemantics (swap16Sem interp ks) :=
  ⟨by funext k p; rfl, by funext k p i; rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. `NoBareRand16` and Exact `gamma'` Agreement -/

/-- A term satisfies `NoBareRand16 interp ks g` if `randTerm 16 64` appears only as the secret key
argument of `DY.PQKem.kemPk` or `DY.PQKem.kemRejKey`, and no other `kemPk`/`kemRejKey` secret key
concretizes to `fillFresh 16 64`. -/
inductive NoBareRand16 (interp : ExternInterpretation) (ks : KeygenSetup)
    (g : Ghost) : DY.Bytes → Prop where
  | rand (ts sz : Nat) (hne : ¬ (ts = 16 ∧ sz = 64)) : NoBareRand16 interp ks g (randTerm ts sz)
  | lit (v : ByteArray) : NoBareRand16 interp ks g (DY.Literal.literalToBytes v)
  | concat {a b : DY.Bytes} :
      NoBareRand16 interp ks g a → NoBareRand16 interp ks g b →
      NoBareRand16 interp ks g (DY.Concat.concat a b)
  | dhPk {sk : DY.Bytes} :
      NoBareRand16 interp ks g sk → NoBareRand16 interp ks g (DY.DiffieHellman.dhPk sk)
  | dhPack {pk sk : DY.Bytes} :
      NoBareRand16 interp ks g pk → NoBareRand16 interp ks g sk →
      NoBareRand16 interp ks g (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)
  | kdf {salt ikm : DY.Bytes} :
      NoBareRand16 interp ks g salt → NoBareRand16 interp ks g ikm →
      NoBareRand16 interp ks g (DY.KdfExtract.kdfExtract salt ikm)
  | sym {key iv msg : DY.Bytes} :
      NoBareRand16 interp ks g key → NoBareRand16 interp ks g iv → NoBareRand16 interp ks g msg →
      NoBareRand16 interp ks g (DY.SymEnc.symEnc key iv msg)
  | trunc {a : DY.Bytes} :
      NoBareRand16 interp ks g a → NoBareRand16 interp ks g (DY.Trunc.trunc8 a)
  | variant {k : DY.Bytes} (v : Fin 4) (tor : Fin 8) :
      NoBareRand16 interp ks g k →
      NoBareRand16 interp ks g
        (({ key := k, variation := v, torsion := tor } : DY.X25519.Variant.SubF DY.Bytes).pack)
  | kemPk_rand16 : NoBareRand16 interp ks g (DY.PQKem.kemPk (randTerm 16 64))
  | kemPk_other {sk : DY.Bytes} :
      NoBareRand16 interp ks g sk → gamma interp (realOpaqueSem interp) g sk ≠ fillFresh 16 64 →
      NoBareRand16 interp ks g (DY.PQKem.kemPk sk)
  | kemEncap {pk e : DY.Bytes} :
      NoBareRand16 interp ks g pk → NoBareRand16 interp ks g e →
      NoBareRand16 interp ks g (DY.PQKem.kemEncap pk e).1
  | kemSS {pk e : DY.Bytes} :
      NoBareRand16 interp ks g pk → NoBareRand16 interp ks g e →
      NoBareRand16 interp ks g (DY.PQKem.kemEncap pk e).2
  | kemRej_rand16 {ct : DY.Bytes} :
      NoBareRand16 interp ks g ct →
      NoBareRand16 interp ks g (DY.PQKem.kemRejKey (randTerm 16 64) ct)
  | kemRej_other {sk ct : DY.Bytes} :
      NoBareRand16 interp ks g sk → NoBareRand16 interp ks g ct →
      gamma interp (realOpaqueSem interp) g sk ≠ fillFresh 16 64 →
      NoBareRand16 interp ks g (DY.PQKem.kemRejKey sk ct)
  | vk {sk : DY.Bytes} :
      NoBareRand16 interp ks g sk → NoBareRand16 interp ks g (DY.Signature.vk sk)
  | sign {sk nonce msg : DY.Bytes} :
      NoBareRand16 interp ks g sk → NoBareRand16 interp ks g nonce → NoBareRand16 interp ks g msg →
      NoBareRand16 interp ks g (DY.Signature.sign sk nonce msg)
  | spqrInit {a p : DY.Bytes} :
      NoBareRand16 interp ks g a → NoBareRand16 interp ks g p →
      NoBareRand16 interp ks g (DY.Spqr.spqrInit a p)
  | spqrSendState {st c : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g c →
      NoBareRand16 interp ks g (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack)
  | spqrSendKey {st c : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g c →
      NoBareRand16 interp ks g (({ st := st, coins := c } : DY.Spqr.SendKey.SubF DY.Bytes).pack)
  | spqrSendMsg {st c : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g c →
      NoBareRand16 interp ks g (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)
  | spqrRecvState {st m : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g m →
      NoBareRand16 interp ks g (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack)
  | spqrRecvKey {st m : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g m →
      NoBareRand16 interp ks g (({ st := st, msg := m } : DY.Spqr.RecvKey.SubF DY.Bytes).pack)
  | spqrChainKey {a p i : DY.Bytes} :
      NoBareRand16 interp ks g a → NoBareRand16 interp ks g p → NoBareRand16 interp ks g i →
      NoBareRand16 interp ks g (DY.Spqr.spqrChainKey a p i)
  | trWire {rk ct pq : DY.Bytes} (ver : UInt8) (ctr prevCtr : UInt32)
      (ev : DY.TrWire.EncodingVariation) :
      NoBareRand16 interp ks g rk → NoBareRand16 interp ks g ct → NoBareRand16 interp ks g pq →
      NoBareRand16 interp ks g
        (({ version := ver, senderRatchetKey := rk, counter := ctr, previousCounter := prevCtr,
            ciphertext := ct, pqRatchet := pq, encodingVariation := ev } :
          DY.TrWire.TrWireMsg.SubF DY.Bytes).pack)

section Swap16Proof
unseal DY.Bytes

private def SwapRel (ks : KeygenSetup) (r1 r2 : ConcretizedTerm) : Prop :=
  r1.bytes = r2.bytes ∧ r1.shape = r2.shape ∧
  ∀ x ∈ r1.memo,
    x = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨ x ∈ r2.memo

private theorem swapRel_flatMap {ks : KeygenSetup} {l1 l2 : List ConcretizedTerm}
    (h : List.Forall₂ (SwapRel ks) l1 l2) {x} (hx : x ∈ l1.flatMap (·.memo)) :
    x = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨
    x ∈ l2.flatMap (·.memo) := by
  induction h with
  | nil => cases hx
  | cons hab _ ih =>
    rw [List.flatMap_cons, List.mem_append] at hx ⊢
    exact hx.elim (fun h1 => (hab.2.2 x h1).imp_right Or.inl) (fun h2 => (ih h2).imp_right Or.inr)

private theorem swapRel_node {ks : KeygenSetup} {b : HwBytes} {t sh : DY.Bytes}
    {l1 l2 : List ConcretizedTerm} (h : List.Forall₂ (SwapRel ks) l1 l2) :
    SwapRel ks (node b t sh l1) (node b t sh l2) :=
  ⟨rfl, rfl, fun _ hx =>
    (List.mem_cons.mp hx).elim (fun h1 => Or.inr (List.mem_cons.mpr (Or.inl h1)))
      (fun h2 => (swapRel_flatMap h h2).imp_right (List.mem_cons_of_mem _))⟩

private theorem swapRel_opaque {ks : KeygenSetup} {b : HwBytes} {l1 l2 : List ConcretizedTerm}
    (h : List.Forall₂ (SwapRel ks) l1 l2) : SwapRel ks (opaqueNode b l1) (opaqueNode b l2) :=
  ⟨rfl, rfl, fun _ hx => swapRel_flatMap h hx⟩

private theorem gamma'_randTerm_cl (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts sz : Nat) :
    gamma' interp S g (randTerm ts sz) =
      if sz = 0 then opaqueNode [] [] else node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] := by
  unfold gamma' randTerm; rw [rec_eq_concretizeAll (concretizeRandom g)]; rfl

local macro "swap_node1" c1:term:max c2:term:max d:term:max ih1:ident : tactic =>
  `(tactic| (
    unfold gamma' at $ih1 ⊢
    rw [rec_eq_concretizeAll $c1, rec_eq_concretizeAll $c2]
    dsimp only [$d:term, swap16Ghost]; rw [($ih1).1, ($ih1).2.1]
    exact swapRel_node (.cons $ih1 .nil)))

local macro "swap_node2" c1:term:max c2:term:max d:term:max ih1:ident ih2:ident : tactic =>
  `(tactic| (
    unfold gamma' at $ih1 $ih2 ⊢
    rw [rec_eq_concretizeAll $c1, rec_eq_concretizeAll $c2]
    dsimp only [$d:term, swap16Ghost]; rw [($ih1).1, ($ih1).2.1, ($ih2).1, ($ih2).2.1]
    exact swapRel_node (.cons $ih1 (.cons $ih2 .nil))))

local macro "swap_node3" c1:term:max c2:term:max d:term:max ih1:ident ih2:ident ih3:ident : tactic =>
  `(tactic| (
    unfold gamma' at $ih1 $ih2 $ih3 ⊢
    rw [rec_eq_concretizeAll $c1, rec_eq_concretizeAll $c2]
    dsimp only [$d:term, swap16Ghost]
    rw [($ih1).1, ($ih1).2.1, ($ih2).1, ($ih2).2.1, ($ih3).1, ($ih3).2.1]
    exact swapRel_node (.cons $ih1 (.cons $ih2 (.cons $ih3 .nil)))))

local macro "swap_op1" c:term:max ih1:ident : tactic =>
  `(tactic| (
    unfold gamma' at $ih1 ⊢
    rw [rec_eq_concretizeAll ($c (realOpaqueSem _)),
        rec_eq_concretizeAll ($c (swap16Sem _ _))]
    dsimp only [$c:term, spqrKeyNode, swap16Sem]; rw [($ih1).1]
    exact swapRel_opaque (.cons $ih1 .nil)))

local macro "swap_op2" c:term:max ih1:ident ih2:ident : tactic =>
  `(tactic| (
    unfold gamma' at $ih1 $ih2 ⊢
    rw [rec_eq_concretizeAll ($c (realOpaqueSem _)),
        rec_eq_concretizeAll ($c (swap16Sem _ _))]
    dsimp only [$c:term, spqrKeyNode, swap16Sem]; rw [($ih1).1, ($ih2).1]
    exact swapRel_opaque (.cons $ih1 (.cons $ih2 .nil))))

local macro "swap_op3" c:term:max ih1:ident ih2:ident ih3:ident : tactic =>
  `(tactic| (
    unfold gamma' at $ih1 $ih2 $ih3 ⊢
    rw [rec_eq_concretizeAll ($c (realOpaqueSem _)),
        rec_eq_concretizeAll ($c (swap16Sem _ _))]
    dsimp only [$c:term, spqrKeyNode, swap16Sem]; rw [($ih1).1, ($ih2).1, ($ih3).1]
    exact swapRel_opaque (.cons $ih1 (.cons $ih2 (.cons $ih3 .nil)))))

private theorem gamma'_swap16_eq {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} (h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB) :
    ∀ {t : DY.Bytes}, NoBareRand16 interp ks g t →
      SwapRel ks (gamma' interp (realOpaqueSem interp) g t)
        (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t) := by
  have hr1 : (randTerm 16 64).rec (concretizeAll interp (realOpaqueSem interp) g) =
      node (keygenLrKyberSeed ks.coinsB) (randTerm 16 64) (randTerm 16 64) [] := by
    have h := gamma'_randTerm_cl interp (realOpaqueSem interp) g 16 64
    unfold gamma' at h; rw [h, h16]; rfl
  have hr2 : (randTerm 16 64).rec
      (concretizeAll interp (swap16Sem interp ks) (swap16Ghost g)) =
      node (fillFresh 16 64) (randTerm 16 64) (randTerm 16 64) [] := by
    have h := gamma'_randTerm_cl interp (swap16Sem interp ks) (swap16Ghost g) 16 64
    unfold gamma' at h; rw [h]; rfl
  have hreal_pk : (realOpaqueSem interp).kemPk = realKemPk := rfl
  have hsw_pk : (swap16Sem interp ks).kemPk =
      fun x => realKemPk (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x) := rfl
  have hreal_dec : (realOpaqueSem interp).kemDecap = realKemDecap := rfl
  have hsw_dec : (swap16Sem interp ks).kemDecap =
      fun x ct => realKemDecap (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x) ct := rfl
  intro t ht
  induction ht with
  | rand ts sz hne =>
    rw [gamma'_randTerm_cl, gamma'_randTerm_cl]
    simp only [swap16Ghost, hne, ↓reduceIte]; exact ⟨rfl, rfl, fun _ hx => Or.inr hx⟩
  | lit v =>
    dsimp only [DY.Literal.literalToBytes]; unfold gamma'
    rw [rec_eq_concretizeAll concretizeLit, rec_eq_concretizeAll concretizeLit]
    dsimp only [concretizeLit]; exact ⟨rfl, rfl, fun _ hx => Or.inr hx⟩
  | concat _ _ iha ihb =>
    dsimp only [DY.Concat.concat]
    swap_node2 concretizeConcat concretizeConcat concretizeConcat iha ihb
  | dhPk _ ih =>
    dsimp only [DY.DiffieHellman.dhPk]
    swap_node1 (concretizeDhPk interp) (concretizeDhPk interp) concretizeDhPk ih
  | dhPack _ _ iha ihb =>
    swap_node2 (concretizeDh interp) (concretizeDh interp) concretizeDh iha ihb
  | kdf _ _ iha ihb =>
    dsimp only [DY.KdfExtract.kdfExtract]
    swap_node2 (concretizeKdf interp) (concretizeKdf interp) concretizeKdf iha ihb
  | sym _ _ _ iha ihb ihc =>
    dsimp only [DY.SymEnc.symEnc]
    swap_node3 (concretizeSym interp) (concretizeSym interp) concretizeSym iha ihb ihc
  | trunc _ ih =>
    dsimp only [DY.Trunc.trunc8]
    swap_node1 concretizeTrunc concretizeTrunc concretizeTrunc ih
  | variant _ _ _ ih =>
    swap_node1 (concretizeVariant interp) (concretizeVariant interp) concretizeVariant ih
  | kemPk_rand16 =>
    dsimp only [DY.PQKem.kemPk]; unfold gamma' SwapRel
    rw [rec_eq_concretizeAll (concretizeKemPk (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemPk (swap16Sem interp ks))]
    dsimp only [concretizeKemPk]; rw [hr1, hr2, hreal_pk, hsw_pk]
    simp only [opaqueNode, node, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton]
    exact ⟨trivial, trivial, fun _ hx => Or.inl hx⟩
  | kemPk_other _ hne ih =>
    dsimp only [DY.PQKem.kemPk]; unfold gamma gamma' at hne; unfold gamma' at ih ⊢
    rw [rec_eq_concretizeAll (concretizeKemPk (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemPk (swap16Sem interp ks))]
    dsimp only [concretizeKemPk]; rw [← ih.1, hreal_pk, hsw_pk]
    dsimp only; simp only [hne, ↓reduceIte]; exact swapRel_opaque (.cons ih .nil)
  | kemEncap _ _ iha ihb =>
    dsimp only [DY.PQKem.kemEncap]; unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeKemEncap interp),
        rec_eq_concretizeAll (concretizeKemEncap interp)]
    simp only [concretizeKemEncap, iha.1, iha.2.1, ihb.1, ihb.2.1]
    split_ifs <;> [exact swapRel_node (.cons iha (.cons ihb .nil));
      exact swapRel_opaque (.cons iha (.cons ihb .nil))]
  | kemSS _ _ iha ihb =>
    dsimp only [DY.PQKem.kemEncap]; unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeKemSS interp (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemSS interp (swap16Sem interp ks))]
    simp only [concretizeKemSS, iha.1, iha.2.1, ihb.1, ihb.2.1]
    split_ifs <;> [exact swapRel_node (.cons iha (.cons ihb .nil));
      exact swapRel_opaque (.cons iha (.cons ihb .nil))]
  | kemRej_rand16 _ ihc =>
    dsimp only [DY.PQKem.kemRejKey]; unfold gamma' at ihc ⊢; unfold SwapRel
    rw [rec_eq_concretizeAll (concretizeKemRej (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemRej (swap16Sem interp ks))]
    dsimp only [concretizeKemRej]; rw [hr1, hr2]; dsimp only [node]
    rw [ihc.1, ihc.2.1, hreal_dec, hsw_dec]
    simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h1
    · exact (ihc.2.2 x h2).imp_right (fun h => Or.inr (Or.inr h))
  | kemRej_other _ _ hne ihs ihc =>
    dsimp only [DY.PQKem.kemRejKey]; unfold gamma gamma' at hne; unfold gamma' at ihs ihc ⊢
    rw [rec_eq_concretizeAll (concretizeKemRej (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemRej (swap16Sem interp ks))]
    dsimp only [concretizeKemRej]; rw [← ihs.1, ihs.2.1, ihc.1, ihc.2.1, hreal_dec, hsw_dec]
    dsimp only; simp only [hne, ↓reduceIte]; exact swapRel_node (.cons ihs (.cons ihc .nil))
  | vk _ ih => dsimp only [DY.Signature.vk]; swap_op1 concretizeVk ih
  | sign _ _ _ ihs ihn ihm => dsimp only [DY.Signature.sign]; swap_op3 concretizeSign ihs ihn ihm
  | spqrInit _ _ iha ihp => dsimp only [DY.Spqr.spqrInit]; swap_op2 concretizeSpqrInit iha ihp
  | spqrSendState _ _ iha ihb => swap_op2 concretizeSpqrSendState iha ihb
  | spqrSendKey _ _ iha ihb => swap_op2 concretizeSpqrSendKey iha ihb
  | spqrSendMsg _ _ iha ihb => swap_op2 concretizeSpqrSendMsg iha ihb
  | spqrRecvState _ _ iha ihb => swap_op2 concretizeSpqrRecvState iha ihb
  | spqrRecvKey _ _ iha ihb => swap_op2 concretizeSpqrRecvKey iha ihb
  | spqrChainKey _ _ _ iha ihp ihi =>
    dsimp only [DY.Spqr.spqrChainKey]; swap_op3 concretizeSpqrChainKey iha ihp ihi
  | trWire _ _ _ _ _ _ _ ihr ihc ihp =>
    swap_node3 (concretizeTrWire g) (concretizeTrWire (swap16Ghost g)) concretizeTrWire ihr ihc ihp

theorem gamma_swap16_eq {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} (h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB) {t : DY.Bytes}
    (ht : NoBareRand16 interp ks g t) :
    gamma interp (realOpaqueSem interp) g t =
      gamma interp (swap16Sem interp ks) (swap16Ghost g) t :=
  (gamma'_swap16_eq h16 ht).1

end Swap16Proof

/-! ### Shared Comparse Closure Combinators and `NoBareRand16` Protocol Closure -/

theorem pred_concatPrefixes {P : DY.Bytes → Prop}
    (hConcat : ∀ {l r}, P l → P r → P (DY.Concat.concat l r)) :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, P p) → P tail → P (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by rw [concatPrefixes_nil]; exact ht
  | p :: ps, _, hps, ht => by
    rw [concatPrefixes_cons]
    exact hConcat (hps p List.mem_cons_self)
      (pred_concatPrefixes hConcat (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

theorem pred_bool_mem {P : DY.Bytes → Prop} (hLit : ∀ b, P (DY.Literal.literalToBytes b))
    (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    P p := by
  obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp; exact hLit ba

theorem pred_slowNat_mem {P : DY.Bytes → Prop} (hLit : ∀ b, P (DY.Literal.literalToBytes b)) :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n → P p
  | 0, _, hp => by rw [slowNat_serialize_zero] at hp; exact pred_bool_mem hLit false hp
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    exact (List.mem_append.mp hp).elim (pred_bool_mem hLit true) (pred_slowNat_mem hLit n)

theorem pred_uint32_mem {P : DY.Bytes → Prop} (hLit : ∀ b, P (DY.Literal.literalToBytes b))
    (x : UInt32) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    P p := by
  obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton x
  rw [hser, List.mem_singleton] at hp; subst hp; exact hLit ba

theorem pred_slowString_mem {P : DY.Bytes → Prop} (hLit : ∀ b, P (DY.Literal.literalToBytes b))
    (s : String) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s) :
    P p := by
  rw [slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  exact hp.elim (pred_slowNat_mem hLit _) (fun h => h ▸ hLit _)

section NoBareClosure
variable {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}

private theorem noBareRand16_algPredCore : AlgPredCore (NoBareRand16 interp ks g) :=
  ⟨.lit, .concat, .kdf, .trunc⟩

theorem noBareRand16_litOf (bs : HwBytes) : NoBareRand16 interp ks g (litOf bs) := .lit _

theorem noBareRand16_agree_dhPk {a b : DY.Bytes}
    (ha : NoBareRand16 interp ks g a) (hb : NoBareRand16 interp ks g b) :
    NoBareRand16 interp ks g (agree (DY.DiffieHellman.dhPk a) b) := by
  unfold agree
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq]
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.dhPk]
  rw [DY.BytesView.view_pack]; dsimp only
  split_ifs <;> [exact .dhPack (.dhPk ha) hb; exact .dhPack (.dhPk hb) ha]

theorem noBareRand16_pqxdhIkm {d1 d2 d3 ss : DY.Bytes} {d4 : Option DY.Bytes}
    (h1 : NoBareRand16 interp ks g d1) (h2 : NoBareRand16 interp ks g d2)
    (h3 : NoBareRand16 interp ks g d3)
    (h4 : ∀ d, d4 = some d → NoBareRand16 interp ks g d)
    (hss : NoBareRand16 interp ks g ss) :
    NoBareRand16 interp ks g (pqxdhIkm d1 d2 d3 d4 ss) :=
  noBareRand16_algPredCore.pqxdhIkm_ok h1 h2 h3 h4 hss

theorem noBareRand16_pqxdhKdf {ikm : DY.Bytes} (hikm : NoBareRand16 interp ks g ikm) :
    NoBareRand16 interp ks g (pqxdhKdf ikm).rk ∧
    NoBareRand16 interp ks g (pqxdhKdf ikm).ck ∧
    NoBareRand16 interp ks g (pqxdhKdf ikm).pqr :=
  noBareRand16_algPredCore.pqxdhKdf_ok hikm

theorem noBareRand16_kdfRk {rk dhOut : DY.Bytes}
    (hrk : NoBareRand16 interp ks g rk) (hdh : NoBareRand16 interp ks g dhOut) :
    NoBareRand16 interp ks g (kdfRk rk dhOut).1 ∧ NoBareRand16 interp ks g (kdfRk rk dhOut).2 :=
  noBareRand16_algPredCore.kdfRk_ok hrk hdh

theorem noBareRand16_kdfCk {ck : DY.Bytes} (hck : NoBareRand16 interp ks g ck) :
    NoBareRand16 interp ks g (kdfCk ck).1 ∧ NoBareRand16 interp ks g (kdfCk ck).2 :=
  noBareRand16_algPredCore.kdfCk_ok hck

theorem noBareRand16_trMsgKeys {salt seed : DY.Bytes}
    (hs : NoBareRand16 interp ks g salt) (he : NoBareRand16 interp ks g seed) :
    NoBareRand16 interp ks g (trMsgKeys salt seed).cipherKey ∧
    NoBareRand16 interp ks g (trMsgKeys salt seed).macKey ∧
    NoBareRand16 interp ks g (trMsgKeys salt seed).iv :=
  noBareRand16_algPredCore.trMsgKeys_ok hs he

theorem noBareRand16_computeMac {mk sIk rIk wire : DY.Bytes}
    (hm : NoBareRand16 interp ks g mk) (hs : NoBareRand16 interp ks g sIk)
    (hr : NoBareRand16 interp ks g rIk) (hw : NoBareRand16 interp ks g wire) :
    NoBareRand16 interp ks g (computeMac mk sIk rIk wire) :=
  noBareRand16_algPredCore.computeMac_ok hm hs hr hw

theorem noBareRand16_serializedIk {ik : DY.Bytes} (hik : NoBareRand16 interp ks g ik) :
    NoBareRand16 interp ks g (serializedIk ik) :=
  noBareRand16_algPredCore.serializedIk_ok hik

theorem noBareRand16_concatPrefixes {ps : List DY.Bytes} {tail : DY.Bytes}
    (hps : ∀ p ∈ ps, NoBareRand16 interp ks g p) (ht : NoBareRand16 interp ks g tail) :
    NoBareRand16 interp ks g (_root_.Comparse.concatPrefixes ps tail) :=
  pred_concatPrefixes .concat hps ht

theorem noBareRand16_bool_mem (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    NoBareRand16 interp ks g p :=
  pred_bool_mem .lit b hp

theorem noBareRand16_slowNat_mem (n : Nat) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n) :
    NoBareRand16 interp ks g p :=
  pred_slowNat_mem .lit n hp

private theorem noBareRand16_serialize_pqxdh
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hsk : NoBareRand16 interp ks g ls.state.sk) :
    NoBareRand16 interp ks g (DY.Comparse.serialize ls) := by
  rw [serialize_local_pqxdh_eq_bridge]
  refine pred_concatPrefixes .concat (fun p hp => ?_) hsk
  simp only [List.mem_append] at hp
  rcases hp with hs | hb1 | hb2
  · exact pred_slowString_mem .lit _ hs
  · exact pred_bool_mem .lit _ hb1
  · exact pred_bool_mem .lit _ hb2

end NoBareClosure

/-! ## 3. Computable Extra-Setup Disjointness & General `MemoCollisionOnKeygen` Refutation -/

/-- UTF-8 participant byte strings that can appear inside `Comparse.serialize` of a `PQXDHState`
record for `"alice"` or `"bob"`. -/
@[expose] def pqxdhSerNameBytes : List HwBytes :=
  [DY.Libsignal.Composed.Refinement.ofByteArray "alice".toUTF8,
   DY.Libsignal.Composed.Refinement.ofByteArray "bob".toUTF8]

/-- Extra / changed `PQXDHState` secret-key leaves in `setupTraceN ks` relative to legacy
`setupTrace r0` (`nA = 0`, `nB = 0 | 1`). -/
@[expose] def extraSetupLeavesKg (ks : KeygenSetup) : List (Nat × Nat × HwBytes) :=
  if ks.nB = 0 then
    [(16, 64, keygenLrKyberSeed ks.coinsB),
     (22, 32, keygenSpkSec ks.coinsA),
     (28, 64, keygenLrKyberSeed ks.coinsA)]
  else
    [(16, 64, keygenLrKyberSeed ks.coinsB),
     (22, 32, keygenOpkSec ks.coinsB 0),
     (26, 64, keygenOtKyberSeed ks.coinsB 0),
     (32, 32, keygenSpkSec ks.coinsA),
     (38, 64, keygenLrKyberSeed ks.coinsA)]

/-- Decidable check verifying disjointness of extra/changed setup leaves against `allCs` and
`anchorSfxs`. -/
@[expose] def extraLeavesDisjointBool (allCs : List CandEntry) (anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  (extraLeaves.all fun e =>
    allCs.all fun c => e.2.2 != c.bytes) &&
  (extraLeaves.all fun e =>
    anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ e.2.2.length) &&
        (e.2.2.drop (e.2.2.length - sfx.length) == sfx))) &&
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (pqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  (allCs.all fun c =>
    !c.ai ||
      ((extraLeaves.all fun e =>
          !(decide (e.2.2.length ≤ c.bytes.length) &&
            (c.bytes.drop (c.bytes.length - e.2.2.length) == e.2.2))) &&
       (c.bytes.length != 1) &&
       (pqxdhSerNameBytes.all fun lb => c.bytes != lb)))

section PqxdhSerMemo
unseal DY.Bytes

private theorem gamma'_lit_eq_cl (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (v : ByteArray) :
    gamma' interp S g (DY.Literal.literalToBytes v) =
      node (DY.Libsignal.Composed.Refinement.ofByteArray v)
        (DY.Literal.literalToBytes v) (DY.Literal.literalToBytes v) [] := by
  dsimp only [DY.Literal.literalToBytes]; unfold gamma'
  rw [rec_eq_concretizeAll concretizeLit]; rfl

private theorem concatPrefixes_suffix (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tail : DY.Bytes) :
    ∀ qs : List DY.Bytes,
      List.IsSuffix (gamma interp S g tail)
        (gamma interp S g (_root_.Comparse.concatPrefixes qs tail))
  | [] => by rw [concatPrefixes_nil]
  | q :: qs => by
    rw [concatPrefixes_cons]; unfold gamma gamma'
    dsimp only [DY.Concat.concat]; rw [rec_eq_concretizeAll concretizeConcat]
    exact (concatPrefixes_suffix interp S g tail qs).trans (List.suffix_append _ _)

private theorem concatPrefixes_memo_all (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      (∀ p ∈ ps, ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) →
      ∀ x ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo,
        x ∈ (gamma' interp S g tail).memo ∨
        (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
          List.IsSuffix (gamma interp S g tail) x.2.2 ∧
          (gamma interp S g tail).length < x.2.2.length) ∨
        (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
          ∃ p ∈ ps, x.2.2 = gamma interp S g p)
  | [], _, _, _, hx => by rw [concatPrefixes_nil] at hx; exact Or.inl hx
  | p :: ps, tail, hps, x, hx => by
    rw [concatPrefixes_cons] at hx
    dsimp only [DY.Concat.concat] at hx; unfold gamma' at hx
    rw [rec_eq_concretizeAll concretizeConcat] at hx
    simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hx
    obtain ⟨v, hp_eq, hv_pos⟩ := hps p List.mem_cons_self
    have hlit := gamma'_lit_eq_cl interp S g v; unfold gamma' at hlit
    rcases hx with rfl | hxp | hxt
    · have hsuf := concatPrefixes_suffix interp S g tail ps
      refine Or.inr (Or.inl ⟨
        BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol.assumedInjectiveKg_concat _ _,
        hsuf.trans (List.suffix_append _ _), ?_⟩)
      have hp_len : 0 < (p.rec (concretizeAll interp S g)).bytes.length := by
        rw [hp_eq, hlit]
        simpa [node, DY.Libsignal.Composed.Refinement.ofByteArray] using hv_pos
      have hsuf_le := hsuf.length_le; rw [List.length_append]
      change (gamma interp S g tail).length <
        (p.rec (concretizeAll interp S g)).bytes.length +
          (gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length
      omega
    · rw [hp_eq, hlit] at hxp
      simp only [node, List.flatMap_nil, List.mem_singleton] at hxp; subst hxp
      refine Or.inr (Or.inr ⟨
        BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol.assumedInjectiveKg_lit { lit := v },
        p, List.mem_cons_self, by rw [hp_eq]; unfold gamma; rw [gamma'_lit_eq_cl]; rfl⟩)
    · exact (concatPrefixes_memo_all interp S g ps tail
        (fun q hq => hps q (List.mem_cons_of_mem _ hq)) x hxt).imp_right fun h =>
        h.imp_right fun ⟨ha, q, hq, hb⟩ => ⟨ha, q, List.mem_cons_of_mem _ hq, hb⟩

private theorem bool_lit_len1 (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
    (∀ interp S g, (gamma interp S g p).length = 1) := by
  obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  refine ⟨⟨ba, rfl, by omega⟩, fun interp S g => ?_⟩
  unfold gamma; rw [gamma'_lit_eq_cl]
  simpa [node, DY.Libsignal.Composed.Refinement.ofByteArray] using hsz

private theorem slowNat_lit_pos :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      (∀ interp S g, (gamma interp S g p).length = 1)
  | 0, _, hp => by rw [slowNat_serialize_zero] at hp; exact bool_lit_len1 false hp
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    exact (List.mem_append.mp hp).elim (bool_lit_len1 true) (slowNat_lit_pos n)

theorem serialize_pqxdh_memo_all (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo) :
    x ∈ (gamma' interp S g ls.state.sk).memo ∨
    (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
      List.IsSuffix (gamma interp S g ls.state.sk) x.2.2 ∧
      (gamma interp S g ls.state.sk).length < x.2.2.length) ∨
    (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
      (x.2.2.length = 1 ∨ x.2.2 ∈ pqxdhSerNameBytes)) := by
  rw [serialize_local_pqxdh_eq_bridge] at hx
  have hps : ∀ p ∈ _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 ++
          _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.2),
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      ((gamma interp S g p).length = 1 ∨ gamma interp S g p ∈ pqxdhSerNameBytes) := by
    intro p hp; rw [slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hnat | rfl) | (hb1 | hb2)
    · exact ⟨(slowNat_lit_pos _ hnat).1, Or.inl ((slowNat_lit_pos _ hnat).2 interp S g)⟩
    · refine ⟨⟨ls.participant.toUTF8, rfl, ?_⟩, Or.inr ?_⟩
      · rcases hpart with h | h <;> rw [h]
        · have := alice_utf8_sizes.2; omega
        · have := bob_utf8_sizes.2; omega
      · unfold gamma; rw [gamma'_lit_eq_cl]
        rcases hpart with h | h <;> simp [h, node, pqxdhSerNameBytes]
    · exact ⟨(bool_lit_len1 _ hb1).1, Or.inl ((bool_lit_len1 _ hb1).2 interp S g)⟩
    · exact ⟨(bool_lit_len1 _ hb2).1, Or.inl ((bool_lit_len1 _ hb2).2 interp S g)⟩
  exact (concatPrefixes_memo_all interp S g _ ls.state.sk (fun p hp => (hps p hp).1) x hx).imp_right
    fun h => h.imp_right fun ⟨ha, p, hp, hxb⟩ => ⟨ha, hxb ▸ (hps p hp).2⟩

end PqxdhSerMemo

theorem not_isSuffix_of_drop_check {sfx bs : HwBytes}
    (h : (!(decide (sfx.length ≤ bs.length) &&
      (bs.drop (bs.length - sfx.length) == sfx))) = true) :
    ¬ List.IsSuffix sfx bs := by
  intro hsub; obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
  rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact h hdrop

/-- **General Block 4 `MemoCollisionOnKeygen` Refutation:**
Combines any legacy `noCandCollisionHsBool newCs proxyCs anchorSfxs = true` certificate with a fast
`extraLeavesDisjointBool (proxyCs ++ newCs) anchorSfxs extraLeaves = true` check to refute
`MemoCollisionOnKeygen` directly on `(realOpaqueSem interp, g)`! -/
theorem not_memoCollisionOnKeygen_of_candHsBool_swap16
    {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {sends visPts newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {newCs proxyCs : List CandEntry}
    {anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB)
    (h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraLeaves)
    (hsts : storedStatesN ks tr = sts)
    (hsends : ((vis.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hpts : plaintextTermsKg vis = visPts)
    (hNewNB : ∀ t ∈ newTerms, NoBareRand16 interp ks g t)
    (hNew : ListCovers (visPts ++ newPts) shapeFn newCs
      (newTerms.flatMap fun t => (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t).memo))
    (hSendsNB : ∀ t ∈ sends, NoBareRand16 interp ks g t)
    (hPtsNB : ∀ t ∈ visPts, NoBareRand16 interp ks g t)
    (hStsRootsNB : ∀ ls ∈ sts, ∀ p ∈ trStateProxyRoots ls, NoBareRand16 interp ks g p)
    (hStsAnchorNB : ∀ ls ∈ sts,
      NoBareRand16 interp ks g (stateAnchorPair ls).1 ∧
      NoBareRand16 interp ks g (stateAnchorPair ls).2)
    (hSecCover : ∀ i ls, tr.getLocalStateAt PQXDHState i = some ls →
      (NoBareRand16 interp ks g ls.state.sk ∧
        ListCovers (visPts ++ newPts) shapeFn proxyCs
          (gamma' interp (swap16Sem interp ks) (swap16Ghost g) (DY.Comparse.serialize ls)).memo) ∨
      ((ls.participant = "alice" ∨ ls.participant = "bob") ∧
        ∃ ts sz, sz ≠ 0 ∧ ls.state.sk = randTerm ts sz ∧ (ts, sz, g.σ ts sz) ∈ extraLeaves))
    (hProxy : ListCovers (visPts ++ newPts) shapeFn proxyCs
      ((sends ++ sts.flatMap trStateProxyRoots ++ visPts).flatMap
        fun t => (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t).memo))
    (hAnchors : ∀ ls ∈ sts,
      (gamma interp (swap16Sem interp ks) (swap16Ghost g) (stateAnchorPair ls).1 ++
       gamma interp (swap16Sem interp ks) (swap16Ghost g) (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : noCandCollisionHsBool newCs proxyCs anchorSfxs = true)
    (hextra : extraLeavesDisjointBool (proxyCs ++ newCs) anchorSfxs extraLeaves = true) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp) g known tr vis newTerms newPts := by
  unfold noCandCollisionHsBool at hb
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append, forceTrieOnce_eq] at hb
  obtain ⟨hAnchorOk, hallPairs⟩ := Bool.and_eq_true_iff.mp hb
  unfold extraLeavesDisjointBool at hextra
  simp only [Bool.and_eq_true] at hextra
  obtain ⟨⟨⟨⟨hExCs, hExAnc⟩, hExPair⟩, hExLit⟩, hCsEx⟩ := hextra
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hpts] at hpt₁ hpt₂
  have h_ex_ne_c : ∀ e ∈ extraLeaves, ∀ c ∈ proxyCs ++ newCs, e.2.2 ≠ c.bytes := fun e he c hc =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExCs e he) c hc)
  have h_ex_no_anc : ∀ e ∈ extraLeaves, ∀ sfx ∈ anchorSfxs, ¬ List.IsSuffix sfx e.2.2 :=
    fun e he sfx hsfx =>
      not_isSuffix_of_drop_check (List.all_eq_true.mp (List.all_eq_true.mp hExAnc e he) sfx hsfx)
  have h_ex_nosuf : ∀ e₁ ∈ extraLeaves, ∀ e₂ ∈ extraLeaves, List.IsSuffix e₂.2.2 e₁.2.2 →
      e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2 := fun e₁ he₁ e₂ he₂ hsub => by
    rcases Bool.or_eq_true_iff.mp
        (List.all_eq_true.mp (List.all_eq_true.mp hExPair e₁ he₁) e₂ he₂) with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
    · exact absurd hsub (not_isSuffix_of_drop_check h)
  have h_ex_ne_lit : ∀ e ∈ extraLeaves,
      e.2.2.length ≠ 1 ∧ ∀ lb ∈ pqxdhSerNameBytes, e.2.2 ≠ lb := fun e he => by
    have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hExLit e he)
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  let cls₂ (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
    (∃ c ∈ proxyCs ++ newCs, EntryCovered (visPts ++ newPts) shapeFn c x) ∨
    (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ x = (randTerm ts sz, randTerm ts sz, bs)) ∨
    (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
      ((∃ sfx ∈ anchorSfxs, List.IsSuffix sfx x.2.2) ∨
       (∃ e ∈ extraLeaves, List.IsSuffix e.2.2 x.2.2 ∧ e.2.2.length < x.2.2.length) ∨
       (x.2.2.length = 1 ∨ x.2.2 ∈ pqxdhSerNameBytes)))
  have ofSwap : ∀ {x t}, NoBareRand16 interp ks g t →
      x ∈ (gamma' interp (realOpaqueSem interp) g t).memo →
      (x ∈ (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t).memo →
        ∃ c ∈ proxyCs ++ newCs, EntryCovered (visPts ++ newPts) shapeFn c x) → cls₂ x :=
    fun hnb hx hcov => ((gamma'_swap16_eq h16 hnb).2.2 _ hx).elim
      (fun h => Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, h⟩))
      (fun h => Or.inl (hcov h))
  have hx₁_cls : (∃ c₁ ∈ newCs, EntryCovered (visPts ++ newPts) shapeFn c₁ x₁) ∨
      (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ x₁ = (randTerm ts sz, randTerm ts sz, bs)) := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁
    exact ((gamma'_swap16_eq h16 (hNewNB t₁ ht₁)).2.2 x₁ hmx₁).elim
      (fun h => Or.inr ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, h⟩)
      (fun h => Or.inl (hNew x₁ (List.mem_flatMap.mpr ⟨t₁, ht₁, h⟩)))
  have hx₂_cls : cls₂ x₂ := by
    rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
      dsimp only [prefixTermsKeygen, principalTermsKeygen] at ht₂
      rw [hsts, hsends, hpts] at ht₂; simp only [List.mem_append, List.mem_map] at ht₂
      rcases ht₂ with ((hsend | ⟨ls, hls, rfl⟩) | hsec') | hpt
      · exact ofSwap (hSendsNB t₂ hsend) hmx₂ fun hsw =>
          let ⟨c, hc, hcov⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨t₂, by simp [hsend], hsw⟩)
          ⟨c, List.mem_append_left _ hc, hcov⟩
      · rcases serialize_localTR_memo interp (realOpaqueSem interp) g ls hmx₂ with
            ⟨p, hp, hmxp⟩ | ⟨hinj₂, hsfx₂⟩
        · exact ofSwap (hStsRootsNB ls hls p hp) hmxp fun hsw =>
            let ⟨c, hc, hcov⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨p, by
              simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨ls, hls, hp⟩), hsw⟩)
            ⟨c, List.mem_append_left _ hc, hcov⟩
        · refine Or.inr (Or.inr ⟨hinj₂, Or.inl ⟨_, hAnchors ls hls, ?_⟩⟩)
          have hanc := hStsAnchorNB ls hls
          rwa [← gamma_swap16_eq h16 hanc.1, ← gamma_swap16_eq h16 hanc.2]
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp (show t₂ ∈ storedSecretsKg tr from hsec')
        cases hget : tr.getLocalStateAt PQXDHState i with
        | none => rw [hget] at hi; cases hi
        | some ls =>
          rw [hget] at hi; injection hi with hser; subst hser
          rcases hSecCover i ls hget with ⟨hnb, hcov⟩ | ⟨hpart, ts, sz, hsz, hsk_eq, hmem_ex⟩
          · exact ofSwap (noBareRand16_serialize_pqxdh ls hnb) hmx₂ fun hsw =>
              let ⟨c, hc, hcov'⟩ := hcov x₂ hsw; ⟨c, List.mem_append_left _ hc, hcov'⟩
          · rcases serialize_pqxdh_memo_all interp (realOpaqueSem interp) g ls hpart hmx₂ with
                hmxsk | ⟨hinj₂, hsuf, hlt⟩ | ⟨hinj₂, hlit⟩
            · rw [hsk_eq, gamma'_randTerm_cl] at hmxsk
              simp only [hsz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hmxsk
              exact Or.inr (Or.inl ⟨ts, sz, g.σ ts sz, hmem_ex, hmxsk⟩)
            · have hγsk : gamma interp (realOpaqueSem interp) g ls.state.sk = g.σ ts sz := by
                rw [hsk_eq]; unfold gamma; rw [gamma'_randTerm_cl]; simp [hsz, node]
              rw [hγsk] at hsuf hlt
              exact Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inl ⟨(ts, sz, g.σ ts sz), hmem_ex, hsuf, hlt⟩)⟩)
            · exact Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inr hlit)⟩)
      · exact ofSwap (hPtsNB t₂ hpt) hmx₂ fun hsw =>
          let ⟨c, hc, hcov⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨t₂, by simp [hpt], hsw⟩)
          ⟨c, List.mem_append_left _ hc, hcov⟩
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
      exact ofSwap (hNewNB t₂ ht₂) hmx₂ fun hsw =>
        let ⟨c, hc, hcov⟩ := hNew x₂ (List.mem_flatMap.mpr ⟨t₂, ht₂, hsw⟩)
        ⟨c, List.mem_append_right _ hc, hcov⟩
  rcases hx₁_cls with ⟨c₁, hc₁_mem, hc₁_cov⟩ | ⟨ts₁, sz₁, bs₁, he₁, rfl⟩
  · rcases hx₂_cls with ⟨c₂, hc₂_mem, hc₂_cov⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨hinj₂, hbad₂⟩
    · by_cases hb_eq : c₁.bytes = c₂.bytes
      · have hbuck : c₂ ∈ trieBucket
            ((proxyCs ++ newCs).foldl (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m)
              (emptyTrie 8)) (firstTwoBytesKey c₁.bytes) :=
          hb_eq ▸ foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
            (Or.inl hc₂_mem)
        exact candPairSafe_sound hc₁_cov hc₂_cov
          (List.all_eq_true.mp (List.all_eq_true.mp hallPairs c₁ hc₁_mem) c₂ hbuck)
          ⟨hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
      · exact hb_eq (hc₁_cov.1.trans (hbytes.trans hc₂_cov.1.symm))
    · exact h_ex_ne_c (ts₂, sz₂, bs₂) he₂ c₁ (List.mem_append_right _ hc₁_mem)
        (hbytes.symm.trans hc₁_cov.1.symm)
    · have hinj₁ : DY.Libsignal.Composed.Refinement.assumedInjective x₁.1 = true :=
        hinj.elim id fun h2 => by rw [show assumedInjectiveKg x₂.1 = false from hinj₂] at h2; cases h2
      have hc₁_ai := hc₁_cov.2.1 hinj₁
      have h1 := List.all_eq_true.mp hCsEx c₁ (List.mem_append_right _ hc₁_mem)
      simp only [hc₁_ai, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      rcases hbad₂ with ⟨sfx, hsfx, hsub⟩ | ⟨e, he, hsub, _⟩ | hlen1 | hname
      · have hanc₁ := List.all_eq_true.mp hAnchorOk c₁ hc₁_mem
        simp only [hc₁_ai, Bool.not_true, Bool.false_or] at hanc₁
        rw [← hbytes, ← hc₁_cov.1] at hsub
        exact not_isSuffix_of_drop_check (List.all_eq_true.mp hanc₁ sfx hsfx) hsub
      · rw [← hbytes, ← hc₁_cov.1] at hsub
        exact not_isSuffix_of_drop_check (List.all_eq_true.mp h1.1.1 e he) hsub
      · exact bne_iff_ne.mp h1.1.2 (by rw [hc₁_cov.1, hbytes]; exact hlen1)
      · exact bne_iff_ne.mp (List.all_eq_true.mp h1.2 x₂.2.2 hname) (hc₁_cov.1.trans hbytes)
  · rcases hx₂_cls with ⟨c₂, hc₂_mem, hc₂_cov⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨_, hbad₂⟩
    · exact h_ex_ne_c (ts₁, sz₁, bs₁) he₁ c₂ hc₂_mem (hbytes.trans hc₂_cov.1.symm)
    · obtain ⟨rfl, rfl, _⟩ := h_ex_nosuf (ts₁, sz₁, bs₁) he₁ (ts₂, sz₂, bs₂) he₂ (by rw [hbytes])
      exact hne_sh rfl
    · rcases hbad₂ with ⟨sfx, hsfx, hsub⟩ | ⟨e, he, hsub, hlt⟩ | hlen1 | hname
      · exact h_ex_no_anc (ts₁, sz₁, bs₁) he₁ sfx hsfx (hbytes ▸ hsub)
      · rw [← hbytes] at hsub hlt
        obtain ⟨_, _, heq_bs⟩ := h_ex_nosuf (ts₁, sz₁, bs₁) he₁ e he hsub
        rw [heq_bs] at hlt; omega
      · exact (h_ex_ne_lit (ts₁, sz₁, bs₁) he₁).1 (by rw [hbytes]; exact hlen1)
      · exact (h_ex_ne_lit (ts₁, sz₁, bs₁) he₁).2 x₂.2.2 hname hbytes

/-! ## 4. `KyberMismatchOnKeygen` and `MacTagForgeryOrCollisionKg` Refutations -/

theorem not_kyberMismatchOnKeygen_of_view_none {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRepKg}
    (hnone : x.ct.view? DY.PQKem.Encap.SubF = none) :
    ¬ KyberMismatchOnKeygen interp kemKeyGen ks S g p x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, hct_eq, _, _, _, _⟩
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF) hct_eq
  dsimp only [DY.PQKem.kemEncap] at hv; rw [hnone, DY.BytesView.view_pack] at hv; cases hv

theorem not_kyberMismatchOnKeygen_compKyberRow0 {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {p : PreKeyFields} {x : PreKeyRepKg} {e₀ : DY.Bytes}
    (hReal : RealPrimsMatchKg interp)
    (hkid : p.kyberPreKeyId = some 1#32)
    (hxct : x.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) e₀).1)
    (hpk : (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).1 = compKyberPk)
    (hsk : (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).2 = compKyberSk)
    (he : gamma interp S g e₀ = compKyberE0) :
    ¬ KyberMismatchOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks S g p x := by
  obtain ⟨hEnc0, hDec0⟩ := compKyberRow0_encaps_decaps
  have hsk_len : compKyberSk.length = 3168 := by
    unfold compKyberSk
    rw [List.length_drop, Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length]
  have he_len : (gamma interp S g e₀).length = 32 :=
    he.symm ▸ Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length 32 _
  rintro ⟨_, _, _, _, _, _, hkid', _, hseed', hct_eq, _, _, henc', hndec'⟩
  rw [hkid] at hkid'; injection hkid' with hkid_eq; subst hkid_eq
  unfold keygenKyberSeed? at hseed'; simp only [↓reduceIte, Option.some.injEq] at hseed'; subst hseed'
  obtain ⟨_, rfl⟩ := kemEncap_fst_inj (hxct.symm.trans hct_eq)
  rw [hpk] at henc'; rw [hsk] at hndec'
  have hEnc : CryptoGames.MLKEM.kyber1024Encaps compKyberPk (gamma interp S g e₀) =
      (compKyberCt0, compKyberSs0) := he.symm ▸ hEnc0
  have henc_i := hReal.2.2.2.2.2.1 ⟨compKyberPk, compKyberPk_length⟩ ⟨gamma interp S g e₀, he_len⟩
  change interp kyberEncapsSymbol [compKyberPk, gamma interp S g e₀] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec
      ⟨compKyberPk, compKyberPk_length⟩ ⟨gamma interp S g e₀, he_len⟩).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec
      ⟨compKyberPk, compKyberPk_length⟩ ⟨gamma interp S g e₀, he_len⟩).2.toList) at henc_i
  have henc_fst : (CryptoGames.MLKEM.kyber1024EncapsVec
      ⟨compKyberPk, compKyberPk_length⟩ ⟨gamma interp S g e₀, he_len⟩).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.fst hEnc
  have henc_snd : (CryptoGames.MLKEM.kyber1024EncapsVec
      ⟨compKyberPk, compKyberPk_length⟩ ⟨gamma interp S g e₀, he_len⟩).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.snd hEnc
  rw [henc_fst, henc_snd] at henc_i
  rw [henc_i] at henc'
  simp only [Option.map_some, List.take_left' compKyberCt0_length, List.drop_left' compKyberCt0_length,
    Option.some.injEq, Prod.mk.injEq] at henc'
  rcases henc' with ⟨rfl, rfl⟩
  have hdec_i := hReal.2.2.2.2.2.2 ⟨compKyberSk, hsk_len⟩ ⟨compKyberCt0, compKyberCt0_length⟩
  change interp kyberDecapsSymbol [compKyberSk, compKyberCt0] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec
      ⟨compKyberSk, hsk_len⟩ ⟨compKyberCt0, compKyberCt0_length⟩).toList at hdec_i
  have hdec_vec : (CryptoGames.MLKEM.kyber1024DecapsVec
      ⟨compKyberSk, hsk_len⟩ ⟨compKyberCt0, compKyberCt0_length⟩).toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024DecapsVec; exact hDec0
  rw [hdec_vec] at hdec_i; exact hndec' hdec_i

/-- Refutes `MacTagForgeryOrCollisionKg` whenever `ctxs = [ctx]` is a singleton trial whose
`ownSalts` are all contained in `honest`. -/
theorem not_macTagForgeryOrCollisionKg_of_singleton_ownSalts_sub
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {honest : List DY.Bytes}
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg} {ctx : TrialCtxKg}
    (hsub : ∀ k ∈ ctx.ownSalts, k ∈ honest) :
    ¬ MacTagForgeryOrCollisionKg interp S g known honest msg [ctx] := by
  rintro (⟨c, hc, _, _, k, hk, _, _, hall⟩ | ⟨c, hc, _, hseed, _, _, _, c₀, hc₀, _, hseed₀, hne, _⟩)
  · rw [List.mem_singleton] at hc; subst hc; exact hall k (hsub k hk) rfl
  · rw [List.mem_singleton] at hc hc₀; subst hc hc₀
    rw [hseed] at hseed₀; injection hseed₀ with hseq; subst hseq; exact hne rfl

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
