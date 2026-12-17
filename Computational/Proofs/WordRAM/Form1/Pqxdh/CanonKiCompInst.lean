/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound

/-!
# Truncating `KeyInd` `sig`/`gdh` Reductions & `KeyIndAdvLinkSpqr` (`CanonKiCompInst`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primImpl_eq_pure)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (wireBridge)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif liftImpl)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD gdhReal shcrYOK
  sigReal)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (capDefault)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (CodShort codShort_default
  codShort_primVal sigSign_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndAdvLink KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange
  canonAuthPrimR2 pqAuthPrimWireSecW pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (AnsDeclOn DeclGood KiTruncTag
  canonKiTruncR reSampR_canonKiTruncR_runEqD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (kernelSim1_mono_ans
  keyIndNativePrimAns keyIndNativeSigDdhAns keyIndNativeSigDdhAns_of_ansPred
  pqAuthSigDdh_tight_wireCompat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2
  answersInSInv_keyIndGdhReal answersInSInv_keyIndSigReal coinUnif_gdhReal coinUnif_sigReal
  keyIndSigDdhAnsPred pqBaseSampFn pqBaseSampFn_deq runEqD_pqSigDdhToAuthR runEqD_reSampR
  runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded
  clampFixedBounded_gdh clampFixedBounded_sig clampIn1 clampIn1_eval clampIn2
  pqSigDdhToAuthR_clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest ShcrIn₁Honest
  SigInHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2 pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_primL)
open MainSecurity (OracleRAMTransducer TransducerWireSpec)
open MainSecurity.RAMBound (RAMWordWindow)
open ReductionDsl (CostedReduction GameCodec PTag pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary PrimBaseSpec
  Primitives QueryBudget Setup keyIndSpec primSpec sigAndDdhSpec)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface sigAndDdhOracle)
open SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst

open OracleComp OracleSpec
open _root_.MainSecurity (OracleRAMTransducer RAMMacros RAMWordWindow TransducerWireSpec)
open _root_.ReductionDsl (CostedReduction GameCodec PTag pqAtomicOps pqAtomicSig
  pqSigAndDdhIface)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary PrimBaseSpec
  Primitives QueryBudget Setup keyIndSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (pqxdhKeyInd1KeyKindCostedSims)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primImpl_eq_pure)
open Form1.Pqxdh.Link (KernelSim1 KernelSim2 answersInSInv_keyIndGdhReal answersInSInv_keyIndSigReal
  coinUnif_gdhReal coinUnif_sigReal keyIndSigDdhAnsPred pqBaseSampFn pqBaseSampFn_deq
  runEqD_pqSigDdhToAuthR runEqD_reSampR runEqD_wire_of_kernelSim1)

theorem declLe_of_codShort (t : PTag) (v : (pqAuthSigAndDdhIface.cod (.inl (.inl t))).denote)
    (h : CodShort t v) : DeclLe (pqAuthSigAndDdhIface.cod (.inl (.inl t))) v := by
  cases t <;> exact h

theorem declLe_default : (g : pqAuthSigAndDdhIface.Tag) → (hg : KiTruncTag g) →
    (x : (pqAuthSigAndDdhIface.dom g).denote) →
    DeclLe (pqAuthSigAndDdhIface.cod g)
      (pqAuthSigAndDdhIface.dec g x
        (capDefault (PrimBaseSpec + sigAndDdhSpec) (pqAuthSigAndDdhIface.enc g x)))
  | .inl (.inl t), _, x => declLe_of_codShort t _ (codShort_default t x)
  | .inr (.inl _), _, _ => Nat.zero_le _
  | .inl (.inr _), hg, _ | .inr (.inr _), hg, _ => hg.elim

theorem ansDeclOn_capChalS {k : ℕ} (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    {σ : Type} (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp))
    (Inv : σ → Prop) (h : AnsDeclOn impl Inv) :
    AnsDeclOn (AdvTransfer.capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec)) impl)
      (fun bs => Inv bs.2) := by
  intro g hg x bs hs p hp
  let q := pqAuthSigAndDdhIface.enc g x
  change p ∈ support (if ∃ j, ps j q = true ∧ bs.1 j = 0 then
      pure (capDefault (PrimBaseSpec + sigAndDdhSpec) q, bs)
    else (fun r => (r.1, (_root_.MainSecurity.capDec ps q bs.1, r.2))) <$> (impl q).run bs.2) at hp
  split_ifs at hp
  · rw [support_pure, Set.mem_singleton_iff] at hp
    exact hp ▸ declLe_default g hg x
  · rw [support_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact h g hg x bs.2 hs r hr

private theorem ansDeclOn_of_prim_sig {σ : Type} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)) (sk : Bytes)
    (hPrim : ∀ (t : PTag) (x : (pqAuthSigAndDdhIface.dom (.inl (.inl t))).denote) (s : σ),
      (impl (.inl (.inr (ReductionDsl.PTag.enc (ℓ := 0) (Pt := Empty) t x)))).run s =
        (StateT.lift (_root_.SignalPqxdh.primImpl P (ReductionDsl.PTag.enc (ℓ := 0) (Pt := Empty) t x))).run s)
    (hSig : ∀ (x : Bytes) (s : σ) (p : Bytes × σ),
      p ∈ support ((impl (.inr (.inl (_root_.SignalPqxdh.SigQuery.sign x)))).run s) →
        ∃ r : Bytes, p.1 = P.sigSign sk x r) :
    AnsDeclOn impl (fun _ => True) := by
  intro g hg x s _ p hp
  rcases g with (t | _) | (_ | _)
  · change p ∈ support ((impl (.inl (.inr (ReductionDsl.PTag.enc (ℓ := 0) (Pt := Empty) t x)))).run s) at hp
    rw [hPrim t x s, primImpl_eq_pure, StateT.run_lift, pure_bind, support_pure] at hp
    exact (Set.mem_singleton_iff.mp hp) ▸ declLe_of_codShort t _ (codShort_primVal hP t x)
  · exact hg.elim
  · obtain ⟨r, hr⟩ := hSig x s p hp
    exact hr ▸ (sigSign_length hP sk x r).le
  · exact hg.elim

theorem ansDeclOn_sigReal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    AnsDeclOn (sigReal P isValidDhTriple sk) (fun _ => True) :=
  ansDeclOn_of_prim_sig hP (sigReal P isValidDhTriple sk) sk (fun _ _ _ => rfl)
    fun x s p hp => by
      change p ∈ support ((liftM _root_.SignalPqxdh.sampleRandom64 >>= fun r =>
        modify (x :: ·) >>= fun _ => pure (P.sigSign sk x r) :
          StateT (List Bytes) ProbComp Bytes).run s) at hp
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_pure,
        pure_bind, bind_assoc, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨r, -, _, -, rfl⟩ := hp
      exact ⟨r, rfl⟩

theorem ansDeclOn_gdhReal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes) :
    AnsDeclOn (liftImpl (gdhReal P isValidDhTriple sc)) (fun _ => True) :=
  ansDeclOn_of_prim_sig hP (liftImpl (gdhReal P isValidDhTriple sc)) sc (fun _ _ _ => rfl)
    fun x s p hp => by
      change p ∈ support ((StateT.lift (_root_.SignalPqxdh.sampleRandom64 >>= fun r =>
        pure (P.sigSign sc x r) : ProbComp Bytes)).run s) at hp
      simp only [StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨r, -, rfl⟩ := hp
      exact ⟨r, rfl⟩

@[expose] def canonKiTSigR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw)
    (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
@[expose] def canonKiTGdhR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw)
    (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))

structure CanonKeyIndKernelSimHT (S : Setup) (b : QueryBudget) (w cap : Nat) (hw : 0 < w)
    (R : KeyIndReds) (A : BoundedAdv (KeyIndAdversary S) b) : Prop where
  sig_kernel : ∀ pk : Bytes, SigInHonest pk →
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) (keyIndNativeSigDdhAns cap)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (sigWire (keyIndGame S)) R.sig w b.q_total A.1.run pk
  gdh_kernel : ∀ U V : Bytes, GdhInHonest (U, V) →
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) (keyIndNativeSigDdhAns cap)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
      (gdhWire (keyIndGame S)) R.gdh w b.q_total A.1.run (U, V)
  shcr_kernel : ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives),
    CryptoWellFormedPrimitivesδ P →
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) (keyIndNativePrimAns cap)
      (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (shcrYOK P) (shcrWire (keyIndGame S)) R.shcr w b.q_total A.1.run (pk, sk)

private abbrev KiGoodT {w : ℕ} (hw : 0 < w) (nAns : ℕ) : ImplClass (PrimBaseSpec + sigAndDdhSpec) :=
  let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
  fun σ chal s =>
    (CoinUnif (fun m => Js.fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s) ∧
    DeclGood σ chal s

private theorem keyIndTruncArm_runEqD {S : Setup} {rIn out}
    {Cd : GameCodec pqAtomicSig (keyIndSpec S)} {w nAns cap qFuel : Nat}
    (hw : 0 < w) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    (P0 : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) Cd rIn .unit .bool out)
    (wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (PrimBaseSpec + sigAndDdhOracle.spec) rIn.denote Unit Bool out.denote)
    (hw_br : wire.bridge = _root_.MainSecurity.RAMBound.unifAssocBridge primSpec sigAndDdhSpec)
    (R : OracleRAMTransducer) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (x : rIn.denote)
    (hInR : Compile.CompileSimOn.RedQueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR P0))
    (hClamp : clampFixedBounded rIn x)
    (hK0 : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (keyIndNativeSigDdhAns cap) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 P0)))
      wire R w qFuel oa x) :
    RunEqD (KiGoodT hw nAns)
      (R.eval w MainSecurity.RAMMacros.none wire (fun _ => oa) x qFuel) (P0.eval (fun _ => oa) x) := by
  let fs := pqBaseSampFn w hw
  let R0 := pqSigDdhToAuthR (clampIn1 P0)
  let Rd := canonKiTruncR tightWidths R0
  have hK := kernelSim1_mono_ans (pqAuthSigDdhWireSecW tightWidths) fs
    (fun _ _ _ => keyIndNativeSigDdhAns_of_ansPred hw hwc hnc) Rd wire R w qFuel oa x hK0
  have hWire0 := runEqD_wire_of_kernelSim1 (pqAuthSigDdhWireSecW tightWidths)
    pqAuthSigDdh_tight_wireCompat fs (keyIndSigDdhAnsPred w nAns) Rd wire hw_br R w qFuel oa x hK
    (Good := KiGoodT hw nAns) (fun _ _ _ hg => hg.1.2)
  have hTr := reSampR_canonKiTruncR_runEqD tightWidths fs R0
    (by dsimp only [R0]; rw [pqSigDdhToAuthR_clampIn1]; exact redQueriesIn_clampIn1 _ _ hInR)
    (fun _ => oa) x (Good := KiGoodT hw nAns) (fun _ _ _ hg => hg.2)
  have h0 : RunEqD (KiGoodT hw nAns) ((reSampR fs R0).eval (fun _ => oa) x) ((clampIn1 P0).eval (fun _ => oa) x) :=
    (runEqD_reSampR fs (pqBaseSampFn_deq w hw) R0 oa x (fun _ _ _ hg => hg.1.1)).trans
      (runEqD_pqSigDdhToAuthR (clampIn1 P0) oa x)
  rw [clampIn1_eval _ _ hClamp] at h0
  exact hWire0.trans (hTr.trans h0)

theorem keyIndAdvLink_of_canonKernelSimHT {S : Setup} {b : QueryBudget} {w nAns cap : Nat}
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : CanonKeyIndKernelSimHT S b w cap hw R A) :
    KeyIndAdvLink S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  refine Link.keyIndAdvLink_of_armRunEq (fun _ => KiGoodT hw nAns) (fun _ => KiGoodT hw nAns) ?_ ?_ ?_ ?_ ?_
  · intro P hP pk ⟨sk0, hsk0⟩
    have hpkLen : SigInHonest pk := hsk0 ▸ (hP.x25519Base_len sk0).le
    exact keyIndTruncArm_runEqD hw hwc hnc (sigKeyInd1KeyKindAtomicProgH S b)
      (sigWire (keyIndGame S)) rfl R.sig A.1.run pk (sigKH_toAuth_inRange S b)
      (clampFixedBounded_sig hpkLen) (hSim.sig_kernel pk hpkLen)
  · intro P hP sk
    exact ⟨⟨coinUnif_capChalS_primL _ _ Link.sigCap_coin_false _ (coinUnif_sigReal P P.isValidDhTriple sk),
      fun _ => True, answersInSInv_keyIndSigReal hP P.isValidDhTriple sk hw h12 h16 _, trivial⟩,
      fun _ => True, fun _ _ _ _ _ => trivial,
      ansDeclOn_capChalS _ _ _ (ansDeclOn_sigReal hP P.isValidDhTriple sk), trivial⟩
  · intro P hP pk sk hkp
    exact PqCanonSimHoles.keyIndShcrH_runEqD2_canon hw h12 h16 hwc hnc hP hkp
      (hSim.shcr_kernel pk sk hkp P hP)
  · intro P hP U V ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩⟩
    have hUVLen : GdhInHonest (U, V) := ⟨hu0 ▸ (hP.x25519Base_len u0).le, hv0 ▸ (hP.x25519Base_len v0).le⟩
    exact keyIndTruncArm_runEqD hw hwc hnc (fgKeyInd1KeyGapDhKindAtomicProgH S b)
      (gdhWire (keyIndGame S)) rfl R.gdh A.1.run (U, V) (gdhKH_toAuth_inRange S b)
      (clampFixedBounded_gdh (uv := (U, V)) hUVLen) (hSim.gdh_kernel U V hUVLen)
  · intro P hP sc
    exact ⟨⟨coinUnif_capChalS_primL _ _ Link.gdhCap_coin_false _ (coinUnif_gdhReal P P.isValidDhTriple sc),
      fun _ => True, answersInSInv_keyIndGdhReal hP P.isValidDhTriple sc hw h12 h16 _, trivial⟩,
      fun _ => True, fun _ _ _ _ _ => trivial,
      ansDeclOn_capChalS _ _ _ (ansDeclOn_gdhReal hP P.isValidDhTriple sc), trivial⟩

theorem keyIndAdvLinkSpqr_of_canonKernelSimHT {S : Setup} {b : QueryBudget} {w : Nat}
    (hW : RAMWordWindow w) {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (hSim : CanonKeyIndKernelSimHT S b w PqCanonSimHoles.keyIndAnsCap (by have := hW.1; omega)
      R A) :
    UnboundedAssembly.KeyIndAdvLinkSpqr S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  have h1 := hW.1
  have h2 := hW.2
  have hc : PqCanonSimHoles.keyIndAnsCap = 2 ^ 17 := rfl
  exact fun P hP _ => keyIndAdvLink_of_canonKernelSimHT (nAns := PqCanonSimHoles.keyIndAnsCap)
    (by omega) (by omega) (by decide) (by omega) le_rfl hSim P hP

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
