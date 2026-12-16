/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFSampR  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqBlobOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.SignalPqxdh.Security.SaltKey
import LibsignalBinary.UntrustedSpecs.Crypto.Hkdf
import ProofLib.Solvers

/-!
# Canonical PQXDH `WireSec` retracts, argument-relativized `PrimOKCOn`, and `Comp` normalizers

Untrusted, proof-side only (L3). Supplies:
1. Argument-relativized query compilation (`QueriesArgIn`, `PrimOKCOn`, `genC_primOn`,
   `QueryCodeOKArgOn`, `queryPrimOKN_on_tag`, `queryPrimOKN_on`).
2. Generic `WireSec` retract decoding (`decode_encode_of_retract`, `pqQuerySer_queryCodeOKOn`)
   and `reSampI` transfers (`ansBridgeReSamp`, `querySerReSamp`).
3. Width-configured `WireSec` instances (`CanonWidths`, `tightWidths`, `pq*WireSecW`).
4. Canonical `Comp` / reduction normalizers (`canonAuthPrimC/R/R2`, `canonAuthSigDdhC/R`,
   `canonPrfMkC/R`, `canonPrfHmacC/R`) preserving `.eval`, `compOpsB pqMFOpB`, and `queries`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits
  wordsFor packBits writeWords)
open _root_.MainSecurity.RAMBound (unifBridge unifAssocBridge)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid AtomicPureOp pqAtomicSig pqAtomicOps PB handlerImpl runFuel)
open _root_.SignalPqxdh (Bytes PrimQuery primSpec PrimBaseSpec sigAndDdhSpec prfMsgKeysSpec
  prfHmacSpec effectiveHkdfSaltBytes)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface msgKeysT msgKeysV msgKeysOfV
  FirstMsgPTag AuthPTag pqAuthPrimIface sigAndDdhOracle saltKeyEnc msgKeyPrfOracle hmacPrfOracle
  pqAuthSigAndDdhIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (saltKeyB_toList_some)
open Computational.Proofs.WordRAM.RamLib.Run (obind runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryOK queryIn)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_spec packBits_length
  packBits_length_le)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameDiscipline
  wireSpec wireEval AnsPred guardRun wireEvalA gsupp)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT fits_mono)
open Computational.Proofs.WordRAM.Compile.Prims (execs straight_spec loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt CompOKG_ret_of AGuardOK
  guardRun_obind guardRun_pure obind_pure_comp wireEvalA_bind wireEvalA_ret gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid straight_det
  FinPost FinPost.discipline)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (fits_bind bind_keyK bind_keyC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC codePrim CompOKG.congr
  eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB compOpsB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ qSeg1 qSeg1_exec qSeg1_safe qSeg1_length
  TailPre TailPost envHead envHead_cons qEnc aEnc guardRun_queryThen mem_gsupp_query framePre_head
  wordsAt_writeWords writeWords_below unpackWords_writeWords_take runIn_none_of_block
  queryCfg_regs_ne queryCfg_regs_outLen)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN qSeg3N codeQueryN codeQueryN_length
  queryTailN)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec authPTagAnsFwd authPTag_fwd_back
  effectiveHkdfSaltBytes_some_toList)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)

/-! ## 1. Argument-relativized `PrimOKCOn`, `QueriesArgIn`, and `queryPrimOKN_on` -/

section ArgRel

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Every `.query g e` node of `cm` evaluates its argument inside `U g` at every environment. -/
@[expose] def QueriesArgIn (U : (g : I.Tag) → (I.dom g).denote → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ => True
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      QueriesArgIn U c ∧ QueriesArgIn U k
  | _, _, .query g e => ∀ ρ, U g (e.eval ρ)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => QueriesArgIn U b

theorem QueriesArgIn.of_queriesIn {V : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn V cm → QueriesArgIn (fun g _ => V g) cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ => intro _; trivial
  | query _ _ => intro h _; exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

theorem QueriesArgIn.mono {U V : (g : I.Tag) → (I.dom g).denote → Prop}
    (hUV : ∀ g x, U g x → V g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesArgIn U cm → QueriesArgIn V cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ => intro _; trivial
  | query g e => intro h ρ; exact hUV g (e.eval ρ) (h ρ)
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

theorem queriesArgIn_reSampC (f : SampFn I) {U : (g : I.Tag) → (I.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesArgIn (I := reSampI I f) U (reSampC f cm) ↔ QueriesArgIn U cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => exact Iff.rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact and_congr ih1 ih2
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

/-- `QueriesArgIn U` for all three programs of a single-stage reduction. -/
structure RedQueriesArgIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : QueriesArgIn U R.init
  handle : QueriesArgIn U R.handle
  finish : QueriesArgIn U R.finish

/-- `QueriesArgIn U` for all six programs of a two-stage reduction. -/
structure RedQueriesArgIn2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : QueriesArgIn U R.init
  handlePre : QueriesArgIn U R.handlePre
  chDone : QueriesArgIn U R.chDone
  resume : QueriesArgIn U R.resume
  handlePost : QueriesArgIn U R.handlePost
  finish : QueriesArgIn U R.finish

section Compiled

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

/-- Argument-relativized primitive block hypothesis: `CompOKGAt` on head arguments `Q x`. -/
@[expose] def PrimOKCOn {d u : Ty S} (Q : d.denote → Prop) (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (g : Gen) (len req : Nat)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → ∀ (x : d.denote), Q x → ∀ (ρ : Env Δ) (hb : Nat),
        ∃ F, CompOKGAt w M enc A p o len (cmP Δ) offs dst room time (.cons x ρ) hb F

theorem PrimOKC.toOn {d u : Ty S} {Q : d.denote → Prop} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → Nat}
    (h : PrimOKC w M enc A g len req cmP Y) : PrimOKCOn Q w M enc A g len req cmP Y := by
  obtain ⟨hl, hΔ⟩ := h
  refine ⟨hl, fun Δ => ?_⟩
  obtain ⟨time, hb, ok⟩ := hΔ Δ
  exact ⟨time, hb, fun p offs dst room o hr hblk x _ ρ hb0 =>
    ok p offs dst room o hr hblk (.cons x ρ) hb0⟩

theorem PrimOKCOn.mono_time {d u : Ty S} {Q : d.denote → Prop} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → Nat}
    (h : PrimOKCOn Q w M enc A g len req cmP Y) (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKCOn Q w M enc A g len req cmP Y' := by
  obtain ⟨hl, hΔ⟩ := h
  refine ⟨hl, fun Δ => ?_⟩
  obtain ⟨time, hb, ok⟩ := hΔ Δ
  exact ⟨time, fun x ρ => le_trans (hb x ρ) (hY x), ok⟩

/-- Argument-relativized `genC_prim`: `gP` is entered solely at `e.eval ρ` (`hQ ρ`). -/
theorem genC_primOn {Γ : List (Ty S)} {d u : Ty S} {Q : d.denote → Prop} (e : Expr O Γ d)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u) {gE gP : Gen}
    {lE rE lP rP : Nat} {XE X : Env Γ → Nat} {Y : d.denote → Nat}
    (hE : GenOK w M enc B gE lE rE XE e) (hP : PrimOKCOn Q w M enc A gP lP rP cmP Y)
    (hQ : ∀ ρ, Q (e.eval ρ))
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w enc ρ →
      compFitsW w enc A cm ρ → compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hX : ∀ ρ, B * e.cost + XE ρ + Y (e.eval ρ) + 6 ≤ B * cm.cost + X ρ) :
    GenOKC w M enc A B (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) X cm := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun offs dst o => by simp [codePrim, hlE, hlP, copyFin_length]; omega,
    fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6, fun ρ => ?_, ?_⟩
  · have := hbE ρ; have := hbP (e.eval ρ) ρ; have := hX ρ
    show tE ρ + tP (.cons (e.eval ρ) ρ) + 6 ≤ B * cm.cost + X ρ; bound_solve
  intro p offs dst room o hr hblk
  simp only [codePrim] at hblk
  have hE' := hblk.left.left
  have hP' := blockAt_cast (o + lE) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + lE + lP) hblk.right
    (by simp only [List.length_append, hlE, hlP]; omega)
  refine CompOKG.congr ?_ hW hfit
  intro ρ hb
  obtain ⟨gE0, hgE⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
  obtain ⟨-, hJc⟩ := CompOKG_ret_of (I := I) (A := A) e ρ hb hgE
  obtain ⟨Fk0, hFk0⟩ := okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lE) (by omega) hP'
    (e.eval ρ) (hQ ρ) ρ hb
  let fin := copyFin (dst + 2) dst
  let G : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)) :=
    fun c₁ => obind (Fk0 c₁) (fun vc => pure (some (vc.1, execs fin vc.2)))
  refine ⟨fun c₀ => obind (pure (some (e.eval ρ, gE0 c₀))) (fun ac => G ac.2), fun c₀ => ?_, ?_⟩
  · have hob : obind (pure (some (e.eval ρ, gE0 c₀))) (fun ac => G ac.2) = G (gE0 c₀) := by
      simp [obind]
    dsimp only; rw [hob]; dsimp only [G]
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    change Option.map Prod.fst <$> guardRun I A (Fk0 (gE0 c₀)) = _
    rw [hFk0.1 (gE0 c₀), wireEvalA_bind, wireEvalA_ret]; simp [obind]
  · have hS := straight_det (spec := wireSpec I) (w := w) (M := M) fin hfin
    rw [copyFin_length] at hS
    have hBC : JSpec (spec := wireSpec I) w M p (o + lE) (lP + 6)
        (fun c₁ => FramePre w enc (.cons (e.eval ρ) ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
          (tP (.cons (e.eval ρ) ρ)) c₁ ∧ compFitsW w enc A (cmP Γ) (.cons (e.eval ρ) ρ))
        _ (tP (.cons (e.eval ρ) ρ) + 6) G :=
      JSpec.bind hFk0.2 (fun v => JSpec.ofDet v (execs fin) hS)
        (fun c₁ v c₂ _ h _ hd => (bind_keyC (by omega) h.1 hd.1).1)
    have hA := hJc.mono
      (Pre' := fun c₀ => FramePre w enc ρ offs hb dst room
        (tE ρ + (tP (.cons (e.eval ρ) ρ) + 6)) c₀ ∧
        compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
      (fun c₀ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by bound_solve),
        (fits_bind.1 h.2).1⟩)
      (fun _ _ _ _ h => h) le_rfl
    have hAll := JSpec.bind hA (fun _ => hBC) (fun c₀ a c₁ _ h _ ⟨hdc, hga⟩ => by
      obtain rfl := eq_of_mem_gsupp_ret hga
      have hv := (fits_bind.1 h.2).2 (e.eval ρ) hga
      exact ⟨bind_keyK (by omega) (by omega) h.1 hdc hv.1, hv.2⟩)
    rw [show lE + (lP + 6) = lE + lP + 6 by omega] at hAll
    refine hAll.mono (fun c₀ h => by dsimp only at h; exact ⟨FramePre.mono_head h.1 (by omega), h.2⟩)
      ?_ (by dsimp only; omega)
    rintro c₀ v c₃ ⟨hP0, hfit0⟩ ⟨a, c₁, -, ⟨hdc, hga⟩, -, v', c₂, -, ⟨hdk, hgv⟩, -, rfl, rfl, -⟩
    dsimp only at hP0 ⊢
    obtain rfl := eq_of_mem_gsupp_ret hga
    have hv := (fits_bind.1 hfit0).2 (e.eval ρ) hga
    have hK := bind_keyK (tB := tP (.cons (e.eval ρ) ρ)) (by omega) (by omega) hP0 hdc hv.1
    have hfp := (bind_keyC (by omega) hK hdk).2
    have hm1 := (Mid.ofDisc hdc).widen (dst := dst) (room := room) (by omega) (by omega)
    have hm2 := (Mid.ofDisc hdk).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨FinPost.discipline (hm1.trans hm2) (by omega) hfp (by rw [copyFin_length]),
      gsupp_bind A hga hgv⟩

/-- `QueryCodeOK` relativized to `(tag, argument)` pairs satisfying `U g x`. -/
@[expose] def QueryCodeOKArgOn (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (U : (g : I.Tag) → (I.dom g).denote → Prop) (qc : QueryCode I) :
    Prop :=
  ∀ g, PrimOKCOn (O := O) (U g) w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

theorem QueryCodeOKOn.toArgOn {U : I.Tag → Prop} {qc : QueryCode I}
    (hlen : ∀ g offs dst o, (qc.gQ g offs dst o).length = qc.lQ g)
    (h : QueryCodeOKOn (O := O) w M enc A B U qc) :
    QueryCodeOKArgOn (O := O) w M enc A B (fun g _ => U g) qc := by
  intro g; by_cases hg : U g
  · exact PrimOKC.toOn (h g hg)
  · exact ⟨hlen g, fun _ => ⟨fun _ => 0, fun _ _ => Nat.zero_le _,
      fun _ _ _ _ _ _ _ _ hx => absurd hx hg⟩⟩

open Classical in
/-- Tag-local guard `queryPrimOKN_on`: `guardC` only needs `AGuardOK w M A_g` for `A_g` agreeing
with `A` at the fixed tag `g`. -/
theorem queryPrimOKN_on_tag {A_g : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (Q : (I.dom g).denote → Prop) (hAg : ∀ x y, A_g g x y ↔ A g x y)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, Q x → BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A_g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKCOn (O := O) Q w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12) := by
  refine ⟨codeQueryN_length hlS hlG hlD, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) +
    tG (L (envHead ρ)) + tD (Lsuf (envHead ρ)) + 12, fun x ρ => le_rfl, ?_⟩⟩
  intro p offs dst room o hroom hblk x hxQ ρ' hb
  simp only [CompOKGAt, envHead_cons]
  have hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws hO; obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]; obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]; simpa using hdec x hxQ
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk; rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
    hblk.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hblk.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12 := ⟨_, rfl⟩
  rw [← hY]
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧ bs.length ≤ Lsuf x ∧
      aEnc I g x a = qEnc I g x ++ bs := fun a => by
    by_cases ha : A g x a
    · obtain ⟨bs, h⟩ := hsplitN x a ha; exact ⟨bs, fun _ => h⟩
    · exact ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A g x a →
      BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
        (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD (bsf a).length))
        (fun c c' => c' = gK c ∧
          TailPost w enc (I.cod g) a (aEnc I g x a) hb dst (tD (bsf a).length) c c')
        (tG (aEnc I g x a).length + 4 + tD (bsf a).length + 3) (fun c => pure (some (gK c))) := fun a => by
    by_cases ha : A g x a
    · obtain ⟨hIn, -, hsp⟩ := hbsf a ha
      obtain ⟨gK, h⟩ := queryTailN hw g x a ((hAg x a).mpr ha) (hG p _ hBG) hB3 hKD
        (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      exact ⟨gK, fun _ => h⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose gK hgK using keyK
  have hLa : ∀ a, A g x a → (aEnc I g x a).length ≤ L x := fun a ha => hL x a ha
  have hbsL : ∀ a, A g x a → (bsf a).length ≤ Lsuf x := fun a ha => (hbsf a ha).2.1
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
  have hH := det_seq (block_mono hH1
      (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc; obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
        exact qSeg1_safe _ c (fits_mono (by bound_solve) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, -⟩ := framePre_head hc; obtain ⟨-, -, _, _, _, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], by rw [hC]; exact fits_mono (by bound_solve) hfit⟩)
  have hHead := JSpec.ofDet x (fun c => gS (execs (qSeg1 (offs.headD 0)) c))
    (block_mono hH (fun _ _ h => h)
      (Post' := fun c c' => c' = gS (execs (qSeg1 (offs.headD 0)) c) ∧
        (FramePre w enc (Env.cons x ρ') offs hb dst room Y c ∧
          SerFPost regC regQ KeepS (tS x) OutS x (execs (qSeg1 (offs.headD 0)) c) c'))
      (fun _ _ _ hc _ h => ⟨h.2.1, hc, h.2.2⟩) le_rfl)
  obtain ⟨PreQ, hPreQ⟩ : ∃ PreQ : RAMCfg numRegs → Prop, ∀ c, PreQ c ↔
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
        c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = (qEnc I g x).length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
      (packBits w (qEnc I g x)).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y) := ⟨_, fun _ => Iff.rfl⟩
  have hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := fun c hc => by
    obtain ⟨-, hQ, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]; exact fits_mono (by bound_solve) hF
  have hin : ∀ c, PreQ c → ∃ rest, queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
    intro c hc; obtain ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨hwsl, _, rest, hdec'⟩ := hOutX _ _ hO
    have hwf : wordsFor w (c.data.regs regQ) = ws.length := by rw [hQ, ← packBits_length hw, hwsl]
    exact ⟨rest, by unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec'⟩
  have hok : ∀ c a, PreQ c → A g x a → queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
    intro c a hc ha; obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    have := hLa a ha; have := packBits_length_le hw (aEnc I g x a)
    exact ⟨fits_mono (show (aEnc I g x a).length ≤ _ by bound_solve) hF,
      fits_mono (show c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ _ by bound_solve) hF⟩
  have hK : ∀ a, A g x a → JSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
      (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD (bsf a).length))
      (fun qc v c' => v = a ∧ c' = gK a qc ∧
        TailPost w enc (I.cod g) a (aEnc I g x a) hb dst (tD (bsf a).length) qc c')
      (tG (L x) + 4 + tD (Lsuf x) + 3) (fun c => pure (some (a, gK a c))) := fun a ha => by
    refine (JSpec.ofDet a (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h) ?_
    have := hmG (hLa a ha); have := hmD (hbsL a ha); bound_solve
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hpre : ∀ c a, c.pc = o + (4 + lS) → PreQ c → A g x a →
      TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD (bsf a).length)
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) := by
    intro c a _ hc ha; obtain ⟨-, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
    have := hLa a ha; have := packBits_length_le hw (aEnc I g x a); have := hmD (hbsL a ha)
    refine ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]; exact fits_mono (by bound_solve) hF
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
    · rw [hne c a regHp (by decide)]; exact hbhp
    · rw [hne c a regFp (by decide)]; exact hfd
    · rw [hne c a regC (by decide)]; exact fits_mono (by bound_solve) hF
  have hbad : ∀ c a, c.pc = o + (4 + lS) → PreQ c → ¬ A g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ T,
      runIn (spec := wireSpec I) w M p (o + (4 + lS) + 1) (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) T
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
    intro c a hpc hc ha hok' T
    have ha' : ¬ A_g g x a := fun h => ha ((hAg x a).mp h)
    obtain ⟨-, hQ, -⟩ := (hPreQ c).1 hc; obtain ⟨_, hGB⟩ := hG p _ hBG g x a (spec := wireSpec I)
    refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha']))
      (by bound_solve) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_⟩ T
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]; exact hok'.2
    · rw [hne c a regQ (by decide)]; exact hQ
  have ht : ∀ c a, PreQ c → A g x a → 1 + wordsFor w (c.data.regs regQ) +
      (packBits w (aEnc I g x a)).length + (tG (L x) + 4 + tD (Lsuf x) + 3) ≤
        1 + tS x + L x + (tG (L x) + 4 + tD (Lsuf x) + 3) := by
    intro c a hc ha; obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    have := packBits_length_le hw (aEnc I g x a); have := hLa a ha; bound_solve
  have hQT := Computational.Proofs.WordRAM.Compile.QueryG.JSpec.queryThen
    (spec := wireSpec I) (o := o + (4 + lS)) (lK := lG + 4 + lD + 3)
    (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => A g x a) hok hK
    hpre hbad (fun c hc => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc; rw [hQ, ← packBits_length hw]; bound_solve) ht
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD
    obtain ⟨-, -, h0, _, hbhp, hfit0, -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    obtain ⟨hwslen, hn, -⟩ := hOutX _ _ hO; subst hc₁
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
      rw [hhp, hHp1]
    refine (hPreQ _).2 ⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, by rw [hn],
      by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
      by rw [hhp']; exact hbhp, by rw [hfp]; omega, by rw [hhp']; exact hfit0⟩)
  rw [show lS + lG + lD + 12 = 4 + lS + (1 + (lG + 4 + lD + 3)) by omega]
  refine ⟨_, fun c => ?_, hAll.mono (fun _ h => h.1) ?_ (by rw [hY]; bound_solve)⟩
  · simp only [Computational.Proofs.WordRAM.RamLib.Run.obind_pure_some]
    exact (guardRun_queryThen A g x _).trans rfl
  · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha, -, hva, hc₂, hTP⟩
    subst v; subst hc₂
    obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
    obtain ⟨hwslen, _, -⟩ := hOutX _ _ hO
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c; subst hc₁
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
      rw [hhp, hHp1]
    have hcC : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regC =
        c.data.regs regHp + (packBits w (qEnc I g x)).length := by rw [hcur, hC1, hwslen]
    have hqfp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regFp (by decide)
    have hqhp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regHp (by decide)
    have hqC := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regC (by decide)
    have := hLa a ha; have := hmD (hbsL a ha)
    have h4 : (packBits w (qEnc I g x)).length ≤ tS x := by rw [← hwslen]; exact hwsl
    refine ⟨⟨by rw [hTfp, hqfp, hfp], by rw [hqhp, hhp'] at hTle; exact hTle,
      by rw [hqC, hcC] at hTle'; bound_solve, by rw [hqfp, hfp] at hTR; exact hTR, ?_⟩,
      mem_gsupp_query A g x a ha⟩
    intro i hi hne'
    have hi' : i ≠ c.data.regs regFp + dst := by omega
    rw [hTbelow i (by rw [hqC, hcC]; omega) (by rw [hqfp, hfp]; exact hi')]
    show writeWords _ _ _ i = _
    rw [writeWords_below _ _ _ (by rw [hcC]; omega), hm,
      writeWords_below _ _ _ (by rw [hC1]; exact hi), hM1]

/-- Argument-relativized `QueryGN.queryPrimOKN`: requires `hdec` only for `Q x`. -/
theorem queryPrimOKN_on (hw : 0 < w) (g : I.Tag) (Q : (I.dom g).denote → Prop)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, Q x → BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKCOn (O := O) Q w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12) :=
  queryPrimOKN_on_tag (A_g := A) hw g Q (fun _ _ => Iff.rfl) hlS hlG hlD hKS2 hKD
    hS hOut hdec hG hD hsplitN hL hmG hmD

end Compiled

end ArgRel

/-! ## 2. Generic `WireSec` retract decoding, `pqQuerySer_queryCodeOKOn`, and `reSampI` lifts -/

section WireQuerySer

/-- Under `B.domCodec` and `LawfulBitCodec W.Domain`, `ofQ (toQ g x) = ⟨g, x⟩` discharges `hdec`. -/
theorem decode_encode_of_retract {S : Sig} {ιW ιT : Type} {W : OracleSpec ιW}
    {T : OracleSpec ιT} {J : Iface S T} [BitCodec W.Domain] (hL : LawfulBitCodec W.Domain)
    (B : WireSec W T J) {g : J.Tag} {x : (J.dom g).denote}
    (h : B.ofQ (B.toQ g x) = ⟨g, x⟩) :
    @BitCodec.decode _ B.domCodec (@BitCodec.encode _ B.domCodec ⟨g, x⟩) = some (⟨g, x⟩, []) := by
  show (BitCodec.decode (α := W.Domain) (BitCodec.encode (B.toQ g x))).map
    (fun p => (B.ofQ p.1, p.2)) = some (⟨g, x⟩, [])
  have hd := hL (B.toQ g x) []; rw [List.append_nil] at hd; rw [hd, Option.map_some, h]

/-- Closed `QueryCodeOKOn` (tag-only) when `ws.ofQ (ws.toQ g x) = ⟨g, x⟩` holds on `U g`. -/
theorem pqQuerySer_queryCodeOKOn {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hLW : LawfulBitCodec W.Domain) {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (ws : WireSec W T I) (htoQ : ∀ g x, ws.toQ g x = B.toQ g x)
    (hpair : ∀ g x y,
      BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q))
    {O : Ops pqAtomicSig} {cap Bm : Nat} {M : RAMMacros}
    (hw : 0 < w) (hcap : Fits w cap) (U : I.Tag → Prop)
    (hRet : ∀ g, U g → ∀ x, ws.ofQ (ws.toQ g x) = ⟨g, x⟩) :
    letI := ws.domCodec; letI := ws.pairCodec
    QueryCodeOKOn (O := O) w M sEnc (B.nativeAnsA cap) Bm U (Sr.nativeQueryCode hw cap) :=
  letI := ws.domCodec; letI := ws.pairCodec
  fun g hg =>
    Computational.Proofs.WordRAM.Compile.QueryG.PrimOKC.mono_time
      (Sr.primOKC hw hcap g
        (fun x => by show BitCodec.encode (ws.toQ g x) = _; rw [htoQ g x])
        (fun g' x y => by
          show BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : W.Domain, W.Range q) =
            BitCodec.encode (ws.toQ g' x) ++ layEnc sEnc (B.codLay g') y
          rw [hpair g' x y, htoQ g' x]; exact B.pair_encode_split g' x y)
        (fun x => decode_encode_of_retract hLW ws (hRet g hg x)))
      (fun _ => Nat.le_add_left _ (Bm * I.qCost g))

/-- `PqIfaceAnsBridge` transfers across `reSampI I f` unchanged. -/
@[expose] def ansBridgeReSamp {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (f : SampFn I) : PqIfaceAnsBridge (reSampI I f) W where
  codLay := B.codLay; toQ := B.toQ; emb := B.emb; enc_eq := B.enc_eq; ansBack := B.ansBack
  dec_heq := B.dec_heq; ansFwd := B.ansFwd; ansEnc := B.ansEnc; layWB_zero := B.layWB_zero
  noNat := B.noNat; layK_le := B.layK_le; layOK_all := B.layOK_all; back_fwd := B.back_fwd
  fwd_back := B.fwd_back; layEnc_ansBack := B.layEnc_ansBack; sigma_split := B.sigma_split

/-- `PqIfaceQuerySer` transfers across `reSampI I f` unchanged. -/
@[expose] def querySerReSamp {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w) (f : SampFn I) :
    PqIfaceQuerySer (ansBridgeReSamp B f) w where
  ser := Sr.ser; bits_eq := Sr.bits_eq; len_le := Sr.len_le; sp_ser := Sr.sp_ser
  time_le := Sr.time_le; time_bits_le := Sr.time_bits_le; cod_pbSmall := Sr.cod_pbSmall
  desLen_le := Sr.desLen_le

end WireQuerySer

/-! ## 3. Canonical width-configured `WireSec`s -/

/-- Canonical nominal `ℕ+` parameters for PQXDH `AuthPTag` and challenger tags. -/
structure CanonWidths where
  sig : ℕ+
  hkdf : ℕ+
  spqrP : ℕ+
  spqrC : ℕ+
  spqrRecvC : ℕ+
  dmk : ℕ+
  encA : ℕ+
  encM : ℕ+
  encC : ℕ+
  decA : ℕ+
  decC : ℕ+
  decM : ℕ+
  prfMk : ℕ+
  hmac : ℕ+

/-- Tight canonical widths matching the exact maxima (`dom`) and minima (`cod`) across all ten
PQXDH `KeyInd` and `Auth` reductions. -/
@[expose] def tightWidths : CanonWidths where
  sig := 1569; hkdf := 192; spqrP := 32; spqrC := 8192; spqrRecvC := 8192; dmk := 32
  encA := 8318; encM := 4096; encC := 8184; decA := 8318; decC := 8192; decM := 32
  prfMk := 32; hmac := 24839

/-- Canonical right-inverse section `PrimQuery → Σ t : AuthPTag, t.dom.denote` at widths `W`. -/
@[expose] def authPTagOfPrimW (W : CanonWidths) : PrimQuery → Σ t : AuthPTag, t.dom.denote
  | .x25519 sk pk => ⟨.inl .x25519, (sk, pk)⟩
  | .x25519Base sk => ⟨.inl .x25519Base, sk⟩
  | .isCanonical pk => ⟨.inl .isCanonical, pk⟩
  | .pow8 pk => ⟨.inl .pow8, pk⟩
  | .sigPkGen sk => ⟨.inl .sigPkGen, sk⟩
  | .sigSign sk m r => ⟨.inl (.sigSign W.sig), (sk, m, r)⟩
  | .sigVerify pk m sg => ⟨.inl (.sigVerify W.sig), (pk, m, sg)⟩
  | .kemKeyGen seed => ⟨.inl .kemKeyGen, seed⟩
  | .kemEncaps pk r => ⟨.inl .kemEncaps, (pk, r)⟩
  | .kemDecaps sk ct => ⟨.inl .kemDecaps, (sk, ct)⟩
  | .hkdfDerive96 ikm => ⟨.inl (.hkdfDerive96 W.hkdf), ikm⟩
  | .rootCreateChain rk dh => ⟨.inr .rootCreateChain, (rk, dh)⟩
  | .chainKdfSeed ck => ⟨.inr .chainKdfSeed, ck⟩
  | .chainKdfNext ck => ⟨.inr .chainKdfNext, ck⟩
  | .spqrInitSend p r => ⟨.inr (.spqrInitSend W.spqrP W.spqrC), (p, r)⟩
  | .spqrInitRecv p m => ⟨.inr (.spqrInitRecv W.spqrP W.spqrRecvC), (p, m)⟩
  | .deriveMsgKeys k s => ⟨.inr (.deriveMsgKeys W.dmk), (k, s)⟩
  | .aeadEnc mk ad pt => ⟨.inr (.aeadEnc W.encA W.encM W.encC), (msgKeysV mk, ad, pt)⟩
  | .aeadDec mk ad ct => ⟨.inr (.aeadDec W.decA W.decC W.decM), (msgKeysV mk, ad, ct)⟩

theorem authPTag_enc_ofPrimW (W : CanonWidths) (q : PrimQuery) :
    (authPTagOfPrimW W q).1.enc (authPTagOfPrimW W q).2 = q := by
  cases q with
  | aeadEnc mk _ _ | aeadDec mk _ _ => cases mk; rfl
  | _ => rfl

/-- Canonical tag predicate on `AuthPTag` at widths `W`. -/
@[expose] def CanonAuthPTag (W : CanonWidths) : AuthPTag → Prop
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => True
  | .inl (.sigSign m) | .inl (.sigVerify m) => m = W.sig
  | .inl (.hkdfDerive96 m) => m = W.hkdf
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => True
  | .inr (.spqrInitSend p c) => p = W.spqrP ∧ c = W.spqrC
  | .inr (.spqrInitRecv p c) => p = W.spqrP ∧ c = W.spqrRecvC
  | .inr (.deriveMsgKeys s) => s = W.dmk
  | .inr (.aeadEnc a m c) => a = W.encA ∧ m = W.encM ∧ c = W.encC
  | .inr (.aeadDec a c m) => a = W.decA ∧ c = W.decC ∧ m = W.decM

theorem authPTagOfPrimW_enc (W : CanonWidths) (t : AuthPTag) (ht : CanonAuthPTag W t)
    (x : t.dom.denote) : authPTagOfPrimW W (t.enc x) = ⟨t, x⟩ := by
  rcases t with t | t
  · cases t with
    | sigSign _ | sigVerify _ => subst ht; rcases x with ⟨_, _, _⟩; rfl
    | hkdfDerive96 _ => subst ht; rfl
    | x25519 | kemEncaps | kemDecaps => rcases x with ⟨_, _⟩; rfl
    | _ => rfl
  · cases t with
    | rootCreateChain => rcases x with ⟨_, _⟩; rfl
    | chainKdfSeed | chainKdfNext => rfl
    | spqrInitSend _ _ | spqrInitRecv _ _ => obtain ⟨rfl, rfl⟩ := ht; rcases x with ⟨_, _⟩; rfl
    | deriveMsgKeys _ => subst ht; rcases x with ⟨_, _⟩; rfl
    | aeadEnc _ _ _ | aeadDec _ _ _ => obtain ⟨rfl, rfl, rfl⟩ := ht; rcases x with ⟨⟨_, _, _⟩, _, _⟩; rfl

/-- 1. Width-configured `WireSec` for `pqAuthPrimIface` ↔ `primSpec`. -/
@[expose] def pqAuthPrimWireSecW (W : CanonWidths) : WireSec primSpec PrimBaseSpec pqAuthPrimIface where
  toQ := AuthPTag.enc; ofQ := authPTagOfPrimW W; toQ_ofQ := authPTag_enc_ofPrimW W
  ansFwd := authPTagAnsFwd; ansBack := AuthPTag.dec; fwd_back := authPTag_fwd_back

theorem pqAuthPrimW_bridgeCompat (W : CanonWidths) :
    @BridgeCompatJ _ _ _ pqAuthPrimIface (pqAuthPrimWireSecW W).domCodec
      (pqAuthPrimWireSecW W).pairCodec _ _ _ _ (pqAuthPrimWireSecW W).wireIso
      (unifBridge primSpec) :=
  (pqAuthPrimWireSecW W).bridgeCompat (unifBridge primSpec) (fun _ => rfl) (fun _ _ => rfl)

theorem pqAuthPrimW_ofQ_toQ (W : CanonWidths) (t : AuthPTag) (ht : CanonAuthPTag W t)
    (x : t.dom.denote) : (pqAuthPrimWireSecW W).ofQ ((pqAuthPrimWireSecW W).toQ t x) = ⟨t, x⟩ :=
  authPTagOfPrimW_enc W t ht x

/-- 2. Width-configured `WireSec` for `pqAuthSigAndDdhIface` ↔ `primSpec + sigAndDdhSpec`. -/
@[expose] def pqAuthSigDdhWireSecW (W : CanonWidths) :
    WireSec (primSpec + sigAndDdhSpec) _ pqAuthSigAndDdhIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr (.inl _), msg => .inr (.inl (.sign msg))
    | .inr (.inr ()), x => .inr (.inr x)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrimW W q).1, (authPTagOfPrimW W q).2⟩
    | .inr (.inl (.sign msg)) => ⟨.inr (.inl W.sig), msg⟩
    | .inr (.inr x) => ⟨.inr (.inr ()), x⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrimW W q)
    | .inr (.inl (.sign _)) | .inr (.inr _) => rfl
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr (.inl _), _, y | .inr (.inr ()), _, y => y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr (.inl _), _, a | .inr (.inr ()), _, a => a
  fwd_back
    | .inl t, x, a => authPTag_fwd_back t x a
    | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl

theorem pqAuthSigDdhW_bridgeCompat (W : CanonWidths) :
    @BridgeCompatJ _ _ _ pqAuthSigAndDdhIface (pqAuthSigDdhWireSecW W).domCodec
      (pqAuthSigDdhWireSecW W).pairCodec _ _ _ _ (pqAuthSigDdhWireSecW W).wireIso
      (unifAssocBridge primSpec sigAndDdhSpec) :=
  (pqAuthSigDdhWireSecW W).bridgeCompat (unifAssocBridge primSpec sigAndDdhSpec) (fun _ => rfl) <|
    by rintro (t | (_ | ⟨⟩)) _ <;> rfl

/-- Canonical tag predicate on `pqAuthSigAndDdhIface`. -/
@[expose] def CanonAuthSigDdhTag (W : CanonWidths) : pqAuthSigAndDdhIface.Tag → Prop
  | .inl t => CanonAuthPTag W t
  | .inr (.inl m) => m = W.sig
  | .inr (.inr ()) => True

theorem pqAuthSigDdhW_ofQ_toQ (W : CanonWidths) (g : pqAuthSigAndDdhIface.Tag)
    (hg : CanonAuthSigDdhTag W g) (x : (pqAuthSigAndDdhIface.dom g).denote) :
    (pqAuthSigDdhWireSecW W).ofQ ((pqAuthSigDdhWireSecW W).toQ g x) = ⟨g, x⟩ := by
  rcases g with t | (m | ⟨⟩)
  · have h := authPTagOfPrimW_enc W t hg x
    change (⟨Sum.inl (authPTagOfPrimW W (t.enc x)).1, (authPTagOfPrimW W (t.enc x)).2⟩ :
      Σ g' : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g').denote) = ⟨.inl t, x⟩
    rw [h]
  · subst hg; rfl
  · rfl

/-- 3. Width-configured `WireSec` for `pqPrfMkIface` ↔ `primSpec + prfMsgKeysSpec`. -/
@[expose] def pqPrfMkWireSecW (W : CanonWidths) :
    WireSec (primSpec + prfMsgKeysSpec) _ pqPrfMkIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr _, salt? => .inr (saltKeyEnc salt?)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrimW W q).1, (authPTagOfPrimW W q).2⟩
    | .inr (.derive v) => ⟨.inr W.prfMk, some v.toList⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrimW W q)
    | .inr (.derive v) => by
        show Sum.inr (SignalPqxdh.PrfMsgKeysQuery.derive (effectiveHkdfSaltBytes (some v.toList))) = _
        rw [effectiveHkdfSaltBytes_some_toList]
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr _, _, y => msgKeysOfV y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr _, _, a => msgKeysV a
  fwd_back
    | .inl t, x, a => authPTag_fwd_back t x a
    | .inr _, _, a => by cases a; rfl

theorem pqPrfMkW_bridgeCompat (W : CanonWidths) :
    @BridgeCompatJ _ _ _ pqPrfMkIface (pqPrfMkWireSecW W).domCodec
      (pqPrfMkWireSecW W).pairCodec _ _ _ _ (pqPrfMkWireSecW W).wireIso
      (unifAssocBridge primSpec prfMsgKeysSpec) :=
  (pqPrfMkWireSecW W).bridgeCompat (unifAssocBridge primSpec prfMsgKeysSpec) (fun _ => rfl) <| by
    rintro (t | _) _ <;> rfl

/-- Canonical `(tag, argument)` predicate on `pqPrfMkIface`. -/
@[expose] def CanonPrfMkArg (W : CanonWidths) :
    (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → Prop
  | .inl t, _ => CanonAuthPTag W t
  | .inr s, salt? => s = W.prfMk ∧ ∃ bs : Bytes, salt? = some bs ∧ bs.length = 32

theorem pqPrfMkW_ofQ_toQ (W : CanonWidths) (g : pqPrfMkIface.Tag)
    (x : (pqPrfMkIface.dom g).denote) (hx : CanonPrfMkArg W g x) :
    (pqPrfMkWireSecW W).ofQ ((pqPrfMkWireSecW W).toQ g x) = ⟨g, x⟩ := by
  rcases g with t | s
  · have h := authPTagOfPrimW_enc W t hx x
    change (⟨Sum.inl (authPTagOfPrimW W (t.enc x)).1, (authPTagOfPrimW W (t.enc x)).2⟩ :
      Σ g' : pqPrfMkIface.Tag, (pqPrfMkIface.dom g').denote) = ⟨.inl t, x⟩
    rw [h]
  · obtain ⟨rfl, bs, rfl, hbs⟩ := hx
    have heff : (effectiveHkdfSaltBytes (some bs)).toList = bs := by
      rw [saltKeyB_toList_some (Nat.le_of_eq hbs), hbs]; simp
    show (⟨Sum.inr W.prfMk, some (effectiveHkdfSaltBytes (some bs)).toList⟩ :
      Σ g' : pqPrfMkIface.Tag, (pqPrfMkIface.dom g').denote) = ⟨Sum.inr W.prfMk, some bs⟩
    rw [heff]

/-- 4. Width-configured `WireSec` for `pqPrfHmacIface` ↔ `primSpec + prfHmacSpec`. -/
@[expose] def pqPrfHmacWireSecW (W : CanonWidths) :
    WireSec (primSpec + prfHmacSpec) _ pqPrfHmacIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr _, msg => .inr (.eval msg)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrimW W q).1, (authPTagOfPrimW W q).2⟩
    | .inr (.eval msg) => ⟨.inr W.hmac, msg⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrimW W q)
    | .inr (.eval _) => rfl
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr _, _, y => y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr _, _, a => a
  fwd_back
    | .inl t, x, a => authPTag_fwd_back t x a
    | .inr _, _, _ => rfl

theorem pqPrfHmacW_bridgeCompat (W : CanonWidths) :
    @BridgeCompatJ _ _ _ pqPrfHmacIface (pqPrfHmacWireSecW W).domCodec
      (pqPrfHmacWireSecW W).pairCodec _ _ _ _ (pqPrfHmacWireSecW W).wireIso
      (unifAssocBridge primSpec prfHmacSpec) :=
  (pqPrfHmacWireSecW W).bridgeCompat (unifAssocBridge primSpec prfHmacSpec) (fun _ => rfl) <| by
    rintro (t | _) _ <;> rfl

/-- Canonical tag predicate on `pqPrfHmacIface`. -/
@[expose] def CanonPrfHmacTag (W : CanonWidths) : pqPrfHmacIface.Tag → Prop
  | .inl t => CanonAuthPTag W t
  | .inr m => m = W.hmac

theorem pqPrfHmacW_ofQ_toQ (W : CanonWidths) (g : pqPrfHmacIface.Tag)
    (hg : CanonPrfHmacTag W g) (x : (pqPrfHmacIface.dom g).denote) :
    (pqPrfHmacWireSecW W).ofQ ((pqPrfHmacWireSecW W).toQ g x) = ⟨g, x⟩ := by
  rcases g with t | m
  · have h := authPTagOfPrimW_enc W t hg x
    change (⟨Sum.inl (authPTagOfPrimW W (t.enc x)).1, (authPTagOfPrimW W (t.enc x)).2⟩ :
      Σ g' : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g').denote) = ⟨.inl t, x⟩
    rw [h]
  · subst hg; rfl

/-! ## 4. Canonical `Comp` and reduction normalizers -/

section Normalizers

abbrev PBT (k : ℕ+) : Ty pqAtomicSig := PB (ℓ := 0) (Pt := Empty) k

/-- Type-level `PB` cast along `a = b`. -/
@[expose] def castPB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) : Expr pqAtomicOps Γ (PBT b) := h ▸ e

private theorem castPB_eval {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) (ρ : Env Γ) : (castPB h e).eval ρ = e.eval ρ := by
  cases h; rfl

@[simp] theorem castPB_cost {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) : (castPB h e).cost = e.cost := by cases h; rfl

@[simp] theorem castPB_size {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) : (castPB h e).size = e.size := by cases h; rfl

@[simp] theorem castPB_exprOpsB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+}
    (p : AtomicPureOp → Bool) (h : a = b) (e : Expr pqAtomicOps Γ (PBT a)) :
    exprOpsB p (castPB h e) = exprOpsB p e := by cases h; rfl

def pnatSub (M k : ℕ+) (hlt : k.val < M.val) : ℕ+ := ⟨M.val - k.val, Nat.sub_pos_of_lt hlt⟩

theorem k_add_pnatSub {k M : ℕ+} (hlt : k.val < M.val) : k + pnatSub M k hlt = M :=
  Subtype.ext (Nat.add_sub_of_le (Nat.le_of_lt hlt))

/-- Total `PBT k → PBT M` widener. -/
@[expose] def widenPBE (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) : Expr pqAtomicOps Γ (PBT M) :=
  if h : k = M then castPB h e
  else if hlt : k.val < M.val then
    castPB (k_add_pnatSub hlt) (.op (O := pqAtomicOps) (.pbytesWiden k (pnatSub M k hlt)) e)
  else .op (O := pqAtomicOps) (.pbytesTakeK k M) e

theorem widenPBE_eval {k M : ℕ+} (hk : k.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) (ρ : Env Γ) : (widenPBE k M e).eval ρ = e.eval ρ := by
  unfold widenPBE; split_ifs with h hlt
  · exact castPB_eval h e ρ
  · rw [castPB_eval]; rfl
  · exfalso; exact h (Subtype.ext (Nat.le_antisymm hk (Nat.not_lt.mp hlt)))

private theorem widenPBE_exprOpsB_pqMFOpB (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) : exprOpsB pqMFOpB (widenPBE k M e) = exprOpsB pqMFOpB e := by
  unfold widenPBE; split_ifs with h _
  · exact castPB_exprOpsB pqMFOpB h e
  · rw [castPB_exprOpsB]; simp [exprOpsB, pqMFOpB]
  · simp [exprOpsB, pqMFOpB]

/-- 32-byte all-zero literal. -/
@[expose] def zero32E {Γ : List (Ty pqAtomicSig)} : Expr pqAtomicOps Γ (PBT 32) :=
  .op (O := pqAtomicOps) (.pbytesLit 32 (List.replicate 32 0)) .unit

/-- Pads/truncates head variable `v : PBT s` to 32 bytes. -/
@[expose] def fit32VarE (s : ℕ+) {Γ : List (Ty pqAtomicSig)} :
    Expr pqAtomicOps (PBT s :: Γ) (PBT 32) :=
  .op (O := pqAtomicOps) (.pbytesTakeK (s + 32) 32)
    (.op (O := pqAtomicOps) (.pbytesCat s 32) (.pair (.var .zero) zero32E))

/-- Normalizes an optional salt expression to `some (effectiveHkdfSaltBytes (e.eval ρ)).toList`. -/
@[expose] def canonSaltE (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) : Expr pqAtomicOps Γ (.opt (PBT M)) :=
  .caseOpt e (.some (widenPBE 32 M zero32E)) (.some (widenPBE 32 M (fit32VarE s)))

theorem canonSaltE_eval (s M : ℕ+) (hM : 32 ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) (ρ : Env Γ) :
    (canonSaltE s M e).eval ρ = some (effectiveHkdfSaltBytes (e.eval ρ)).toList := by
  have hM' : (32 : ℕ+).val ≤ M.val := hM
  dsimp only [canonSaltE, Expr.eval]
  rcases e.eval ρ with _ | bs
  · exact congrArg some ((widenPBE_eval hM' zero32E ρ).trans rfl)
  · refine congrArg some ((widenPBE_eval hM' (fit32VarE s) (.cons bs ρ)).trans ?_)
    show (bs ++ List.replicate 32 (0 : UInt8)).take 32 = (effectiveHkdfSaltBytes (some bs)).toList
    rw [List.take_append, List.take_replicate, Nat.min_eq_left (Nat.sub_le 32 bs.length)]; rfl

private theorem canonSaltE_len32 (s M : ℕ+) (hM : 32 ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) (ρ : Env Γ) :
    ∃ bs : Bytes, (canonSaltE s M e).eval ρ = some bs ∧ bs.length = 32 :=
  ⟨(effectiveHkdfSaltBytes (e.eval ρ)).toList, canonSaltE_eval s M hM e ρ,
    (effectiveHkdfSaltBytes (e.eval ρ)).toList_length⟩

/-- Tag range condition ensuring `widenPBE` never hits its truncating fallback. -/
@[expose] def AuthPTagInRange (W : CanonWidths) : AuthPTag → Prop
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => True
  | .inl (.sigSign m) | .inl (.sigVerify m) => m.val ≤ W.sig.val
  | .inl (.hkdfDerive96 m) => m.val ≤ W.hkdf.val
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => True
  | .inr (.spqrInitSend p c) => W.spqrP.val ≤ p.val ∧ W.spqrC.val ≤ c.val
  | .inr (.spqrInitRecv p c) => W.spqrP.val ≤ p.val ∧ c.val ≤ W.spqrRecvC.val
  | .inr (.deriveMsgKeys s) => s.val ≤ W.dmk.val
  | .inr (.aeadEnc a m c) => a.val ≤ W.encA.val ∧ m.val ≤ W.encM.val ∧ W.encC.val ≤ c.val
  | .inr (.aeadDec a c m) => a.val ≤ W.decA.val ∧ c.val ≤ W.decC.val ∧ W.decM.val ≤ m.val

@[expose] def AuthSigDdhTagInRange (W : CanonWidths) : pqAuthSigAndDdhIface.Tag → Prop
  | .inl t => AuthPTagInRange W t
  | .inr (.inl m) => m.val ≤ W.sig.val
  | .inr (.inr ()) => True

@[expose] def PrfMkTagInRange (W : CanonWidths) : pqPrfMkIface.Tag → Prop
  | .inl t => AuthPTagInRange W t
  | .inr _ => True

@[expose] def PrfHmacTagInRange (W : CanonWidths) : pqPrfHmacIface.Tag → Prop
  | .inl t => AuthPTagInRange W t
  | .inr m => m.val ≤ W.hmac.val

/-- Domain widener for `.sigSign` / `.sigVerify`. -/
@[expose] def widenSigDom (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT M) (PBT 64))) :=
  if h : m = M then h ▸ e
  else .letE e (.pair (.fst (.var .zero))
    (.pair (widenPBE m M (.fst (.snd (.var .zero)))) (.snd (.snd (.var .zero)))))

/-- Domain widener for `.spqrInitRecv`. -/
@[expose] def widenSpqrRecvDom (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    Expr pqAtomicOps Γ (.prod (PBT 32) (PBT M)) :=
  if h : c = M then h ▸ e
  else .letE e (.pair (.fst (.var .zero)) (widenPBE c M (.snd (.var .zero))))

/-- Domain widener for `.deriveMsgKeys`. -/
@[expose] def widenDmkDom (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT M))) :=
  if h : s = M then h ▸ e
  else .letE e (.pair (.fst (.var .zero))
    (.caseOpt (.snd (.var .zero)) .none (.some (widenPBE s M (.var .zero)))))

/-- Domain widener for `.aeadEnc` / `.aeadDec`. -/
@[expose] def widenAeadDom (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) :
    Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT A) (PBT B))) :=
  if h : a = A ∧ b = B then h.1 ▸ h.2 ▸ e
  else .letE e (.pair (.fst (.var .zero))
    (.pair (widenPBE a A (.fst (.snd (.var .zero)))) (widenPBE b B (.snd (.snd (.var .zero))))))

/-- Canonicalize one `AuthPTag` query over any interface `I`. -/
@[expose] def canonAuthPTagQuery {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod) :
    (t : AuthPTag) → Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod
  | .inl .x25519, e => inj (.inl .x25519) e
  | .inl .x25519Base, e => inj (.inl .x25519Base) e
  | .inl .isCanonical, e => inj (.inl .isCanonical) e
  | .inl .pow8, e => inj (.inl .pow8) e
  | .inl .sigPkGen, e => inj (.inl .sigPkGen) e
  | .inl (.sigSign m), e => inj (.inl (.sigSign W.sig)) (widenSigDom m W.sig e)
  | .inl (.sigVerify m), e => inj (.inl (.sigVerify W.sig)) (widenSigDom m W.sig e)
  | .inl .kemKeyGen, e => inj (.inl .kemKeyGen) e
  | .inl .kemEncaps, e => inj (.inl .kemEncaps) e
  | .inl .kemDecaps, e => inj (.inl .kemDecaps) e
  | .inl (.hkdfDerive96 m), e => inj (.inl (.hkdfDerive96 W.hkdf)) (widenPBE m W.hkdf e)
  | .inr .rootCreateChain, e => inj (.inr .rootCreateChain) e
  | .inr .chainKdfSeed, e => inj (.inr .chainKdfSeed) e
  | .inr .chainKdfNext, e => inj (.inr .chainKdfNext) e
  | .inr (.spqrInitSend p c), e =>
      if h : p = W.spqrP ∧ c = W.spqrC then
        h.1 ▸ h.2 ▸ inj (.inr (.spqrInitSend W.spqrP W.spqrC)) e
      else
        .bind (inj (.inr (.spqrInitSend W.spqrP W.spqrC)) e)
          (.ret (.caseOpt (.var .zero) .none
            (.some (.pair (widenPBE W.spqrP p (.fst (.var .zero)))
              (.pair (.fst (.snd (.var .zero)))
                (widenPBE W.spqrC c (.snd (.snd (.var .zero)))))))))
  | .inr (.spqrInitRecv p c), e =>
      let e' := widenSpqrRecvDom c W.spqrRecvC e
      if hp : p = W.spqrP then hp ▸ inj (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) e'
      else
        .bind (inj (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) e')
          (.ret (.caseOpt (.var .zero) .none
            (.some (.pair (widenPBE W.spqrP p (.fst (.var .zero))) (.snd (.var .zero))))))
  | .inr (.deriveMsgKeys s), e => inj (.inr (.deriveMsgKeys W.dmk)) (widenDmkDom s W.dmk e)
  | .inr (.aeadEnc a m c), e =>
      let e' := widenAeadDom a m W.encA W.encM e
      if hc : c = W.encC then hc ▸ inj (.inr (.aeadEnc W.encA W.encM W.encC)) e'
      else
        .bind (inj (.inr (.aeadEnc W.encA W.encM W.encC)) e')
          (.ret (widenPBE W.encC c (.var .zero)))
  | .inr (.aeadDec a c m), e =>
      let e' := widenAeadDom a c W.decA W.decC e
      if hm : m = W.decM then hm ▸ inj (.inr (.aeadDec W.decA W.decC W.decM)) e'
      else
        .bind (inj (.inr (.aeadDec W.decA W.decC W.decM)) e')
          (.ret (.caseOpt (.var .zero) .none (.some (widenPBE W.decM m (.var .zero)))))

/-- Canonical tag map on `AuthPTag`. -/
@[expose] def canonAuthPTag (W : CanonWidths) : AuthPTag → AuthPTag
  | .inl (.sigSign _) => .inl (.sigSign W.sig)
  | .inl (.sigVerify _) => .inl (.sigVerify W.sig)
  | .inl (.hkdfDerive96 _) => .inl (.hkdfDerive96 W.hkdf)
  | .inr (.spqrInitSend _ _) => .inr (.spqrInitSend W.spqrP W.spqrC)
  | .inr (.spqrInitRecv _ _) => .inr (.spqrInitRecv W.spqrP W.spqrRecvC)
  | .inr (.deriveMsgKeys _) => .inr (.deriveMsgKeys W.dmk)
  | .inr (.aeadEnc _ _ _) => .inr (.aeadEnc W.encA W.encM W.encC)
  | .inr (.aeadDec _ _ _) => .inr (.aeadDec W.decA W.decC W.decM)
  | t => t

private theorem widenSigDom_eval {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom; split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hm]

private theorem widenSpqrRecvDom_eval {c M : ℕ+} (hc : c.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom; split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenDmkDom_eval {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ) :
    (widenDmkDom s M e).eval ρ = e.eval ρ := by
  unfold widenDmkDom; split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get]
    rcases e.eval ρ with ⟨k, _ | bs⟩ <;> simp [Expr.eval, Env.get, widenPBE_eval hs]

private theorem widenAeadDom_eval {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

private theorem widenSigDom_ops {p : AtomicPureOp → Bool}
    (hp : ∀ k M {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)),
      exprOpsB p (widenPBE k M e) = exprOpsB p e) (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    exprOpsB p (widenSigDom m M e) = exprOpsB p e := by
  unfold widenSigDom; split_ifs with h
  · cases h; rfl
  · simp [exprOpsB, hp]

private theorem widenSpqrRecvDom_ops {p : AtomicPureOp → Bool}
    (hp : ∀ k M {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)),
      exprOpsB p (widenPBE k M e) = exprOpsB p e) (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    exprOpsB p (widenSpqrRecvDom c M e) = exprOpsB p e := by
  unfold widenSpqrRecvDom; split_ifs with h
  · cases h; rfl
  · simp [exprOpsB, hp]

private theorem widenDmkDom_ops {p : AtomicPureOp → Bool}
    (hp : ∀ k M {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)),
      exprOpsB p (widenPBE k M e) = exprOpsB p e) (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    exprOpsB p (widenDmkDom s M e) = exprOpsB p e := by
  unfold widenDmkDom; split_ifs with h
  · cases h; rfl
  · simp [exprOpsB, hp]

private theorem widenAeadDom_ops {p : AtomicPureOp → Bool}
    (hp : ∀ k M {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)),
      exprOpsB p (widenPBE k M e) = exprOpsB p e) (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) :
    exprOpsB p (widenAeadDom a b A B e) = exprOpsB p e := by
  unfold widenAeadDom; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp [exprOpsB, hp]

/-- Unified evaluation agreement for `canonAuthPTagQuery` over any `AuthPTag`-injecting `Iface`. -/
private theorem canonAuthPTagQuery_eval_gen {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (f : (q : PrimQuery) → OracleComp T (primSpec q))
    (hInj : ∀ t e ρ, (inj t e).eval ρ = t.dec (e.eval ρ) <$> f (t.enc (e.eval ρ)))
    (t : AuthPTag) (ht : AuthPTagInRange W t) (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    (canonAuthPTagQuery W inj t e).eval ρ = (inj t e).eval ρ := by
  rcases t with t | t
  · cases t with
    | sigSign _ | sigVerify _ =>
        dsimp only [canonAuthPTagQuery]; rw [hInj, hInj, widenSigDom_eval ht e ρ]
        rcases e.eval ρ with ⟨_, _, _⟩; rfl
    | hkdfDerive96 _ =>
        dsimp only [canonAuthPTagQuery]; rw [hInj, hInj, widenPBE_eval ht e ρ]; rfl
    | _ => rfl
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | deriveMsgKeys _ =>
        dsimp only [canonAuthPTagQuery]; rw [hInj, hInj, widenDmkDom_eval ht e ρ]
        rcases e.eval ρ with ⟨_, _⟩; rfl
    | spqrInitSend _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · simp only [Comp.eval, hInj]
          refine (bind_congr (g := pure) fun x => by
            rcases x with _ | ⟨_, _, _⟩ <;> simp [Expr.eval, Env.get, widenPBE_eval ht.1, widenPBE_eval ht.2]).trans ?_
          rw [bind_pure]; rcases e.eval ρ with ⟨_, _⟩; rfl
    | spqrInitRecv _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hp
        · subst hp; rw [hInj, hInj, widenSpqrRecvDom_eval ht.2 e ρ]; rcases e.eval ρ with ⟨_, _⟩; rfl
        · simp only [Comp.eval, hInj]; rw [widenSpqrRecvDom_eval ht.2 e ρ]
          refine (bind_congr (g := pure) fun x => by
            rcases x with _ | ⟨_, _⟩ <;> simp [Expr.eval, Env.get, widenPBE_eval ht.1]).trans ?_
          rw [bind_pure]; rcases e.eval ρ with ⟨_, _⟩; rfl
    | aeadEnc _ _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hc
        · subst hc; rw [hInj, hInj, widenAeadDom_eval ht.1 ht.2.1 e ρ]
          rcases e.eval ρ with ⟨⟨_, _, _⟩, _, _⟩; rfl
        · simp only [Comp.eval, hInj]; rw [widenAeadDom_eval ht.1 ht.2.1 e ρ]
          refine (bind_congr (g := pure) fun _ => by simp [widenPBE_eval ht.2.2, Expr.eval, Env.get]).trans ?_
          rw [bind_pure]; rcases e.eval ρ with ⟨⟨_, _, _⟩, _, _⟩; rfl
    | aeadDec _ _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hm
        · subst hm; rw [hInj, hInj, widenAeadDom_eval ht.1 ht.2.1 e ρ]
          rcases e.eval ρ with ⟨⟨_, _, _⟩, _, _⟩; rfl
        · simp only [Comp.eval, hInj]; rw [widenAeadDom_eval ht.1 ht.2.1 e ρ]
          refine (bind_congr (g := pure) fun x => by
            rcases x with _ | _ <;> simp [Expr.eval, Env.get, widenPBE_eval ht.2.2]).trans ?_
          rw [bind_pure]; rcases e.eval ρ with ⟨⟨_, _, _⟩, _, _⟩; rfl

/-- Evaluation agreement for `canonAuthPTagQuery` on `pqAuthPrimIface`. -/
theorem canonAuthPTagQuery_prim_eval (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (t : AuthPTag) (ht : AuthPTagInRange W t) (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') t e).eval ρ =
      (Comp.query (I := pqAuthPrimIface) t e).eval ρ :=
  canonAuthPTagQuery_eval_gen W _ (fun q => liftM (PrimBaseSpec.query (.inr q)))
    (fun _ _ _ => rfl) t ht e ρ

private theorem canonAuthPTagQuery_chal_eval (C : ChallengerOracle) (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    (canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqAuthChalIface C) (Sum.inl t') e') t e).eval ρ =
      (Comp.query (I := pqAuthChalIface C) (Sum.inl t) e).eval ρ :=
  canonAuthPTagQuery_eval_gen W _
    (fun q => liftM ((PrimBaseSpec + C.spec).query (.inl (.inr q))))
    (fun _ _ _ => rfl) t ht e ρ

private theorem canonAuthPTagQuery_queriesIn {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (W : CanonWidths) (U : I.Tag → Prop) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, CanonAuthPTag W t → QueriesIn U (inj t e))
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    QueriesIn U (canonAuthPTagQuery W inj t e) := by
  rcases t with t | t
  · cases t <;> exact hinj _ _ (by simp [CanonAuthPTag])
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
        exact hinj _ _ (by simp [CanonAuthPTag])
    | spqrInitSend _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hinj _ _ ⟨rfl, rfl⟩
        · exact ⟨hinj _ _ ⟨rfl, rfl⟩, trivial⟩
    | spqrInitRecv _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hp
        · subst hp; exact hinj _ _ ⟨rfl, rfl⟩
        · exact ⟨hinj _ _ ⟨rfl, rfl⟩, trivial⟩
    | aeadEnc _ _ _ | aeadDec _ _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · subst h; exact hinj _ _ ⟨rfl, rfl, rfl⟩
        · exact ⟨hinj _ _ ⟨rfl, rfl, rfl⟩, trivial⟩

private theorem canonAuthPTagQuery_ops {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) {p : AtomicPureOp → Bool}
    (hp : ∀ k M {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)),
      exprOpsB p (widenPBE k M e) = exprOpsB p e) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, compOpsB p (inj t e) = exprOpsB p e)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    compOpsB p (canonAuthPTagQuery W inj t e) = exprOpsB p e := by
  rcases t with t | t
  · cases t with
    | sigSign _ | sigVerify _ => simp [canonAuthPTagQuery, hinj, widenSigDom_ops hp]
    | hkdfDerive96 _ => simp [canonAuthPTagQuery, hinj, hp]
    | _ => exact hinj _ _
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hinj _ _
    | deriveMsgKeys _ => simp [canonAuthPTagQuery, hinj, widenDmkDom_ops hp]
    | spqrInitSend _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hinj _ _
        · simp [compOpsB, exprOpsB, hinj, hp]
    | spqrInitRecv _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hp0
        · subst hp0; simp [hinj, widenSpqrRecvDom_ops hp]
        · simp [compOpsB, exprOpsB, hinj, widenSpqrRecvDom_ops hp, hp]
    | aeadEnc _ _ _ | aeadDec _ _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · subst h; simp [hinj, widenAeadDom_ops hp]
        · simp [compOpsB, exprOpsB, hinj, widenAeadDom_ops hp, hp]

private theorem canonAuthPTagQuery_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) {wt : I.Tag → Nat} {ws : I.smp.Samp → Nat} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (fTag : AuthPTag → I.Tag) (hinj : ∀ t e, (inj t e).queries wt ws = wt (fTag t))
    (hwt : ∀ t, wt (fTag (canonAuthPTag W t)) = wt (fTag t))
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery W inj t e).queries wt ws = wt (fTag t) := by
  have h0 := hwt t
  rcases t with t | t
  · cases t <;> exact (hinj _ _).trans h0
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact (hinj _ _).trans h0
    | spqrInitSend p0 c0 =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hinj _ _
        · simp only [Comp.queries, Nat.add_zero, hinj]; exact hwt (.inr (.spqrInitSend p0 c0))
    | spqrInitRecv p0 c0 =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hp0
        · cases hp0; exact (hinj _ _).trans (hwt (.inr (.spqrInitRecv W.spqrP c0)))
        · simp only [Comp.queries, Nat.add_zero, hinj]; exact hwt (.inr (.spqrInitRecv p0 c0))
    | aeadEnc a m c0 =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hc
        · cases hc; exact (hinj _ _).trans (hwt (.inr (.aeadEnc a m W.encC)))
        · simp only [Comp.queries, Nat.add_zero, hinj]; exact hwt (.inr (.aeadEnc a m c0))
    | aeadDec a c0 m =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hm
        · cases hm; exact (hinj _ _).trans (hwt (.inr (.aeadDec a c0 W.decM)))
        · simp only [Comp.queries, Nat.add_zero, hinj]; exact hwt (.inr (.aeadDec a c0 m))

/-! ### Generic `Comp` walker and reduction wrappers -/

/-- Generic query-node rewriter on `Comp pqAtomicOps I`. -/
@[expose] def mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps I Γ t → Comp pqAtomicOps I Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (mapQueryComp fQ c) (mapQueryComp fQ k)
  | _, _, .ite b c d => .ite b (mapQueryComp fQ c) (mapQueryComp fQ d)
  | _, _, .caseOpt e n s => .caseOpt e (mapQueryComp fQ n) (mapQueryComp fQ s)
  | _, _, .caseSum e l r => .caseSum e (mapQueryComp fQ l) (mapQueryComp fQ r)
  | _, _, .sample s e => .sample s e
  | _, _, .query g e => fQ g e
  | _, _, .iter n e body => .iter n e (mapQueryComp fQ body)
  | _, _, .findM K l p => .findM K l (mapQueryComp fQ p)
  | _, _, .anyM K l p => .anyM K l (mapQueryComp fQ p)
  | _, _, .mapM K l f => .mapM K l (mapQueryComp fQ f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (mapQueryComp fQ p) mk
  | _, _, .foldM K l z f => .foldM K l z (mapQueryComp fQ f)

theorem mapQueryComp_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {R : I.Tag → Prop}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), R g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ), (fQ g e).eval ρ = (Comp.query g e).eval ρ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn R c → ∀ (ρ : Env Γ), (mapQueryComp @fQ c).eval ρ = c.eval ρ := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _ _; rfl
  | query g e => intro hR ρ; exact hfQ g hR e ρ
  | bind _ _ ih1 ih2 =>
      intro h ρ; simp only [mapQueryComp, Comp.eval, ih1 h.1 ρ]
      exact bind_congr fun x => ih2 h.2 (.cons x ρ)
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h ρ; simp only [mapQueryComp, Comp.eval]; split <;> [exact ih1 h.1 _; exact ih2 h.2 _]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro h ρ; simp only [mapQueryComp, Comp.eval]; congr 1; funext x; exact ih h (.cons x ρ)
  | foldM _ _ _ _ ih =>
      intro h ρ; simp only [mapQueryComp, Comp.eval]
      congr 1; funext x acc; exact ih h (.cons x (.cons acc ρ))

theorem mapQueryComp_queriesIn {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {U : I.Tag → Prop}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      QueriesIn U (fQ g e)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn U (mapQueryComp @fQ c) := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => trivial
  | query g e => exact hfQ g e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem mapQueryComp_queriesArgIn {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {U : (g : I.Tag) → (I.dom g).denote → Prop}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      QueriesArgIn U (fQ g e)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesArgIn U (mapQueryComp @fQ c) := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => trivial
  | query g e => exact hfQ g e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

theorem mapQueryComp_compOpsB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {p : AtomicPureOp → Bool}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compOpsB p (fQ g e) = exprOpsB p e) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compOpsB p (mapQueryComp @fQ c) = compOpsB p c := by
  intro Γ t c; induction c with
  | query g e => exact hfQ g e
  | _ => simp_all [mapQueryComp, compOpsB]

theorem mapQueryComp_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {wt : I.Tag → Nat} {ws : I.smp.Samp → Nat}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      (fQ g e).queries wt ws = wt g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      (mapQueryComp @fQ c).queries wt ws = c.queries wt ws := by
  intro Γ t c; induction c with
  | query g e => exact hfQ g e
  | _ => simp_all [mapQueryComp, Comp.queries]

/-- Lift `mapQueryComp` to a single-stage `CostedReduction`. -/
@[expose] def mapQueryRed {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps I G Cd rIn aIn aOut out where
  σ := R.σ; init := mapQueryComp @fQ R.init; handle := mapQueryComp @fQ R.handle
  finish := mapQueryComp @fQ R.finish

theorem mapQueryRed_eval {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Rng : I.Tag → Prop}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ), (fQ g e).eval ρ = (Comp.query g e).eval ρ)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (hR : RedQueriesIn Rng R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (mapQueryRed @fQ R).eval Adv x = R.eval Adv x := by
  unfold CostedReduction.eval CostedReduction.impl; dsimp only [mapQueryRed]
  have hh : handlerImpl (C := Cd) (mapQueryComp @fQ R.handle) = handlerImpl (C := Cd) R.handle := by
    funext q; rcases q with u | t
    · rfl
    · apply StateT.ext; intro s; simp only [handlerImpl, mapQueryComp_eval fQ hfQ R.handle hR.handle]
  rw [mapQueryComp_eval fQ hfQ R.init hR.init, hh]
  exact bind_congr fun p => bind_congr fun _ => mapQueryComp_eval fQ hfQ R.finish hR.finish _

/-- Lift `mapQueryComp` to a two-stage `TwoStageCostedReduction`. -/
@[expose] def mapQueryRed2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out where
  σ := R.σ; π := R.π; init := mapQueryComp @fQ R.init; handlePre := mapQueryComp @fQ R.handlePre
  chDone := mapQueryComp @fQ R.chDone; resume := mapQueryComp @fQ R.resume
  handlePost := mapQueryComp @fQ R.handlePost; finish := mapQueryComp @fQ R.finish

theorem mapQueryRed2_eval1 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Rng : I.Tag → Prop}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ), (fQ g e).eval ρ = (Comp.query g e).eval ρ)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 Rng R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : Nat)
    (dflt : aOut.denote) :
    (mapQueryRed2 @fQ R).eval1 Adv x fuel dflt = R.eval1 Adv x fuel dflt := by
  have hr1 : ∀ {α : Type} (d0 : α) (oa : OracleComp (unifSpec + G) α) (n : Nat) (s : R.σ.denote),
      (mapQueryRed2 @fQ R).run1 d0 oa n s = R.run1 d0 oa n s := by
    intro α d0 oa; induction oa using OracleComp.inductionOn with
    | pure _ => intros; rfl
    | query_bind q k ih =>
        intro n s; rcases q with u | t
        · simp only [TwoStageCostedReduction.run1, construct_query_bind]
          exact bind_congr fun v => ih v n s
        · cases n with
          | zero => rfl
          | succ n =>
              unfold TwoStageCostedReduction.run1; rw [construct_query_bind, construct_query_bind]
              dsimp only [mapQueryRed2]; rw [mapQueryComp_eval fQ hfQ R.handlePre hR.handlePre]
              refine bind_congr fun r => ?_
              rcases r with ⟨v, s'⟩ | ⟨_, _, _⟩ <;> [exact ih (Cd.rdec t v) n s'; rfl]
  unfold TwoStageCostedReduction.eval1; dsimp only [mapQueryRed2]
  rw [mapQueryComp_eval fQ hfQ R.init hR.init]
  refine bind_congr fun p => ?_
  have h1 := hr1 dflt (Adv p.1) fuel p.2; dsimp only [mapQueryRed2] at h1; rw [h1]
  refine bind_congr fun m => ?_
  rcases m with ⟨b, s'⟩ | ⟨_, _, _, _, _⟩
  · dsimp only; rw [mapQueryComp_eval fQ hfQ R.chDone hR.chDone]
  · rfl

theorem mapQueryRed2_eval2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Rng : I.Tag → Prop}
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ), (fQ g e).eval ρ = (Comp.query g e).eval ρ)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 Rng R)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : Nat)
    (dflt : aOut.denote) :
    (mapQueryRed2 @fQ R).eval2 m y fuel dflt = R.eval2 m y fuel dflt := by
  unfold TwoStageCostedReduction.eval2; dsimp only [mapQueryRed2]
  rcases m with ⟨b, s⟩ | ⟨t, c, p, s, k⟩
  · simp only [pure_bind, mapQueryComp_eval fQ hfQ R.finish hR.finish]
  · dsimp only; rw [mapQueryComp_eval fQ hfQ R.resume hR.resume]
    have hrf : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (n : Nat) (st : R.σ.denote),
        runFuel (C := Cd) (mapQueryComp @fQ R.handlePost) dflt oa n st =
          runFuel (C := Cd) R.handlePost dflt oa n st := by
      intro oa; induction oa using OracleComp.inductionOn with
      | pure _ => intros; rfl
      | query_bind q' k' ih =>
          intro n st; rcases q' with u | q'
          · unfold runFuel; rw [construct_query_bind, construct_query_bind]
            exact bind_congr fun v => ih v n st
          · cases n with
            | zero => rfl
            | succ n =>
                unfold runFuel; rw [construct_query_bind, construct_query_bind]; dsimp only
                rw [mapQueryComp_eval fQ hfQ R.handlePost hR.handlePost]
                exact bind_congr fun r => ih (Cd.rdec q' r.1) n r.2
    refine bind_congr fun q => ?_
    rw [hrf]; exact bind_congr fun _ => mapQueryComp_eval fQ hfQ R.finish hR.finish _

/-! ### Concrete normalizers for all four PQXDH interfaces -/

/-- 1. `pqAuthPrimIface` canonical normalizer. -/
@[expose] def canonAuthPrimC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Comp pqAtomicOps pqAuthPrimIface Γ t :=
  mapQueryComp (fun g e =>
    canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) c

@[expose] def canonAuthPrimR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out :=
  mapQueryRed (fun g e =>
    canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) R

@[expose] def canonAuthPrimR2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out :=
  mapQueryRed2 (fun g e =>
    canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) R

private theorem canonAuthPrimC_queriesIn (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    QueriesIn (CanonAuthPTag W) (canonAuthPrimC W c) :=
  mapQueryComp_queriesIn _ (fun g e =>
    canonAuthPTagQuery_queriesIn pqAuthPrimIface W (CanonAuthPTag W)
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      (fun _ _ ht => by dsimp only [QueriesIn]; exact ht) g e) c

theorem canonAuthPrimR_queriesIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out) :
    RedQueriesIn (CanonAuthPTag W) (canonAuthPrimR W R) :=
  ⟨canonAuthPrimC_queriesIn W R.init, canonAuthPrimC_queriesIn W R.handle,
    canonAuthPrimC_queriesIn W R.finish⟩

theorem canonAuthPrimR2_queriesIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    RedQueriesIn2 (CanonAuthPTag W) (canonAuthPrimR2 W R) :=
  ⟨canonAuthPrimC_queriesIn W R.init, canonAuthPrimC_queriesIn W R.handlePre,
    canonAuthPrimC_queriesIn W R.chDone, canonAuthPrimC_queriesIn W R.resume,
    canonAuthPrimC_queriesIn W R.handlePost, canonAuthPrimC_queriesIn W R.finish⟩

theorem canonAuthPrimC_pqMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compOpsB pqMFOpB (canonAuthPrimC W c) = compOpsB pqMFOpB c :=
  mapQueryComp_compOpsB _ (fun g e =>
    canonAuthPTagQuery_ops W widenPBE_exprOpsB_pqMFOpB
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g e) c

theorem canonAuthPrimC_queries (W : CanonWidths) {wt : AuthPTag → Nat}
    {ws : pqAuthPrimIface.smp.Samp → Nat} (hwt : ∀ t, wt (canonAuthPTag W t) = wt t)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (canonAuthPrimC W c).queries wt ws = c.queries wt ws :=
  mapQueryComp_queries _ (fun g e =>
    canonAuthPTagQuery_queries W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      id (fun _ _ => rfl) hwt g e) c

theorem canonAuthPrimR2_totalQueries {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (W : CanonWidths) {wt : AuthPTag → Nat}
    {ws : pqAuthPrimIface.smp.Samp → Nat} (hwt : ∀ t, wt (canonAuthPTag W t) = wt t)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (q : Nat) :
    (canonAuthPrimR2 W R).totalQueries wt ws q = R.totalQueries wt ws q := by
  show Comp.queries wt ws (canonAuthPrimC W R.init) +
      q * max (Comp.queries wt ws (canonAuthPrimC W R.handlePre))
        (Comp.queries wt ws (canonAuthPrimC W R.handlePost)) +
      max (Comp.queries wt ws (canonAuthPrimC W R.chDone))
        (Comp.queries wt ws (canonAuthPrimC W R.resume)) +
      Comp.queries wt ws (canonAuthPrimC W R.finish) = R.totalQueries wt ws q
  unfold TwoStageCostedReduction.totalQueries; simp only [canonAuthPrimC_queries W hwt]

/-- 2. `pqAuthSigAndDdhIface` canonical normalizer. -/
@[expose] def canonAuthSigDdhQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} :
    (g : pqAuthSigAndDdhIface.Tag) → Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
      Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g)
  | .inl t, e =>
      canonAuthPTagQuery W
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e') t e
  | .inr (.inl m), e =>
      Comp.query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inl W.sig)) (widenPBE m W.sig e)
  | .inr (.inr ()), e =>
      Comp.query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inr ())) e

@[expose] def canonAuthSigDdhC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t :=
  mapQueryComp (fun g e => canonAuthSigDdhQuery W g e) c

@[expose] def canonAuthSigDdhR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out :=
  mapQueryRed (fun g e => canonAuthSigDdhQuery W g e) R

private theorem canonAuthSigDdhQuery_eval (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    (canonAuthSigDdhQuery W g e).eval ρ = (Comp.query g e).eval ρ := by
  rcases g with t0 | (m | ⟨⟩)
  · exact canonAuthPTagQuery_chal_eval sigAndDdhOracle W t0 hg e ρ
  · change (id : Bytes → Bytes) <$> (liftM ((PrimBaseSpec + sigAndDdhOracle.spec).query
        (.inr (.inl (.sign ((widenPBE m W.sig e).eval ρ))))) : OracleComp _ _) =
      (id : Bytes → Bytes) <$> (liftM ((PrimBaseSpec + sigAndDdhOracle.spec).query
        (.inr (.inl (.sign (e.eval ρ))))) : OracleComp _ _)
    rw [widenPBE_eval hg e ρ]; rfl
  · rfl

theorem canonAuthSigDdhC_eval (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) : (canonAuthSigDdhC W c).eval ρ = c.eval ρ :=
  mapQueryComp_eval _ (canonAuthSigDdhQuery_eval W) c hR ρ

theorem canonAuthSigDdhR_eval {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (canonAuthSigDdhR W R).eval Adv x = R.eval Adv x :=
  mapQueryRed_eval _ (canonAuthSigDdhQuery_eval W) R hR Adv x

theorem canonAuthSigDdhC_queriesIn (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    QueriesIn (CanonAuthSigDdhTag W) (canonAuthSigDdhC W c) :=
  mapQueryComp_queriesIn _ (fun g e => by
    rcases g with t0 | (m | ⟨⟩)
    · exact canonAuthPTagQuery_queriesIn pqAuthSigAndDdhIface W (CanonAuthSigDdhTag W)
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
        (fun _ _ ht => by dsimp only [QueriesIn]; exact ht) t0 e
    · exact rfl
    · trivial) c

theorem canonAuthSigDdhR_queriesIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    RedQueriesIn (CanonAuthSigDdhTag W) (canonAuthSigDdhR W R) :=
  ⟨canonAuthSigDdhC_queriesIn W R.init, canonAuthSigDdhC_queriesIn W R.handle,
    canonAuthSigDdhC_queriesIn W R.finish⟩

theorem canonAuthSigDdhC_pqMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB pqMFOpB (canonAuthSigDdhC W c) = compOpsB pqMFOpB c :=
  mapQueryComp_compOpsB _ (fun g e => by
    rcases g with t0 | (m | ⟨⟩)
    · exact canonAuthPTagQuery_ops W widenPBE_exprOpsB_pqMFOpB
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
        (fun _ _ => rfl) t0 e
    · exact widenPBE_exprOpsB_pqMFOpB m W.sig e
    · rfl) c

theorem canonAuthSigDdhC_queries (W : CanonWidths) {wt : pqAuthSigAndDdhIface.Tag → Nat}
    {ws : pqAuthSigAndDdhIface.smp.Samp → Nat}
    (hwtL : ∀ t, wt (.inl (canonAuthPTag W t)) = wt (.inl t))
    (hwtR : ∀ m, wt (.inr (.inl W.sig)) = wt (.inr (.inl m)))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    (canonAuthSigDdhC W c).queries wt ws = c.queries wt ws :=
  mapQueryComp_queries _ (fun g e => by
    rcases g with t0 | (m | ⟨⟩)
    · exact canonAuthPTagQuery_queries W
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
        Sum.inl (fun _ _ => rfl) hwtL t0 e
    · exact hwtR m
    · rfl) c

/-- 3. `pqPrfMkIface` canonical normalizer. -/
@[expose] def canonPrfMkQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} :
    (g : pqPrfMkIface.Tag) → Expr pqAtomicOps Γ (pqPrfMkIface.dom g) →
      Comp pqAtomicOps pqPrfMkIface Γ (pqPrfMkIface.cod g)
  | .inl t, e =>
      canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') t e
  | .inr s, e =>
      Comp.query (I := pqPrfMkIface) (Sum.inr W.prfMk) (canonSaltE s W.prfMk e)

@[expose] def canonPrfMkC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) : Comp pqAtomicOps pqPrfMkIface Γ t :=
  mapQueryComp (fun g e => canonPrfMkQuery W g e) c

@[expose] def canonPrfMkR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out :=
  mapQueryRed (fun g e => canonPrfMkQuery W g e) R

private def CanonPrfMkInlTag (W : CanonWidths) : pqPrfMkIface.Tag → Prop
  | .inl t => CanonAuthPTag W t
  | .inr _ => False

theorem canonPrfMkC_eval (W : CanonWidths) (hMk : 32 ≤ W.prfMk.val)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hR : QueriesIn (PrfMkTagInRange W) c)
    (ρ : Env Γ) : (canonPrfMkC W c).eval ρ = c.eval ρ :=
  mapQueryComp_eval _ (fun g hg e ρ' => by
    rcases g with t0 | s
    · exact canonAuthPTagQuery_chal_eval msgKeyPrfOracle W t0 hg e ρ'
    · change msgKeysV <$> (liftM ((PrimBaseSpec + msgKeyPrfOracle.spec).query
          (.inr (saltKeyEnc ((canonSaltE s W.prfMk e).eval ρ')))) : OracleComp _ _) =
        msgKeysV <$> (liftM ((PrimBaseSpec + msgKeyPrfOracle.spec).query
          (.inr (saltKeyEnc (e.eval ρ')))) : OracleComp _ _)
      rw [canonSaltE_eval s W.prfMk hMk e ρ']; unfold saltKeyEnc
      rw [effectiveHkdfSaltBytes_some_toList]; rfl) c hR ρ

private theorem canonPrfMkC_queriesArgIn (W : CanonWidths) (hMk : 32 ≤ W.prfMk.val)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    QueriesArgIn (CanonPrfMkArg W) (canonPrfMkC W c) :=
  mapQueryComp_queriesArgIn _ (fun g e => by
    rcases g with t0 | s
    · refine QueriesArgIn.mono (U := fun g' _ => CanonPrfMkInlTag W g')
        (fun g' _ hx => by rcases g' with t | _ <;> [exact hx; exact hx.elim]) _ ?_
      exact QueriesArgIn.of_queriesIn _
        (canonAuthPTagQuery_queriesIn pqPrfMkIface W (CanonPrfMkInlTag W)
          (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
          (fun _ _ ht => by dsimp only [QueriesIn]; exact ht) t0 e)
    · exact fun ρ => ⟨rfl, canonSaltE_len32 s W.prfMk hMk e ρ⟩) c

theorem canonPrfMkR_queriesArgIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths) (hMk : 32 ≤ W.prfMk.val)
    (R : CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out) :
    RedQueriesArgIn (CanonPrfMkArg W) (canonPrfMkR W R) :=
  ⟨canonPrfMkC_queriesArgIn W hMk R.init, canonPrfMkC_queriesArgIn W hMk R.handle,
    canonPrfMkC_queriesArgIn W hMk R.finish⟩

theorem canonPrfMkC_queries (W : CanonWidths) {wt : pqPrfMkIface.Tag → Nat}
    {ws : pqPrfMkIface.smp.Samp → Nat}
    (hwtL : ∀ t, wt (.inl (canonAuthPTag W t)) = wt (.inl t))
    (hwtR : ∀ s, wt (.inr W.prfMk) = wt (.inr s))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    (canonPrfMkC W c).queries wt ws = c.queries wt ws :=
  mapQueryComp_queries _ (fun g e => by
    rcases g with t0 | s
    · exact canonAuthPTagQuery_queries W
        (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
        Sum.inl (fun _ _ => rfl) hwtL t0 e
    · exact hwtR s) c

/-- 4. `pqPrfHmacIface` canonical normalizer. -/
@[expose] def canonPrfHmacQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} :
    (g : pqPrfHmacIface.Tag) → Expr pqAtomicOps Γ (pqPrfHmacIface.dom g) →
      Comp pqAtomicOps pqPrfHmacIface Γ (pqPrfHmacIface.cod g)
  | .inl t, e =>
      canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e') t e
  | .inr m, e =>
      Comp.query (I := pqPrfHmacIface) (Sum.inr W.hmac) (widenPBE m W.hmac e)

@[expose] def canonPrfHmacC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) : Comp pqAtomicOps pqPrfHmacIface Γ t :=
  mapQueryComp (fun g e => canonPrfHmacQuery W g e) c

@[expose] def canonPrfHmacR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out :=
  mapQueryRed (fun g e => canonPrfHmacQuery W g e) R

theorem canonPrfHmacC_eval (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (hR : QueriesIn (PrfHmacTagInRange W) c)
    (ρ : Env Γ) : (canonPrfHmacC W c).eval ρ = c.eval ρ :=
  mapQueryComp_eval _ (fun g hg e ρ' => by
    rcases g with t0 | m
    · exact canonAuthPTagQuery_chal_eval hmacPrfOracle W t0 hg e ρ'
    · change (id : Bytes → Bytes) <$> (liftM ((PrimBaseSpec + hmacPrfOracle.spec).query
          (.inr (.eval ((widenPBE m W.hmac e).eval ρ')))) : OracleComp _ _) =
        (id : Bytes → Bytes) <$> (liftM ((PrimBaseSpec + hmacPrfOracle.spec).query
          (.inr (.eval (e.eval ρ')))) : OracleComp _ _)
      rw [widenPBE_eval hg e ρ']; rfl) c hR ρ

private theorem canonPrfHmacC_queriesIn (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    QueriesIn (CanonPrfHmacTag W) (canonPrfHmacC W c) :=
  mapQueryComp_queriesIn _ (fun g e => by
    rcases g with t0 | m
    · exact canonAuthPTagQuery_queriesIn pqPrfHmacIface W (CanonPrfHmacTag W)
        (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
        (fun _ _ ht => by dsimp only [QueriesIn]; exact ht) t0 e
    · exact rfl) c

theorem canonPrfHmacR_queriesIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out) :
    RedQueriesIn (CanonPrfHmacTag W) (canonPrfHmacR W R) :=
  ⟨canonPrfHmacC_queriesIn W R.init, canonPrfHmacC_queriesIn W R.handle,
    canonPrfHmacC_queriesIn W R.finish⟩

theorem canonPrfHmacC_queries (W : CanonWidths) {wt : pqPrfHmacIface.Tag → Nat}
    {ws : pqPrfHmacIface.smp.Samp → Nat}
    (hwtL : ∀ t, wt (.inl (canonAuthPTag W t)) = wt (.inl t))
    (hwtR : ∀ m, wt (.inr W.hmac) = wt (.inr m))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    (canonPrfHmacC W c).queries wt ws = c.queries wt ws :=
  mapQueryComp_queries _ (fun g e => by
    rcases g with t0 | m
    · exact canonAuthPTagQuery_queries W
        (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
        Sum.inl (fun _ _ => rfl) hwtL t0 e
    · exact hwtR m) c

end Normalizers

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
