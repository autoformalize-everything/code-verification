/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsCongrClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.SessionTouchedClose

/-!
# SessionTouchedLWireBase — `CompOKGHT_iter_sum`, `genCHT_iter_sum`, and `RedGenOK{1,2}HTSum`

**Not trusted.** Base module for `SessionTouchedLWire`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase

open OracleComp OracleSpec
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.E2E.RAM (SaltPrfG SlotG fsQ)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMData RAMMacros RAMProgram)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty atomicFsOps atomicSig iterM)
open RamLib.Instr (condHolds goto_data)
open RamLib.Spec (BlockAt BlockAt.singleton)
open Compile.CodeSizeDepth (CompOps ExprOps)
open Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Compile.CompCompileOn (QueriesIn)
open Compile.CompIter (JSpec_loopN codeIter fits_iter iterDec
  iterDec_length iterInit iterInit_length iterRound)
open Compile.Compose (FramePre.mono_head Mid pre_of_mid seq_det
  straight_det)
open Compile.ExprCompile (ExtCode Gen blockAt_cast)
open Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Compile.Interface (AnsPred Slots gsupp numRegs regFp regHp
  wireEval wireSpec)
open Compile.Prims (exec execs loadSlot storeSlot)
open Compile.ReSamp (reSampR reSampR2)
open Compile.Spec (FramePre compFitsW)
open Compile.Templates.Scalar (copyFin copyFin_length r2 r3 r4)
open Compile.Touched.Basic (ExprOKT GenOKT framePre_win_lt_hp
  instrsTouchedBelow_append isSimpleAll)
open Compile.Touched.CompLoops (copyFin_instrsTouchedBelow
  copyFin_isSimpleAll genCHT_bind iterDec_instrsTouchedBelow iterInit_instrsTouchedBelow
  iterInit_isSimpleAll)
open Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompOKGHT CompOKGHT_ret ExtOKCHaltOn GenOKCHT
  blockExitsHaltTouchedWhere_loop blockExitsHaltTouchedWhere_of_det
  blockExitsHaltTouchedWhere_seq blockHaltTouchedWhere_seq simple_blockExitsHaltTouchedWhere)
open Native.PqLay (aEnc)
open Native.SessLayPt (ptBitsOf)
open DynIdsFsSim (dynFsLSaltRed dynFsMultiRed
  dynFsMultiRedAuth dynFsPrgRedAuth dynFsPrgRedZero dynFsSlotWireRed)
open DynIdsTransducers (dynFsCompileCodeInst)
open FsAssembly (fsLiftRest1 fsLiftRest2 fsPadIface)
open FsCodeDefs (fsPrimAnsCap fsSlotAnsCap)
open FsExtCode (fsEMF fsOpB)
open FsIterSum (CompOKG_iter_sum CompXBSum IterInvSum
  iterRound_JSpec_sum iterSum iterSum_le_of_le iterSum_sub_succ iter_bodyPre_sum iter_init_sum)
open FsReSamp (fsCoinPadIfaceR fsLiftCoin2R fsSampFn
  saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR)
open FsSimBase (coinDomCodecR coinPairCodecR fsCoinPadA
  fsSaltPadA fsSlotPadA padDomCodec padPairCodec redQueriesIn2_liftRestRed2_isLeft
  redQueriesIn_liftRestRed_isLeft)
open SessionTouchedClose (compileExpr_fsEMF97_okT)
open SessionTouchedSliceFs (fsCoinEC_extOKCHaltOn
  saltPrfEC_extOKCHaltOn slotOtccaEC_extOKCHaltOn)

/-! ## §1. `CompOKGHT_iter_sum` and `genCHT_iter_sum` -/

section LoopTemplate
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}

/-- **`iter n e body` step-indexed template (`CompOKGHT P`)**, lifting `FsIterSum.CompOKG_iter_sum`
to `CompOKGHT P`. -/
theorem CompOKGHT_iter_sum {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S}
    (n : Nat) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (offs : Slots) (dst room o le lb : Nat)
    (tE : Env Γ → Nat) (tb : Env (t :: Γ) → Nat) (tK : Nat → Env Γ → Nat)
    (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK j ρ)
    (hE : ExprOKT w M enc p o le e offs (dst + 1) (room - 1) tE)
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    (hB : CompOKGHT P w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKGHT P w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + iterSum (fun j => tK j ρ + 17) n + 12) := by
  refine ⟨CompOKG_iter_sum n e body offs dst room o le lb tE tb tK hroom htk hE.1 hinit hbr hB.1
    hstp hjmp hfin, ?_⟩
  intro ρ hb Td c₀ res ⟨hpc₀, hP₀, hfit₀⟩ hres
  dsimp only at hP₀
  set Ttot := tE ρ + iterSum (fun j => tK j ρ + 17) n + 12
  set B0 := c₀.data.regs regHp + Ttot
  obtain ⟨gE, hgE⟩ := hE.1 ρ hb (spec := wireSpec I)
  choose Fb hB' using fun s : t.denote => hB.1 (.cons s ρ) hb
  obtain ⟨hn, hfe, hfb⟩ := fits_iter.1 hfit₀
  let fsem := fun a : t.denote => wireEval body (.cons a ρ)
  have hPe : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP₀
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  have hPostE := (hgE.post c₀ ⟨hpc₀, hPe, hfe⟩ (gE c₀) (by simp)).1.2.2.2
  have hInitSum := iter_init_sum (A := A) fsem (X := fun j => tK j ρ + 17) hroom
    (by simp only [Ttot]; omega) hn hP₀ hPostE
  have hESpec := hgE.mono (Pre' := fun c => c.pc = o ∧ c = c₀)
    (fun c ⟨hpc, hc⟩ => by subst hc; exact ⟨hpc, hPe, hfe⟩) (fun _ _ _ h => h) le_rfl
  have hETch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p o le (fun c => c = c₀) (fun _ => B0) :=
    ((blockExitsHaltTouchedWhere_of_det (P := P) hgE (hE.2 ρ hb (spec := wireSpec I))
      (fun _ _ h => h)).toBlockHaltTouchedWhere).mono
      (fun c _ hc => by subst hc; exact ⟨hPe, hfe⟩)
      (fun c _ hc => by subst hc; simp only [B0, Ttot]; omega)
  have hInSpec := straight_det (spec := wireSpec I) (w := w) (M := M) (iterInit n dst) hinit
  rw [iterInit_length] at hInSpec
  have hInSpec' := hInSpec.mono (Pre' := fun c₁ => c₁.pc = o + le ∧ c₁ = gE c₀)
    (fun c₁ ⟨hpc₁, hc₁⟩ => by subst hc₁; exact ⟨hpc₁, hInitSum.1⟩) (fun _ _ _ h => h) le_rfl
  have hInEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + le) 5
      (fun c₁ => c₁ = gE c₀) (fun _ => B0) := by
    simpa [iterInit_length] using simple_blockExitsHaltTouchedWhere (P := P) (iterInit n dst) hinit
      (iterInit_isSimpleAll n dst) (fun c₁ _ hc₁ => by
        subst hc₁; have := hPostE.1; have := framePre_win_lt_hp hP₀ (j := 2) (by omega)
        exact iterInit_instrsTouchedBelow n dst (by simp only [B0, Ttot]; omega))
  have hPreSpec := seq_det hESpec hInSpec' (fun _ _ hc _ => by subst hc; rfl)
  have hPreTch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (le + 5)
      (fun c => c = c₀) (fun _ => B0) :=
    blockHaltTouchedWhere_seq hESpec hETch hInEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun _ _ _ hc _ _ ⟨hc₁, _⟩ => by subst hc hc₁; exact ⟨rfl, le_rfl⟩)
  have hRoundSpec := iterRound_JSpec_sum n e body offs dst room o le lb tE tb tK hroom htk hstp
    ρ hb c₀ hP₀ hfit₀ hB'
  have hRoundTch : ∀ k s, BlockHaltTouchedWhere (spec := wireSpec I) P w M p (o + (le + 5) + 1)
      (lb + 15) (fun c => IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ)
        (fun j => tK j ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false) (fun _ => B0) := by
    intro k s; obtain ⟨_, -, hJb_s⟩ := hB.1 (.cons s ρ) hb
    let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
    have hStpEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p
        ((o + (le + 5) + 1) + lb) 15 (fun c₂ => c₂.data.regs regFp = c₀.data.regs regFp) (fun _ => B0) := by
      have hstp' : BlockAt p ((o + (le + 5) + 1) + lb) stp := by simpa [stp, Nat.add_assoc] using hstp
      have hlen_stp : stp.length = 15 := by simp [stp]
      simpa [hlen_stp] using simple_blockExitsHaltTouchedWhere (P := P) stp hstp' (by simp [stp])
        (fun c₂ _ hfp₂ => by
          have := framePre_win_lt_hp hP₀ (j := 1) (by omega)
          have := framePre_win_lt_hp hP₀ (j := 2) (by omega)
          have := hP₀.2.2.2.1; have := hP₀.2.2.2.2.1
          simp only [stp, instrsTouchedBelow_append]
          refine ⟨copyFin_instrsTouchedBelow (dst + 3) (dst + 1)
            (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega), ?_⟩
          have hfp_c : (execs (copyFin (dst + 3) (dst + 1)) c₂).data.regs regFp = c₂.data.regs regFp := by
            simp [copyFin, loadSlot, storeSlot, exec, RAMData.set, r2, r4, regFp]
          exact iterDec_instrsTouchedBelow dst (by simp only [B0, Ttot]; omega))
    have hPreB : ∀ c : RAMCfg numRegs,
        IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (fun j => tK j ρ + 17) c₀ (k + 1) s c ∧
          condHolds c (.eq r2 r3) = false →
        FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) (tb (.cons s ρ)) c ∧
        compFitsW w enc A body (.cons s ρ) ∧ c.data.regs regHp + tb (.cons s ρ) ≤ B0 := by
      intro c ⟨hI, _⟩; obtain ⟨hk, hs, -, -, -, -, hm⟩ := id hI
      obtain ⟨hvs, hcs⟩ := hfb (n - (k + 1)) (by omega) s hs
      have := htk ρ _ (by omega) s hs; have := iterSum_sub_succ (fun j => tK j ρ + 17) hk
      have := iterSum_le_of_le (fun j => tK j ρ + 17) (a := n - k) (b := n) (by omega)
      have := hm.2.2.1
      exact ⟨iter_bodyPre_sum (X := fun j => tK j ρ + 17) hroom (by simp only [Ttot]; omega)
        (by omega) hP₀ hI hvs, hcs, by simp only [B0, Ttot]; omega⟩
    exact blockHaltTouchedWhere_seq hJb_s.toBlockSpec
      ((hB.2 (.cons s ρ) hb).mono (fun c _ h => ⟨(hPreB c h).1, (hPreB c h).2.1⟩)
        (fun c _ h => (hPreB c h).2.2)) hStpEx
      (fun c _ h => ⟨(hPreB c h).1, (hPreB c h).2.1⟩) (fun _ _ _ => le_rfl)
      (fun _ _ _ ⟨hI, _⟩ _ _ ⟨_, _, hd, _⟩ => ⟨hd.1.trans hI.2.2.2.2.2.2.1, le_rfl⟩)
  have hLoopSpec := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p)
    (o := o + (le + 5)) (lb := lb + 15) (K := n) (cnd := .eq r2 r3)
    (Inv := IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (fun j => tK j ρ + 17) c₀)
    (s0 := fun _ => e.eval ρ) (tB := fun k => tK (n - (k + 1)) ρ + 15) (FB := iterRound dst Fb)
    hbr hjmp (fun _ _ _ _ hc h => IterInvSum.data hc h)
    (fun _ _ ⟨_, _, h2, h3, _⟩ => by simp [condHolds, h2, h3])
    (fun _ _ _ ⟨_, _, h2, h3, _⟩ => by simp [condHolds, h2, h3]) hRoundSpec
  have hLoopEx := blockExitsHaltTouchedWhere_loop (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (o := o + (le + 5)) (lb := lb + 15) (K := n) (.eq r2 r3)
    (Inv := IterInvSum w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (fun j => tK j ρ + 17) c₀)
    (s0 := fun _ => e.eval ρ) (tB := fun k => tK (n - (k + 1)) ρ + 15)
    (FB := iterRound dst Fb) (B := B0) hbr hjmp (fun _ _ _ _ hc h => IterInvSum.data hc h)
    (fun _ _ ⟨_, _, h2, h3, _⟩ => by simp [condHolds, h2, h3]) hRoundSpec hRoundTch
  have hFinEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p
      ((o + (le + 5)) + (lb + 15 + 2)) 6 (fun c_ex => c_ex.data.regs regFp = c₀.data.regs regFp)
      (fun _ => B0) := by
    simpa [copyFin_length] using simple_blockExitsHaltTouchedWhere (P := P) (copyFin (dst + 1) dst)
      (by simpa [Nat.add_assoc] using hfin) (copyFin_isSimpleAll _ _) (fun _ _ _ => by
        have := framePre_win_lt_hp hP₀ (j := 0) (by omega)
        have := framePre_win_lt_hp hP₀ (j := 1) (by omega)
        exact copyFin_instrsTouchedBelow (dst + 1) dst (by simp only [B0, Ttot]; omega)
          (by simp only [B0, Ttot]; omega))
  have hLoopFinEx := blockExitsHaltTouchedWhere_seq hLoopSpec.toBlockSpec
    hLoopEx.toBlockHaltTouchedWhere hFinEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ ⟨_, _, _, _, hI_l, _, hc_ex⟩ => by
      subst hc_ex; exact ⟨by simp only [goto_data]; exact hI_l.2.2.2.2.2.2.1, le_rfl⟩)
  have hAll := blockHaltTouchedWhere_seq hPreSpec hPreTch hLoopFinEx (fun _ _ h => h)
    (fun _ _ _ => le_rfl) (fun c _ _ hc _ _ ⟨hc₁, _⟩ => by subst c hc₁; exact ⟨hInitSum.2, le_rfl⟩)
  rw [show (le + 5) + ((lb + 15 + 2) + 6) = le + lb + 28 by omega] at hAll
  exact hAll Td c₀ res ⟨hpc₀, rfl⟩ hres

private theorem iterSum_body_overhead_ht (cb B : Nat) (f : Nat → Nat) (hB17 : 17 ≤ B) :
    ∀ n : Nat, iterSum (fun k => (B * cb + f k) + 17) n ≤ n * (B * cb + B) + iterSum f n
  | 0 => by simp [iterSum]
  | n + 1 => by
      have := iterSum_body_overhead_ht cb B f hB17 n; simp only [iterSum, Nat.succ_mul]; omega

/-- Generator-level `Comp.iter` combinator accepting step-indexed `Y : Nat → Env Γ → Nat`. -/
theorem genCHT_iter_sum {B le lb re rb : Nat} {gE gB : Gen}
    {Γ : List (Ty S)} {t : Ty S} {X : Env Γ → Nat} {Xb : Env (t :: Γ) → Nat}
    (n : Nat) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t) (Y : Nat → Env Γ → Nat)
    (hE : GenOKT w M enc B gE le re X e) (hB : GenOKCHT P w M enc A B gB lb rb Xb body)
    (hY : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      Xb (.cons a ρ) ≤ Y j ρ) (hB17 : 17 ≤ B) :
    GenOKCHT P w M enc A B (codeIter n gE le gB lb) (le + lb + 28)
      (max 3 (max (re + 1) (rb + 3))) (fun ρ => X ρ + iterSum (Y · ρ) n) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + iterSum (fun k => (B * body.cost + Y k ρ) + 17) n + 12, fun ρ => ?_, ?_⟩
  · have := hbE ρ; have := iterSum_body_overhead_ht body.cost B (fun k => Y k ρ) hB17 n
    have : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by
      simp only [Comp.cost]; ring
    beta_reduce; omega
  intro p offs dst room o hr hblk; simp only [codeIter] at hblk
  have hlI := iterInit_length n dst
  have hA := hblk.left.left.left.left.left.left
  have hI := blockAt_cast (o + le) hblk.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 5)) hblk.left.left.left.left.right
    (by simp only [List.length_append, hlE, hlI]))
  have hBd := blockAt_cast (o + (le + 5) + 1) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI]; try omega)
  have hS := blockAt_cast (o + (le + 5) + 1 + lb) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB]; try omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 5) + (lb + 15) + 1) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB,
      copyFin_length, iterDec_length]; try omega))
  have hF := blockAt_cast (o + (le + 5) + (lb + 15 + 2)) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB,
      copyFin_length, iterDec_length]; try omega)
  exact CompOKGHT_iter_sum P n e body offs dst room o le lb tE tb
    (fun k ρ => B * body.cost + Y k ρ) (by omega)
    (fun ρ j hj' a ha => by have := hbB (.cons a ρ); have := hY ρ j hj' a ha; dsimp only at *; omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hA) hI hbr
    (okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega) hBd) hS hj hF

end LoopTemplate

/-! ## §2. `RedGenOK{1,2}HTSum`, `compileComp_fsEMF97_okHTSum`, & Dynamic `Fs` Instances -/

/-- 1-stage `RedGenOK1HT` accepting `CompXBSum`. -/
structure RedGenOK1HTSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : ∀ {X}, CompXBSum A E EC R.init X →
    GenOKCHT P w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X R.init
  handle : ∀ {X}, CompXBSum A E EC R.handle X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) X R.handle
  finish : ∀ {X}, CompXBSum A E EC R.finish X →
    GenOKCHT P w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) X R.finish

/-- 2-stage `RedGenOK2HT` accepting `CompXBSum`. -/
structure RedGenOK2HTSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : ∀ {X}, CompXBSum A E EC R.init X →
    GenOKCHT P w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X R.init
  handlePre : ∀ {X}, CompXBSum A E EC R.handlePre X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handlePre) (compLen E EC R.handlePre) (compReq E EC R.handlePre) X R.handlePre
  chDone : ∀ {X}, CompXBSum A E EC R.chDone X →
    GenOKCHT P w M enc A B (compileComp w E EC R.chDone) (compLen E EC R.chDone) (compReq E EC R.chDone) X R.chDone
  resume : ∀ {X}, CompXBSum A E EC R.resume X →
    GenOKCHT P w M enc A B (compileComp w E EC R.resume) (compLen E EC R.resume) (compReq E EC R.resume) X R.resume
  handlePost : ∀ {X}, CompXBSum A E EC R.handlePost X →
    GenOKCHT P w M enc A B (compileComp w E EC R.handlePost) (compLen E EC R.handlePost) (compReq E EC R.handlePost) X R.handlePost
  finish : ∀ {X}, CompXBSum A E EC R.finish X →
    GenOKCHT P w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) X R.finish

theorem compileComp_fsEMF97_okHTSum {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {M : RAMMacros}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} {U : I.Tag → Prop}
    (hw : 64 ≤ w) (hB : 28 ≤ B) (hwB : 23 * w + 30 ≤ 128 * B)
    (sc : SampCode I) (qc : QueryCode I)
    (hEC : ExtOKCHaltOn P U w M (aEnc ℓ Pt) A B
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t} {X : Env Γ → ℕ}
    (hX : CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hOc : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cm)
    (hUc : QueriesIn U cm) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    GenOKCHT P w M (aEnc ℓ Pt) A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      X cm := by
  intro E EC
  have hExpr := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ' t') (he : ExprOps fsOpB e) =>
    compileExpr_fsEMF97_okT (M := M) hw hB hwB e he
  revert hOc hUc
  induction hX with
  | ret e X h =>
      intro hO' _; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO'
      refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
        CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
      have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k _ _ _ _ _ h ihc ihk =>
      intro hO' hU'; exact genCHT_bind P c k (ihc hO'.1 hU'.1) (ihk hO'.2 hU'.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd =>
      intro hO' hU'
      exact (hEC.ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO'.1) (ihc hO'.2.1 hU'.1) (ihd hO'.2.2 hU'.2)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
      intro hO' hU'
      exact (hEC.caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO'.1) (ihn hO'.2.1 hU'.1) (ihs hO'.2.2 hU'.2)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
      intro hO' hU'
      exact (hEC.caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO'.1) (ihl hO'.2.1 hU'.1) (ihr hO'.2.2 hU'.2)).mono_X h
  | sample s e _ h => intro hO' _; exact (hEC.sample_ok s e _ _ _ _ (hExpr e hO')).mono_X h
  | query g e _ h => intro hO' hU'; exact (hEC.query_ok g e _ _ _ _ hU' (hExpr e hO')).mono_X h
  | iterSum n e body _ Y _ _ hY h ihb =>
      intro hO' hU'; dsimp only [E, EC, compileComp, compLen, compReq, asmExtCodeC]
      exact (genCHT_iter_sum P n e body Y (hExpr e hO'.1) (ihb hO'.2 hU') hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
      intro hO' hU'; exact (hEC.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hO'.2 hU')).mono_X h
  | anyM K l p _ _ _ h ihp =>
      intro hO' hU'; exact (hEC.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hO'.2 hU')).mono_X h
  | mapM K l f _ _ _ h ihf =>
      intro hO' hU'; exact (hEC.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihf hO'.2 hU')).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
      intro hO' hU'
      exact (hEC.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hO'.2.1 hU') (hExpr mk hO'.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
      intro hO' hU'
      exact (hEC.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO'.1) (hExpr z hO'.2.1) (ihf hO'.2.2 hU') hY).mono_X h

private theorem mkRedGenOK1HTSum {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {A : AnsPred I} {U : I.Tag → Prop} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    {sc : SampCode I} {qc : QueryCode I}
    {R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn aOut out}
    (hEC : ExtOKCHaltOn P U w RAMMacros.none (aEnc ℓ Pt) A 35
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode))
    (hO : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.init ∧
      CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.handle ∧
      CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.finish)
    (hQ : QueriesIn U R.init ∧ QueriesIn U R.handle ∧ QueriesIn U R.finish) :
    RedGenOK1HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) A
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode) R :=
  { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1 hQ.1
    handle := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1 hQ.2.1
    finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2 hQ.2.2 }

private theorem mkRedGenOK2HTSum {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {A : AnsPred I} {U : I.Tag → Prop} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    {sc : SampCode I} {qc : QueryCode I}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn aOut ch rIn2 out}
    (hEC : ExtOKCHaltOn P U w RAMMacros.none (aEnc ℓ Pt) A 35
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode))
    (hO : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.init ∧
      CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.handlePre ∧
      CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.chDone ∧
      CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.resume ∧
      CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.handlePost ∧
      CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R.finish)
    (hQ : QueriesIn U R.init ∧ QueriesIn U R.handlePre ∧ QueriesIn U R.chDone ∧
      QueriesIn U R.resume ∧ QueriesIn U R.handlePost ∧ QueriesIn U R.finish) :
    RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) A
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode) R :=
  { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1 hQ.1
    handlePre := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1 hQ.2.1
    chDone := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.1 hQ.2.2.1
    resume := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.1 hQ.2.2.2.1
    handlePost := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.1 hQ.2.2.2.2.1
    finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2.2.2.2 hQ.2.2.2.2.2 }

theorem dynSlotWireRed_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (m : ℕ) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m).EC
        (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ _ P hPrim hSlot
  exact mkRedGenOK1HTSum hw hw192
    (slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS _ P hPrim hSlot)
    (DynIdsFsSim.dynFsSlotWireRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m)
    ⟨(redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init,
     (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle,
     (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish⟩

theorem dynLSaltRed_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) (saltPrfWireSurjR ℓ Pt w hw0)
    let I_salt := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_salt).Domain, (wireSpec I_salt).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSalt : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed.E
        (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed.EC
        (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))) := by
  intro _ _ _ P hPrim hSalt
  exact mkRedGenOK1HTSum hw hw192
    (saltPrfEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP _ P hPrim hSalt)
    (DynIdsFsSim.dynFsLSaltRedR_ops (Pt := Pt) ℓ C encT hw0)
    ⟨(redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init,
     (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle,
     (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish⟩

theorem dynPrgRedZero_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (m : ℕ) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    ∀ (P : ∀ q' : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r),
      RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedZero m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedZero m).EC
        (fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsPrgRedZero (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ _ P hPrim
  exact mkRedGenOK2HTSum hw hw192
    (fsCoinEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP _ P hPrim)
    (DynIdsFsSim.dynFsPrgRedZeroR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m)
    ⟨(redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).init,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePre,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).chDone,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).resume,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePost,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).finish⟩

theorem dynPrgRedAuth_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (m : ℕ) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    ∀ (P : ∀ q' : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r),
      RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedAuth m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).prgRedAuth m).EC
        (fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsPrgRedAuth (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ _ P hPrim
  exact mkRedGenOK2HTSum hw hw192
    (fsCoinEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP _ P hPrim)
    (DynIdsFsSim.dynFsPrgRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m)
    ⟨(redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).init,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePre,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).chDone,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).resume,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePost,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).finish⟩

theorem dynMultiRed_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (la : Bool) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRed la).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRed la).EC
        (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsMultiRed (Pt := Pt) ℓ C encT (fsQ q) la))) := by
  intro _ _ _ P hPrim hSlot
  exact mkRedGenOK2HTSum hw hw192
    (slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS _ P hPrim hSlot)
    (DynIdsFsSim.dynFsMultiRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la)
    ⟨(redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).init,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePre,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).chDone,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).resume,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePost,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).finish⟩

theorem dynMultiRedAuth_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (la : Bool) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK2HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRedAuth la).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).multiRedAuth la).EC
        (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR2 (fsSampFn ℓ Pt w hw0) (dynFsMultiRedAuth (Pt := Pt) ℓ C encT (fsQ q) la))) := by
  intro _ _ _ P hPrim hSlot
  exact mkRedGenOK2HTSum hw hw192
    (slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS _ P hPrim hSlot)
    (DynIdsFsSim.dynFsMultiRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la)
    ⟨(redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).init,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePre,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).chDone,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).resume,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).handlePost,
     (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _).finish⟩

end Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
