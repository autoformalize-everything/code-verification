/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound  -- proof-setup: allow-public-import Re-exports SerFSOKT, SerFOKT, NSerIT, compileSer_sound for unified CodecBundle
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag

/-!
# Unified Deserializer Soundness & Bidirectional `CodecBundle` (`CodecSchema/Sound`)

**Not trusted.** Strictly layered above `CodecSchema/{Schema,Leaves,SerSound}`, `RamLib/`,
`Native/*`, and `Compile/MacroWord/` — zero upward imports of `Templates/*`, `Touched/*`,
`Session/*`, or `Form1/*`. Discharges deserializer touched-address soundness (`ndes_touched`),
tight per-bit slope bounds (`compileDesNode_slope_cost`), block wrappers (`nw_desFOKNT`), and the
bidirectional `CodecBundle`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Sound

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor)
open _root_.ReductionDsl (Sig Ty)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto goto_data condHolds)
open Interface (numRegs regHp ValFitsW)
open Prims (exec execs Safe SafeAll execs_pc)
open QueryGN (DesFPreN DesFOKN)
open MacroExtDet (DetB)
open MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD fits_mono set_regs)
open MacroWord.Ser (iteC_parts)
open MacroWord.SerComb (blockAt_app)
open MacroWord.DesComb (desRestoreR desRestoreR_safe desProdP1 desProdP1_facts desProdP1_safe
  desProdP2 desProdP2_facts desProdP2_safe desOptArmP desOptArmP_facts desSumArmP desSumArmP_facts)
open DslWordCodecProofs (packBits_length)
open Native.Layout (Frame Lay TagLay fixBits fixBits_length layEnc layEncList tagPay LayOK
  LayOKList TagOK)
open Native.Code (BitsAt cpFrameLen rdFix_length rdNat_length rdBase_length)
open Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Native.LeafSpec (RdPre RdPost rdNatT)
open Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI bitsAt_frame rdPre_of rdPre_prefix
  ndesUnit ndesBool ndesNat ndesFix ndesBase)
open Native.DesComb (ndesProd ndesOpt ndesOptAlloc ndesOptTime ndesSum ndesSumAlloc ndesSumTime)
open Native.DesList (nlPre nlB1 nlB2 nlPre_facts nlPre_safe nlB1_facts nlB1_safe nlB2_facts
  nlB2_safe encPre layEncList_cons layEncList_split layEncList_head nhp nlAlloc nprev nhp_zero
  nhp_succ nhp_ge nhp_ge_idx nhp_le nprev_bounds tBL loopT_tBL layOKList_get nlInvJ nlInv
  nlInv_step ndesListTime ndesList)
open Native.DesTag (TagLay.depth idx_le_depth tagPay_one tagPay_inl tagPay_inr tagOK_one tagOK_inl
  tagOK_inr idx_inl idx_inr layEnc_tag layOK_tag NTagI ntagOne ntagP ntagP_facts ntagConsCode
  ntagConsAlloc ntagConsTime ntagCons ndesTag)
open Native.Des (rdAll LayW TagW ndes ntag)
open Native.DesFOKN (div_split div_le_wordsFor bitsAt_norm nwP nwP_length NwRegs nwP_facts
  nwP_safe nwCode nw_desFOKN)
open Native.DesCost (wordsFor_le_self)
open Touched.Basic (BlockTouched BlockExitsTouched InstrTouchedBelow InstrsTouchedBelow)
open Schema (BaseCodec WireSchema TagSchema compileDesNode compileTagDesNode)
open Leaves (DetBT DetBT.toBlockExitsTouched DetBT.mono DetBT.monoPreB DetBT.len_eq detBT_vac_of
  detBT_point detBT_straight detBT_noMem detBT_seq detBT_seqC detBT_ite_true detBT_ite_false
  detBT_loopK detB_with_blockExitsTouched blockAt_cons allNoMem rdFix_detBT rdNat_detBT rdBase_detBT)
open SerSound (NSerIT compileSer_nserIT)

/-! ## §2. Unified Deserializer Soundness (ALL 11 Constructors, `DesFOKNT`, `ndes_touched`) -/

section DesSound

variable {S : Sig}

/-- Touched-aware `QueryGN.DesFOKN` contract (`DesFOKN` + canonical `BlockExitsTouched`). -/
@[expose] def DesFOKNT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs) (o len hb : Nat)
    (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  DesFOKN (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In ∧
  ∀ pre bs v, In bs v → BlockExitsTouched (spec := spec) w M p o len
    (DesFPreN w hb inp off inLen (tD bs.length) pre bs) (fun c => c.data.regs regHp + tD bs.length)

theorem DesFOKNT.blockTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {o len hb : Nat}
    {inp off inLen dstR : Fin numRegs} {Keep : Fin numRegs → Prop} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (h : DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In)
    (pre bs : List Bool) (v : t.denote) (hv : In bs v) :
    BlockTouched (spec := spec) w M p o len
      (DesFPreN w hb inp off inLen (tD bs.length) pre bs) (fun c => c.data.regs regHp + tD bs.length) :=
  (h.2 pre bs v hv).toBlockTouched

/-- Touched-aware contract on a native deserializer node `D : NDesI w enc L`: every run touches
only memory addresses `< hp + D.alloc v`. -/
@[expose] def NDesTouched {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {L : Lay t} (D : NDesI w enc L) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), LayOK enc L v → ValFitsW w enc t v → BlockAt p o (D.code o) →
    ∃ g, DetBT (spec := spec) w M p o D.len (NDesPre w (layEnc enc L v) (D.alloc v)) g
      (NDesPost w enc t v (layEnc enc L v) (D.alloc v)) (D.time v)
      (fun c => c.data.regs regHp + D.alloc v)

/-- Touched-aware contract on a native tag-chain node `T : NTagI w enc TL`. -/
@[expose] def NTagTouched {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {TL : TagLay t} (T : NTagI w enc TL) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), TagOK enc TL v → ValFitsW w enc t v → BlockAt p o (T.code o) →
    ∃ g, DetBT (spec := spec) w M p o T.len
      (fun c => NDesPre w (tagPay enc TL v) (T.alloc v) c ∧ c.data.regs rD = TL.idx v ∧ Fits w (TL.idx v)) g
      (NDesPost w enc t v (tagPay enc TL v) (T.alloc v)) (T.time v)
      (fun c => c.data.regs regHp + T.alloc v)

/-! ### 2.1 Standalone Deserializer Combinator `NDesTouched` Proofs -/

section DesCombTouched

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

private theorem st {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros) {p : RAMProgram numRegs}
    (is : List (RAMInstr numRegs)) (o : Nat) (hb : BlockAt p o is)
    (Pre : RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat)
    (hSafe : ∀ c, Pre c → SafeAll w is c) (hTch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) (fun _ _ => True) is.length B :=
  detBT_straight is o hb Pre B hSafe hTch

private theorem nm {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros) {p : RAMProgram numRegs}
    (is : List (RAMInstr numRegs)) (o : Nat) (hb : BlockAt p o is) (hnm : allNoMem is = true)
    (Pre : RAMCfg numRegs → Prop) (B : RAMCfg numRegs → Nat)
    (hSafe : ∀ c, Pre c → SafeAll w is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) (fun _ _ => True) is.length B :=
  detBT_noMem is o hb hnm Pre B hSafe

private theorem nscr2 {f g : Fin numRegs → Nat} (hR : ∀ i, ¬ NScratch i → i ≠ regHp → f i = g i)
    (r : Fin numRegs) (h : ¬ NScratch r ∧ r ≠ regHp := by decide) : f r = g r := hR r h.1 h.2

private theorem nscr3 {f g : Fin numRegs → Nat}
    (hR : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → f i = g i)
    (r : Fin numRegs) (h : ¬ NScratch r ∧ r ≠ rR ∧ r ≠ regHp := by decide) : f r = g r :=
  hR r h.1 h.2.1 h.2.2

private theorem nscr3' {f g : Fin numRegs → Nat}
    (hR : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → f i = g i)
    (r : Fin numRegs) (h : ¬ NScratch r ∧ r ≠ regHp ∧ r ≠ rR := by decide) : f r = g r :=
  hR r h.1 h.2.1 h.2.2

private theorem rd6_r {f g : Fin numRegs → Nat}
    (hR : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → f i = g i)
    (r : Fin numRegs) (h : r ≠ rX ∧ r ≠ rT ∧ r ≠ rI ∧ r ≠ rD ∧ r ≠ rN ∧ r ≠ rSB := by decide) :
    f r = g r := hR r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

private theorem des_point {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o len t : Nat} {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hFun : DetB (spec := spec) w M p o len Pre g Q t)
    (h : ∀ c₀, c₀.pc = o → Pre c₀ →
      ∃ g', DetBT (spec := spec) w M p o len (fun c => c = c₀) g' (fun _ _ => True) t B) :
    ∃ g', DetBT (spec := spec) w M p o len Pre g' Q t B :=
  ⟨g, detB_with_blockExitsTouched hFun (detBT_point Pre (fun _ _ => True) B h).choose_spec.toBlockExitsTouched⟩

private theorem leaf_store_touched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o lr tR n : Nat} {bs : List Bool} {k : Fin numRegs}
    {gR : RAMCfg numRegs → RAMCfg numRegs} {QR : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hR : DetBT (spec := spec) w M p o lr (NDesPre w bs n) gR QR tR (fun c => c.data.regs regHp + n))
    (hS : BlockAt p (o + lr) [.store rR k])
    (hKeepR : ∀ c, NDesPre w bs n c → QR c (gR c) → (gR c).data.regs rR = c.data.regs rR) :
    BlockExitsTouched (spec := spec) w M p o (lr + 1) (NDesPre w bs n) (fun c => c.data.regs regHp + n) := by
  have hSt := st spec w M [.store rR k] (o + lr) hS (fun _ => True) (fun c => c.data.regs rR + 1)
    (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ => ⟨by simp [InstrTouchedBelow], trivial⟩)
  exact (detBT_seq hR hSt (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
    (fun c _ hpre hq => by rw [hKeepR c hpre hq]; have := hpre.Rhp; omega)).toBlockExitsTouched

private theorem ndesRdLeaf {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S} {L : Lay t} {D : NDesI w enc L} {o lr tR val : Nat} {v : t.denote}
    {bs : List Bool} {gD gR : RAMCfg numRegs → RAMCfg numRegs}
    (hD : DetB (spec := spec) w M p o (lr + 1) (NDesPre w (layEnc enc L v) 0) gD
      (NDesPost w enc t v (layEnc enc L v) 0) (D.time v))
    (hE : layEnc enc L v = bs) (hSt : BlockAt p (o + lr) [.store rR rN])
    (hR : DetBT (spec := spec) w M p o lr (RdPre w bs) gR (RdPost bs val) tR
      (fun c => c.data.regs rC + (c.data.regs rSB + bs.length) / w + 1)) :
    ∃ g, DetBT (spec := spec) w M p o (lr + 1) (NDesPre w (layEnc enc L v) 0) g
      (NDesPost w enc t v (layEnc enc L v) 0) (D.time v) (fun c => c.data.regs regHp + 0) :=
  ⟨gD, detB_with_blockExitsTouched hD (leaf_store_touched
    (hR.monoPreB (Pre' := NDesPre w (layEnc enc L v) 0) (B' := fun c => c.data.regs regHp + 0)
      (fun _ h => rdPre_of (hE ▸ h))
      (fun _ _ h => by have hs := h.sR; have hr := h.Rhp; rw [hE] at hs; omega))
    hSt fun _ _ hq => rd6_r hq.2.2.2 rR)⟩

private theorem ndesUnit_touched : NDesTouched (ndesUnit (S := S) w enc) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hD⟩ := (ndesUnit (S := S) w enc).ok (spec := spec) M p o v hl hv hc
  exact ⟨g, detB_with_blockExitsTouched hD (st spec w M [.store rR rZ] o hc
    (NDesPre w (layEnc enc (.unit : Lay .unit) v) 0) (fun c => c.data.regs regHp + 0)
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ hpre => ⟨by simp [InstrTouchedBelow]; have := hpre.Rhp; omega, trivial⟩)).toBlockExitsTouched⟩

private theorem ndesBool_touched (hw : 0 < w) : NDesTouched (ndesBool (S := S) w enc hw (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨_, hD⟩ := (ndesBool (S := S) w enc hw (rdAll w)).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hSt⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨_, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) 1 (if v then 1 else 0) o hw (by cases v <;> decide) hRd
  have hfb : fixBits 1 (if v then 1 else 0) = [v] := by cases v <;> rfl
  rw [hfb] at hF
  exact ndesRdLeaf (D := ndesBool w enc hw (rdAll w)) hD (by simp [layEnc]) hSt hF

private theorem ndesNat_touched : NDesTouched (ndesNat (S := S) w enc (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨_, hD⟩ := (ndesNat (S := S) w enc (rdAll w)).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hSt⟩ := blockAt_app hc (rdNat_length o)
  obtain ⟨_, hN⟩ := rdNat_detBT (spec := spec) (w := w) (M := M) (p := p) v o hRd
  exact ndesRdLeaf (D := ndesNat w enc (rdAll w)) hD (by simp [layEnc]) hSt hN

private theorem ndesFix_touched (k : Nat) (hk : k ≤ w) : NDesTouched (ndesFix (S := S) w enc k hk (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨_, hD⟩ := (ndesFix (S := S) w enc k hk (rdAll w)).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hSt⟩ := blockAt_app hc (rdFix_length k o)
  obtain ⟨_, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) k v o hk (by simpa [LayOK] using hl) hRd
  exact ndesRdLeaf (D := ndesFix w enc k hk (rdAll w)) hD (by simp [layEnc]) hSt
    (hF.monoPreB (fun _ h => h) (fun _ _ _ => by rw [fixBits_length]))

private theorem ndesBase_touched (b : S.Base) (fr : Frame) : NDesTouched (ndesBase (S := S) w enc b fr (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hD⟩ := (ndesBase (S := S) w enc b fr (rdAll w)).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hSt⟩ := blockAt_app hc (rdBase_length fr o)
  have hE : layEnc enc (.base b fr) v = enc b v := by simp [layEnc]
  obtain ⟨_, hB⟩ := rdBase_detBT (spec := spec) (w := w) (M := M) (p := p) fr (enc b v) o (by simpa [LayOK] using hl) hRd
  have hB' := (hB.len_eq (l' := cpFrameLen fr + 8) (rdBase_length fr o)).monoPreB
    (Pre' := NDesPre w (layEnc enc (.base b fr) v) (1 + wordsFor w (enc b v).length))
    (B' := fun c => c.data.regs regHp + (1 + wordsFor w (enc b v).length))
    (fun _ h => let h' : NDesPre w (enc b v) (1 + wordsFor w (enc b v).length) _ := hE ▸ h
      ⟨rdPre_of h', ⟨lt_trans h'.sR h'.Rhp, fits_mono h'.fitH (by omega)⟩⟩) (fun _ _ _ => by omega)
  exact ⟨g, detB_with_blockExitsTouched hD (leaf_store_touched hB' hSt fun _ _ hq =>
    hq.2.2.2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩

private theorem allNoMem_desProdP2 : allNoMem desProdP2 = true := rfl

private theorem ndesPre_step {n : Nat} {bs : List Bool} {c0 c : RAMCfg numRegs}
    (hw : 0 < w) (h1 : c0.data.regs rONE = 1) (h0 : c0.data.regs rZ = 0) (hwr : c0.data.regs rWR = w)
    (hregs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c.data.regs i = c0.data.regs i)
    (hbits : BitsAt w c.data.mem (c0.data.regs rC) (c.data.regs rSB) bs)
    (hsR : c0.data.regs rC + (c.data.regs rSB + bs.length) / w < c.data.regs rR)
    (hRhp : c.data.regs rR < c.data.regs regHp)
    (hfitS : Fits w (c0.data.regs rC + c.data.regs rSB + bs.length))
    (hfitH : Fits w (c.data.regs regHp + n + bs.length + 2)) : NDesPre w bs n c :=
  have rC' := nscr3 hregs rC
  ⟨hw, (nscr3 hregs rONE).trans h1, (nscr3 hregs rZ).trans h0, (nscr3 hregs rWR).trans hwr,
   rC'.symm ▸ hbits, rC'.symm ▸ hsR, hRhp, rC'.symm ▸ hfitS, hfitH⟩

private theorem ndesProd_touched {t u : Ty S} {L1 : Lay t} {L2 : Lay u}
    {A : NDesI w enc L1} {B : NDesI w enc L2} (hAT : NDesTouched A) (hBT : NDesTouched B) :
    NDesTouched (ndesProd A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨_, hFun⟩ := (ndesProd A B).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hl1, hl2⟩ : LayOK enc L1 v.1 ∧ LayOK enc L2 v.2 := by simpa [LayOK] using hl
  obtain ⟨hP1, hr1⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hr2⟩ := blockAt_app hr1 (A.code_length _)
  obtain ⟨hP2, hr3⟩ := blockAt_app hr2 (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hr3 (B.code_length _)
  obtain ⟨gA, hA⟩ := hAT (spec := spec) M p (o + 6) v.1 hl1 hv.1 hAc
  obtain ⟨gB, hB⟩ := hBT (spec := spec) M p (o + 6 + A.len + 1) v.2 hl2 hv.2 hBc
  refine des_point hFun (fun c0 hpc hpre => ?_)
  set B₀ := c0.data.regs regHp + (3 + A.alloc v.1 + B.alloc v.2)
  obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
  obtain ⟨hb1, hb2⟩ := bitsAt_append.mp (by simpa [layEnc] using hbits)
  simp only [layEnc, ndesProd, List.length_append] at hsR hfitS hfitH
  have hdiv1 := Nat.div_le_div_right (c := w) (by omega : c0.data.regs rSB + (layEnc enc L1 v.1).length ≤
    c0.data.regs rSB + ((layEnc enc L1 v.1).length + (layEnc enc L2 v.2).length))
  have hdiv2 : (c0.data.regs rSB + (layEnc enc L1 v.1).length + (layEnc enc L2 v.2).length) / w =
      (c0.data.regs rSB + ((layEnc enc L1 v.1).length + (layEnc enc L2 v.2).length)) / w := by rw [Nat.add_assoc]
  set c1 := execs desProdP1 c0; obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
  have r1o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i :=
    fun i hi hR hh => r1o i hR (nscr_ne hi).2.1 hh
  have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB (by decide) (by decide) (by decide)
  have hm1 : ∀ x, x ≠ c0.data.regs rR → x ≠ c0.data.regs regHp + 1 + 1 → c1.data.mem x = c0.data.mem x :=
    fun _ hx1 hx2 => by rw [m1, Function.update_of_ne hx2, Function.update_of_ne hx1]
  have hpreA : NDesPre w (layEnc enc L1 v.1) (A.alloc v.1) c1 := ndesPre_step hw h1 h0 hwr r1o'
    (by rw [r1SB]; exact bitsAt_frame hw (fun x hx => hm1 x (by omega) (by omega)) hb1)
    (by rw [r1SB, r1R]; omega) (by rw [r1R, r1Hp]; omega)
    (by rw [r1SB]; exact fits_mono hfitS (by omega)) (by rw [r1Hp]; exact fits_mono hfitH (by omega))
  set c2 := gA c1; obtain ⟨hpc2, ⟨⟨hpA, sbA, _, memA, regsA⟩, _⟩, _⟩ := hA.facts (by rw [execs_pc, hpc]; rfl) hpreA
  rw [r1Hp] at hpA memA; rw [r1R] at memA; rw [r1SB] at sbA
  have r2o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c2.data.regs i = c0.data.regs i :=
    fun i hi hR hh => (regsA i hi hh).trans (r1o' i hi hR hh)
  have r2R : c2.data.regs rR = c0.data.regs regHp := (nscr2 regsA rR).trans r1R
  have c2ONE : c2.data.regs rONE = 1 := (nscr3 r2o rONE).trans h1
  set c3 := execs desProdP2 c2; obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2; rw [r2R, c2ONE] at r3R
  have r3o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i :=
    fun i hi hR hh => (r3o i hR).trans (r2o i hi hR hh)
  have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 := (r3o regHp (by decide)).trans hpA
  have r3SB : c3.data.regs rSB = c0.data.regs rSB + (layEnc enc L1 v.1).length := (r3o rSB (by decide)).trans sbA
  have hm3 : ∀ x, x < c0.data.regs regHp → x ≠ c0.data.regs rR → c3.data.mem x = c0.data.mem x :=
    fun x hx1 hx2 => by rw [m3, memA x (by omega) (Or.inl (by omega)), hm1 x hx2 (by omega)]
  have hpreB : NDesPre w (layEnc enc L2 v.2) (B.alloc v.2) c3 := ndesPre_step hw h1 h0 hwr r3o'
    (by rw [r3SB]; exact bitsAt_frame hw (fun x hx => hm3 x (by omega) (by omega)) hb2)
    (by rw [r3SB, r3R, hdiv2]; omega) (by rw [r3R, r3Hp]; omega)
    (by rw [r3SB]; exact fits_mono hfitS (by omega)) (by rw [r3Hp]; exact fits_mono hfitH (by omega))
  set c4 := gB c3; obtain ⟨_, ⟨⟨_, _, _, _, regsB⟩, _⟩, _⟩ := hB.facts (by rw [execs_pc, hpc2]; rfl) hpreB
  have r4R : c4.data.regs rR = c0.data.regs regHp + 1 := (nscr2 regsB rR).trans r3R
  have c4ONE : c4.data.regs rONE = 1 := ((nscr2 regsB rONE).trans (nscr3 r3o' rONE)).trans h1
  have hD1 := st spec w M desProdP1 o hP1 (fun c => c = c0) (fun _ => B₀)
    (fun _ h => h ▸ desProdP1_safe c0 h1 (fits_mono hfitH (by omega)))
    (fun _ _ h => h ▸ by simp +decide [desProdP1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1]; exact ⟨by omega, by omega⟩)
  have hD2 := nm spec w M desProdP2 _ hP2 allNoMem_desProdP2 (fun c => c = c2) (fun _ => B₀)
    (fun _ h => h ▸ desProdP2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega)))
  have hD3 := st spec w M desRestoreR _ hP3 (fun c => c = c4) (fun _ => B₀)
    (fun _ h => h ▸ desRestoreR_safe c4 c4ONE (by rw [r4R]; exact fits_mono hfitH (by omega)))
    (fun _ _ h => h ▸ by simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, c4ONE, r4R]; omega)
  have hA' := hA.monoPreB (Pre' := fun c => c = c1) (B' := fun _ => B₀) (fun _ h => h ▸ hpreA) (fun _ _ h => by subst h; rw [r1Hp]; omega)
  have hB' := hB.monoPreB (Pre' := fun c => c = c3) (B' := fun _ => B₀) (fun _ h => h ▸ hpreB) (fun _ _ h => by subst h; rw [r3Hp]; omega)
  have h15 := detBT_seqC hD1 (detBT_seqC hA' (detBT_seqC hD2 (detBT_seqC hB' hD3 (fun _ _ h _ => by rw [h]))
    (fun _ _ h _ => by rw [h])) (fun _ _ h _ => by rw [h])) (fun _ _ h _ => by rw [h])
  exact ⟨_, h15.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩

private theorem desArm_touched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {tC : Ty S} {vC : tC.denote} {bsC : List Bool} {nC lC tC' lp o B₀ : Nat}
    {Q : RAMCfg numRegs → Prop} {gC : RAMCfg numRegs → RAMCfg numRegs}
    (P : List (RAMInstr numRegs)) (c1 : RAMCfg numRegs)
    (hPl : P.length = lp) (hPb : BlockAt p o P) (hRb : BlockAt p (o + lp + lC) desRestoreR)
    (hC : DetBT (spec := spec) w M p (o + lp) lC (fun c => NDesPre w bsC nC c ∧ Q c) gC
      (NDesPost w enc tC vC bsC nC) tC' (fun c => c.data.regs regHp + nC))
    (hsafeP : SafeAll w P c1) (htchP : InstrsTouchedBelow B₀ P c1)
    (hpreC : NDesPre w bsC nC (execs P c1)) (hQC : Q (execs P c1))
    (hB_C : (execs P c1).data.regs regHp + nC ≤ B₀) (hR1 : (execs P c1).data.regs rR + 1 < B₀)
    (hfitR : Fits w ((execs P c1).data.regs rR + 1)) :
    ∃ g, DetBT (spec := spec) w M p o (lp + (lC + 2)) (fun c => c = c1) g
      (fun _ _ => True) (lp + (tC' + 2)) (fun _ => B₀) := by
  set c2 := execs P c1
  have hP := (st spec w M P o hPb (fun c => c = c1) (fun _ => B₀) (fun _ h => h ▸ hsafeP) (fun _ _ h => h ▸ htchP)).len_eq hPl
  have hC' := hC.monoPreB (Pre' := fun c => c = c2) (B' := fun _ => B₀) (fun _ h => h ▸ ⟨hpreC, hQC⟩) (fun _ _ h => h ▸ hB_C)
  have hR := st spec w M desRestoreR _ hRb (fun c => c.data.regs rONE = 1 ∧ c.data.regs rR = c2.data.regs rR) (fun _ => B₀)
    (fun _ ⟨h1, hR'⟩ => desRestoreR_safe _ h1 (hR' ▸ hfitR))
    (fun _ _ ⟨h1, hR'⟩ => by simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1, hR']; exact hR1)
  have hAll := detBT_seqC hP (detBT_seqC hC' hR (fun _ _ h hq => by
    subst h; exact ⟨(nscr2 hq.2.2.2.2 rONE).trans hpreC.one, nscr2 hq.2.2.2.2 rR⟩)) (fun _ _ h _ => by rw [h])
  have hRL : desRestoreR.length = 2 := rfl
  exact ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by rw [hPl, hRL])⟩

private theorem ndesOpt_touched {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hAT : NDesTouched A) :
    NDesTouched (ndesOpt (rdAll w) A) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨_, hFun⟩ := (ndesOpt (rdAll w) A).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o); obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desOptArmP ++ (A.code (o + 16 + 1 + 5) ++ desRestoreR)).length = 5 + (A.len + 2) := by
    simp [desOptArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, List.length_singleton] at hbr hj hT
  refine des_point hFun (fun c0 hpc hpre => ?_)
  have hhw := hpre.wpos
  cases v with
  | none =>
      set B₀ := c0.data.regs regHp + 0; have hEn : layEnc enc (.opt L) none = [false] := by simp [layEnc]
      obtain ⟨gF, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) 1 0 o hhw (by omega) hRd
      rw [show fixBits 1 0 = [false] from rfl] at hF
      have hF0 := hF.monoPreB (Pre' := fun c => c = c0) (B' := fun _ => B₀) (fun _ h => h ▸ rdPre_of (hEn ▸ hpre))
        (fun _ _ h => by have hs := hpre.sR; have hr := hpre.Rhp; rw [hEn, List.length_singleton] at hs; rw [h]; unfold B₀; omega)
      set c1 := gF c0; obtain ⟨_, ⟨⟨hN, _, _, hRg⟩, _⟩, _⟩ := hF0.facts hpc rfl
      have hR1 : c1.data.regs rR = c0.data.regs rR := rd6_r hRg rR
      have hSt := st spec w M [.store rR rZ] _ hT (fun c => c = goto c1 (o + 16 + (5 + (A.len + 2)) + 2)) (fun _ => B₀)
        (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ h => h ▸ ⟨by simp [InstrTouchedBelow, hR1]; have := hpre.Rhp; omega, trivial⟩)
      have hIte := detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hSt
        (fun _ _ h => by subst h; simp [condHolds, c1, hN, (rd6_r hRg rZ).trans hpre.zero])
        (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)
      exact ⟨_, (detBT_seqC hF0 hIte (fun _ _ h _ => by rw [h])).mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩
  | some a =>
      set B₀ := c0.data.regs regHp + (2 + A.alloc a)
      obtain ⟨hPb, hr1⟩ := blockAt_app hE (by rfl : desOptArmP.length = 5)
      obtain ⟨hAc, hRb⟩ := blockAt_app hr1 (A.code_length _)
      obtain ⟨_, hA⟩ := hAT (spec := spec) M p (o + 16 + 1 + 5) a (by simpa [LayOK] using hl) hv hAc
      obtain ⟨gF, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) 1 1 o hhw (by omega) hRd
      rw [show fixBits 1 1 = [true] from rfl] at hF
      have hpre' : NDesPre w ([true] ++ layEnc enc L a) (2 + A.alloc a) c0 := by
        rw [show layEnc enc (.opt L) (some a) = [true] ++ layEnc enc L a by simp [layEnc]] at hpre; exact hpre
      have hRhp := hpre'.Rhp; have hfitH := hpre'.fitH; have hfitS := hpre'.fitS; have hsR := hpre'.sR
      simp only [List.length_append, List.length_singleton] at hsR hfitS hfitH
      have hF0 := hF.monoPreB (Pre' := fun c => c = c0) (B' := fun _ => B₀) (fun _ h => h ▸ rdPre_prefix hpre')
        (fun _ _ h => by
          have := Nat.div_le_div_right (c := w) (by omega : c0.data.regs rSB + 1 ≤ c0.data.regs rSB + (1 + (layEnc enc L a).length))
          rw [h]; unfold B₀; omega)
      set c1 := gF c0; obtain ⟨_, ⟨⟨hN, hSB1, hM1, hRg⟩, _⟩, _⟩ := hF0.facts hpc rfl
      change c1.data.mem = c0.data.mem at hM1
      have r1o : ∀ i, ¬ NScratch i → c1.data.regs i = c0.data.regs i := fun i hi => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi; exact hRg i h1 h2 h3 h4 h5 h6
      have h1Z := (r1o rZ (by decide)).trans hpre.zero; have h1ONE := (r1o rONE (by decide)).trans hpre.one
      have r1R := r1o rR (by decide); have r1Hp := r1o regHp (by decide)
      obtain ⟨mP, rPR, rPHp, rPo⟩ := desOptArmP_facts (goto c1 (o + 16 + 1)) h1ONE
      simp only [goto_data, hM1, r1R, r1Hp] at mP rPR rPHp rPo
      have hdiv2 : (c0.data.regs rSB + 1 + (layEnc enc L a).length) / w =
          (c0.data.regs rSB + (1 + (layEnc enc L a).length)) / w := by rw [Nat.add_assoc]
      have hpreA : NDesPre w (layEnc enc L a) (A.alloc a) (execs desOptArmP (goto c1 (o + 16 + 1))) :=
        ndesPre_step hhw hpre.one hpre.zero hpre.wr
          (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 hh]; exact r1o i hi)
          (by rw [rPo rSB (by decide) (by decide) (by decide), hSB1, List.length_singleton]
              exact bitsAt_frame hhw (fun x hx => by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
                (bitsAt_append.mp hpre'.bits).2)
          (by rw [rPo rSB (by decide) (by decide) (by decide), hSB1, rPR, List.length_singleton, Nat.add_assoc]; omega)
          (by rw [rPR, rPHp]; omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide), hSB1, List.length_singleton]; exact fits_mono hfitS (by omega))
          (by rw [rPHp]; exact fits_mono hfitH (by omega))
      obtain ⟨_, hArm⟩ := desArm_touched (B₀ := B₀) desOptArmP (goto c1 (o + 16 + 1)) rfl hPb hRb
        (hA.monoPreB (Pre' := fun c => NDesPre w (layEnc enc L a) (A.alloc a) c ∧ True) (fun _ h => h.1) (fun _ _ _ => le_rfl))
        (by simp +decide [desOptArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, r1Hp]
            exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩)
        (by simp +decide [desOptArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1ONE, r1R, r1Hp]
            exact ⟨by unfold B₀; omega, by unfold B₀; omega⟩)
        hpreA trivial (by rw [rPHp]; unfold B₀; omega) (by rw [rPR]; unfold B₀; omega) (by rw [rPR]; exact fits_mono hfitH (by omega))
      have hIte := detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hArm
        (fun _ _ h => by subst h; simp [condHolds, c1, hN, h1Z]) (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)
      exact ⟨_, (detBT_seqC hF0 hIte (fun _ _ h _ => by rw [h])).mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩

private theorem ndesSum_touched {t u : Ty S} {L1 : Lay t} {L2 : Lay u}
    {A : NDesI w enc L1} {B : NDesI w enc L2} (hAT : NDesTouched A) (hBT : NDesTouched B) :
    NDesTouched (ndesSum (rdAll w) A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨_, hFun⟩ := (ndesSum (rdAll w) A B).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o); obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desSumArmP rONE ++ (B.code (o + 16 + 1 + 7) ++ desRestoreR)).length = 7 + (B.len + 2) := by
    simp [desSumArmP, desRestoreR, B.code_length]; omega
  have hTl : (desSumArmP rZ ++ (A.code (o + 16 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length = 7 + (A.len + 2) := by
    simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, hTl] at hbr hj hT
  have mkArm : ∀ {tc : Ty S} {Lc : Lay tc} (C : NDesI w enc Lc) (armO : Nat) (tag : Bool) (val : tc.denote)
      (_ : NDesTouched C) (_ : LayOK enc Lc val) (_ : ValFitsW w enc tc val)
      (_ : BlockAt p armO (desSumArmP (if tag then rONE else rZ) ++ (C.code (armO + 7) ++ desRestoreR)))
      (_ : layEnc enc (.sum L1 L2) v = [tag] ++ layEnc enc Lc val) (_ : ndesSumAlloc A B v = 3 + C.alloc val)
      (_ : ndesSumTime A B v = (16 * 1 + 8) + ((7 + (C.time val + 2)) + 2))
      (_ : ∀ (c0 c1 : RAMCfg numRegs) (gArm : RAMCfg numRegs → RAMCfg numRegs),
        c1.data.regs rN = (if tag then 1 else 0) → c1.data.regs rZ = 0 →
        DetBT (spec := spec) w M p armO (7 + (C.len + 2)) (fun c => c = goto c1 armO) gArm
          (fun _ _ => True) (7 + (C.time val + 2)) (fun _ => c0.data.regs regHp + (3 + C.alloc val)) →
        ∃ gI, DetBT (spec := spec) w M p (o + 16) ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
          (fun c => c = c1) gI (fun _ _ => True) ((7 + (C.time val + 2)) + 2) (fun _ => c0.data.regs regHp + (3 + C.alloc val))),
      ∃ g, DetBT (spec := spec) w M p o (16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))))
        (NDesPre w (layEnc enc (.sum L1 L2) v) (ndesSumAlloc A B v)) g (fun _ _ => True) (ndesSumTime A B v)
        (fun c => c.data.regs regHp + ndesSumAlloc A B v) := by
    intro tc Lc C armO tag val hCT hlc hvc hArmB hEnc hAl hTm hIteWrap
    let reg := if tag then rONE else rZ
    obtain ⟨hPb, hr1⟩ := blockAt_app hArmB (by rfl : (desSumArmP reg).length = 7)
    obtain ⟨hCc, hRb⟩ := blockAt_app hr1 (C.code_length _)
    obtain ⟨_, hC⟩ := hCT (spec := spec) M p (armO + 7) val hlc hvc hCc
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    set B₀ := c0.data.regs regHp + (3 + C.alloc val)
    have hpre' : NDesPre w ([tag] ++ layEnc enc Lc val) (3 + C.alloc val) c0 := by rw [hEnc, hAl] at hpre; exact hpre
    obtain ⟨gF, hF⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) 1 (if tag then 1 else 0) o hpre'.wpos (by cases tag <;> decide) hRd
    rw [show fixBits 1 (if tag then 1 else 0) = [tag] by cases tag <;> rfl] at hF
    have hRhp := hpre'.Rhp; have hfitH := hpre'.fitH; have hfitS := hpre'.fitS; have hsR := hpre'.sR
    simp only [List.length_append, List.length_singleton] at hsR hfitS hfitH
    have hF0 := hF.monoPreB (Pre' := fun c => c = c0) (B' := fun _ => B₀) (fun _ h => h ▸ rdPre_prefix hpre')
      (fun _ _ h => by
        have := Nat.div_le_div_right (c := w) (by omega : c0.data.regs rSB + 1 ≤ c0.data.regs rSB + (1 + (layEnc enc Lc val).length))
        rw [h]; unfold B₀; omega)
    set c1 := gF c0; obtain ⟨_, ⟨⟨hN, hSB1, hM1, hRg⟩, _⟩, _⟩ := hF0.facts hpc rfl
    change c1.data.mem = c0.data.mem at hM1
    have r1o : ∀ i, ¬ NScratch i → c1.data.regs i = c0.data.regs i := fun i hi => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi; exact hRg i h1 h2 h3 h4 h5 h6
    have h1ONE := (r1o rONE (by decide)).trans hpre'.one; have r1R := r1o rR (by decide); have r1Hp := r1o regHp (by decide)
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts reg (by cases tag <;> simp [reg]) (goto c1 armO) h1ONE
    simp only [goto_data, hM1, r1R, r1Hp] at mP rPR rPHp rPo
    have hdiv2 : (c0.data.regs rSB + 1 + (layEnc enc Lc val).length) / w =
        (c0.data.regs rSB + (1 + (layEnc enc Lc val).length)) / w := by rw [Nat.add_assoc]
    have hpreC : NDesPre w (layEnc enc Lc val) (C.alloc val) (execs (desSumArmP reg) (goto c1 armO)) :=
      ndesPre_step hpre'.wpos hpre'.one hpre'.zero hpre'.wr
        (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh]; exact r1o i hi)
        (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide), hSB1, List.length_singleton]
            exact bitsAt_frame hpre'.wpos (fun x hx => by
              rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
              (bitsAt_append.mp hpre'.bits).2)
        (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide), hSB1, rPR, List.length_singleton, Nat.add_assoc]; omega)
        (by rw [rPR, rPHp]; omega)
        (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide), hSB1, List.length_singleton]; exact fits_mono hfitS (by omega))
        (by rw [rPHp]; exact fits_mono hfitH (by omega))
    obtain ⟨gArm, hArm⟩ := desArm_touched (B₀ := B₀) (desSumArmP reg) (goto c1 armO) rfl hPb hRb
      (hC.monoPreB (Pre' := fun c => NDesPre w (layEnc enc Lc val) (C.alloc val) c ∧ True) (fun _ h => h.1) (fun _ _ _ => le_rfl))
      (by cases tag <;> (simp +decide [reg, desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, r1Hp]
                         exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩))
      (by cases tag <;> (simp +decide [reg, desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1ONE, r1R, r1Hp]
                         exact ⟨by omega, by omega, by omega⟩))
      hpreC trivial (by rw [rPHp]; omega) (by rw [rPR]; omega) (by rw [rPR]; exact fits_mono hfitH (by omega))
    obtain ⟨_, hIte⟩ := hIteWrap c0 c1 gArm hN ((r1o rZ (by decide)).trans hpre'.zero) hArm
    exact ⟨_, (detBT_seqC hF0 hIte (fun _ _ h _ => by rw [h])).mono (fun _ h => h) (fun _ _ _ _ => trivial)
      (fun _ _ h => by subst h; rw [hAl]) (by rw [hTm])⟩
  have hBTch : ∃ g, DetBT (spec := spec) w M p o (ndesSum (rdAll w) A B).len
      (NDesPre w (layEnc enc (.sum L1 L2) v) ((ndesSum (rdAll w) A B).alloc v)) g
      (fun _ _ => True) ((ndesSum (rdAll w) A B).time v) (fun c => c.data.regs regHp + (ndesSum (rdAll w) A B).alloc v) := by
    cases v with
    | inl a =>
        exact mkArm A _ false a hAT (by simpa [LayOK] using hl) hv hT (by simp [layEnc]) rfl rfl
          (fun _ c1 _ r1N h1Z hArm => ⟨_, (detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hArm
            (fun _ _ h => by subst h; simp [condHolds, r1N, h1Z]) (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)).mono
            (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩)
    | inr b =>
        exact mkArm B _ true b hBT (by simpa [LayOK] using hl) hv hE (by simp [layEnc]) rfl rfl
          (fun _ c1 _ r1N h1Z hArm => ⟨_, (detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hArm
            (fun _ _ h => by subst h; simp [condHolds, r1N, h1Z]) (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)).mono
            (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩)
  exact ⟨_, detB_with_blockExitsTouched hFun hBTch.choose_spec.toBlockExitsTouched⟩

private theorem ndesList_touched {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hAT : NDesTouched A) :
    NDesTouched (ndesList (rdAll w) A) := by
  intro ι spec _ _ M p o l hl hv hc
  obtain ⟨_, hFun⟩ := (ndesList (rdAll w) A).ok (spec := spec) M p o l hl hv hc
  have hLenc : layEnc enc (.list L) l = layEncList enc L l := by simp [layEnc]
  have hLok : LayOKList enc L l := by simpa [LayOK] using hl
  obtain ⟨hP, hR1⟩ := blockAt_app hc (by rfl : nlPre.length = 9)
  obtain ⟨hRd0, hR2⟩ := blockAt_app hR1 (rdFix_length 1 _)
  obtain ⟨hbrB, hR3⟩ := blockAt_cons hR2
  obtain ⟨hB1, hR4⟩ := blockAt_app hR3 (by rfl : nlB1.length = 15)
  obtain ⟨hAc, hR5⟩ := blockAt_app hR4 (A.code_length _)
  obtain ⟨hB2, hR6⟩ := blockAt_app hR5 (by rfl : nlB2.length = 3)
  obtain ⟨hRd, hR7⟩ := blockAt_app hR6 (rdFix_length 1 _)
  obtain ⟨hJB, hE⟩ := blockAt_cons hR7
  have hbr : p[o + 9 + 16]? = some (.branch (.eq rN rZ) (o + 9 + 16 + (15 + (A.len + (3 + 16))) + 2)) := by
    have := hbrB 0 (by simp); simpa using this
  have hj : p[o + 9 + 16 + 1 + (15 + (A.len + (3 + 16)))]? = some (.jump (o + 9 + 16)) := by
    have := hJB 0 (by simp); rw [show o + 9 + 16 + 1 + 15 + A.len + 3 + 16 = o + 9 + 16 + 1 + (15 + (A.len + (3 + 16))) by omega] at this
    simpa using this
  have hE' : BlockAt p (o + 9 + 16 + (15 + (A.len + (3 + 16)) + 2)) nlB2 := by
    rw [show o + 9 + 16 + 1 + 15 + A.len + 3 + 16 + 1 = o + 9 + 16 + (15 + (A.len + (3 + 16)) + 2) by omega] at hE; exact hE
  refine des_point hFun (fun c0 hpc hpre => ?_)
  change NDesPre w (layEnc enc (.list L) l) (nlAlloc A l) c0 at hpre
  rw [hLenc] at hpre
  obtain ⟨hw, h1, hz, hwr, hbitsL, hsR, hDH, hfitS, hfitH⟩ := hpre
  set H := c0.data.regs regHp; set D := c0.data.regs rR; set S0 := c0.data.regs rSB; set B₀ := H + nlAlloc A l
  have hbs1 : 1 ≤ (layEncList enc L l).length := by rw [layEncList_head (enc := enc) (L := L) l]; simp
  have hD0 := st spec w M nlPre o hP (fun c => c = c0) (fun _ => B₀)
    (fun _ h => h ▸ nlPre_safe c0 h1 (fits_mono hfitH (by unfold B₀ nlAlloc H; omega)))
    (fun _ _ h => h ▸ by simp +decide [nlPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1]
                         repeat' apply And.intro; all_goals (unfold B₀ nlAlloc; omega))
  set cP := execs nlPre c0; obtain ⟨mP, rPR, rPHp, rPo⟩ := nlPre_facts c0 h1 hz
  have mPlow : ∀ x, x < D → cP.data.mem x = c0.data.mem x := fun _ _ => by
    rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have rPx : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → cP.data.regs i = c0.data.regs i :=
    fun i hi hh hR' => by obtain ⟨hX, hT, _, _, hN, _⟩ := nscr_ne hi; exact rPo i hR' hX hT hN hh
  have hb0 := hbitsL; rw [layEncList_head (enc := enc) (L := L) l] at hb0
  obtain ⟨hbF0, _⟩ := (bitsAt_append (xs := [!l.isEmpty]) (ys := _)).mp hb0
  have rPSB := rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdiv0 := Nat.div_le_div_right (c := w) (by dsimp only [S0]; omega : c0.data.regs rSB + 1 ≤ S0 + (layEncList enc L l).length)
  have hrd0 : RdPre w [!l.isEmpty] cP :=
    ⟨hw, (nscr3' rPx rONE).trans h1, (nscr3' rPx rZ).trans hz, (nscr3' rPx rWR).trans hwr,
     by rw [nscr3' rPx rC, rPSB]; exact bitsAt_frame hw (fun x hx => mPlow x (by simp only [List.length_singleton] at hx; dsimp only [D] at hsR ⊢; omega)) hbF0,
     by rw [nscr3' rPx rC, rPSB]; exact fits_mono hfitS (by simp only [List.length_singleton]; omega)⟩
  set b0 := !l.isEmpty
  obtain ⟨gF0, hF0raw⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) 1 (if b0 then 1 else 0) (o + 9) hw (by cases b0 <;> decide) hRd0
  rw [show fixBits 1 (if b0 then 1 else 0) = [b0] by cases b0 <;> rfl] at hF0raw
  have hDF0 := hF0raw.monoPreB (Pre' := fun c => c = cP) (B' := fun _ => B₀) (fun _ h => h ▸ hrd0)
    (fun _ _ h => by rw [h, nscr3' rPx rC, rPSB]; unfold B₀ nlAlloc H; dsimp only [D] at hsR hDH; omega)
  set c1 := gF0 cP; obtain ⟨_, ⟨⟨rFN, rFSB, mF, rFraw⟩, _⟩, _⟩ := hDF0.facts (by rw [execs_pc, hpc]; rfl) rfl
  have rFo : ∀ i, ¬ NScratch i → c1.data.regs i = cP.data.regs i := fun i hi => by
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := nscr_ne hi; exact rFraw i h1' h2' h3' h4' h5' h6'
  have hInv0 : nlInv A l H D S0 c0.data.regs c0.data.mem l.length c1 := by
    refine ⟨le_rfl, ?_⟩; rw [Nat.sub_self]
    exact ⟨Nat.zero_le _, by rw [rFN]; cases l <;> rfl, (rFo rR (by decide)).trans rPR,
      by rw [rFo regHp (by decide), rPHp, nhp_zero], by rw [rFSB, rPSB]; simp [encPre]; rfl,
      fun i hi hh hR' => (rFo i hi).trans (rPx i hi hh hR'),
      by rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
      by rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
      by rw [mF, mP, Function.update_of_ne (by omega), Function.update_self], by rw [mF, mP, Function.update_self]; rfl,
      fun h => absurd h (Nat.lt_irrefl 0), fun _ hi => absurd hi (by omega), fun _ _ hi => absurd hi (by omega),
      fun _ ha hout => by rw [nhp_zero] at hout; rw [mF, mP, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne ha]⟩
  have hBody : ∀ k, ∃ gB, DetBT (spec := spec) w M p (o + 9 + 16 + 1) (15 + (A.len + (3 + 16)))
      (nlInv A l H D S0 c0.data.regs c0.data.mem (k + 1)) gB
      (fun _ => nlInv A l H D S0 c0.data.regs c0.data.mem k) (tBL A.time l k) (fun _ => B₀) := by
    intro k; by_cases hk : k + 1 ≤ l.length; swap
    · exact detBT_vac_of (fun _ h => hk h.1)
    refine detBT_point _ _ _ (fun c hpcC hinv => ?_)
    set j := l.length - (k + 1); have hj' : j < l.length := by omega
    have hinvJ : nlInvJ A l H D S0 c0.data.regs c0.data.mem j c := hinv.2
    have hinvJ' := hinvJ
    obtain ⟨_, _, rRc, hpc_, sbc, regc, _, mH, _, mP', _, _, _, memc⟩ := hinvJ'
    have cONE : c.data.regs rONE = 1 := (nscr3' regc rONE).trans h1
    have hsucc := nhp_succ A l H j hj'; have hge := nhp_ge A l H j; have hle := nhp_le A l H (j + 1)
    have hgei := nhp_ge_idx A l H j (by omega); have hpb := nprev_bounds A l H j (by omega)
    have hPne : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by rw [rRc, mP']; omega
    have hB1D := st spec w M nlB1 _ hB1 (fun x => x = c) (fun _ => B₀)
      (fun _ h => h ▸ nlB1_safe c cONE hPne (by rw [hpc_]; exact fits_mono hfitH (by omega))
        (by rw [rRc, hpc_]; omega) (by rw [rRc, mH, hpc_]; omega))
      (fun _ _ h => h ▸ by
        simp +decide [nlB1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          Function.update_of_ne, cONE, rRc, hpc_, mP', mH, show H ≠ H + 1 + 1 + 1 by omega, show H ≠ nprev A l H j by omega]
        repeat' apply And.intro; all_goals (unfold B₀; omega))
    set cA0 := execs nlB1 c; obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hPne
    rw [rRc, mP', mH, hpc_] at m1; rw [hpc_] at r1R r1Hp
    have hFull : layEncList enc L l = (encPre enc L (l.take j) ++ [true]) ++ (layEnc enc L l[j] ++ layEncList enc L (l.drop (j + 1))) := by
      rw [layEncList_split (enc := enc) (L := L) l j, List.drop_eq_getElem_cons hj', layEncList_cons]; simp [List.append_assoc]
    have hlenFull := congrArg List.length hFull; simp only [List.length_append, List.length_singleton] at hlenFull
    have hTailBits : BitsAt w c0.data.mem (c0.data.regs rC) (S0 + (encPre enc L (l.take j)).length + 1)
        (layEnc enc L l[j] ++ layEncList enc L (l.drop (j + 1))) := by
      have hba := hbitsL; rw [hFull] at hba; simpa [List.length_append, Nat.add_assoc] using (bitsAt_append.mp hba).2
    have hm1Low : ∀ x, x < D → cA0.data.mem x = c0.data.mem x := fun x _ => by
      rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), memc x (by omega) (Or.inl (by omega))]
    have r1SB := (r1o rSB (by decide) (by decide) (by decide) (by decide)).trans sbc
    have hdivJ := Nat.div_le_div_right (c := w) (by omega : S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length ≤ S0 + (layEncList enc L l).length)
    have hpreA : NDesPre w (layEnc enc L l[j]) (A.alloc l[j]) cA0 := ndesPre_step hw h1 hz hwr
      (fun i hi hR' hh => by obtain ⟨_, hT', _, _, hN', _⟩ := nscr_ne hi; rw [r1o i hR' hT' hN' hh, regc i hi hh hR'])
      (by rw [r1SB]; exact bitsAt_frame hw (fun x hx => hm1Low x (by omega)) (bitsAt_append.mp hTailBits).1)
      (by rw [r1SB, r1R]; omega) (by rw [r1R, r1Hp]; omega) (by rw [r1SB]; exact fits_mono hfitS (by omega))
      (by rw [r1Hp]; exact fits_mono hfitH (by omega))
    obtain ⟨gA, hAD⟩ := hAT (spec := spec) M p (o + 9 + 16 + 1 + 15) l[j] (layOKList_get hLok j hj') (hv.2 l[j] (List.getElem_mem hj')) hAc
    have hAD' := hAD.monoPreB (Pre' := fun x => x = cA0) (B' := fun _ => B₀) (fun _ h => h ▸ hpreA) (fun _ _ h => by subst h; rw [r1Hp]; unfold B₀; omega)
    set cA1 := gA cA0; obtain ⟨_, ⟨hpostA, _⟩, _⟩ := hAD'.facts (by rw [execs_pc, hpcC]; rfl) rfl
    have hA1R : cA1.data.regs rR = nhp A l H j := (nscr2 hpostA.2.2.2.2 rR).trans r1R
    have hA1ONE : cA1.data.regs rONE = 1 := ((nscr2 hpostA.2.2.2.2 rONE).trans (r1o rONE (by decide) (by decide) (by decide) (by decide))).trans cONE
    have hB2D := st spec w M nlB2 _ hB2 (fun x => x = cA1) (fun _ => B₀)
      (fun _ h => h ▸ nlB2_safe cA1 hA1ONE (by rw [hA1R]; exact fits_mono hfitH (by omega)))
      (fun _ _ h => h ▸ by simp +decide [nlB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hA1ONE, hA1R]; unfold B₀; omega)
    set cB2 := execs nlB2 cA1; obtain ⟨mB2, _, rB2o⟩ := nlB2_facts cA1 hA1ONE
    set bN := !(l.drop (j + 1)).isEmpty
    have hnextEq : (if j + 1 = l.length then 0 else 1) = if bN then 1 else 0 := by
      show (if j + 1 = l.length then 0 else 1) = if !(l.drop (j + 1)).isEmpty then 1 else 0
      cases hd : l.drop (j + 1) with
      | nil => have := List.drop_eq_nil_iff.1 hd; simp [show j + 1 = l.length by omega]
      | cons _ _ =>
          have hne : j + 1 ≠ l.length := fun heq => by rw [heq, List.drop_length] at hd; cases hd
          simp [hne]
    have hTail2 := (bitsAt_append.mp hTailBits).2; rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))] at hTail2
    obtain ⟨hbNext, _⟩ := (bitsAt_append (xs := [bN]) (ys := _)).mp hTail2
    have hB2C : cB2.data.regs rC = c0.data.regs rC := by
      rw [rB2o rC (by decide) (by decide), nscr2 hpostA.2.2.2.2 rC, r1o rC (by decide) (by decide) (by decide) (by decide), nscr3' regc rC]
    have hB2SB : cB2.data.regs rSB = S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length := by
      rw [rB2o rSB (by decide) (by decide), hpostA.2.1, r1SB]
    have h1d : 1 ≤ (layEncList enc L (l.drop (j + 1))).length := by rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))]; simp
    have hdivN := Nat.div_le_div_right (c := w) (by omega : S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length + 1 ≤ S0 + (layEncList enc L l).length)
    have hrdNext : RdPre w [bN] cB2 :=
      ⟨hw, by rw [rB2o rONE (by decide) (by decide), hA1ONE],
       by rw [rB2o rZ (by decide) (by decide), nscr2 hpostA.2.2.2.2 rZ, r1o rZ (by decide) (by decide) (by decide) (by decide), (nscr3' regc rZ).trans hz],
       by rw [rB2o rWR (by decide) (by decide), nscr2 hpostA.2.2.2.2 rWR, r1o rWR (by decide) (by decide) (by decide) (by decide), (nscr3' regc rWR).trans hwr],
       by rw [hB2C, hB2SB]; exact bitsAt_frame hw (fun x hx => by
            simp only [List.length_singleton] at hx
            rw [mB2, hpostA.2.2.2.1 x (by rw [r1R]; omega) (Or.inl (by rw [r1Hp]; omega)), hm1Low x (by omega)]) hbNext,
       by rw [hB2C, hB2SB]; exact fits_mono hfitS (by simp only [List.length_singleton]; omega)⟩
    obtain ⟨gFN, hFNraw⟩ := rdFix_detBT (spec := spec) (w := w) (M := M) (p := p) 1 (if bN then 1 else 0)
      (o + 9 + 16 + 1 + 15 + A.len + 3) hw (by cases bN <;> decide) hRd
    rw [show fixBits 1 (if bN then 1 else 0) = [bN] by cases bN <;> rfl] at hFNraw
    have hDFN := hFNraw.monoPreB (Pre' := fun x => x = cB2) (B' := fun _ => B₀) (fun _ h => h ▸ hrdNext)
      (fun _ _ h => by rw [h, hB2C, hB2SB]; unfold B₀ nlAlloc; omega)
    have h14 := detBT_seqC hB1D (detBT_seqC hAD' (detBT_seqC hB2D hDFN (fun _ _ h _ => by rw [h]))
      (fun _ _ h _ => by rw [h])) (fun _ _ h _ => by rw [h])
    have hrev : (l.reverse[k]?.map A.time).getD 0 = A.time l[j] := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]; simp only [Option.map_some, Option.getD_some]; congr 2; omega
    have hL1 : nlB1.length = 15 := rfl; have hL2 : nlB2.length = 3 := rfl
    refine ⟨_, h14.mono (fun _ h => h) (fun x _ hx ⟨_, _, _, hqFN⟩ => ?_) (fun _ _ _ => le_rfl)
      (by simp only [tBL, hL1, hL2, hrev]; omega)⟩
    subst hx; refine ⟨by omega, ?_⟩; rw [show l.length - k = j + 1 by omega]
    exact nlInv_step A l H D S0 c0.data.regs c0.data.mem j hj' x cA1 (gFN cB2) h1 hDH hinvJ
      hpostA (by rw [hqFN.1, ← hnextEq]) (by simpa using hqFN.2.1) hqFN.2.2.1
      (fun i hi => by obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := nscr_ne hi; exact hqFN.2.2.2 i h1' h2' h3' h4' h5' h6')
  obtain ⟨_, hL⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (tBL A.time l) (.eq rN rZ)
    (nlInv A l H D S0 c0.data.regs c0.data.mem) (fun c => l.length - c.data.mem H) hbr hj (fun _ _ _ h => h)
    (fun _ _ ⟨_, _, hN, _, _, _, hregs, _⟩ => by simp [condHolds, hN, (nscr3' hregs rZ).trans hz])
    (fun k _ _ ⟨hk, _, hN, _, _, _, hregs, _⟩ => by simp [condHolds, hN, show l.length - (k + 1) ≠ l.length by omega, (nscr3' hregs rZ).trans hz])
    (fun _ _ ⟨hk, _, _, _, _, _, _, _, hH, _⟩ => by simp only [hH]; omega) hBody l.length
  have hEp := st spec w M nlB2 _ hE' (nlInv A l H D S0 c0.data.regs c0.data.mem 0) (fun _ => B₀)
    (fun c ⟨_, _, _, hRr, _, _, hregs, _⟩ => nlB2_safe c ((nscr3' hregs rONE).trans h1) (by rw [hRr]; exact fits_mono hfitH (by omega)))
    (fun _ _ ⟨_, _, _, hRr, _, _, hregs, _⟩ => by
      simp +decide [nlB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, (nscr3' hregs rONE).trans h1, hRr]
      unfold B₀ nlAlloc; omega)
  have hAll := detBT_seqC hD0 (detBT_seqC hDF0 (detBT_seqC hL hEp (fun _ _ _ h => h)) (fun _ _ h _ => by rw [h]; exact hInv0))
    (fun _ _ h _ => by rw [h])
  have hLp : nlPre.length = 9 := rfl; have hL2 : nlB2.length = 3 := rfl
  exact ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl)
    (by rw [hLp, hL2, loopT_tBL]; dsimp only [ndesList, ndesListTime]; omega)⟩

private theorem ntagOne_touched {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hAT : NDesTouched A) :
    NTagTouched (ntagOne A) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨g, hg⟩ := hAT (spec := spec) M p o v (tagOK_one hl) hv hc
  rw [tagPay_one]; exact ⟨g, hg.monoPreB (fun _ h => h.1) (fun _ _ _ => le_rfl)⟩

private theorem ntagCons_touched {t u : Ty S} {L : Lay t} {T : TagLay u}
    {A : NDesI w enc L} {B : NTagI w enc T} (hAT : NDesTouched A) (hBT : NTagTouched B) :
    NTagTouched (ntagCons A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨_, hFun⟩ := (ntagCons A B).ok (spec := spec) M p o v hl hv hc
  change BlockAt p o (ntagConsCode A B o) at hc; unfold ntagConsCode at hc
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hc
  have hEl : (ntagP ++ (B.code (o + 1 + 8) ++ desRestoreR)).length = 8 + (B.len + 2) := by
    simp [ntagP, desSumArmP, desRestoreR, B.code_length]; omega
  have hTl : (desSumArmP rZ ++ (A.code (o + (8 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length = 7 + (A.len + 2) := by
    simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, hTl] at hbr hj hT
  refine des_point hFun (fun c0 _ ⟨hpre, hD0, hfD⟩ => ?_)
  have hRhp := hpre.Rhp; have hfitH := hpre.fitH; have h1ONE := hpre.one; have h1Z := hpre.zero; have hsR := hpre.sR
  cases v with
  | inl a =>
      rw [tagPay_inl] at hpre hfitH hsR; rw [idx_inl] at hD0 hfD; dsimp only [ntagCons, ntagConsAlloc] at hfitH
      set B₀ := c0.data.regs regHp + (1 + 2 + A.alloc a)
      obtain ⟨hPb, hr1⟩ := blockAt_app hT (by rfl : (desSumArmP rZ).length = 7)
      obtain ⟨hAc, hRb⟩ := blockAt_app hr1 (A.code_length _)
      obtain ⟨_, hA⟩ := hAT (spec := spec) M p _ a (tagOK_inl hl) hv hAc
      obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rZ (Or.inl rfl) (goto c0 _) h1ONE
      simp only [goto_data, h1Z] at mP rPR rPHp rPo
      have hpreA : NDesPre w (layEnc enc L a) (A.alloc a) (execs (desSumArmP rZ) (goto c0 _)) :=
        ndesPre_step hpre.wpos h1ONE h1Z hpre.wr
          (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]
              exact bitsAt_frame hpre.wpos (fun x hx => by
                rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) hpre.bits)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide), rPR]; omega) (by rw [rPR, rPHp]; omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact hpre.fitS) (by rw [rPHp]; exact fits_mono hfitH (by omega))
      obtain ⟨_, hArm⟩ := desArm_touched (B₀ := B₀) (desSumArmP rZ) (goto c0 _) rfl hPb hRb
        (hA.monoPreB (Pre' := fun c => NDesPre w (layEnc enc L a) (A.alloc a) c ∧ True) (fun _ h => h.1) (fun _ _ _ => le_rfl))
        (by simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE]
            exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩)
        (by simp +decide [desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1ONE]
            exact ⟨by omega, by omega, by omega⟩)
        hpreA trivial (by rw [rPHp]; omega) (by rw [rPR]; omega) (by rw [rPR]; exact fits_mono hfitH (by omega))
      have hIte := detBT_ite_true (.eq rD rZ) (Pre := fun c => c = c0) hbr hj hArm
        (fun _ _ h => by subst h; simp [condHolds, hD0, h1Z]) (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)
      exact ⟨_, hIte.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩
  | inr b =>
      rw [tagPay_inr] at hpre hfitH hsR; rw [idx_inr] at hD0 hfD; dsimp only [ntagCons, ntagConsAlloc] at hfitH
      set B₀ := c0.data.regs regHp + (1 + 2 + B.alloc b)
      obtain ⟨hPb, hr1⟩ := blockAt_app hE (by rfl : ntagP.length = 8)
      obtain ⟨hBc, hRb⟩ := blockAt_app hr1 (B.code_length _)
      obtain ⟨_, hB⟩ := hBT (spec := spec) M p _ b (tagOK_inr hl) hv hBc
      obtain ⟨mP, rPR, rPHp, rPD, rPo⟩ := ntagP_facts (goto c0 (o + 1)) h1ONE
      simp only [goto_data] at mP rPR rPHp rPD rPo
      have hpreB : NDesPre w (tagPay enc T b) (B.alloc b) (execs ntagP (goto c0 (o + 1))) :=
        ndesPre_step hpre.wpos h1ONE h1Z hpre.wr
          (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh (nscr_ne hi).2.2.2.1)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
              exact bitsAt_frame hpre.wpos (fun x hx => by
                rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) hpre.bits)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide), rPR]; omega) (by rw [rPR, rPHp]; omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpre.fitS)
          (by rw [rPHp]; exact fits_mono hfitH (by omega))
      obtain ⟨_, hArm⟩ := desArm_touched (B₀ := B₀) (Q := fun c => c.data.regs rD = T.idx b ∧ Fits w (T.idx b))
        ntagP (goto c0 (o + 1)) rfl hPb hRb hB
        (by simp +decide [ntagP, desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, hD0]
            exact ⟨fits_mono hfD (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩)
        (by simp +decide [ntagP, desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1ONE]
            exact ⟨by omega, by omega, by omega⟩)
        hpreB ⟨by rw [rPD, hD0]; rfl, fits_mono hfD (by omega)⟩ (by rw [rPHp]; omega) (by rw [rPR]; omega)
        (by rw [rPR]; exact fits_mono hfitH (by omega))
      have hIte := detBT_ite_false (.eq rD rZ) (Pre := fun c => c = c0) hbr hj hArm
        (fun _ _ h => by subst h; simp [condHolds, hD0, h1Z]) (fun _ _ h => by rw [h]) (fun _ _ _ => le_rfl)
      exact ⟨_, hIte.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ h => h ▸ le_rfl) le_rfl⟩

private theorem ndesTag_touched {t : Ty S} {T : TagLay t} {B : NTagI w enc T}
    (hBT : NTagTouched B) (hdep : TagLay.depth T < 2 ^ w) :
    NDesTouched (ndesTag (rdAll w) B hdep) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨gAll, hFun⟩ := (ndesTag (rdAll w) B hdep).ok (spec := spec) M p o v hl hv hc
  obtain ⟨hRd, hr1⟩ := blockAt_app hc (rdNat_length o); obtain ⟨hCp, hBc⟩ := blockAt_cons hr1
  obtain ⟨_, hB⟩ := hBT (spec := spec) M p (o + 48 + 1) v (layOK_tag hl) hv hBc
  obtain ⟨gN, hN⟩ := rdNat_detBT (spec := spec) (w := w) (M := M) (p := p) (T.idx v) o hRd
  have hidx : T.idx v < 2 ^ w := lt_of_le_of_lt (idx_le_depth T v) hdep
  rw [Nat.min_eq_left (Nat.le_sub_one_of_lt hidx)] at hN
  have hN' := hN.mono (Pre' := NDesPre w (layEnc enc (.tag T) v) (B.alloc v))
    (Q' := fun c c' => NDesPre w (BitCodec.encode (T.idx v) ++ tagPay enc T v) (B.alloc v) c ∧
      RdPost (BitCodec.encode (T.idx v)) (T.idx v) c c') (B' := fun c => c.data.regs regHp + B.alloc v)
    (fun _ h => rdPre_prefix (by simpa [layEnc_tag] using h)) (fun _ _ h hq => ⟨by simpa [layEnc_tag] using h, hq⟩)
    (fun c _ h => by
      have h1 := h.sR; have h2 := h.Rhp; simp only [layEnc_tag, List.length_append] at h1
      have := Nat.div_le_div_right (c := w) (by omega : c.data.regs rSB + (BitCodec.encode (T.idx v)).length ≤
        c.data.regs rSB + ((BitCodec.encode (T.idx v)).length + (tagPay enc T v).length))
      omega) le_rfl
  have hCpD := nm spec w M [.copy rD rN] (o + 48) hCp rfl (fun _ => True) (fun _ => 0) (fun _ _ => by simp [SafeAll, Safe])
  have hNC := detBT_seq hN' hCpD (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)
  have hAll := detBT_seq hNC hB
    (fun c _ _ ⟨⟨hpre, hNv, hSB, hM, hRg⟩, _⟩ => by
      have r2o : ∀ i, ¬ NScratch i → (execs [.copy rD rN] (gN c)).data.regs i = c.data.regs i :=
        fun i hi => by obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi; simp [exec, h4, hRg i h1 h2 h3 h4 h5 h6]
      have hSB2 : (execs [.copy rD rN] (gN c)).data.regs rSB = c.data.regs rSB + (BitCodec.encode (T.idx v)).length := by simp [exec, hSB]
      obtain ⟨hw, h1, hz, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
      simp only [List.length_append] at hsR hfitS hfitH
      exact ⟨⟨hw, (r2o rONE (by decide)).trans h1, (r2o rZ (by decide)).trans hz, (r2o rWR (by decide)).trans hwr,
        by rw [show (execs [.copy rD rN] (gN c)).data.mem = c.data.mem by simp [exec, hM], r2o rC (by decide), hSB2]
           exact (bitsAt_append.mp hbits).2,
        by rw [r2o rC (by decide), r2o rR (by decide), hSB2, Nat.add_assoc]; exact hsR,
        by rw [r2o rR (by decide), r2o regHp (by decide)]; exact hRhp,
        by rw [r2o rC (by decide), hSB2]; exact fits_mono hfitS (by omega),
        by rw [r2o regHp (by decide)]; exact fits_mono hfitH (by omega)⟩, by simp [exec, hNv], hidx⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨⟨_, hq⟩, _⟩ => by
      have hhp : (execs [.copy rD rN] (gN c)).data.regs regHp = c.data.regs regHp := by
        simp only [execs, exec, MainSecurity.RAMData.set, Function.update_of_ne (by decide : regHp ≠ rD)]
        exact rd6_r hq.2.2.2 regHp
      rw [hhp])
  exact ⟨gAll, detB_with_blockExitsTouched hFun hAll.toBlockExitsTouched⟩

/-! ### 2.2 ONE Mutual Induction for ALL Deserializer Layouts (`ndes_touched`) -/

mutual

/-- **Unified touched-address soundness for ALL `Lay` constructors (including `.list`)!** -/
theorem ndes_touched (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L), NDesTouched (ndes w enc hw L hL)
  | _, .unit, _ => ndesUnit_touched
  | _, .bool, _ => ndesBool_touched hw
  | _, .nat, _ => ndesNat_touched
  | _, .natFix k, h => ndesFix_touched k h
  | _, .base b fr, _ => ndesBase_touched b fr
  | _, .opt L, h => ndesOpt_touched (ndes_touched hw L h)
  | _, .sum L M, h => ndesSum_touched (ndes_touched hw L h.1) (ndes_touched hw M h.2)
  | _, .prod L M, h => ndesProd_touched (ndes_touched hw L h.1) (ndes_touched hw M h.2)
  | _, .list L, h => ndesList_touched (ndes_touched hw L h)
  | _, .tag T, h => ndesTag_touched (ntag_touched hw T h.2) h.1

/-- Unified touched-address soundness for `TagLay`. -/
theorem ntag_touched (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T), NTagTouched (ntag w enc hw T hT)
  | _, .one L, h => ntagOne_touched (ndes_touched hw L h)
  | _, .cons L T, h => ntagCons_touched (ndes_touched hw L h.1) (ntag_touched hw T h.2)

end

/-! ### 2.3 Tight Per-Bit Slope Bound for List-Free Schemas -/

mutual

/-- Tight deserializer cost bound (`alloc + time ≤ desSlope * |encode v| + desConst`) for list-free `WireSchema`. -/
theorem compileDesNode_slope_cost (hw : 0 < w) :
    ∀ {t : Ty S} (s : WireSchema S t) (hW : s.WF w) (_hNL : s.noList = true) (v : t.denote),
      (compileDesNode w enc hw s hW).alloc v + (compileDesNode w enc hw s hW).time v ≤
        s.desSlope * (s.encode enc v).length + s.desConst
  | _, .unit, _, _, _ => by simp [compileDesNode, WireSchema.toLay, ndes, ndesUnit, WireSchema.desConst]
  | _, .bool, _, _, _ => by simp [compileDesNode, WireSchema.toLay, ndes, ndesBool, WireSchema.desConst]
  | _, .nat, _, _, _ => by simp only [compileDesNode, WireSchema.toLay, ndes, ndesNat, WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, rdNatT]; omega
  | _, .fixed k, _, _, _ => by simp only [compileDesNode, WireSchema.toLay, ndes, ndesFix, WireSchema.desSlope, WireSchema.desConst]; omega
  | _, .bytes b, _, _, v | _, .blob b _, _, _, v => by
      have := wordsFor_le_self w (enc b v).length
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesBase, WireSchema.desSlope, WireSchema.desConst, WireSchema.encode]; omega
  | _, .prod A B, hW, hNL, v => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hNL
      have ih1 := compileDesNode_slope_cost hw A hW.1 h1 v.1; have ih2 := compileDesNode_slope_cost hw B hW.2 h2 v.2
      have := le_max_left A.desSlope B.desSlope; have := le_max_right A.desSlope B.desSlope
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesProd, WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, List.length_append] at ih1 ih2 ⊢; nlinarith
  | _, .opt A, _, _, none => by simp only [compileDesNode, WireSchema.toLay, ndes, ndesOpt, ndesOptAlloc, ndesOptTime, WireSchema.desConst]; omega
  | _, .opt A, hW, hNL, some a => by
      have ih := compileDesNode_slope_cost hw A hW hNL a
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesOpt, ndesOptAlloc, ndesOptTime, WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, List.length_cons] at ih ⊢; nlinarith
  | _, .sum A B, hW, hNL, .inl a => by
      have ih := compileDesNode_slope_cost hw A hW.1 (Bool.and_eq_true_iff.1 hNL).1 a
      have := le_max_left A.desSlope B.desSlope; have := le_max_left A.desConst B.desConst
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesSum, ndesSumAlloc, ndesSumTime, WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, List.length_cons] at ih ⊢; nlinarith
  | _, .sum A B, hW, hNL, .inr b => by
      have ih := compileDesNode_slope_cost hw B hW.2 (Bool.and_eq_true_iff.1 hNL).2 b
      have := le_max_right A.desSlope B.desSlope; have := le_max_right A.desConst B.desConst
      simp only [compileDesNode, WireSchema.toLay, ndes, ndesSum, ndesSumAlloc, ndesSumTime, WireSchema.desSlope, WireSchema.desConst, WireSchema.encode, List.length_cons] at ih ⊢; nlinarith
  | _, .list _, _, hNL, _ => Bool.noConfusion hNL
  | _, .tagged T, hW, hNL, v => by
      have ih := compileTagDesNode_slope_cost hw T hW.2 hNL v
      have := le_max_left 33 T.desSlope; have := le_max_right 33 T.desSlope
      simp only [compileDesNode, compileTagDesNode, WireSchema.toLay, ndes, ndesTag, WireSchema.desSlope,
        WireSchema.desConst, WireSchema.encode, rdNatT, List.length_append, (T.idx_eq_toLay v).symm] at ih ⊢; nlinarith

/-- Tight deserializer cost bound for list-free `TagSchema`. -/
theorem compileTagDesNode_slope_cost (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagSchema S t) (hW : T.WF w) (_hNL : T.noList = true) (v : t.denote),
      (compileTagDesNode w enc hw T hW).alloc v + (compileTagDesNode w enc hw T hW).time v ≤
        T.desSlope * (T.encodePay enc v).length + T.desConst
  | _, .one A, hW, hNL, v => compileDesNode_slope_cost hw A hW hNL v
  | _, .cons A T, hW, hNL, .inl a => by
      have ih := compileDesNode_slope_cost hw A hW.1 (Bool.and_eq_true_iff.1 hNL).1 a
      have := le_max_left A.desSlope T.desSlope; have := le_max_left A.desConst T.desConst
      simp only [compileTagDesNode, compileDesNode, TagSchema.toLay, ntag, ntagCons, ntagConsAlloc, ntagConsTime,
        TagSchema.desSlope, TagSchema.desConst, TagSchema.encodePay] at ih ⊢; nlinarith
  | _, .cons A T, hW, hNL, .inr b => by
      have ih := compileTagDesNode_slope_cost hw T hW.2 (Bool.and_eq_true_iff.1 hNL).2 b
      have := le_max_right A.desSlope T.desSlope; have := le_max_right A.desConst T.desConst
      simp only [compileTagDesNode, TagSchema.toLay, ntag, ntagCons, ntagConsAlloc, ntagConsTime,
        TagSchema.desSlope, TagSchema.desConst, TagSchema.encodePay] at ih ⊢; nlinarith

end

/-! ### 2.4 Block-Level Deserializer Contracts (`nw_desFOKNT`) -/

private theorem allNoMem_nwP (w : Nat) (inp off : Fin numRegs) : allNoMem (nwP w inp off) = true := rfl

/-- Wrapped native deserializer block `nwCode D inp off dstR` satisfies `DesFOKNT`. -/
theorem nw_desFOKNT {t : Ty S} {L : Lay t} (D : NDesI w enc L) (hDT : NDesTouched D) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      D.alloc v + D.time v + bs.length + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (nwCode D inp off dstR o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In := by
  refine ⟨nw_desFOKN D hw M p o hb inp off inLen dstR Keep tD In hr hdH hKeep hIn hc, ?_⟩
  intro pre bs v hv; obtain ⟨rfl, hl, hvf, hbd⟩ := hIn bs v hv
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 8))
  rw [show o + 8 + D.len = o + (8 + D.len) by omega] at hbL
  obtain ⟨_, hD⟩ := hDT (spec := spec) M p (o + 8) v hl hvf hbD
  have hP := nm spec w M (nwP w inp off) o hbP (allNoMem_nwP w inp off)
    (DesFPreN w hb inp off inLen (tD (layEnc enc L v).length) pre (layEnc enc L v))
    (fun c => c.data.regs regHp + tD (layEnc enc L v).length)
    (fun c ⟨hoff, _, _, hin, _, _, hfit⟩ => by
      rw [packBits_length hw, List.length_append] at hin
      have := div_le_wordsFor (w := w) (pre.length + (layEnc enc L v).length)
      have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length (layEnc enc L v).length)
      exact nwP_safe hw hr c (fits_mono hfit (by rw [hoff]; omega)) (fits_mono hfit (by omega)))
  have hL := st spec w M [.load dstR rR] _ hbL (fun _ => True) (fun c => c.data.regs rR + 1)
    (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ => ⟨by simp [InstrTouchedBelow], trivial⟩)
  have h1 := detBT_seq hP hD
    (fun c _ ⟨hoff, _, hW, hin, _, _, hfit⟩ _ => by
      obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, _⟩ := nwP_facts (w := w) hr c
      rw [packBits_length hw, List.length_append] at hin
      have := div_le_wordsFor (w := w) (pre.length + (layEnc enc L v).length)
      have := div_split hw pre.length (layEnc enc L v).length
      have := Nat.mod_lt pre.length hw
      have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length (layEnc enc L v).length)
      rw [hoff] at rC1 rSB1
      exact ⟨hw, rONE1, rZ1, rWR1, by rw [m1, rC1, rSB1]; exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW),
        by rw [rC1, rSB1, rR1]; omega, by rw [rR1, rHp1]; omega,
        by rw [rC1, rSB1]; exact fits_mono hfit (by omega), by rw [rHp1]; exact fits_mono hfit (by omega)⟩)
    (fun _ _ _ => le_rfl) (fun c _ _ _ => by rw [(nwP_facts (w := w) hr c).2.2.2.2.2.2.2.1]; omega)
  exact (detBT_seq h1 hL (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (fun c _ _ ⟨_, hpost⟩ => by
    rw [nscr2 hpost.2.2.2.2 rR, (nwP_facts (w := w) hr c).2.2.2.2.2.2.1]; omega)).toBlockExitsTouched

end DesCombTouched
end DesSound

/-! ## §3. Unified Bidirectional `CodecBundle` -/

section Bundle

variable {S : Sig}

/-- **Bidirectional certified wire-codec bundle** tying together a `BaseCodec S` and well-formed `WireSchema S t`. -/
structure CodecBundle (bc : BaseCodec S) (w : Nat) {t : Ty S} (s : WireSchema S t) : Prop where
  hw : 0 < w
  hW : s.WF w

namespace CodecBundle

variable {bc : BaseCodec S} {w : Nat} {t : Ty S} {s : WireSchema S t}

/-- Build a `CodecBundle` directly from the computable word-size lower bound `s.wordBits ≤ w`. -/
theorem ofWordBits (hw : 0 < w) (hwb : s.wordBits ≤ w) : CodecBundle bc w s :=
  ⟨hw, s.wf_of_wordBits_le hwb⟩

/-- Zero-stack `NSerIT` serializer node for list-free schemas (`s.noList = true`). -/
@[expose] def toNSerIT (B : CodecBundle bc w s) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (hNL : s.noList = true) (hV : ∀ v, s.Valid bc.enc v) (π : List Bool) :
    NSerIT w bc.enc lenR t π :=
  compileSer_nserIT h13 s B.hW hNL hV π

end CodecBundle
end Bundle

end Computational.Proofs.WordRAM.Compile.CodecSchema.Sound
