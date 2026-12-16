/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import Fig8ExtCode types and builders appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sharedWF_fs, sharedWF_f8, fsAnsCap, and fig8AnsCap appear in public signatures
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Challenger `QueryCode`s and native `RedCode` for `Fig8Slice` (`Session/Fig8ChallCodecs`)

**Not trusted.** Provides the challenger query codecs and `ValFitsW`-relativized answer predicates
for `fsaeadHeaderIface` (`FsG`) and `fig8SmIface` (`Fig8G`), discharging `ChalTargetPrimOK`,
closed `QueryCodeOKOn`, and closed `RedGenOK1` under `RAMMacros.none`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMProgram natToBits packBits wordsFor writeWords)
open ReductionDsl (BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec Iface Ops PlainT PtT
  SMTag SMTagDF Sig Ty atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT fig8CtOfV fig8CtT
  fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV
  fsSendStT fsaeadHeaderIface lctOfV lctT lpubOfV lpubT smRrDec smRrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encodeRawBits)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.Compose (ExprOK.mono_time seq_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtOK Gen blockAt_cast compileExpr
  compileExpr_ok compileExpr_ok' exprExtra exprLen exprReq foldrX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Repr Slots ValFitsW
  ansGuard exprFitsW guardRun numRegs regFp regHp wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB DetB.queries QFree QFree.append
  QFree.cons det_ite_false det_ite_true det_seq det_straight det_vac noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desOptArmP
  desOptArmP_facts desProdP1 desProdP2 desRestoreR desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono rC rD rN rONE rR rSB rWR rX rZ
  set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app det_point)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_mono Repr_stable Repr_update Safe
  SafeAll exec execs execs_pc loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (JSpec.queryThen PrimOKC.mono_time TailPost
  TailPre aEnc envHead envHead_cons framePre_head mem_gsupp_query qEnc qSeg1 qSeg1_exec
  qSeg1_length qSeg1_safe qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN codeQueryN_length
  qSeg3N qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (gen_foldrB gen_mapB)
open Computational.Proofs.WordRAM.Compile.Templates.ListSearch (gen_anyB gen_findB)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdFix rdFix_length rdNat rdNat_length)
open Computational.Proofs.WordRAM.Native.Des (ndes rdAll)
open Computational.Proofs.WordRAM.Native.DesComb (arm_core layEnc_opt_none layEnc_opt_some
  layEnc_prod layEnc_sum_inl layEnc_sum_inr ndesOpt ndesOptAlloc ndesProd ndesSum ndesSumAlloc
  prod_core tag_read)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono ndes_cost)
open Computational.Proofs.WordRAM.Native.DesFOKN (bitsAt_norm div_le_wordsFor div_split load_facts
  nwP nwP_facts nwP_length nwP_safe qfree_nwP)
open Computational.Proofs.WordRAM.Native.DesI (NDesI NDesPost NDesPre NScratch bitsAt_frame
  layEnc_nat leafQ_of_rd leaf_ok nscr_ne qfree_rdFix qfree_rdNat rdPre_of)
open Computational.Proofs.WordRAM.Native.DesList (cellPtr_of_links encPre encPre_length_full
  encPre_take_succ flag_read layEncList_cons layEncList_head layEncList_split layEnc_list
  loopT_tBL ndesList nhp nhp_ge nhp_ge_idx nhp_le nhp_length nhp_mono nhp_succ nhp_zero nlAlloc
  nlB1 nlB1_facts nlB1_safe nlB2 nlB2_facts nlB2_safe nlPre nlPre_facts nlPre_safe nprev
  nprev_bounds tBL)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre rdNatT)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (keep_regFp nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadHeaderCod_adm
  sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc
  sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPt_layEnc_eq_sLay
  sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (encode_boolToParty fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDFChalSer fig8SmDFChalSer_bits_inr fsaeadHeaderChalSer
  fsaeadHeaderChalSer_bits_inr lawful_wireBij_domCodec length_lt_layEncList
  mem_layEnc_le_layEncList regQ_ge13)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK fig8DFG_sigma_split
  fig8G_sigma_split fig8ToSessOps_redOps fig8UnliftedOpB fsG_sigma_split mkSessQueryCodeOfChal
  mkSessQueryCodeOfChal_okOn_at pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits reSampQC
  reSamp_liftFig8_queriesIn_flat sessBaseExtCodeC sessFlatTag sessPureExtCode
  sessRedGenOK1_of_queryCodeOKOn sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8AnsBack fig8AnsFwd fig8DFAnsBack
  fig8DFAnsFwd fig8DFOfQ fig8DFToQ fig8OfQ fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsBack
  fsHdrAnsFwd fsHdrOfQ fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap fig8DFAnsCap fsAnsCap
  sharedWF_df sharedWF_f8 sharedWF_fs)

namespace Computational.Proofs.WordRAM.Session.Fig8ChallCodecs

/-! ## 1. `NatLeavesLt`, saturating `.nat` clamping (`clampNat`), and layout invariants -/

theorem natLeavesLt_mono {S : Sig} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ (t : Ty S) (v : t.denote), NatLeavesLt B₁ t v → NatLeavesLt B₂ t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .opt _, none, _ => trivial
  | .nat, _, hn => lt_of_lt_of_le hn hB
  | .opt t, some a, ha => natLeavesLt_mono hB t a ha
  | .prod t u, (a, b), h => ⟨natLeavesLt_mono hB t a h.1, natLeavesLt_mono hB u b h.2⟩
  | .sum t _, .inl a, ha => natLeavesLt_mono hB t a ha
  | .sum _ u, .inr b, hb => natLeavesLt_mono hB u b hb
  | .list t, _, hl => fun x hx => natLeavesLt_mono hB t x (hl x hx)
  | .tbl t, _, hf => fun k => natLeavesLt_mono hB t _ (hf k)

/-- Structural saturation of `.nat` leaves at `capNat` across any table-free DSL type. -/
@[expose] def clampNat {S : Sig} (capNat : ℕ) : (t : Ty S) → t.NoTbl → t.denote → t.denote
  | .base _, _, v | .unit, _, v | .bool, _, v => v
  | .nat, _, n => min n capNat
  | .opt _, _, none => none
  | .opt t, h, some a => some (clampNat capNat t h a)
  | .prod t u, h, (a, b) => (clampNat capNat t h.1 a, clampNat capNat u h.2 b)
  | .sum t _, h, .inl a => .inl (clampNat capNat t h.1 a)
  | .sum _ u, h, .inr b => .inr (clampNat capNat u h.2 b)
  | .list t, h, l => l.map (clampNat capNat t h)
  | .tbl _, h, _ => h.elim

/-- `clampNat capNat` is the identity on every value satisfying `NatLeavesLt (capNat + 1)`. -/
theorem clampNat_eq_self {S : Sig} {capNat : ℕ} :
    ∀ (t : Ty S) (h : t.NoTbl) (v : t.denote),
      NatLeavesLt (capNat + 1) t v → clampNat capNat t h v = v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .opt _, _, none, _ => rfl
  | .nat, _, n, hn => Nat.min_eq_left (Nat.lt_succ_iff.mp hn)
  | .opt t, h, some a, hv => congrArg some (clampNat_eq_self t h a hv)
  | .prod t u, h, (a, b), hv =>
      Prod.ext (clampNat_eq_self t h.1 a hv.1) (clampNat_eq_self u h.2 b hv.2)
  | .sum t _, h, .inl a, hv => congrArg Sum.inl (clampNat_eq_self t h.1 a hv)
  | .sum _ u, h, .inr b, hv => congrArg Sum.inr (clampNat_eq_self u h.2 b hv)
  | .list t, h, l, hv => by
      simp only [clampNat]
      exact (List.map_congr_left fun x hx => clampNat_eq_self t h x (hv x hx)).trans (List.map_id l)
  | .tbl _, h, _, _ => h.elim

/-- Every output of `clampNat capNat` satisfies `NatLeavesLt (capNat + 1)`. -/
theorem natLeavesLt_clampNat {S : Sig} (capNat : ℕ) :
    ∀ (t : Ty S) (h : t.NoTbl) (v : t.denote),
      NatLeavesLt (capNat + 1) t (clampNat capNat t h v)
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .opt _, _, none => trivial
  | .nat, _, n => Nat.lt_succ_of_le (Nat.min_le_right n capNat)
  | .opt t, h, some a => natLeavesLt_clampNat capNat t h a
  | .prod t u, h, (a, b) =>
      ⟨natLeavesLt_clampNat capNat t h.1 a, natLeavesLt_clampNat capNat u h.2 b⟩
  | .sum t _, h, .inl a => natLeavesLt_clampNat capNat t h.1 a
  | .sum _ u, h, .inr b => natLeavesLt_clampNat capNat u h.2 b
  | .list t, h, _ => fun _ hy =>
      let ⟨x, _, hx⟩ := List.mem_map.1 hy; hx ▸ natLeavesLt_clampNat capNat t h x
  | .tbl _, h, _ => h.elim

/-- Bit-length of `natToBits` is monotone. -/
theorem natToBits_length_mono : ∀ {a b : ℕ}, a ≤ b → (natToBits a).length ≤ (natToBits b).length := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
      intro hab
      cases a with
      | zero => simp [natToBits]
      | succ k =>
          cases b with
          | zero => omega
          | succ m =>
              unfold natToBits
              simp only [List.length_cons]
              have hm : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
              have hdiv : (k + 1) / 2 ≤ (m + 1) / 2 := Nat.div_le_div_right hab
              exact Nat.succ_le_succ (ih ((m + 1) / 2) hm hdiv)

theorem encode_nat_length_eq (n : ℕ) : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
  change (encodeRawBits (natToBits n)).length = 2 * (natToBits n).length + 2
  induction natToBits n with
  | nil => rfl
  | cons _ tl ih =>
      simp only [encodeRawBits, List.flatMap_cons, List.append_assoc, List.length_cons,
        List.length_append, List.length_nil] at ih ⊢
      omega

theorem encode_nat_length_mono {a b : ℕ} (hab : a ≤ b) :
    (BitCodec.encode a).length ≤ (BitCodec.encode b).length := by
  rw [encode_nat_length_eq a, encode_nat_length_eq b]
  have := natToBits_length_mono hab
  omega

/-- Clamping `.nat` leaves never increases the `sLayPt` bit-encoding length. -/
theorem layEnc_clampNat_length_le {ℓ capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) (clampNat capNat t h v)).length ≤
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .opt _, _, none => le_rfl
  | .nat, _, n => by
      simp only [sLayPt, clampNat, layEnc]
      exact encode_nat_length_mono (Nat.min_le_left n capNat)
  | .opt t, h, some a => by
      simp only [sLayPt, clampNat, layEnc, List.length_cons]
      exact Nat.succ_le_succ (layEnc_clampNat_length_le t h a)
  | .prod t u, h, (a, b) => by
      simp only [sLayPt, clampNat, layEnc, List.length_append]
      exact Nat.add_le_add (layEnc_clampNat_length_le t h.1 a) (layEnc_clampNat_length_le u h.2 b)
  | .sum t _, h, .inl a => by
      simp only [sLayPt, clampNat, layEnc, List.length_cons]
      exact Nat.succ_le_succ (layEnc_clampNat_length_le t h.1 a)
  | .sum _ u, h, .inr b => by
      simp only [sLayPt, clampNat, layEnc, List.length_cons]
      exact Nat.succ_le_succ (layEnc_clampNat_length_le u h.2 b)
  | .list t, h, l => by
      simp only [sLayPt, clampNat, layEnc]
      induction l with
      | nil => simp [layEncList]
      | cons a tl ih =>
          have ha := layEnc_clampNat_length_le (capNat := capNat) t h a
          simp only [List.map_cons, layEncList, List.length_cons, List.length_append]; omega
  | .tbl _, h, _ => h.elim

/-- Whenever `Fits w capNat` and the `sLayPt` bit-encoding of `v` has length `< 2 ^ w`,
`clampNat capNat t h v` satisfies `ValFitsW w (aEnc ℓ Pt) t`. -/
theorem valFitsW_clampNat {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hcapNat : Fits w capNat) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length →
        ValFitsW w (aEnc ℓ Pt) t (clampNat capNat t h v)
  | .base _, _, _, hf => by simpa only [sLayPt, clampNat, layEnc, ValFitsW] using hf
  | .unit, _, _, _ | .bool, _, _, _ | .opt _, _, none, _ => trivial
  | .nat, _, n, _ => fits_mono hcapNat (Nat.min_le_right n capNat)
  | .opt t, h, some a, hf =>
      valFitsW_clampNat hcapNat t h a (fits_mono hf (by simp [sLayPt, layEnc]))
  | .prod t u, h, (a, b), hf =>
      ⟨valFitsW_clampNat hcapNat t h.1 a (fits_mono hf (by simp [sLayPt, layEnc])),
       valFitsW_clampNat hcapNat u h.2 b (fits_mono hf (by simp [sLayPt, layEnc]))⟩
  | .sum t _, h, .inl a, hf =>
      valFitsW_clampNat hcapNat t h.1 a (fits_mono hf (by simp [sLayPt, layEnc]))
  | .sum _ u, h, .inr b, hf =>
      valFitsW_clampNat hcapNat u h.2 b (fits_mono hf (by simp [sLayPt, layEnc]))
  | .list t, h, l, hf => by
      simp only [sLayPt, layEnc] at hf
      refine ⟨?_, ?_⟩
      · simp only [clampNat, List.length_map]
        exact fits_mono hf (Nat.le_of_lt (length_lt_layEncList (sLayPt ℓ Pt t h) l))
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact valFitsW_clampNat hcapNat t h x
          (fits_mono hf (mem_layEnc_le_layEncList (sLayPt ℓ Pt t h) l x hx))
  | .tbl _, h, _, _ => h.elim

/-! ## 2. Clamped native deserializer (`sLayPtDesCodeCap`, `sLayPt_desFOKN_clamp`) -/

/-- Query-free native deserializer node parameterized by arbitrary `.nat` saturation cap
(omitting `NDesI.ok` because `.nat` saturates at `capNat` rather than `2 ^ w - 1`). -/
structure NDesCap (w : ℕ) {S : Sig} (t : Ty S) where
  code : ℕ → List (RAMInstr numRegs)
  len : ℕ
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → ℕ
  time : t.denote → ℕ

/-- Lift a standard `NDesI` into `NDesCap`. -/
@[expose] def NDesCap.ofNDesI {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Lay t} (D : NDesI w enc L) : NDesCap w t where
  code := D.code
  len := D.len
  code_length := D.code_length
  qfree := D.qfree
  alloc := D.alloc
  time := D.time

/-- 3-instruction branchless clamp `rN := min rN capNat` via truncated subtraction
`capNat - (capNat - rN)` (scratch `rD`, `rX`). -/
@[expose] def clampRegCode (capNat : ℕ) : List (RAMInstr numRegs) :=
  [.const rD capNat, .bin .sub rX rD rN, .bin .sub rN rD rX]

private theorem clampRegCode_safe {w capNat : ℕ} (hcapNat : Fits w capNat) (c : RAMCfg numRegs) :
    SafeAll w (clampRegCode capNat) c := by
  have h1 : Fits w (capNat - c.data.regs rN) := fits_mono hcapNat (Nat.sub_le _ _)
  have h2 : Fits w (capNat - (capNat - c.data.regs rN)) := fits_mono hcapNat (Nat.sub_le _ _)
  simp +decide [clampRegCode, SafeAll, Safe, exec, set_regs, MainSecurity.RAMBinOp.eval,
    hcapNat, h1, h2]

private theorem clampRegCode_facts (capNat : ℕ) (c : RAMCfg numRegs) :
    (execs (clampRegCode capNat) c).data.regs rN = min (c.data.regs rN) capNat ∧
    (execs (clampRegCode capNat) c).data.mem = c.data.mem ∧
    (∀ i, i ≠ rD → i ≠ rX → i ≠ rN → (execs (clampRegCode capNat) c).data.regs i = c.data.regs i) := by
  refine ⟨?_, rfl, fun i hD hX hN => ?_⟩
  · have hmin : capNat - (capNat - c.data.regs rN) = min (c.data.regs rN) capNat := by omega
    simpa +decide [clampRegCode, execs, exec, set_regs, MainSecurity.RAMBinOp.eval] using hmin
  · simp +decide [clampRegCode, execs, exec, set_regs, hD, hX, hN]

/-- Framed `ℕ` leaf deserializer saturating at `capNat`. -/
@[expose] def ndesNatCap {S : Sig} (w capNat : ℕ) : NDesCap (S := S) w .nat where
  code o := (rdNat o ++ clampRegCode capNat) ++ [.store rR rN]
  len := (48 + 3) + 1
  code_length o := by simp [rdNat_length, clampRegCode]
  qfree o := ((qfree_rdNat o).append (qfree_lit rfl)).append (qfree_lit rfl)
  alloc _ := 0
  time v := (rdNatT v + 3) + 1

@[expose] def ndesProdCap {S : Sig} {w : ℕ} {t u : Ty S} (A : NDesCap w t) (B : NDesCap w u) :
    NDesCap w (.prod t u) where
  code o := desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++ (B.code (o + 6 + A.len + 1) ++
    desRestoreR)))
  len := 6 + (A.len + (1 + (B.len + 2)))
  code_length o := by simp [desProdP1, desProdP2, desRestoreR, A.code_length, B.code_length]; omega
  qfree o := (qfree_lit rfl).append ((A.qfree _).append
    ((qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl))))
  alloc v := 3 + A.alloc v.1 + B.alloc v.2
  time v := 6 + (A.time v.1 + (1 + (B.time v.2 + 2)))

@[expose] def ndesOptCap {S : Sig} {w : ℕ} {t : Ty S} (A : NDesCap w t) :
    NDesCap w (.opt t) where
  code o := rdFix 1 o ++ iteC (.eq rN rZ) (o + 16)
    (fun o' => desOptArmP ++ (A.code (o' + 5) ++ desRestoreR))
    (fun _ => [.store rR rZ])
  len := 16 + ((5 + (A.len + 2)) + 2 + 1)
  code_length o := by simp [iteC, desOptArmP, desRestoreR, rdFix_length, A.code_length]; omega
  qfree o := (qfree_rdFix 1 o).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl)))
    (fun _ => qfree_lit rfl))
  alloc
    | none => 0
    | some a => 2 + A.alloc a
  time
    | none => (16 * 1 + 8) + (1 + 2)
    | some a => (16 * 1 + 8) + ((5 + (A.time a + 2)) + 2)

@[expose] def ndesSumCap {S : Sig} {w : ℕ} {t u : Ty S} (A : NDesCap w t) (B : NDesCap w u) :
    NDesCap w (.sum t u) where
  code o := rdFix 1 o ++ iteC (.eq rN rZ) (o + 16)
    (fun o' => desSumArmP rONE ++ (B.code (o' + 7) ++ desRestoreR))
    (fun o' => desSumArmP rZ ++ (A.code (o' + 7) ++ desRestoreR))
  len := 16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
  code_length o := by
    simp [iteC, desSumArmP, desRestoreR, rdFix_length, A.code_length, B.code_length]; omega
  qfree o := (qfree_rdFix 1 o).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl)))
    (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl))))
  alloc
    | .inl a => 3 + A.alloc a
    | .inr b => 3 + B.alloc b
  time
    | .inl a => (16 * 1 + 8) + ((7 + (A.time a + 2)) + 2)
    | .inr b => (16 * 1 + 8) + ((7 + (B.time b + 2)) + 2)

@[expose] def ndesListCap {S : Sig} {w : ℕ} {t : Ty S} (A : NDesCap w t) :
    NDesCap w (.list t) where
  code o := nlPre ++ (rdFix 1 (o + 9) ++
    (.branch (.eq rN rZ) (o + 9 + 16 + (15 + (A.len + (3 + 16))) + 2) ::
      (nlB1 ++ (A.code (o + 9 + 16 + 1 + 15) ++ (nlB2 ++
        (rdFix 1 (o + 9 + 16 + 1 + 15 + A.len + 3) ++ (.jump (o + 9 + 16) :: nlB2)))))))
  len := 9 + (16 + ((15 + (A.len + (3 + 16)) + 2) + 3))
  code_length o := by simp [nlPre, nlB1, nlB2, A.code_length, rdFix_length]; omega
  qfree o := (qfree_lit rfl).append
    ((qfree_rdFix 1 _).append (QFree.cons rfl
      ((qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append
        ((qfree_rdFix 1 _).append (QFree.cons rfl (qfree_lit rfl))))))))
  alloc l := 4 + (l.map fun a => 3 + A.alloc a).sum
  time l := 9 + ((16 * 1 + 8) + (((l.map fun a => A.time a + 44).sum + 1) + 3))

section SLayPtCap

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]

/-- Native deserializer of `sLayPt ℓ Pt t h` with `.nat` leaves saturating at `capNat`. -/
@[expose] def sLayPtCap (w : ℕ) (hw : 0 < w) (capNat : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → t.NoTbl → NDesCap w t
  | .unit, h => .ofNDesI (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt .unit h) (sLayPt_layW w .unit h))
  | .bool, h => .ofNDesI (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt .bool h) (sLayPt_layW w .bool h))
  | .base b, h =>
      .ofNDesI (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.base b) h) (sLayPt_layW w (.base b) h))
  | .nat, _ => ndesNatCap w capNat
  | .prod t u, h => ndesProdCap (sLayPtCap w hw capNat t h.1) (sLayPtCap w hw capNat u h.2)
  | .opt t, h => ndesOptCap (sLayPtCap w hw capNat t h)
  | .sum t u, h => ndesSumCap (sLayPtCap w hw capNat t h.1) (sLayPtCap w hw capNat u h.2)
  | .list t, h => ndesListCap (sLayPtCap w hw capNat t h)
  | .tbl _, h => h.elim

private theorem sLayPtCap_alloc_eq {w capNat : ℕ} (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc =
        (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).alloc
  | .unit, _ | .bool, _ | .base _, _ | .nat, _ => rfl
  | .prod t u, h => by
      funext v
      simp [sLayPtCap, ndesProdCap, sLayPt, ndes, ndesProd,
        sLayPtCap_alloc_eq hw t h.1, sLayPtCap_alloc_eq hw u h.2]
  | .opt t, h => by
      funext v
      cases v <;> simp [sLayPtCap, ndesOptCap, sLayPt, ndes, ndesOpt, ndesOptAlloc,
        sLayPtCap_alloc_eq hw t h]
  | .sum t u, h => by
      funext v
      cases v <;> simp [sLayPtCap, ndesSumCap, sLayPt, ndes, ndesSum, ndesSumAlloc,
        sLayPtCap_alloc_eq hw t h.1, sLayPtCap_alloc_eq hw u h.2]
  | .list t, h => by
      funext l
      simp [sLayPtCap, ndesListCap, sLayPt, ndes, ndesList, nlAlloc,
        sLayPtCap_alloc_eq hw t h]
  | .tbl _, h => h.elim

omit [BitCodec Pt] [Zero Pt] in
private theorem list_cost_cap {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (L : Lay t) (A : NDesCap w t) (K : ℕ)
    (hA : ∀ a, A.alloc a + A.time a ≤ K * ((layEnc enc L a).length + 1)) :
    ∀ l : List t.denote,
      (ndesListCap A).alloc l + (ndesListCap A).time l ≤
        (K + 47) * ((layEncList enc L l).length + 1)
  | [] => by simp [ndesListCap, layEncList]; omega
  | a :: l => by
      have ih := list_cost_cap L A K hA l
      have ha := hA a
      simp only [ndesListCap, List.map_cons, List.sum_cons, layEncList, List.length_cons,
        List.length_append] at ih ⊢
      nlinarith [ih, ha]

theorem sLayPtCap_cost {w capNat : ℕ} (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v +
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).time v ≤
      layK (sLayPt ℓ Pt t h) * ((layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length + 1)
  | .unit, h, v | .bool, h, v | .base _, h, v =>
      ndes_cost hw (sLayPt ℓ Pt _ h) (sLayPt_layW w _ h) v
  | .nat, _, v => by
      have hge : 2 ≤ (BitCodec.encode v).length := by rw [encode_nat_length_eq]; omega
      simp only [sLayPtCap, ndesNatCap, sLayPt, layK, layEnc, rdNatT]
      omega
  | .prod t u, h, v => by
      have ih1 := sLayPtCap_cost (capNat := capNat) hw t h.1 v.1
      have ih2 := sLayPtCap_cost (capNat := capNat) hw u h.2 v.2
      simp only [sLayPtCap, ndesProdCap, sLayPt, layK, layEnc, List.length_append] at ih1 ih2 ⊢
      nlinarith [ih1, ih2]
  | .opt _, _, none => by simp [sLayPtCap, ndesOptCap, sLayPt, layK, layEnc]; omega
  | .opt t, h, some a => by
      have ih := sLayPtCap_cost (capNat := capNat) hw t h a
      simp only [sLayPtCap, ndesOptCap, sLayPt, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | .sum t _, h, .inl a => by
      have ih := sLayPtCap_cost (capNat := capNat) hw t h.1 a
      simp only [sLayPtCap, ndesSumCap, sLayPt, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | .sum _ u, h, .inr b => by
      have ih := sLayPtCap_cost (capNat := capNat) hw u h.2 b
      simp only [sLayPtCap, ndesSumCap, sLayPt, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | .list t, h, l => by
      have := list_cost_cap (enc := aEnc ℓ Pt) (sLayPt ℓ Pt t h)
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h) (layK (sLayPt ℓ Pt t h))
        (fun a => sLayPtCap_cost (capNat := capNat) hw t h a) l
      simpa only [sLayPtCap, sLayPt, layK, layEnc] using this
  | .tbl _, h, _ => h.elim

/-- Wrapped `DesFOKN` code block for `sLayPtCap` (`regC`, `regQ`, `regX`). -/
@[expose] def sLayPtDesCodeCap (w : ℕ) (hw : 0 < w) (capNat : ℕ) (t : Ty (atomicSig ℓ Pt))
    (h : t.NoTbl) (o : ℕ) : List (RAMInstr numRegs) :=
  nwP w regC regQ ++ ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).code (o + 8) ++
    [.load regX rR])

/-- Instruction length of `sLayPtDesCodeCap`. -/
@[expose] def sLayPtDesLenCap (w : ℕ) (hw : 0 < w) (capNat : ℕ) (t : Ty (atomicSig ℓ Pt))
    (h : t.NoTbl) : ℕ :=
  8 + (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).len + 1

theorem sLayPtDesCodeCap_length (w : ℕ) (hw : 0 < w) (capNat : ℕ) (t : Ty (atomicSig ℓ Pt))
    (h : t.NoTbl) (o : ℕ) :
    (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h o).length =
      sLayPtDesLenCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h := by
  simp [sLayPtDesCodeCap, sLayPtDesLenCap, nwP,
    (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).code_length]
  omega

end SLayPtCap

section ClampedListDes

variable {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {L : Lay t}

/-- Loop-head invariant of `ndesListCode` when each element `l[i]` deserializes to `f l[i]`. -/
private abbrev NLKeep (i : Fin numRegs) : Prop := ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rR

private def nlInvJMap (A : NDesI w enc L) (f : t.denote → t.denote) (l : List t.denote)
    (H D S0 : ℕ) (R0 : Fin numRegs → ℕ) (m0 : ℕ → ℕ) (j : ℕ) (c : RAMCfg numRegs) : Prop :=
  j ≤ l.length ∧
  c.data.regs rN = (if j = l.length then 0 else 1) ∧
  c.data.regs rR = H ∧
  c.data.regs regHp = nhp A l H j ∧
  c.data.regs rSB = S0 + (encPre enc L (l.take j)).length + 1 ∧
  (∀ i, NLKeep i → c.data.regs i = R0 i) ∧
  c.data.mem D = H ∧
  c.data.mem H = j ∧
  c.data.mem (H + 1 + 1) = D ∧
  c.data.mem (H + 1 + 1 + 1) = nprev A l H j ∧
  (0 < j → c.data.mem (H + 1) = nhp A l H 0) ∧
  (∀ i, i + 1 < j → c.data.mem (nhp A l H i + 1) = nhp A l H (i + 1)) ∧
  (∀ i (hi : i < l.length), i < j →
    Repr w enc (nhp A l H i + 3) (nhp A l H (i + 1)) c.data.mem t (f l[i])
      (c.data.mem (nhp A l H i))) ∧
  (∀ a, a ≠ D → (a < H ∨ nhp A l H j ≤ a) → c.data.mem a = m0 a)

private def nlInvMap (A : NDesI w enc L) (f : t.denote → t.denote) (l : List t.denote)
    (H D S0 : ℕ) (R0 : Fin numRegs → ℕ) (m0 : ℕ → ℕ) (k : ℕ) (c : RAMCfg numRegs) : Prop :=
  k ≤ l.length ∧ nlInvJMap A f l H D S0 R0 m0 (l.length - k) c

private theorem upd4_ne {α : Type} {f : ℕ → α} {a₁ a₂ a₃ a₄ b : ℕ} {v₁ v₂ v₃ v₄ : α}
    (h1 : b ≠ a₁) (h2 : b ≠ a₂) (h3 : b ≠ a₃) (h4 : b ≠ a₄) :
    Function.update (Function.update (Function.update (Function.update f a₁ v₁) a₂ v₂) a₃ v₃)
      a₄ v₄ b = f b := by
  rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
    Function.update_of_ne h1]

private theorem nlInvMap_step (A : NDesI w enc L) (f : t.denote → t.denote) (l : List t.denote)
    (H D S0 : ℕ) (R0 : Fin numRegs → ℕ) (m0 : ℕ → ℕ) (j : ℕ) (hj : j < l.length)
    (c c2 c4 : RAMCfg numRegs) (h1 : R0 rONE = 1) (hDH : D < H)
    (hinv : nlInvJMap A f l H D S0 R0 m0 j c)
    (hpostA : NDesPost w enc t (f l[j]) (layEnc enc L l[j]) (A.alloc l[j]) (execs nlB1 c) c2)
    (h4N : c4.data.regs rN = (if j + 1 = l.length then 0 else 1))
    (h4SB : c4.data.regs rSB = (execs nlB2 c2).data.regs rSB + 1)
    (h4M : c4.data.mem = (execs nlB2 c2).data.mem)
    (h4o : ∀ i, ¬ NScratch i → c4.data.regs i = (execs nlB2 c2).data.regs i) :
    nlInvJMap A f l H D S0 R0 m0 (j + 1) c4 := by
  obtain ⟨-, -, rRc, hpc, sbc, regc, mD, mH, mS, mP, m1c, mlink, mrepr, memc⟩ := hinv
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide)).trans h1
  have hsucc := nhp_succ A l H j hj
  have hge := nhp_ge A l H j
  have hpb := nprev_bounds A l H j (by omega)
  have hP : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by rw [rRc, mP]; omega
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hP
  obtain ⟨c1, hc1⟩ : ∃ c1, execs nlB1 c = c1 := ⟨_, rfl⟩
  rw [hc1] at m1 r1R r1Hp r1o hpostA
  rw [rRc, mP, mH, hpc] at m1; rw [hpc] at r1R r1Hp
  obtain ⟨hpA, sbA, reprA, memA, regsA⟩ := hpostA
  rw [r1Hp] at hpA reprA memA; rw [r1R] at reprA memA
  have r2R : c2.data.regs rR = nhp A l H j := (regsA rR (by decide) (by decide)).trans r1R
  have r2o : ∀ i, NLKeep i → c2.data.regs i = R0 i := fun i ⟨hi, hh, hR⟩ => by
    obtain ⟨_, hT, _, _, hN, _⟩ := nscr_ne hi
    rw [regsA i hi hh, r1o i hR hT hN hh, regc i ⟨hi, hh, hR⟩]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide)).trans h1
  obtain ⟨m3, r3R, r3o⟩ := nlB2_facts c2 c2ONE
  obtain ⟨c3, hc3⟩ : ∃ c3, execs nlB2 c2 = c3 := ⟨_, rfl⟩
  rw [hc3] at m3 r3R r3o h4SB h4M h4o
  rw [r2R, memA (nhp A l H j + 1 + 1) (by omega) (Or.inl (by omega)), m1,
    Function.update_self] at r3R
  have m4 : ∀ a, a ≠ nhp A l H j → a < nhp A l H j + 1 + 1 + 1 → c4.data.mem a =
      Function.update (Function.update (Function.update (Function.update c.data.mem
        (nprev A l H j) (nhp A l H j)) (H + 1 + 1 + 1) (nhp A l H j + 1)) H (j + 1))
        (nhp A l H j + 1 + 1) H a := fun a ha hlt => by
    rw [h4M, m3, memA a ha (Or.inl hlt), m1]
  refine ⟨by omega, h4N, by rw [h4o rR (by decide), r3R], ?_, ?_, fun i ⟨hi, hh, hR⟩ => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h4o regHp (by decide), r3o regHp (by decide) (by decide), hpA, hsucc]
  · rw [h4SB, r3o rSB (by decide) (by decide), sbA,
      r1o rSB (by decide) (by decide) (by decide) (by decide), sbc, encPre_take_succ l j hj]
    simp only [List.length_append, List.length_cons]; omega
  · rw [h4o i hi, r3o i hR (nscr_ne hi).2.1, r2o i ⟨hi, hh, hR⟩]
  · rw [m4 D (by omega) (by omega), upd4_ne (by omega) (by omega) (by omega) (by omega), mD]
  · rw [m4 H (by omega) (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [m4 (H + 1 + 1) (by omega) (by omega),
      upd4_ne (by omega) (by omega) (by omega) (by omega), mS]
  · rw [m4 (H + 1 + 1 + 1) (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]; rfl
  · intro _
    rw [m4 (H + 1) (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simp only [nprev, Function.update_self]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hm := nhp_ge A l H m
      have hnp : nprev A l H (m + 1) = nhp A l H m + 1 := rfl
      rw [Function.update_of_ne (by omega), m1c hjp]
  · intro i hi
    have hi1 := nhp_succ A l H i (by omega)
    have hi2 := nhp_mono A l H (show i + 1 ≤ j by omega)
    have hi0 := nhp_ge A l H i
    rw [m4 (nhp A l H i + 1) (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rcases Nat.lt_or_ge (i + 1) j with hlt | _
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hnp : nprev A l H (m + 1) = nhp A l H m + 1 := rfl
      have := nhp_mono A l H (show i + 1 ≤ m by omega)
      rw [Function.update_of_ne (by omega), mlink i hlt]
    · obtain rfl : j = i + 1 := by omega
      simp only [nprev, Function.update_self]
  · intro i hi hij
    rcases Nat.lt_or_ge i j with hlt | _
    · have hi1 := nhp_succ A l H i hi
      have hi2 := nhp_mono A l H (show i + 1 ≤ j by omega)
      have hi0 := nhp_ge A l H i
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hnp : nprev A l H (m + 1) = nhp A l H m + 1 := rfl
      have hne : ∀ b, (b = nhp A l H i ∨ nhp A l H i + 3 ≤ b) → b < nhp A l H (i + 1) →
          b ≠ nprev A l H (m + 1) := by
        intro b hb1 hb2; rw [hnp]
        rcases Nat.lt_or_ge i m with him | _
        · have := nhp_mono A l H (show i + 1 ≤ m by omega); omega
        · obtain rfl : i = m := by omega
          omega
      have hag : AgreeOn (nhp A l H i + 3) (nhp A l H (i + 1)) c.data.mem c4.data.mem :=
        fun b hb1 hb2 => by
          rw [m4 b (by omega) (by omega),
            upd4_ne (hne b (Or.inr hb1) hb2) (by omega) (by omega) (by omega)]
      have hhd : c4.data.mem (nhp A l H i) = c.data.mem (nhp A l H i) := by
        rw [m4 _ (by omega) (by omega),
          upd4_ne (hne _ (Or.inl rfl) (by omega)) (by omega) (by omega) (by omega)]
      rw [hhd]; exact Repr_stable w enc hag t _ _ (mrepr i hi hlt)
    · obtain rfl : i = j := by omega
      have := reprA (nhp A l H i + 1 + 1 + 1) le_rfl
      rw [show nhp A l H i + 1 + 1 + 1 + A.alloc l[i] = nhp A l H (i + 1) by omega,
        show nhp A l H i + 1 + 1 + 1 = nhp A l H i + 3 by omega] at this
      rw [h4M, m3]; exact this
  · intro a ha hout
    rw [h4M, m3, memA a (by omega) (by omega), m1,
      upd4_ne (by omega) (by omega) (by omega) (by omega), memc a ha (by omega)]

section ClampedListDesRun

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem nlInvMap_body (M : RAMMacros) (p : RAMProgram numRegs)
    (A : NDesI w enc L) (A_cap : NDesCap w t) (f : t.denote → t.denote) (l : List t.denote)
    (H D S0 : ℕ) (R0 : Fin numRegs → ℕ) (m0 : ℕ → ℕ) (ob : ℕ)
    (hElem : ∀ (j : ℕ) (hj : j < l.length),
      ∃ gA, DetB (spec := spec) w M p (ob + 15) A_cap.len
        (NDesPre w (layEnc enc L l[j]) (A.alloc l[j])) gA
        (NDesPost w enc t (f l[j]) (layEnc enc L l[j]) (A.alloc l[j])) (A_cap.time l[j]))
    (hw : 0 < w) (h1 : R0 rONE = 1) (hz : R0 rZ = 0) (hwr : R0 rWR = w)
    (hbits : BitsAt w m0 (R0 rC) S0 (layEncList enc L l))
    (hsR : R0 rC + (S0 + (layEncList enc L l).length) / w < D) (hDH : D < H)
    (hfitS : Fits w (R0 rC + S0 + (layEncList enc L l).length))
    (hfitH : Fits w (H + nlAlloc A l + (layEncList enc L l).length + 2))
    (hB1 : BlockAt p ob nlB1) (hB2 : BlockAt p (ob + 15 + A_cap.len) nlB2)
    (hRd : BlockAt p (ob + 15 + A_cap.len + 3) (rdFix 1 (ob + 15 + A_cap.len + 3))) (k : ℕ) :
    ∃ g, DetB (spec := spec) w M p ob (15 + (A_cap.len + (3 + 16)))
      (nlInvMap A f l H D S0 R0 m0 (k + 1)) g (fun _ c' => nlInvMap A f l H D S0 R0 m0 k c')
      (tBL A_cap.time l k) := by
  by_cases hk : k + 1 ≤ l.length
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) ob _ _ id
      (fun _ c' => nlInvMap A f l H D S0 R0 m0 k c')).mono' (fun c h => hk h.1)
      (fun _ _ _ h => h) le_rfl⟩
  refine det_point _ _ (fun c hpc hinv => ?_)
  obtain ⟨j, hjdef⟩ : ∃ j, l.length - (k + 1) = j := ⟨_, rfl⟩
  have hj : j < l.length := by omega
  have hinvJ : nlInvJMap A f l H D S0 R0 m0 j c := by have := hinv.2; rwa [hjdef] at this
  have hinvJ' := hinvJ
  obtain ⟨-, -, rRc, hpc_, sbc, regc, -, mH, -, mP, -, -, -, memc⟩ := hinvJ
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide)).trans h1
  have hsucc := nhp_succ A l H j hj
  have hge := nhp_ge A l H j
  have hgei := nhp_ge_idx A l H j (by omega)
  have hle1 := nhp_le A l H (j + 1)
  have hpb := nprev_bounds A l H j (by omega)
  have hsplit : layEncList enc L l = encPre enc L (l.take j) ++ ([true] ++ (layEnc enc L l[j] ++
      ([!(l.drop (j + 1)).isEmpty] ++ (layEncList enc L (l.drop (j + 1))).tail))) := by
    rw [layEncList_split (enc := enc) (L := L) l j, List.drop_eq_getElem_cons hj, layEncList_cons]
    conv_lhs => rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))]
    rfl
  have hlen := congrArg List.length hsplit
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hb := hbits; rw [hsplit] at hb
  obtain ⟨-, hb⟩ := bitsAt_append.mp hb; obtain ⟨-, hb⟩ := bitsAt_append.mp hb
  obtain ⟨hbA, hb⟩ := bitsAt_append.mp hb; obtain ⟨hbF, -⟩ := bitsAt_append.mp hb
  simp only [List.length_singleton] at hbA hbF
  have hP : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by rw [rRc, mP]; omega
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hP
  have hsafe1 : SafeAll w nlB1 c := nlB1_safe c cONE hP
    (by rw [hpc_]; exact fits_mono hfitH (by omega)) (by rw [rRc, hpc_]; omega)
    (by rw [rRc, mH, hpc_]; omega)
  obtain ⟨c1, hc1⟩ : ∃ c1, execs nlB1 c = c1 := ⟨_, rfl⟩
  rw [hc1] at m1 r1R r1Hp r1o; rw [rRc, mP, mH, hpc_] at m1; rw [hpc_] at r1R r1Hp
  have hpc1 : c1.pc = ob + 15 := by rw [← hc1, execs_pc, hpc]; rfl
  have r1x : ∀ i, NLKeep i → c1.data.regs i = R0 i := fun i ⟨hi, hh, hR'⟩ => by
    obtain ⟨_, hT, _, _, hN, _⟩ := nscr_ne hi
    rw [r1o i hR' hT hN hh, regc i ⟨hi, hh, hR'⟩]
  have r1C : c1.data.regs rC = R0 rC := r1x rC (by decide)
  have r1SB : c1.data.regs rSB = S0 + (encPre enc L (l.take j)).length + 1 := by
    rw [r1o rSB (by decide) (by decide) (by decide) (by decide), sbc]
  have m1low : ∀ x, x < D → c1.data.mem x = m0 x := fun x hx => by
    rw [m1, upd4_ne (by omega) (by omega) (by omega) (by omega),
      memc x (by omega) (Or.inl (by omega))]
  have hdivA : (S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length) / w ≤
      (S0 + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
  have hpreA : NDesPre w (layEnc enc L l[j]) (A.alloc l[j]) c1 := by
    refine ⟨hw, (r1x rONE (by decide)).trans h1, (r1x rZ (by decide)).trans hz,
      (r1x rWR (by decide)).trans hwr, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r1C, r1SB]; exact bitsAt_frame hw (fun x hx => m1low x (by omega)) hbA
    · rw [r1C, r1SB, r1R]; omega
    · rw [r1R, r1Hp]; omega
    · rw [r1C, r1SB]; exact fits_mono hfitS (by omega)
    · rw [r1Hp]; exact fits_mono hfitH (by omega)
  obtain ⟨gA, hA⟩ := hElem j hj
  obtain ⟨hpc2, hpostA, -⟩ := hA.facts hpc1 hpreA
  obtain ⟨c2, hc2⟩ : ∃ c2, gA c1 = c2 := ⟨_, rfl⟩
  rw [hc2] at hpc2 hpostA
  have hpostA' := hpostA
  obtain ⟨hpA, sbA, -, memA, regsA⟩ := hpostA'
  rw [r1Hp] at hpA memA; rw [r1R] at memA
  have r2x : ∀ i, NLKeep i → c2.data.regs i = R0 i := fun i ⟨hi, hh, hR'⟩ => by
    rw [regsA i hi hh, r1x i ⟨hi, hh, hR'⟩]
  have r2R : c2.data.regs rR = nhp A l H j := (regsA rR (by decide) (by decide)).trans r1R
  have c2ONE : c2.data.regs rONE = 1 := (r2x rONE (by decide)).trans h1
  have m2low : ∀ x, x < D → c2.data.mem x = m0 x := fun x hx => by
    rw [memA x (by omega) (Or.inl (by omega)), m1low x hx]
  obtain ⟨m3, r3R, r3o⟩ := nlB2_facts c2 c2ONE
  have hsafe2 : SafeAll w nlB2 c2 :=
    nlB2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega))
  obtain ⟨c3, hc3⟩ : ∃ c3, execs nlB2 c2 = c3 := ⟨_, rfl⟩
  rw [hc3] at m3 r3R r3o
  have hpc3 : c3.pc = ob + 15 + A_cap.len + 3 := by rw [← hc3, execs_pc, hpc2]; rfl
  have hrd : RdPre w [!(l.drop (j + 1)).isEmpty] c3 := by
    refine ⟨hw, by rw [r3o rONE (by decide) (by decide)]; exact c2ONE,
      by rw [r3o rZ (by decide) (by decide), r2x rZ (by decide)]; exact hz,
      by rw [r3o rWR (by decide) (by decide), r2x rWR (by decide)]; exact hwr, ?_, ?_⟩
    · rw [r3o rC (by decide) (by decide), r2x rC (by decide),
        r3o rSB (by decide) (by decide), sbA, r1SB, m3]
      refine bitsAt_frame hw (fun x hx => m2low x ?_) hbF
      simp only [List.length_singleton] at hx
      have : (S0 + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length + 1) / w ≤
          (S0 + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
      omega
    · rw [r3o rC (by decide) (by decide), r2x rC (by decide),
        r3o rSB (by decide) (by decide), sbA, r1SB]
      exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
  obtain ⟨gF, hDF, -, r4N, r4SB, m4, r4o⟩ :=
    flag_read (spec := spec) (M := M) (p := p) (rdAll w) _ _ c3 hpc3 hrd hRd
  have h4N : (gF c3).data.regs rN = (if j + 1 = l.length then 0 else 1) := by
    rw [r4N]
    by_cases hjn : j + 1 = l.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjn), hjn, List.drop_length]; rfl
    · have hne : l.drop (j + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hjn)]
      cases hd : l.drop (j + 1) with
      | nil => exact absurd hd hne
      | cons _ _ => rfl
  have hInvK : nlInvJMap A f l H D S0 R0 m0 (j + 1) (gF c3) :=
    nlInvMap_step A f l H D S0 R0 m0 j hj c c2 (gF c3) h1 hDH hinvJ' (by rw [hc1]; exact hpostA)
      h4N (by rw [r4SB, hc3]) (by rw [m4, hc3]) (fun i hi => by rw [r4o i hi, hc3])
  have hD1 : DetB (spec := spec) w M p ob 15 (fun c' => c' = c) (execs nlB1)
      (fun _ _ => True) 15 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) nlB1 ob hB1).mono'
      (fun c' h' => h' ▸ hsafe1) (fun _ _ _ _ => trivial) le_rfl
  have hA1 : DetB (spec := spec) w M p (ob + 15) A_cap.len (fun c' => c' = c1) gA
      (fun _ _ => True) (A_cap.time l[j]) :=
    hA.mono' (fun c' h => h ▸ hpreA) (fun _ _ _ _ => trivial) le_rfl
  have hD2 : DetB (spec := spec) w M p (ob + 15 + A_cap.len) 3 (fun c' => c' = c2) (execs nlB2)
      (fun _ _ => True) 3 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) nlB2 _ hB2).mono'
      (fun c' h' => h' ▸ hsafe2) (fun _ _ _ _ => trivial) le_rfl
  have h34 := det_seq hD2 hDF (fun c' _ h' _ => by rw [h', hc3])
  have h24 := det_seq hA1 h34 (fun c' _ h' _ => by rw [h', hc2])
  have h14 := det_seq hD1 h24 (fun c' _ h' _ => by rw [h', hc1])
  refine ⟨_, h14.mono' (fun c' h' => h') ?_ ?_⟩
  · rintro c' - e - -; subst e
    show nlInvMap A f l H D S0 R0 m0 k (gF (execs nlB2 (gA (execs nlB1 c'))))
    rw [hc1, hc2, hc3]; refine ⟨by omega, ?_⟩
    rw [show l.length - k = j + 1 by omega]; exact hInvK
  · unfold tBL
    rw [List.getElem?_reverse (by omega), show l.length - 1 - k = j by omega,
      List.getElem?_eq_getElem hj]; simp

private theorem ndesList_map_ok (M : RAMMacros) (p : RAMProgram numRegs)
    (A : NDesI w enc L) (A_cap : NDesCap w t) (hAlloc : A_cap.alloc = A.alloc)
    (f : t.denote → t.denote) (o : ℕ) (l : List t.denote) (hfitL : Fits w l.length)
    (hElem : ∀ (j : ℕ) (hj : j < l.length),
      BlockAt p (o + 9 + 16 + 1 + 15) (A_cap.code (o + 9 + 16 + 1 + 15)) →
      ∃ gA, DetB (spec := spec) w M p (o + 9 + 16 + 1 + 15) A_cap.len
        (NDesPre w (layEnc enc L l[j]) (A_cap.alloc l[j])) gA
        (NDesPost w enc t (f l[j]) (layEnc enc L l[j]) (A_cap.alloc l[j])) (A_cap.time l[j]))
    (hc : BlockAt p o ((ndesListCap A_cap).code o)) :
    ∃ g, DetB (spec := spec) w M p o (ndesListCap A_cap).len
      (NDesPre w (layEnc enc (Lay.list L) l) ((ndesListCap A_cap).alloc l)) g
      (NDesPost w enc (.list t) (l.map f) (layEnc enc (Lay.list L) l)
        ((ndesListCap A_cap).alloc l))
      ((ndesListCap A_cap).time l) := by
  have hallL : (ndesListCap A_cap).alloc l = nlAlloc A l := by simp [ndesListCap, nlAlloc, hAlloc]
  rw [hallL]; simp only [ndesListCap] at hc ⊢; rw [layEnc_list]
  obtain ⟨hP, hR1⟩ := blockAt_app hc (by rfl : nlPre.length = 9)
  obtain ⟨hRd0, hR2⟩ := blockAt_app hR1 (rdFix_length 1 (o + 9))
  obtain ⟨hbrB, hR3⟩ := blockAt_app (b₁ := [_]) hR2 rfl
  rw [List.length_singleton] at hR3
  obtain ⟨hB1, hR4⟩ := blockAt_app hR3 (by rfl : nlB1.length = 15)
  obtain ⟨hAc, hR5⟩ := blockAt_app hR4 (A_cap.code_length _)
  obtain ⟨hB2, hR6⟩ := blockAt_app hR5 (by rfl : nlB2.length = 3)
  obtain ⟨hRd, hR7⟩ := blockAt_app hR6 (rdFix_length 1 _)
  obtain ⟨hJB, hE⟩ := blockAt_app (b₁ := [_]) hR7 rfl
  rw [List.length_singleton] at hE
  have hbr := hbrB.singleton; have hj := hJB.singleton
  rw [show o + 9 + 16 + 1 + 15 + A_cap.len + 3 + 16 =
    o + 9 + 16 + 1 + (15 + (A_cap.len + (3 + 16))) by omega] at hj
  rw [show o + 9 + 16 + 1 + 15 + A_cap.len + 3 + 16 + 1 =
    o + 9 + 16 + (15 + (A_cap.len + (3 + 16)) + 2) by omega] at hE
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨hw, h1, hz, hwr, hbits, hsR, hDH, hfitS, hfitH⟩ := hpre
  set H := c0.data.regs regHp; set D := c0.data.regs rR; set S0 := c0.data.regs rSB
  have hBody := fun k => nlInvMap_body (spec := spec) M p A A_cap f l H D S0 c0.data.regs
    c0.data.mem (o + 9 + 16 + 1) (fun j hj => by simpa only [hAlloc] using hElem j hj hAc)
    hw h1 hz hwr hbits hsR hDH hfitS hfitH hB1 hB2 hRd k
  have hbs1 : 1 ≤ (layEncList enc L l).length := by
    rw [layEncList_head (enc := enc) (L := L) l]; simp
  obtain ⟨mP, rPR, rPHp, rPo⟩ := nlPre_facts c0 h1 hz
  have hsafeP : SafeAll w nlPre c0 := nlPre_safe c0 h1 (fits_mono hfitH (by unfold nlAlloc; omega))
  obtain ⟨cP, hcP⟩ : ∃ cP, execs nlPre c0 = cP := ⟨_, rfl⟩
  rw [hcP] at mP rPR rPHp rPo
  have hpcP : cP.pc = o + 9 := by rw [← hcP, execs_pc, hpc]; rfl
  have mPlow : ∀ x, x < D → cP.data.mem x = c0.data.mem x := fun x hx => by
    rw [mP, upd4_ne (by omega) (by omega) (by omega) (by omega)]
  have rPx : ∀ i, NLKeep i → cP.data.regs i = c0.data.regs i := fun i ⟨hi, hh, hR'⟩ => by
    obtain ⟨hX, hT, _, _, hN, _⟩ := nscr_ne hi; exact rPo i hR' hX hT hN hh
  have hb0 := hbits; rw [layEncList_head (enc := enc) (L := L) l] at hb0
  obtain ⟨hbF0, -⟩ := (bitsAt_append (xs := [!l.isEmpty]) (ys := _)).mp hb0
  have hrd0 : RdPre w [!l.isEmpty] cP := by
    refine ⟨hw, (rPx rONE (by decide)).trans h1, (rPx rZ (by decide)).trans hz,
      (rPx rWR (by decide)).trans hwr, ?_, ?_⟩
    · rw [rPx rC (by decide), rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
      refine bitsAt_frame hw (fun x hx => mPlow x ?_) hbF0
      simp only [List.length_singleton] at hx
      have : (c0.data.regs rSB + 1) / w ≤ (S0 + (layEncList enc L l).length) / w :=
        Nat.div_le_div_right (by dsimp only [S0]; omega)
      omega
    · rw [rPx rC (by decide), rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
  obtain ⟨gF0, hDF0, -, rFN, rFSB, mF, rFo⟩ :=
    flag_read (spec := spec) (M := M) (p := p) (rdAll w) _ _ cP hpcP hrd0 hRd0
  obtain ⟨c1, hc1⟩ : ∃ c1, gF0 cP = c1 := ⟨_, rfl⟩
  rw [hc1] at rFN rFSB mF rFo
  have hInv0 : nlInvMap A f l H D S0 c0.data.regs c0.data.mem l.length c1 := by
    refine ⟨le_rfl, ?_⟩; rw [Nat.sub_self]
    refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, ?_, ?_, ?_,
      fun h => absurd h (Nat.lt_irrefl 0), fun i hi => absurd hi (by omega),
      fun i _ hi => absurd hi (by omega), fun a ha hout => ?_⟩
    · rw [rFN]; cases l <;> rfl
    · rw [rFo rR (by decide), rPR]
    · rw [rFo regHp (by decide), rPHp, nhp_zero]
    · rw [rFSB, rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [encPre, S0]
    · rw [rFo i hi.1, rPx i hi]
    · rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [mF, mP, Function.update_of_ne (by omega), Function.update_self]
    · rw [mF, mP, Function.update_self]; rfl
    · rw [nhp_zero] at hout; rw [mF, mP, upd4_ne ha (by omega) (by omega) (by omega)]
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (o := o + 9 + 16)
    (lb := 15 + (A_cap.len + (3 + 16))) (tBL A_cap.time l) (.eq rN rZ)
    (nlInvMap A f l H D S0 c0.data.regs c0.data.mem)
    (fun c => l.length - c.data.mem H) hbr hj (fun _ _ _ h => h)
    (fun c _ h => by
      obtain ⟨-, -, hN, -, -, -, hregs, -⟩ := h
      simp [condHolds, hN, (hregs rZ (by decide)).trans hz])
    (fun k c _ h => by
      obtain ⟨hk, -, hN, -, -, -, hregs, -⟩ := h
      have hne : l.length - (k + 1) ≠ l.length := by omega
      simp [condHolds, hN, hne, (hregs rZ (by decide)).trans hz])
    (fun k c h => by
      obtain ⟨hk, -, -, -, -, -, -, -, hH, -⟩ := h; simp only [hH]; omega)
    hBody l.length
  have hEp : DetB (spec := spec) w M p (o + 9 + 16 + (15 + (A_cap.len + (3 + 16)) + 2)) 3
      (nlInvMap A f l H D S0 c0.data.regs c0.data.mem 0) (execs nlB2) (fun _ _ => True) 3 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) nlB2 _ hE).mono'
      (fun c h => by
        obtain ⟨-, -, -, hRr, -, -, hregs, -⟩ := h
        exact nlB2_safe c ((hregs rONE (by decide)).trans h1)
          (by rw [hRr]; exact fits_mono hfitH (by omega)))
      (fun _ _ _ _ => trivial) le_rfl
  have hLE := det_seq hL hEp (fun c _ _ h => h)
  have hFLE := det_seq hDF0 hLE (fun c _ e _ => by rw [e, hc1]; exact hInv0)
  have hD0 : DetB (spec := spec) w M p o 9 (fun c => c = c0) (execs nlPre) (fun _ _ => True) 9 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) nlPre o hP).mono'
      (fun c h => h ▸ hsafeP) (fun _ _ _ _ => trivial) le_rfl
  have hAll := det_seq hD0 hFLE (fun c _ e _ => by rw [e, hcP])
  refine ⟨_, hAll.mono' (fun c h => h) ?_ ?_⟩
  · rintro c - e ⟨-, -, hfin, -⟩ -; subst e
    show NDesPost w enc (.list t) (l.map f) (layEncList enc L l) (nlAlloc A l) c
      (execs nlB2 (gL (gF0 (execs nlPre c))))
    rw [hcP, hc1] at hfin ⊢
    obtain ⟨cf, hcf⟩ : ∃ cf, gL c1 = cf := ⟨_, rfl⟩
    rw [hcf] at hfin ⊢; obtain ⟨-, hJ⟩ := hfin; rw [Nat.sub_zero] at hJ
    obtain ⟨-, -, rRf, hpf, sbf, regsf, mDf, mHf, mSf, -, m1f, mlinkf, mreprf, memf⟩ := hJ
    rw [nhp_length] at hpf memf
    have cfONE : cf.data.regs rONE = 1 := (regsf rONE (by decide)).trans h1
    obtain ⟨mE, rER, rEo⟩ := nlB2_facts cf cfONE
    rw [rRf, mSf] at rER
    have hfull := encPre_length_full (enc := enc) (L := L) l
    refine ⟨by rw [rEo regHp (by decide) (by decide), hpf], ?_, fun hb' hle => ?_,
      fun a ha hout => ?_, fun i hi hh => ?_⟩
    · rw [rEo rSB (by decide) (by decide), sbf]; omega
    · rw [mE, mDf]
      have hcp := cellPtr_of_links cf.data.mem H (nhp A l H) l.length m1f mlinkf
      have hlenM : (l.map f).length = l.length := List.length_map f
      refine ⟨by omega, hle, by unfold nlAlloc; omega, by rw [hlenM]; exact mHf,
        by rw [hlenM]; exact hfitL, fun k hk => ?_⟩
      have hk' : k < l.length := by simpa [hlenM] using hk
      rw [hcp k hk']
      have hk1 := nhp_succ A l H k hk'; have hk2 := nhp_le A l H (k + 1); have hk0 := nhp_ge A l H k
      refine ⟨by omega, by omega, ?_⟩
      have hget : (l.map f).get ⟨k, hk⟩ = f l[k] := by simp
      rw [hget]
      exact Repr_lower_all (by omega) t _ _ (Repr_mono w enc _ hk2 t _ _ (mreprf k hk' hk'))
    · rw [mE, memf a ha (by omega)]
    · by_cases hRi : i = rR
      · subst hRi; exact rER
      · rw [rEo i hRi (nscr_ne hi).2.1, regsf i ⟨hi, hh, hRi⟩]
  · rw [loopT_tBL]

end ClampedListDesRun

end ClampedListDes

private theorem ndesSumCap_arm_ok {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    {t u subT : Ty S} (A : NDesCap w t) (B : NDesCap w u) (subC : NDesCap w subT)
    (o armOff allocSub timeSub : ℕ) (b : Bool) (tagR : Fin numRegs) (htR : tagR = rZ ∨ tagR = rONE)
    (vSub : subT.denote) (vSum : (Ty.sum t u).denote) (bs : List Bool)
    (htagVal : ∀ (c : RAMCfg numRegs), c.data.regs rZ = 0 → c.data.regs rONE = 1 →
      c.data.regs tagR = if b then 1 else 0)
    (hreprSum : ∀ mem hb hp, 0 < hp → hb ≤ hp →
      mem hp = (if b then 1 else 0) →
      Repr w enc (hp + (1 + 2)) (hp + (1 + 2 + allocSub)) mem subT vSub (mem (hp + 1)) →
      Repr w enc hb (hp + (1 + 2 + allocSub)) mem (.sum t u) vSum hp)
    (hc : BlockAt p o ((ndesSumCap A B).code o))
    (hArmOff : armOff = if b then o + 16 + 1 else o + 16 + (7 + (B.len + 2)) + 2)
    (hArmLen : subC.len = if b then B.len else A.len)
    (hArmBlk :
      BlockAt p (o + 16 + 1) (desSumArmP rONE ++ (B.code (o + 16 + 1 + 7) ++ desRestoreR)) →
      BlockAt p (o + 16 + (7 + (B.len + 2)) + 2)
        (desSumArmP rZ ++ (A.code (o + 16 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)) →
      BlockAt p armOff (desSumArmP tagR ++ (subC.code (armOff + 7) ++ desRestoreR)))
    (hSub : BlockAt p (armOff + 7) (subC.code (armOff + 7)) →
      ∃ gS, DetB (spec := spec) w M p (armOff + 7) subC.len
        (NDesPre w bs allocSub) gS (NDesPost w enc subT vSub bs allocSub) timeSub) :
    ∃ g, DetB (spec := spec) w M p o (ndesSumCap A B).len
      (NDesPre w (b :: bs) (3 + allocSub)) g
      (NDesPost w enc (.sum t u) vSum (b :: bs) (3 + allocSub))
      ((16 * 1 + 8) + ((7 + (timeSub + 2)) + 2)) := by
  simp only [ndesSumCap] at hc
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desSumArmP rONE ++ (B.code (o + 16 + 1 + 7) ++ desRestoreR)).length =
      7 + (B.len + 2) := by simp [desSumArmP, desRestoreR, B.code_length]; omega
  have hTl :
      (desSumArmP rZ ++ (A.code (o + 16 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
        7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, hTl] at hbr hj hE hT
  obtain ⟨hPb, hrest⟩ := blockAt_app (hArmBlk hE hT) (by rfl : (desSumArmP tagR).length = 7)
  obtain ⟨hAc, hRb⟩ := blockAt_app hrest (subC.code_length _)
  obtain ⟨gS, hS⟩ := hSub hAc
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  have hpre0 : NDesPre w (b :: bs) (1 + 2 + allocSub) c0 := by
    rw [show 1 + 2 + allocSub = 3 + allocSub by omega]; exact hpre
  have hRhp := hpre.Rhp
  have hfitH := hpre.fitH
  simp only [List.length_cons] at hfitH
  obtain ⟨g0, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) b _ _ o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at hpc1 r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
  have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
  have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
  have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
  have h1Tag : c1.data.regs tagR = if b then 1 else 0 := htagVal c1 h1Z h1ONE
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts tagR htR (goto c1 armOff) h1ONE
  simp only [goto_data, m1, r1R, r1Hp, h1Tag] at mP rPR rPHp rPo
  have hsafeP : SafeAll w (desSumArmP tagR) (goto c1 armOff) := by
    rcases htR with rfl | rfl <;> (
      simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs,
        MainSecurity.RAMBinOp.eval, h1ONE, r1Hp]
      exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩)
  obtain ⟨gE, hE2⟩ := arm_core (spec := spec) (M := M) (p := p) (enc := enc)
    (t' := .sum t u) vSub vSum b _ _ _ _ gS (desSumArmP tagR) 7 1 armOff c0 (goto c1 armOff)
    rfl hPb hS hRb hpre0 hsafeP (by omega) (by omega)
    (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact r1SB)
    (fun i hi hR' hh => by
      rw [rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh]; exact r1o i hi)
    (by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self])
    (by rw [mP, Function.update_self])
    (fun x hx hout => by
      rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
        Function.update_of_ne (by rcases hout with h' | h' <;> omega), Function.update_of_ne hx])
    (fun mem hlow hr hb' hle => hreprSum mem hb' (c0.data.regs regHp) (by omega) hle
      (by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega),
            Function.update_self])
      hr)
  obtain ⟨gI, hI2⟩ : ∃ gI,
      DetB (spec := spec) w M p (o + 16) ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
        (fun c => c = c1) gI (fun c c' => c = c1 → NDesPost w enc (.sum t u) vSum (b :: bs)
          (1 + 2 + allocSub) c0 c') ((7 + (timeSub + 2)) + 2) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hArmOff hArmLen
      subst hArmOff; rw [hArmLen] at hE2
      exact ⟨_, (det_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hE2
        (fun c _ e => by subst e; simp [condHolds, r1N, h1Z]) (fun c _ e => by rw [e])).mono'
        (fun _ h => h) (fun c c' h hq e => by
          have := hq (by rw [e]); unfold NDesPost at this ⊢; simpa only [goto_data] using this)
        le_rfl⟩
    · simp only [↓reduceIte] at hArmOff hArmLen
      subst hArmOff; rw [hArmLen] at hE2
      exact ⟨_, (det_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hE2
        (fun c _ e => by subst e; simp [condHolds, r1N, h1Z]) (fun c _ e => by rw [e])).mono'
        (fun _ h => h) (fun c c' h hq e => by
          have := hq (by rw [e]); unfold NDesPost at this ⊢; simpa only [goto_data] using this)
        le_rfl⟩
  have h01 := det_seq hD0 hI2 (fun c _ h' _ => by rw [h', hc1])
  refine ⟨_, h01.mono' (fun c h' => h') (fun c _ e hq _ => ?_) le_rfl⟩
  subst e; subst hc1
  simpa only [show 1 + 2 + allocSub = 3 + allocSub by omega] using hq.2 rfl

section SLayPtClamp

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Saturating `sLayPtCap` correctness:** for any `adm` type `t`, `Fits w capNat`, and any value
`v` whose `sLayPt` bit-encoding fits a `w`-bit word (`Fits w |layEnc … v|`), `sLayPtCap`
deterministically produces `clampNat capNat t h v` in `alloc v` words and `time v` steps. -/
theorem sLayPt_ndes_clamp_ok {w capNat : ℕ} (hw : 0 < w)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), adm ℓ Pt t = true →
      ∀ (o : ℕ) (v : t.denote),
        Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length →
        BlockAt p o ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).code o) →
        ∃ g, DetB (spec := spec) w M p o
          (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).len
          (NDesPre w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v)
            ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v))
          g
          (NDesPost w (aEnc ℓ Pt) t (clampNat capNat t h v)
            (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v)
            ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v))
          ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).time v)
  | .unit, h, ha, o, v, _, hc =>
      (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt .unit h) (sLayPt_layW w .unit h)).ok M p o v
        (sLayPt_layOK hPt .unit h ha v) trivial hc
  | .bool, h, ha, o, v, _, hc =>
      (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt .bool h) (sLayPt_layW w .bool h)).ok M p o v
        (sLayPt_layOK hPt .bool h ha v) trivial hc
  | .base b, h, ha, o, v, hfit, hc =>
      (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.base b) h) (sLayPt_layW w (.base b) h)).ok M p o v
        (sLayPt_layOK hPt (.base b) h ha v)
        (by simpa only [sLayPt, layEnc, ValFitsW] using hfit) hc
  | .nat, _, _, o, v, _, hc => by
      simp only [sLayPtCap, ndesNatCap, sLayPt, clampNat] at hc ⊢
      rw [layEnc_nat]
      have hb51 : (rdNat o ++ clampRegCode capNat).length = 51 := by
        simp [rdNat_length, clampRegCode]
      have hb := (blockAt_app hc hb51).1
      obtain ⟨hbR, hbC⟩ := blockAt_app hb (rdNat_length o)
      obtain ⟨gR, hgR⟩ := (rdAll w spec M p).1 o v hbR
      rw [rdNat_length] at hgR
      have hC : DetB (spec := spec) w M p (o + 48) 3 (fun _ => True) (execs (clampRegCode capNat))
          (fun _ _ => True) 3 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) (clampRegCode capNat) (o + 48) hbC).mono'
          (fun c _ => clampRegCode_safe hcapNat c) (fun _ _ _ _ => trivial) le_rfl
      have hRC := det_seq
        (hgR.mono' (Pre' := NDesPre w (BitCodec.encode v) 0) (fun c hpre => rdPre_of hpre)
          (fun _ _ _ h => h) le_rfl)
        hC (fun _ _ _ _ => trivial)
      have hv' : Fits w (min (v : ℕ) capNat) := fits_mono hcapNat (Nat.min_le_right v capNat)
      have hcapLe : capNat ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt hcapNat
      refine leaf_ok (spec := spec) (enc := aEnc ℓ Pt) (t := .nat) (min v capNat) _ 0 _ 51 rN _
        hb51 o _
        (hRC.mono' (fun c h => h) (fun c _ _ hq => ?_) le_rfl) hc
      obtain ⟨⟨hN, hSB, hM, hRg⟩, -⟩ := hq
      obtain ⟨hNc, hMc, hRgc⟩ := clampRegCode_facts capNat (gR c)
      have hmin : min (min (v : ℕ) (2 ^ w - 1)) capNat = min (v : ℕ) capNat := by
        rw [Nat.min_assoc, Nat.min_eq_right hcapLe]
      exact leafQ_of_rd (min v capNat) _ _ (fun _ _ _ => ⟨rfl, hv'⟩) c _
        ⟨by rw [hNc, hN, hmin],
         by rw [hRgc rSB (by decide) (by decide) (by decide), hSB],
         by rw [hMc, hM],
         fun i h1 h2 h3 h4 h5 h6 => by
           rw [hRgc i h4 h1 h5, hRg i h1 h2 h3 h4 h5 h6]⟩
  | .prod t u, h, ha, o, (v1, v2), hfit, hc => by
      obtain ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.1 ha
      have hfit1 : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h.1) v1).length :=
        fits_mono hfit (by simp [sLayPt, layEnc])
      have hfit2 : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u h.2) v2).length :=
        fits_mono hfit (by simp [sLayPt, layEnc])
      simp only [sLayPtCap, ndesProdCap, sLayPt, clampNat] at hc ⊢
      rw [layEnc_prod]
      obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
      obtain ⟨hAc, hrest⟩ := blockAt_app hrest
        ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1).code_length _)
      obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
      obtain ⟨hBc, hP3⟩ := blockAt_app hrest
        ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2).code_length _)
      obtain ⟨gA, hA⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt M p t h.1 ha1 (o + 6)
        v1 hfit1 hAc
      obtain ⟨gB, hB⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt M p u h.2 ha2
        (o + 6 + (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1).len + 1) v2 hfit2 hBc
      exact prod_core (spec := spec) (clampNat capNat t h.1 v1) (clampNat capNat u h.2 v2) _ _ _ _
        _ _ _ _ o gA gB hA hB hP1 hP2 hP3
  | .opt t, h, _, o, none, _, hc => by
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h
      change BlockAt p o ((ndesOptCap A).code o) at hc
      change ∃ g, DetB (spec := spec) w M p o (ndesOptCap A).len _ g _ _
      simp only [ndesOptCap] at hc ⊢
      obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, _, hT⟩ := iteC_parts (p := p) hI
      have hEl : (desOptArmP ++ (A.code (o + 16 + 1 + 5) ++ desRestoreR)).length =
          5 + (A.len + 2) := by simp [desOptArmP, desRestoreR, A.code_length]; omega
      simp only [hEl, List.length_singleton] at hbr hj hT
      simp only [sLayPtCap, ndesOptCap, sLayPt, clampNat, layEnc_opt_none]
      refine det_point _ _ (fun c0 hpc hpre => ?_)
      obtain ⟨g0, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
        tag_read (spec := spec) (M := M) (p := p) (rdAll w) false [] _ o c0 hpc hpre hRd
      obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
      rw [hc1] at hpc1 r1N r1SB m1 r1o
      have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
      have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
      have hTN : DetB (spec := spec) w M p (o + 16 + (5 + (A.len + 2)) + 2) 1
          (fun c => c = goto c1 (o + 16 + (5 + (A.len + 2)) + 2)) (execs [.store rR rZ])
          (fun c c' => c = goto c1 (o + 16 + (5 + (A.len + 2)) + 2) →
            NDesPost w (aEnc ℓ Pt) (.opt t) none [false] 0 c0 c') 1 := by
        refine (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rZ] _ hT).mono'
          (fun _ _ => by simp [SafeAll, Safe]) (fun c _ _ _ e => ?_) le_rfl
        subst e
        refine ⟨by simp [execs, exec, r1o regHp (by decide)],
          by simp [execs, exec, r1SB],
          fun _ _ => by simp [execs, exec, r1R, h1Z]; rfl,
          fun a ha _ => by simp [execs, exec, r1R, Function.update_of_ne ha, m1],
          fun i hi _ => by simp [execs, exec, r1o i hi]⟩
      have hI2 := det_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hTN
        (fun c _ e => by subst e; simp [condHolds, r1N, h1Z]) (fun c _ e => by rw [e])
      have h01 := det_seq hD0 hI2 (fun c _ h' _ => by rw [h', hc1])
      refine ⟨_, h01.mono' (fun c h' => h') (fun c _ e hq _ => ?_) le_rfl⟩
      subst e; subst hc1; exact hq.2 rfl
  | .opt t, h, ha, o, some a, hfit, hc => by
      have hfita : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) a).length :=
        fits_mono hfit (by simp [sLayPt, layEnc])
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h
      change BlockAt p o ((ndesOptCap A).code o) at hc
      change ∃ g, DetB (spec := spec) w M p o (ndesOptCap A).len _ g _ _
      simp only [ndesOptCap] at hc ⊢
      obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
      have hEl : (desOptArmP ++ (A.code (o + 16 + 1 + 5) ++ desRestoreR)).length =
          5 + (A.len + 2) := by simp [desOptArmP, desRestoreR, A.code_length]; omega
      simp only [hEl, List.length_singleton] at hbr hj hT
      simp only [sLayPtCap, ndesOptCap, sLayPt, clampNat, layEnc_opt_some]
      obtain ⟨hPb, hrest⟩ := blockAt_app hE (by rfl : desOptArmP.length = 5)
      obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
      obtain ⟨gA, hA⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt M p t h ha
        (o + 16 + 1 + 5) a hfita hAc
      refine det_point _ _ (fun c0 hpc hpre => ?_)
      have hpre0 : NDesPre w (true :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) a) (0 + 2 + A.alloc a)
          c0 := by
        rw [show 0 + 2 + A.alloc a = 2 + A.alloc a by omega]; exact hpre
      have hRhp := hpre.Rhp
      have hfitH := hpre.fitH
      simp only [List.length_cons] at hfitH
      obtain ⟨g0, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
        tag_read (spec := spec) (M := M) (p := p) (rdAll w) true _ _ o c0 hpc hpre hRd
      obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
      rw [hc1] at hpc1 r1N r1SB m1 r1o
      have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
      have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
      have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
      have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
      obtain ⟨mP, rPR, rPHp, rPo⟩ := desOptArmP_facts (goto c1 (o + 16 + 1)) h1ONE
      simp only [goto_data, m1, r1R, r1Hp] at mP rPR rPHp rPo
      have hsafeP : SafeAll w desOptArmP (goto c1 (o + 16 + 1)) := by
        simp +decide [desOptArmP, goto, SafeAll, Safe, exec, set_regs,
          MainSecurity.RAMBinOp.eval, h1ONE, r1Hp]
        exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
      obtain ⟨gE, hE2⟩ := arm_core (spec := spec) (M := M) (p := p) (enc := aEnc ℓ Pt)
        (t' := .opt t) (clampNat capNat t h a) (some (clampNat capNat t h a)) true _ _ _ _ gA
        desOptArmP 5 0 (o + 16 + 1) c0 (goto c1 (o + 16 + 1)) rfl hPb hA hRb hpre0 hsafeP
        (by omega) (by omega) (by rw [rPo rSB (by decide) (by decide) (by decide)]; exact r1SB)
        (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 hh]; exact r1o i hi)
        (by rw [mP, Function.update_of_ne (by omega), Function.update_self])
        (by simp only [Nat.add_zero]; rw [mP, Function.update_self])
        (fun x hx hout => by
          rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
            Function.update_of_ne hx])
        (fun mem _ hr hb' hle => by
          simp only [Nat.zero_add, Nat.add_zero] at hr ⊢
          exact ⟨by omega, hle, by omega, Repr_lower_all (by omega) t _ _ hr⟩)
      have hI2 := det_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hE2
        (fun c _ e => by subst e; simp [condHolds, r1N, h1Z]) (fun c _ e => by rw [e])
      have h01 := det_seq hD0 hI2 (fun c _ h' _ => by rw [h', hc1])
      refine ⟨_, h01.mono' (fun c h' => h') (fun c _ e hq _ => ?_) le_rfl⟩
      subst e; subst hc1
      have := hq.2 rfl
      unfold NDesPost at this ⊢
      simpa only [goto_data] using this
  | .sum t u, h, ha, o, .inl a, hfit, hc => by
      dsimp only [sLayPtCap, ndesSumCap, sLayPt, clampNat] at hc ⊢; rw [layEnc_sum_inl]
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1
      let B := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2
      exact ndesSumCap_arm_ok M p A B A o (o + 16 + (7 + (B.len + 2)) + 2) (A.alloc a) (A.time a)
        false rZ (Or.inl rfl) (clampNat capNat t h.1 a) (.inl (clampNat capNat t h.1 a)) _
        (fun _ hZ _ => hZ)
        (fun _ _ _ hpos hle htag hr =>
          ⟨hpos, hle, by omega, htag, Repr_lower_all (by omega) t _ _ hr⟩)
        hc rfl rfl (fun _ hT => hT)
        (fun hAc => sLayPt_ndes_clamp_ok hw hcapNat hPt M p t h.1
          (Bool.and_eq_true_iff.1 ha).1 _ a (fits_mono hfit (by simp [sLayPt, layEnc])) hAc)
  | .sum t u, h, ha, o, .inr bv, hfit, hc => by
      dsimp only [sLayPtCap, ndesSumCap, sLayPt, clampNat] at hc ⊢; rw [layEnc_sum_inr]
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1
      let B := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2
      exact ndesSumCap_arm_ok M p A B B o (o + 16 + 1) (B.alloc bv) (B.time bv)
        true rONE (Or.inr rfl) (clampNat capNat u h.2 bv) (.inr (clampNat capNat u h.2 bv)) _
        (fun _ _ hONE => hONE)
        (fun _ _ _ hpos hle htag hr =>
          ⟨hpos, hle, by omega, htag, Repr_lower_all (by omega) u _ _ hr⟩)
        hc rfl rfl (fun hE _ => hE)
        (fun hAc => sLayPt_ndes_clamp_ok hw hcapNat hPt M p u h.2
          (Bool.and_eq_true_iff.1 ha).2 _ bv (fits_mono hfit (by simp [sLayPt, layEnc])) hAc)
  | .list t, h, ha, o, l, hfit, hc => by
      simp only [sLayPt, layEnc] at hfit
      have hfitL : Fits w l.length :=
        fits_mono hfit (Nat.le_of_lt (length_lt_layEncList (sLayPt ℓ Pt t h) l))
      exact ndesList_map_ok (spec := spec) M p
        (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w (.list t) h))
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h)
        (sLayPtCap_alloc_eq hw t h)
        (clampNat capNat t h) o l hfitL
        (fun j hj hAc =>
          sLayPt_ndes_clamp_ok hw hcapNat hPt M p t h ha _ l[j]
            (fits_mono hfit (mem_layEnc_le_layEncList (sLayPt ℓ Pt t h) l l[j]
              (List.getElem_mem hj)))
            hAc)
        hc
  | .tbl _, h, _, _, _, _, _ => h.elim

/-- **Generic clamped `DesFOKN` wrapper** around `sLayPtDesCodeCap` for any budget `tD`
dominating `alloc + time + |layEnc| + w + 16` (used by both `ndesTD` and `ndesTD65`). -/
theorem sLayPt_desFOKN_clamp_gen {w capNat : ℕ} (hw : 0 < w)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (tD : ℕ → ℕ)
    (htD : ∀ y : t.denote,
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).alloc y +
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)).time y +
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length + w + 16 ≤
        tD (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y).length)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayPtDesCodeCap w hw capNat t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLenCap w hw capNat t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t tD
      (fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y ∧
        Fits w bs.length ∧
        v = clampNat capNat t (adm_noTbl t ha) y) := by
  intro pre bs v ⟨y, hbs, hfit, hv⟩
  subst hbs hv
  let hnt := adm_noTbl t ha
  let capD := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t hnt
  let encY := layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t hnt) y
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w regC regQ)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (capD.code_length (o + 8))
  rw [show o + 8 + capD.len = o + (8 + capD.len) by omega] at hbL
  obtain ⟨gD, hD⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p t hnt ha (o + 8) y
    hfit hbD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => packBits_length hw xs
  have hbd := htD y
  let Pre := DesFPreN w hb regC regQ regT (tD encY.length) pre encY
  have hP : DetB (spec := spec) w M p o 8 Pre (execs (nwP w regC regQ)) (fun _ _ => True) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w regC regQ) o hbP).mono'
      (fun c hpre => by
        obtain ⟨hoff, -, -, hin, -, -, hfit'⟩ := hpre
        rw [hplen, List.length_append] at hin
        have := div_le_wordsFor (w := w) (pre.length + encY.length)
        have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length encY.length)
        dsimp only [encY] at hfit'
        refine nwP_safe hw nwRegs_regC_regQ c (fits_mono hfit' ?_) (fits_mono hfit' (by omega))
        rw [hoff]; omega)
      (fun _ _ _ _ => trivial) le_rfl
  have hL : DetB (spec := spec) w M p (o + (8 + capD.len)) 1 (fun _ => True)
      (execs [.load regX rR]) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load regX rR] _ hbL).mono'
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have h1 := det_seq hP hD (fun c _ hpre _ => by
    obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) nwRegs_regC_regQ c
    obtain ⟨hoff, -, hW, hin, -, -, hfit'⟩ := hpre
    rw [hplen, List.length_append] at hin
    have hdiv := div_le_wordsFor (w := w) (pre.length + encY.length)
    have hsp := div_split hw pre.length encY.length
    have hmod := Nat.mod_lt pre.length hw
    have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length encY.length)
    dsimp only [encY] at hin hfit' hdiv hsp h2
    rw [hoff] at rC1 rSB1
    refine ⟨hw, rONE1, rZ1, rWR1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m1, rC1, rSB1]; exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
    · rw [rC1, rSB1, rR1]; omega
    · rw [rR1, rHp1]; omega
    · rw [rC1, rSB1]; exact fits_mono hfit' (by omega)
    · rw [rHp1]; exact fits_mono hfit' (by omega))
  have h2 := det_seq h1 hL (fun _ _ _ _ => trivial)
  have hQF : QFree (sLayPtDesCodeCap w hw capNat t hnt o) :=
    (qfree_nwP w regC regQ).append ((capD.qfree _).append (qfree_lit rfl))
  have hNQ := noQ_of_block hc hQF
  rw [sLayPtDesCodeCap_length] at hNQ
  refine ⟨_, h2.mono (fun c hc' => hc') (fun c c' hcc hh => ?_) (by omega)⟩
  obtain ⟨hpc, hpre⟩ := hcc
  obtain ⟨hpc', rfl, ⟨⟨-, hpost⟩, -⟩⟩ := hh
  refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) nwRegs_regC_regQ c
  obtain ⟨hHp, -, hRep, hMem, hRegs⟩ := hpost
  let cD := gD (execs (nwP w regC regQ) c)
  obtain ⟨mL, rLd, rLo⟩ := load_facts regX cD
  obtain ⟨-, -, -, -, -, hbhp, -⟩ := hpre
  have hRR : cD.data.regs rR = c.data.regs regHp + 1 := by
    rw [hRegs rR (by decide) (by decide), rR1]
  have hHp' : (execs [.load regX rR] cD).data.regs regHp = c.data.regs regHp + 2 + capD.alloc y := by
    rw [rLo regHp (Ne.symm regX_ne_regHp), hHp, rHp1]
  refine ⟨?_, ?_, ?_, ?_, hq, fun i hi => ?_⟩
  · rw [hHp', mL, rLd, hRR]
    have := hRep hb (by rw [rHp1]; omega)
    rwa [rHp1, rR1] at this
  · rw [hHp']; omega
  · rw [hHp']; dsimp only [capD, encY]; omega
  · intro a ha
    rw [mL, hMem a (by rw [rR1]; omega) (Or.inl (by rw [rHp1]; omega)), m1]
  · obtain ⟨hs, hh, h1', hz, hwr, hcc, hrr, hd⟩ := keep_regFp i hi
    obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
    rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1' hz hrr hh]

/-- **Clamped `DesFOKN` wrapper** around `sLayPtDesCodeCap`: decodes any `bs = layEnc … y` with
`Fits w bs.length` into `clampNat capNat t h y` in budget `ndesTD (sLayPt ℓ Pt t h) w bs.length`. -/
theorem sLayPt_desFOKN_clamp {w capNat : ℕ} (hw : 0 < w)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayPtDesCodeCap w hw capNat t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLenCap w hw capNat t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t
      (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y ∧
        Fits w bs.length ∧
        v = clampNat capNat t (adm_noTbl t ha) y) :=
  sLayPt_desFOKN_clamp_gen hw hcapNat hPt t ha (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
    (fun y => by
      have hcost := sLayPtCap_cost (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw t (adm_noTbl t ha) y
      unfold ndesTD; nlinarith [hcost])
    M p o hb hc

end SLayPtClamp

/-! ## 3. Clamped `queryPrimOKN_clamp` against `ValFitsW`-relativized `AnsPred` -/

section ClampedQueryPrim

open Classical OracleComp in
private theorem guardRun_queryThen_clamp {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (A A₀ : AnsPred I) (g : I.Tag) (x : (I.dom g).denote)
    (clamp : (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ a, A g x a → A₀ g x a ∧ clamp a = a)
    {σ : Type} (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A₀ g x a then pure (some (clamp a, G a)) else pure none) =
      (simulateQ (ansGuard I A)
        (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run := by
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr (fun a => ?_)
  by_cases ha : A g x a
  · obtain ⟨ha₀, hcl⟩ := hA_imp a ha; simp [ha, ha₀, hcl]; rfl
  · simp [ha]; rfl

section QueryPrimBody

private abbrev bseq := @Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}

private theorem queryTailN_clamp {A₀ : AnsPred I} {p : RAMProgram numRegs}
    {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ} {rawT : Ty S}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (v : rawT.denote)
    (hA₀ : A₀ g x a)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs v)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc rawT v eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w eP).length ≤ eP.length := packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I)
  rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun c _ => by simp [hA₀]))
    (Pre' := TailPre w eP eQ hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h3 := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have h12 := bseq hG1 h3
    (fun c _ _ _ h => by
      obtain ⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ := h
      refine qSeg3N_safe _ (by omega) (fits_mono hFit (by omega)))
  obtain ⟨gD, hDB⟩ := hD eQ bs v hIn
  have h123 := bseq h12 hDB
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
        -, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      refine ⟨?_, ?_, ?_, ?_, hb0, ?_, ?_⟩
      · rw [hQ3, hQ, hQ0]
      · rw [hT3, hT, hQ, hQ0, hTl]; omega
      · rw [hM3, hC3, hm, hC, ← hsplit]; exact hW
      · rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega
      · rw [hHp3, hC, hT]; omega
      · rw [hHp3, hC, hT, hTl]; exact hFit)
  have h4 := straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4
  have h1234 := bseq h123 h4
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
        -, -⟩, -, -, -, -, -, -, hK⟩ := h
      obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      refine qSeg4_safe dst _ ?_
      rw [hK _ hKfp, hFp3, hfp]
      exact fits_mono hFit (by omega))
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [qSeg3N, storeSlot])⟩
  rintro c c' - ⟨⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hC3, hT3, -, hFp3, hM3⟩ := qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
    rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], ?_, ?_, ?_, ?_⟩
  · rw [hHp4]; rw [hHp3, hC, hT] at hle; omega
  · rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega
  · rw [hHp4, hM4, hfp3, Function.update_self]
    exact Repr_update w enc (Or.inl (by omega)) _ _ _ hR
  · intro i hi hne
    rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]

private def TailPreGen (w : ℕ) (eP eQ : List Bool) (hb dst dOff room tDb extraT : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  TailPre w eP eQ hb (dst + dOff) (tDb + extraT) c ∧ c.data.regs regFp + dst + room ≤ hb

private def TailPostGen {S' : Sig} (w : ℕ) (enc' : (b : S'.Base) → S'.den b → List Bool)
    (t : Ty S') (v : t.denote) (eP : List Bool) (hb dst room tDb extraT : ℕ)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧
    c.data.regs regHp ≤ c'.data.regs regHp ∧
    c'.data.regs regHp ≤ c.data.regs regC + eP.length + (tDb + extraT) ∧
    Repr w enc' hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c.data.regs regFp + dst)) ∧
    ∀ i, i < c.data.regs regHp →
      (i < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ i) →
      c'.data.mem i = c.data.mem i

private theorem split_codeQueryN_blocks {p : RAMProgram numRegs}
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD) {offs : Slots} {dst o : ℕ}
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o)) :
    BlockAt p o (qSeg1 (offs.headD 0)) ∧
      BlockAt p (o + 4) (serC (o + 4)) ∧
      BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] ∧
      BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) ∧
      BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N ∧
      BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + (lG + 4))) ∧
      BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk
  rw [hoG] at hblk
  refine ⟨hblk.left.left.left.left.left.left,
    blockAt_cast _ hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot]),
    blockAt_cast _ hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega),
    blockAt_cast _ hblk.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega),
    blockAt_cast _ hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega),
    ?_,
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)⟩
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hblk.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
  rwa [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD

open Classical in
/-- Shared `PrimOKC` core for both `codeQueryN` (with `capAns`) and `codeQueryNPost`. -/
private theorem queryPrimOKN_core {O : Ops S} {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC : ℕ → List (RAMInstr numRegs)} {lS lG lD extraL req dOff extraT : ℕ}
    (codeGen : Gen) (lCode : ℕ) (hreq : dOff < req)
    (hlCode : ∀ offs dst o, (codeGen offs dst o).length = lCode)
    (hLenEq : lCode = 4 + lS + (1 + (lG + 4 + lD + 3 + extraL)))
    {tS L capAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD)
    (hTail : ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o hb : ℕ),
      req ≤ room → BlockAt p o (codeGen offs dst o) →
      BlockAt p o (qSeg1 (offs.headD 0)) ∧
        BlockAt p (o + 4) (serC (o + 4)) ∧
        BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] ∧
        BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) ∧
        ∀ x a, A₀ g x a →
          ∃ (bs : List Bool) (gK : RAMCfg numRegs → RAMCfg numRegs),
            bs.length ≤ capAns x ∧
            BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3 + extraL)
              (TailPreGen w (aEnc I g x a) (qEnc I g x) hb dst dOff room
                (tD bs.length) extraT)
              (fun c c' => c' = gK c ∧
                TailPostGen w enc (I.cod g) (clamp x a) (aEnc I g x a) hb dst room
                  (tD bs.length) extraT c c')
              (tG (aEnc I g x a).length + 4 + tD bs.length + 3 + extraT)
              (fun c => pure (some (gK c)))) :
    PrimOKC (O := O) w M enc A codeGen lCode req
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (capAns x) + 12 + extraT) := by
  have hOut' : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hO
    obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]
    simpa using hdec x
  refine ⟨hlCode, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) +
    tG (L (envHead ρ)) + tD (capAns (envHead ρ)) + 12 + extraT, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o hr hblk ρ hb
  cases ρ with
  | cons x ρ' =>
  simp only [envHead_cons]
  obtain ⟨hB1, hBS, hBQ, hBG, hT⟩ := hTail p offs dst room o hb hr hblk
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * tS x + L x + tG (L x) + tD (capAns x) + 12 + extraT := ⟨_, rfl⟩
  rw [← hY]
  let qEncG := qEnc I g x
  let aEncG := aEnc I g x
  have keyK : ∀ a : (I.cod g).denote,
      ∃ pK : List Bool × (RAMCfg numRegs → RAMCfg numRegs), A₀ g x a →
        pK.1.length ≤ capAns x ∧
        BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3 + extraL)
          (TailPreGen w (aEncG a) qEncG hb dst dOff room (tD pK.1.length) extraT)
          (fun c c' => c' = pK.2 c ∧
            TailPostGen w enc (I.cod g) (clamp x a) (aEncG a) hb dst room (tD pK.1.length) extraT
              c c')
          (tG (aEncG a).length + 4 + tD pK.1.length + 3 + extraT)
          (fun c => pure (some (pK.2 c))) := fun a =>
    if ha : A₀ g x a then
      let ⟨bs, gK, hlen, hsp⟩ := hT x a ha
      ⟨(bs, gK), fun _ => ⟨hlen, hsp⟩⟩
    else ⟨([], id), fun h => absurd h ha⟩
  choose pK hpK using keyK
  let bsf := fun a => (pK a).1
  let gK := fun a => (pK a).2
  have hLa : ∀ a, A₀ g x a → (aEncG a).length ≤ L x := fun a ha => hL x a ha
  have hbsL : ∀ a, A₀ g x a → (bsf a).length ≤ capAns x := fun a ha => (hpK a ha).1
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
  have hH := bseq (block_mono hH1
      (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
        exact qSeg1_safe _ c (fits_mono hfit (by omega)))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, _⟩ := framePre_head hc
      obtain ⟨_, _, _, _, _, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      refine ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], ?_⟩
      rw [hC]; exact fits_mono hfit (by omega))
  have hHead := JSpec.ofDet x (fun c => gS (execs (qSeg1 (offs.headD 0)) c))
    (block_mono hH (fun _ _ h => h)
      (Post' := fun c c' => c' = gS (execs (qSeg1 (offs.headD 0)) c) ∧
        (FramePre w enc (Env.cons x ρ') offs hb dst room Y c ∧
          SerFPost regC regQ KeepS (tS x) OutS x (execs (qSeg1 (offs.headD 0)) c) c'))
      (fun _ _ _ hc _ h => ⟨h.2.1, hc, h.2.2⟩) le_rfl)
  obtain ⟨PreQ, hPreQ⟩ : ∃ PreQ : RAMCfg numRegs → Prop, ∀ c, PreQ c ↔
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
        c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = qEncG.length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w qEncG).length ∧
      (packBits w qEncG).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst + room ≤ hb ∧ Fits w (c.data.regs regHp + Y) := ⟨_, fun _ => Iff.rfl⟩
  have hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
    intro c hc
    obtain ⟨-, hQ, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    exact fits_mono hF (by omega)
  have hin : ∀ c, PreQ c → ∃ rest,
      queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
    intro c hc
    obtain ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨hwsl, _, rest, hdec'⟩ := hOut' _ _ _ hO
    have hwf : wordsFor w (c.data.regs regQ) = ws.length := by rw [hQ, ← packBits_length hw, hwsl]
    refine ⟨rest, ?_⟩
    unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec'
  have hok : ∀ c a, PreQ c → A₀ g x a → queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
    intro c a hc ha
    obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEncG a)
    dsimp only [aEncG, Compile.QueryG.aEnc] at h1 h2
    exact ⟨fits_mono hF (by omega), fits_mono hF (by omega)⟩
  have hK : ∀ a, A₀ g x a → JSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1)
      (lG + 4 + lD + 3 + extraL)
      (TailPreGen w (aEncG a) qEncG hb dst dOff room (tD (bsf a).length) extraT)
      (fun qc v c' => v = clamp x a ∧ c' = gK a qc ∧
        TailPostGen w enc (I.cod g) (clamp x a) (aEncG a) hb dst room (tD (bsf a).length) extraT
          qc c')
      (tG (L x) + 4 + tD (capAns x) + 3 + extraT) (fun c => pure (some (clamp x a, gK a c))) := by
    intro a ha
    refine (JSpec.ofDet (clamp x a) (gK a) (hpK a ha).2).mono (fun _ h => h)
      (fun _ _ _ _ h => h) ?_
    have := hmG (hLa a ha)
    have hDle := hmD (hbsL a ha)
    dsimp only [bsf] at hDle
    omega
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hpre : ∀ c a, c.pc = o + (4 + lS) → PreQ c → A₀ g x a →
      TailPreGen w (aEncG a) qEncG hb dst dOff room (tD (bsf a).length) extraT
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) := by
    intro c a _ hc ha
    obtain ⟨-, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEncG a)
    have h3 := hmD (hbsL a ha)
    refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]; exact fits_mono hF (by omega)
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
    · rw [hne c a regHp (by decide)]; exact hbhp
    · rw [hne c a regFp (by decide)]; omega
    · rw [hne c a regC (by decide)]; exact fits_mono hF (by omega)
    · rw [hne c a regFp (by decide)]; exact hfd
  have hbad : ∀ c a, c.pc = o + (4 + lS) → PreQ c → ¬ A₀ g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ T',
      runIn (spec := wireSpec I) w M p (o + (4 + lS) + 1)
        (o + (4 + lS) + 1 + (lG + 4 + lD + 3 + extraL)) T'
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
    intro c a hpc hc ha₀ hok' T'
    obtain ⟨-, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨_, hGB⟩ := hG₀ p _ hBG g x a (spec := wireSpec I)
    refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha₀]))
      (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_⟩ T'
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]; exact hok'.2
    · rw [hne c a regQ (by decide)]; exact hQ
  have ht : ∀ c a, PreQ c → A₀ g x a → 1 + wordsFor w (c.data.regs regQ) +
      (packBits w (aEncG a)).length + (tG (L x) + 4 + tD (capAns x) + 3 + extraT) ≤
        1 + tS x + L x + (tG (L x) + 4 + tD (capAns x) + 3 + extraT) := by
    intro c a hc ha
    obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    have := packBits_length_le hw (aEncG a)
    have := hLa a ha
    omega
  have hQT := JSpec.queryThen
    (spec := wireSpec I) (o := o + (4 + lS)) (lK := lG + 4 + lD + 3 + extraL)
    (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => A₀ g x a) hok hK
    hpre hbad
    (fun c hc => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]; omega)
    ht
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD' => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD'
    obtain ⟨_, _, h0, hwin, hbhp, hfit', -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    obtain ⟨hwslen, hn, -⟩ := hOut' _ _ _ hO
    subst hc₁
    let c1 := gS (execs (qSeg1 (offs.headD 0)) c)
    have hfp : c1.data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
    have hhp' : c1.data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
    refine (hPreQ _).2 ⟨⟨c.data.mem, ws, hO, ?_⟩, hn, ?_, hwslen ▸ hwsl, h0, ?_, ?_, ?_⟩
    · rw [hm, hC1, hM1, hhp']
    · rw [hcur, hC1, hhp', hwslen]
    · rw [hhp']; exact hbhp
    · rw [hfp]; exact hwin
    · rw [hhp']; exact hfit')
  rw [hLenEq]
  refine ⟨_, fun c => ?_, hAll.mono (fun _ h => h.1) ?_ ?_⟩
  · simp only [obind_pure_some]
    exact guardRun_queryThen_clamp A A₀ g x (clamp x) (hA_imp x)
      (fun a => gK a (queryCfg (spec := wireSpec I) w
        (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a))
  · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha₀, -, hva, hc₂, hTP⟩
    subst v
    obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
    obtain ⟨hwslen, _, -⟩ := hOut' _ _ _ hO
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    subst hc₁ hc₂
    let c1 := gS (execs (qSeg1 (offs.headD 0)) c)
    have hfp : c1.data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
    have hhp' : c1.data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
    have hcC : c1.data.regs regC = c.data.regs regHp + (packBits w qEncG).length := by
      rw [hcur, hC1, hwslen]
    have hqfp := hne c1 a regFp (by decide); have hqhp := hne c1 a regHp (by decide)
    have hqC := hne c1 a regC (by decide)
    have h1 := hLa a ha₀; have h2 := hbsL a ha₀; have h3 := hmD h2
    have h4 : (packBits w qEncG).length ≤ tS x := hwslen ▸ hwsl
    refine ⟨?_, mem_gsupp_query A g x (clamp x a) (hA_clamp x a ha₀)⟩
    dsimp only [FrameDiscipline]
    refine ⟨by rw [hTfp, hqfp, hfp], ?_, ?_, ?_, ?_⟩
    · rw [hqhp, hhp'] at hTle; exact hTle
    · rw [hqC, hcC] at hTle'; omega
    · rw [hqfp, hfp] at hTR; exact hTR
    · intro i hi hout
      rw [hTbelow i (by rw [hqhp, hhp']; exact hi) (by rw [hqfp, hfp]; exact hout)]
      show writeWords _ _ _ i = _
      rw [writeWords_below _ _ _ (by rw [hcC]; omega), hm,
        writeWords_below _ _ _ (by rw [hC1]; exact hi), hM1]
  · rw [hY]; omega

open Classical in
/-- **Answer-cap-evaluated `queryPrimOKN_clamp`:** evaluates `tD` at `capAns x` (bounding only the
answer suffix `bs.length ≤ capAns x`) rather than `L x` (the full `query ++ answer` length). -/
theorem queryPrimOKN_clamp_cap {O : Ops S} {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L capAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (clamp x a) ∧ bs.length ≤ capAns x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (capAns x) + 12) :=
  queryPrimOKN_core (O := O) (A := A) (A₀ := A₀) (lD := lD) (extraL := 0) (req := 1) (dOff := 0)
    (extraT := 0) (capAns := capAns) hw g clamp hA_imp hA_clamp (codeQueryN serC guardC desC lS lG)
    (lS + lG + lD + 12) (by decide) (codeQueryN_length hlS hlG hlD) (by omega) hKS2 hS hOut hdec
    hG₀ hL hmG hmD fun p offs dst room o hb hroom hblk => by
      obtain ⟨hB1, hBS, hBQ, hBG, hB3, hBD, hB4⟩ := split_codeQueryN_blocks hlS hlG hlD hblk
      refine ⟨hB1, hBS, hBQ, hBG, fun x a ha => ?_⟩
      obtain ⟨bs, hIn, hlen, hsp⟩ := hsplitN x a ha
      obtain ⟨gK, hK⟩ := queryTailN_clamp hw g x a (clamp x a) ha (hG₀ p _ hBG) hB3 hKD
        (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      refine ⟨bs, gK, hlen, block_mono hK (fun _ _ hc => hc.1) (fun c c' _ hc _ h => ?_) le_rfl⟩
      obtain ⟨hEq, hTfp, hTle, hTle', hTR, hTbelow⟩ := h
      have hC := hc.1.2.2.1
      exact ⟨hEq, hTfp, hTle, hTle', hTR, fun i hi hout => hTbelow i (by omega) (by omega)⟩

open Classical in
/-- **Clamped `queryPrimOKN`:** executes `guardC` on length-predicate `A₀` and deserializes any `a`
satisfying `A₀ g x a` into `clamp x a`, discharging `PrimOKC` against a stronger `A` whenever
`A g x a → A₀ g x a ∧ clamp x a = a` and `A₀ g x a → A g x (clamp x a)`. -/
theorem queryPrimOKN_clamp {O : Ops S} {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (clamp x a) ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) :=
  queryPrimOKN_clamp_cap (O := O) (A := A) (A₀ := A₀) (capAns := L) hw g clamp hA_imp hA_clamp
    hlS hlG hlD hKS2 hKD hS hOut hdec hG₀ hD
    (fun x a ha => by
      obtain ⟨bs, hIn, hsp⟩ := hsplitN x a ha
      have hlen : bs.length ≤ L x := by
        have h1 := congrArg List.length hsp; have h2 := hL x a ha
        simp only [List.length_append] at h1; omega
      exact ⟨bs, hIn, hlen, hsp⟩)
    hL hmG hmD

end QueryPrimBody

section SessTagPrim

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

/-- Generic tag-local `PrimOKC` on `reSampI (sessBaseIface …) f` evaluating any monotone `tD`
dominating `sLayPtCap`'s cost at `cap` (answer suffix cap). -/
theorem sessTag_primOKC_capNat_gen {w cap capNat : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hAg : ∀ x y, A g x y ↔
      sessWireAnsA hI cap g x y ∧
        ValFitsW w (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y ∧
        NatLeavesLt (capNat + 1) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y)
    (tD : ℕ → ℕ)
    (htD : ∀ y : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote,
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw0 capNat
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)).alloc y +
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw0 capNat
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)).time y +
        (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
            (adm_noTbl _ ha)) y).length + w + 16 ≤
        tD (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
            (adm_noTbl _ ha)) y).length)
    (hmD : Monotone tD) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + tD cap + 12) := by
  intro J_base B J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let hnt := adm_noTbl (J_base.cod g) ha
  have hlayPt : ∀ x y,
      primAddAnsBits (B.toQ g x) (B.ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y :=
    fun x y => (hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) hnt y).symm
  have hdec : ∀ x : (J_re.dom g).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  exact queryPrimOKN_clamp_cap
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := sessWireAnsA hI cap) (capAns := fun _ => cap)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y,
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y ∧
      Fits w bs.length ∧
      v = clampNat capNat (J_base.cod g) hnt y)
    hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y)
    (fun x y hy =>
      let ⟨hy0, _, hnl⟩ := (hAg x y).mp hy
      ⟨hy0, clampNat_eq_self (J_base.cod g) hnt y hnl⟩)
    (fun x y hy0 => by
      refine (hAg x (clampNat capNat (J_base.cod g) hnt y)).mpr ⟨?_, ?_, ?_⟩
      · change (primAddAnsBits (B.toQ g x)
            (B.ansFwd g x (clampNat capNat (J_base.cod g) hnt y))).length ≤ cap
        change (primAddAnsBits (B.toQ g x) (B.ansFwd g x y)).length ≤ cap at hy0
        rw [hlayPt x (clampNat capNat (J_base.cod g) hnt y)]
        rw [hlayPt x y] at hy0
        exact le_trans (layEnc_clampNat_length_le (J_base.cod g) hnt y) hy0
      · have hfit : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y).length := by
          change (primAddAnsBits (B.toQ g x) (B.ansFwd g x y)).length ≤ cap at hy0
          rw [hlayPt x y] at hy0; exact fits_mono hcap hy0
        exact valFitsW_clampNat hcapNat (J_base.cod g) hnt y hfit
      · exact natLeavesLt_clampNat capNat (J_base.cod g) hnt y)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
    serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
        n = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_clamp_gen hw0 hcapNat hPt (J_base.cod g) ha tD htD M p o hb
      hblk)
    (fun x y hy0 =>
      ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
        ⟨y, hlayPt x y, fits_mono hcap hy0, rfl⟩,
        hy0, sessWire_pair_split hSplitW hI g x y⟩)
    (fun x y hy0 => by
      have hsp := sessWire_pair_split hSplitW hI g x y
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
        (BitCodec.encode (B.toQ g x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left hy0 _)
    (fun _ _ _ => le_rfl) hmD

/-- Tag-local `PrimOKC` on `reSampI (sessBaseIface …) f` for any `adm` challenger tag whose
`AnsPred` at `g` equals `sessWireAnsA hI cap g x y ∧ ValFitsW w (aEnc ℓ Pt) (J_base.cod g) y ∧
NatLeavesLt (capNat + 1) (J_base.cod g) y` (allowing `.nat` leaves via `clampNat capNat`
saturation). -/
theorem sessTag_primOKC_capNat {w cap capNat : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hAg : ∀ x y, A g x y ↔
      sessWireAnsA hI cap g x y ∧
        ValFitsW w (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y ∧
        NatLeavesLt (capNat + 1) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w Lx + 12) := by
  intro J_base B J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  let hnt := adm_noTbl (J_base.cod g) ha
  refine PrimOKC.mono_time
    (sessTag_primOKC_capNat_gen hw0 hcap hcapNat hPt hLawful hSplitW hI (A := A) M g ha hAg S0
      hbits hlay (ndesTD (sLayPt ℓ Pt (J_base.cod g) hnt) w)
      (fun y => by
        have hcost := sLayPtCap_cost (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 (J_base.cod g) hnt y
        unfold ndesTD; nlinarith [hcost])
      (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w))
    (fun x => by
      have hm := ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w
        (Nat.le_add_left cap (BitCodec.encode (B.toQ g x)).length)
      dsimp only [B] at hm ⊢; omega)

end SessTagPrim

/-- Empty operator table for pure structural post-processing expressions. -/
@[expose] def emptyOps (S : Sig) : Ops S where
  Op := Empty
  dom := Empty.elim
  cod := Empty.elim
  eval o := o.elim
  cost := Empty.elim

theorem emptyLoopBase_extOK {S : Sig} {w B : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (hB : 28 ≤ B) :
    ExtOK w M enc B (loopBase (emptyOps S)) where
  findB_ok K l q _ _ _ _ _ _ _ _ hl hq := gen_findB K l q hl hq (by omega)
  anyB_ok K l q _ _ _ _ _ _ _ _ hl hq := gen_anyB K l q hl hq (by omega)
  mapB_ok K l f _ _ _ _ _ _ _ _ hl hf := gen_mapB K l f hl hf hB
  foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf := gen_foldrB K l z f hl hz hf (by omega)
  op_ok o := o.elim

private theorem foldrX_zero {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX f (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by simp [foldrX, foldrX_zero f xs z]

/-- Native `query` template followed by a deterministic expression post-processor `postGen`
(reading `dst + 1`, writing `dst + 2`) and `copyFin (dst + 2) dst`. -/
@[expose] def codeQueryNPost (serC guardC desC : ℕ → List (RAMInstr numRegs))
    (postGen : Gen) (lS lG lD : ℕ) : Gen :=
  fun offs dst o =>
    let l1 := lS + lG + lD + 12
    codeQueryN serC guardC desC lS lG offs (dst + 1) o ++
      postGen [dst + 1] (dst + 2) (o + l1) ++
      copyFin (dst + 2) dst

theorem codeQueryNPost_length {serC guardC desC : ℕ → List (RAMInstr numRegs)}
    {postGen : Gen} {lS lG lD lPost : ℕ}
    (hS : ∀ o, (serC o).length = lS) (hG : ∀ o, (guardC o).length = lG)
    (hD : ∀ o, (desC o).length = lD) (hP : ∀ offs dst o, (postGen offs dst o).length = lPost)
    (offs : Slots) (dst o : ℕ) :
    (codeQueryNPost serC guardC desC postGen lS lG lD offs dst o).length =
      (lS + lG + lD + 12) + lPost + 6 := by
  simp [codeQueryNPost, codeQueryN_length hS hG hD, hP, copyFin_length]
  omega

section QueryPostBody

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}

private theorem queryTailN_post {A₀ : AnsPred I} {p : RAMProgram numRegs}
    {oG lG lD lPost hb dst room TPost : ℕ} {tG tD : ℕ → ℕ} {rawT : Ty S}
    (hw : 0 < w) (hroom : 3 ≤ room) (g : I.Tag)
    {ePost : Expr (emptyOps S) [rawT] (I.cod g)}
    (x : (I.dom g).denote) (a vOut : (I.cod g).denote) (vRaw : rawT.denote) (hA₀ : A₀ g x a)
    (hvFit : ValFitsW w enc rawT vRaw)
    (heFit : exprFitsW w enc ePost (.cons vRaw .nil))
    (heVal : ePost.eval (.cons vRaw .nil) = vOut)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)))
    (hPost : ExprOK w M enc p (oG + (lG + 4 + lD + 3)) lPost ePost [dst + 1] (dst + 2) (room - 2)
      (fun _ => TPost))
    (hFin : BlockAt p (oG + (lG + 4 + lD + 3) + lPost) (copyFin (dst + 2) dst))
    (eP eQ bs : List Bool) (hIn : In bs vRaw)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3 + (lPost + 6))
        (TailPreGen w eP eQ hb dst 1 room (tD bs.length) (TPost + 6))
        (fun c c' => c' = gK c ∧
          TailPostGen w enc (I.cod g) vOut eP hb dst room (tD bs.length) (TPost + 6) c c')
        (tG eP.length + 4 + tD bs.length + 3 + (TPost + 6))
        (fun c => pure (some (gK c))) := by
  obtain ⟨gK1, hK1⟩ := queryTailN_clamp (dst := dst + 1) hw g x a vRaw hA₀ hG hS3 hKfp hD hS4
    eP eQ bs hIn heP heQ hsplit
  have hK1' := block_mono hK1
    (Pre' := TailPreGen w eP eQ hb dst 1 room (tD bs.length) (TPost + 6))
    (Post' := fun c c' => c' = gK1 c ∧
      (TailPreGen w eP eQ hb dst 1 room (tD bs.length) (TPost + 6) c ∧
        TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c c'))
    (fun c _ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, fits_mono h7 (by omega)⟩)
    (fun _ _ _ hc _ ⟨hEq, hTP⟩ => ⟨hEq, hc, hTP⟩) le_rfl
  obtain ⟨gE, hEB⟩ := hPost (.cons vRaw .nil) hb (spec := wireSpec I)
  dsimp only at hEB
  have hFP_c1 : ∀ c : RAMCfg numRegs,
      TailPreGen w eP eQ hb dst 1 room (tD bs.length) (TPost + 6) c →
      TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c (gK1 c) →
      FramePre w enc (.cons vRaw .nil) [dst + 1] hb (dst + 2) (room - 2) TPost (gK1 c) := by
    intro c ⟨⟨_, _, _, hb0, hbhp, _, hFit⟩, hwin⟩ ⟨hfp1, hle1, hle1', hR1, _⟩
    refine ⟨⟨?_, trivial⟩, ?_, hb0, ?_, ?_, ?_, ⟨hvFit, trivial⟩⟩
    · rw [hfp1]; exact hR1
    · intro o' ho'; simp at ho'; omega
    · rw [hfp1]; omega
    · omega
    · exact fits_mono hFit (by omega)
  have h12 := seq_det hK1' hEB (fun c _ hc ⟨_, hTP⟩ => ⟨hFP_c1 c hc hTP, heFit⟩)
  have hFinB := straight_spec (spec := wireSpec I) w M p (copyFin (dst + 2) dst) _ hFin
  rw [copyFin_length] at hFinB
  have hFinB' : BlockSpec (spec := wireSpec I) w M p (oG + ((lG + 4 + lD + 3) + lPost)) 6
      (SafeAll w (copyFin (dst + 2) dst))
      (fun c c' => c' = execs (copyFin (dst + 2) dst) c ∧ True) 6
      (fun c => pure (some (execs (copyFin (dst + 2) dst) c))) := by
    rw [show oG + ((lG + 4 + lD + 3) + lPost) = oG + (lG + 4 + lD + 3) + lPost by omega]
    exact hFinB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl
  have h123 := seq_det h12 hFinB' (fun c _ hc ⟨⟨_, hTP⟩, _, hDisc⟩ =>
    (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom (hFP_c1 c hc hTP) hDisc).1)
  rw [show lG + 4 + lD + 3 + (lPost + 6) = (lG + 4 + lD + 3) + lPost + 6 by omega]
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by omega)⟩
  rintro c c₃ - hc - ⟨rfl, ⟨⟨_, hTP⟩, _, hDisc⟩, _⟩
  have hFP1 := hFP_c1 c hc hTP
  have hFinP := (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom hFP1 hDisc).2
  rw [copyFin_length, heVal] at hFinP
  obtain ⟨⟨_, _, hcC, _, _, _, _⟩, hwin⟩ := hc
  obtain ⟨hfp1, hle1, hle1', _, hmem1⟩ := hTP
  obtain ⟨hfp2, hle2, hle2', _, hmem2⟩ := hDisc
  obtain ⟨hfp3, hle3, hle3', hmem3, hR3⟩ := hFinP
  refine ⟨rfl, by rw [hfp3, hfp2, hfp1], by omega, by omega, by rw [hfp2, hfp1] at hR3; exact hR3,
    fun i hi hout => ?_⟩
  rw [hmem3 i (by omega) (by rw [hfp2, hfp1]; omega),
    hmem2 i (by omega) (by rw [hfp1]; omega)]
  exact hmem1 i (by omega) (by omega)

open Classical in
/-- `PrimOKC` for `codeQueryNPost` when wire answers deserialize to an `adm` raw type `rawT` and a
pure `emptyOps` expression `ePost` converts `rawT` into `I.cod g`. -/
theorem queryPrimOKN_post {O : Ops S} {A A₀ : AnsPred I} {rawT : Ty S} (hw : 0 < w) (g : I.Tag)
    (rawClamp : (I.dom g).denote → (I.cod g).denote → rawT.denote)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (ePost : Expr (emptyOps S) [rawT] (I.cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps S)) ePost (.cons v .nil) = 0)
    (hRawFit : ∀ x a, A₀ g x a → ValFitsW w enc rawT (rawClamp x a))
    (hPostFit : ∀ x a, A₀ g x a → exprFitsW w enc ePost (.cons (rawClamp x a) .nil))
    (hPostEval : ∀ x a, A₀ g x a → ePost.eval (.cons (rawClamp x a) .nil) = clamp x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → rawT.denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD rawT tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (rawClamp x a) ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let E0 := loopBase (emptyOps S)
    let lPost := exprLen E0 ePost
    let rPost := exprReq E0 ePost
    let TPost := (w + 28) * ePost.cost
    PrimOKC (O := O) w M enc A
      (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6)
      (max 3 (rPost + 2))
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) := by
  intro E0 lPost rPost TPost
  obtain ⟨hlP, tPost, htPost, okPost⟩ := compileExpr_ok' E0 (emptyLoopBase_extOK (by omega)) ePost
  have htPostLe : ∀ ρ : Env [rawT], tPost ρ ≤ TPost := by
    intro ρ; cases ρ with
    | cons v ρ0 => cases ρ0; have h1 := htPost (.cons v .nil); rw [heZero v] at h1; omega
  refine PrimOKC.mono_time
    (queryPrimOKN_core (O := O) (A := A) (A₀ := A₀) (lD := lD) (extraL := lPost + 6)
      (req := max 3 (rPost + 2)) (dOff := 1) (extraT := TPost + 6) (capAns := L) hw g clamp
      hA_imp hA_clamp (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6) (by omega) (codeQueryNPost_length hlS hlG hlD hlP)
      (by omega) hKS2 hS hOut hdec hG₀ hL hmG hmD
      fun p offs dst room o hb hr hblk => by
        have hroom3 : 3 ≤ room := le_trans (Nat.le_max_left _ _) hr
        have hroomP : rPost ≤ room - 2 := by have := le_trans (Nat.le_max_right _ _) hr; omega
        let l1 := lS + lG + lD + 12
        simp only [codeQueryNPost] at hblk
        have hBP : BlockAt p (o + l1) (compileExpr w E0 ePost [dst + 1] (dst + 2) (o + l1)) :=
          blockAt_cast _ hblk.left.right (by rw [codeQueryN_length hlS hlG hlD])
        have hBF : BlockAt p (o + l1 + lPost) (copyFin (dst + 2) dst) :=
          blockAt_cast _ hblk.right (by simp [codeQueryN_length hlS hlG hlD, hlP]; omega)
        obtain ⟨hB1, hBS, hBQ, hBG, hB3, hBD, hB4⟩ :=
          split_codeQueryN_blocks hlS hlG hlD hblk.left.left
        have hoL1 : o + (4 + lS) + 1 + (lG + 4 + lD + 3) = o + l1 := by omega
        have hPostOK : ExprOK w M enc p (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) lPost ePost
            [dst + 1] (dst + 2) (room - 2) (fun _ => TPost) := by
          rw [hoL1]
          exact ExprOK.mono_time (okPost p [dst + 1] (dst + 2) (room - 2) (o + l1) hroomP hBP)
            htPostLe
        have hBF' : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD + 3) + lPost)
            (copyFin (dst + 2) dst) := by rw [hoL1]; exact hBF
        refine ⟨hB1, hBS, hBQ, hBG, fun x a ha => ?_⟩
        obtain ⟨bs, hIn, hsp⟩ := hsplitN x a ha
        have hlen : bs.length ≤ L x := by
          have h1 := congrArg List.length hsp; have h2 := hL x a ha
          simp only [List.length_append] at h1; omega
        obtain ⟨gK, hK⟩ := queryTailN_post hw hroom3 g x a (clamp x a) (rawClamp x a) ha
          (hRawFit x a ha) (hPostFit x a ha) (hPostEval x a ha)
          (hG₀ p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 hPostOK hBF' _ _ _ hIn rfl rfl hsp
        exact ⟨bs, gK, hlen, hK⟩)
    (fun _ => by omega)

end QueryPostBody

end ClampedQueryPrim

/-! ### `.cr` raw layout type, conversion, clamping, and `crPostExpr` -/

section CrRaw

variable {ℓ : ℕ} {Pt : Type}

/-- Table-free raw DSL type matching `NativeCodecs.instBitCodecPartyState`:
`(id, root, vS, [vR 0, …, vR tcur], γ, curCkaMsg, tcur)`. -/
@[expose, reducible] def fig8CrRawStT : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.prod BV256 (.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt)))
    (.prod (.list (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))))
      (.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt PtT) .nat)))))

@[expose, reducible] def fig8CrRawT : Ty (atomicSig ℓ Pt) :=
  .opt (fig8CrRawStT (ℓ := ℓ) (Pt := Pt))

theorem fig8CrRawT_adm : adm ℓ Pt (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) = true := rfl

@[expose] def toCrRawSt (v : (fig8StT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fig8CrRawStT (ℓ := ℓ) (Pt := Pt)).denote :=
  let (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) := v
  (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc))))))

@[expose] def toCrRaw (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote :=
  Option.map toCrRawSt a

@[expose] def ofCrRawSt (r : (fig8CrRawStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fig8StT (ℓ := ℓ) (Pt := Pt)).denote :=
  let (p, (rk, (vs?, (vrList, (γv, (cur?, tc)))))) := r
  (p, (rk, (vs?, (fun k => (vrList.take (tc + 1)).getD k none, (γv, (cur?, tc))))))

@[expose] def ofCrRaw (r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote) :
    (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote :=
  Option.map ofCrRawSt r

@[expose] def clampCrRaw (capNat : ℕ) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote :=
  clampNat capNat fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a)

@[expose] def clampCr (capNat : ℕ) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote :=
  ofCrRaw (clampCrRaw capNat a)

private theorem sLay_list_map_layEnc [BitCodec Pt] {M : Type} [BitCodec M]
    {msgT : Ty (atomicSig ℓ Pt)} (hm : msgT.NoTbl) (decM : msgT.denote → M)
    (hM : ∀ x, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT hm) x = BitCodec.encode (decM x)) :
    ∀ l : List msgT.denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list msgT) hm) l = BitCodec.encode (l.map decM)
  | [] => by simp only [sLay, layEnc, layEncList, List.map]; rfl
  | x :: xs => by
      have ih := sLay_list_map_layEnc hm decM hM xs
      simp only [sLay, layEnc] at ih
      simp only [sLay, layEnc, layEncList, List.map, hM x, ih]
      rfl

private theorem layEnc_sLay_some [BitCodec Pt] {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl)
    (x : t.denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (@id t.NoTbl h)) x := by simp [sLay, layEnc]

private theorem layEnc_sLay_prod [BitCodec Pt] {t u : Ty (atomicSig ℓ Pt)}
    (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) h) x =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (@id t.NoTbl h.1)) x.1 ++
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt u (@id u.NoTbl h.2)) x.2 := by simp [sLay, layEnc]

private theorem layEnc_sLayPt_some [BitCodec Pt] [Zero Pt] {t : Ty (atomicSig ℓ Pt)}
    (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (@id t.NoTbl h)) x := by simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_prod [BitCodec Pt] [Zero Pt] {t u : Ty (atomicSig ℓ Pt)}
    (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.prod t u) h) x =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (@id t.NoTbl h.1)) x.1 ++
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u (@id u.NoTbl h.2)) x.2 := by simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_list [BitCodec Pt] [Zero Pt] {t : Ty (atomicSig ℓ Pt)}
    (h : (Ty.list t).NoTbl) (xs : List t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.list t) h) xs =
      layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt t (@id t.NoTbl h)) xs := by simp [sLayPt, layEnc]

theorem fig8St_layEnc_toCrRaw [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    BitCodec.encode (a.map fig8StOfV) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a) := by
  rw [sLayPt_layEnc_eq_sLay]
  cases a with
  | none => simp only [Option.map, toCrRaw, sLay]; rw [layEnc_opt_none]; rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hvs := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT)
        (adm_noTbl fsSendStT rfl) fsSendStOfV (sLay_fsSendSt_layEnc _) vs?
      have hvr := sLay_list_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .opt fsRecvStT)
        (adm_noTbl (.opt fsRecvStT) rfl) (Option.map fsRecvStOfV)
        (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRecvStT)
          (adm_noTbl fsRecvStT rfl) fsRecvStOfV (sLay_fsRecvSt_layEnc _))
        ((List.range (tc + 1)).map vrTbl)
      rw [List.map_map] at hvr
      have hcka := sLay_ckaSt_layEnc (ℓ := ℓ) (Pt := Pt) (adm_noTbl ckaStT rfl) γv
      have hcur := sLay_layEnc (ℓ := ℓ) (Pt := Pt) (.opt PtT) (adm_noTbl (.opt PtT) rfl) cur?
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLay_some, layEnc_sLay_prod, layEnc_sLay_prod, layEnc_sLay_prod,
        layEnc_sLay_prod, layEnc_sLay_prod, layEnc_sLay_prod]
      have hp : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) p = BitCodec.encode p := by
        simp [sLay, layEnc]; rfl
      have hrk : layEnc (aEnc ℓ Pt) (sLay ℓ Pt BV256 trivial) rk = BitCodec.encode rk := by
        simp [sLay, layEnc]; rfl
      have htc : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .nat trivial) tc = BitCodec.encode tc := by
        simp [sLay, layEnc]
      dsimp only; rw [hp, hrk, hvs, hvr, hcka, hcur, htc]
      change true :: (BitCodec.encode (ReductionDsl.boolToParty p) ++ (BitCodec.encode rk ++
        (BitCodec.encode (vs?.map fsSendStOfV) ++
          (BitCodec.encode (List.map (Option.map fsRecvStOfV ∘ vrTbl) (List.range (tc + 1))) ++
            (BitCodec.encode (ckaStOfV γv) ++ (BitCodec.encode cur? ++ BitCodec.encode tc)))))) = _
      rw [encode_boolToParty]

private theorem layEncList_take_le {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (L : Lay t) :
    ∀ (xs : List t.denote) (n : ℕ),
      (layEncList enc L (xs.take n)).length ≤ (layEncList enc L xs).length
  | [], _ | _ :: _, 0 => by simp [layEncList]
  | x :: xs, n + 1 => by
      have ih := layEncList_take_le enc L xs n
      simp only [List.take_succ_cons, layEncList, List.length_cons, List.length_append]
      omega

private theorem range_map_getD_self {α : Type} (xs : List (Option α)) :
    (List.range xs.length).map (fun k => xs.getD k none) = xs := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

private theorem layEnc_sLayPt_crRaw_len [BitCodec Pt] [Zero Pt]
    (v : (fig8CrRawStT (ℓ := ℓ) (Pt := Pt)).denote) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (some v)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt .bool trivial) v.1).length +
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt BV256 trivial) v.2.1).length +
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsSendStT) (adm_noTbl _ rfl)) v.2.2.1).length +
        (layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsRecvStT) (adm_noTbl _ rfl)) v.2.2.2.1).length +
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ckaStT (adm_noTbl _ rfl)) v.2.2.2.2.1).length +
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt PtT) (adm_noTbl _ rfl)) v.2.2.2.2.2.1).length +
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt .nat trivial) v.2.2.2.2.2.2).length := by
  rw [layEnc_sLayPt_some, layEnc_sLayPt_prod, layEnc_sLayPt_prod, layEnc_sLayPt_prod,
    layEnc_sLayPt_prod, layEnc_sLayPt_prod, layEnc_sLayPt_prod, layEnc_sLayPt_list]
  simp only [List.length_cons, List.length_append]; omega

theorem toCrRaw_clampCr_length_le {capNat : ℕ} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw (clampCr capNat a))).length ≤
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length := by
  refine le_trans
    (b := (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (clampCrRaw capNat a)).length) ?_
    (layEnc_clampNat_length_le (capNat := capNat) fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)
      (toCrRaw a))
  cases a with
  | none => exact le_rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl := adm_noTbl _ rfl
      let vrList' := ((List.range (tc + 1)).map vrTbl).map (clampNat capNat (.opt fsRecvStT) hntRecv)
      let tc' := min tc capNat
      have hmap : (List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none) =
          vrList'.take (tc' + 1) := by
        have h0 := range_map_getD_self (vrList'.take (tc' + 1))
        rwa [show (vrList'.take (tc' + 1)).length = tc' + 1 by simp [vrList', tc']] at h0
      have hLHS : toCrRaw (clampCr capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) =
          some (p, (rk, (clampNat capNat (.opt fsSendStT) (adm_noTbl _ rfl) vs?,
            (vrList'.take (tc' + 1), (clampNat capNat ckaStT (adm_noTbl _ rfl) γv,
              (clampNat capNat (.opt PtT) (adm_noTbl _ rfl) cur?, tc')))))) := by
        change some (p, (rk, (_, ((List.range (tc' + 1)).map
            (fun k => (vrList'.take (tc' + 1)).getD k none), _)))) = _
        rw [hmap]; rfl
      have hRHS : clampCrRaw capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (clampNat capNat (.opt fsSendStT) (adm_noTbl _ rfl) vs?,
            (vrList', (clampNat capNat ckaStT (adm_noTbl _ rfl) γv,
              (clampNat capNat (.opt PtT) (adm_noTbl _ rfl) cur?, tc')))))) := rfl
      have htake := layEncList_take_le (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsRecvStT) (adm_noTbl _ rfl))
        vrList' (tc' + 1)
      rw [hLHS, hRHS, layEnc_sLayPt_crRaw_len, layEnc_sLayPt_crRaw_len]; dsimp only
      omega

private theorem natLeavesLt_toCrRaw {B : ℕ}
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (ha : NatLeavesLt B (.opt fig8StT) a) :
    NatLeavesLt B fig8CrRawT (toCrRaw a) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := ha
      refine ⟨hp, hrk, hvs, ?_, hγ, hcur, htc⟩
      intro y hy
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
      exact hvr k

theorem clampCr_eq_self {capNat : ℕ}
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
    (hnl : NatLeavesLt (capNat + 1) (.opt fig8StT) a)
    (hcr : ∀ yps, a.map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none) :
    clampCr capNat a = a := by
  unfold clampCr clampCrRaw
  rw [clampNat_eq_self fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a)
    (natLeavesLt_toCrRaw hnl)]
  cases a with
  | none => rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hcr' := hcr _ rfl
      dsimp only [toCrRaw, ofCrRaw, toCrRawSt, ofCrRawSt, Option.map]
      congr 1; congr 1; congr 1; congr 1; congr 1
      funext k
      have htake : (((List.range (tc + 1)).map vrTbl).take (tc + 1)) =
          (List.range (tc + 1)).map vrTbl := List.take_of_length_le (by simp)
      rw [htake]
      by_cases hk : k < tc + 1
      · have hlen : k < ((List.range (tc + 1)).map vrTbl).length := by simp [hk]
        simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some,
          List.getElem_map, List.getElem_range]
      · have hge : ((List.range (tc + 1)).map vrTbl).length ≤ k := by simp; omega
        simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]
        have hkgt : k > tc := by omega
        have hnone : (vrTbl k).map fsRecvStOfV = none := hcr' k hkgt
        cases hvk : vrTbl k with
        | none => rfl
        | some r => rw [hvk] at hnone; cases hnone

private theorem getD_mem_or_none {α : Type} :
    ∀ (xs : List (Option α)) (k : ℕ), xs.getD k none = none ∨ xs.getD k none ∈ xs
  | [], _ => Or.inl rfl
  | _ :: _, 0 => Or.inr (List.Mem.head _)
  | _ :: xs, k + 1 => (getD_mem_or_none xs k).imp_right (List.Mem.tail _)

theorem valFitsW_ofCrRaw {w : ℕ} [BitCodec Pt]
    {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
    (hr : ValFitsW w (aEnc ℓ Pt) fig8CrRawT r) :
    ValFitsW w (aEnc ℓ Pt) (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, ⟨_, hvr⟩, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k _ => ?_, hγ, hcur, htc⟩
      change ValFitsW w (aEnc ℓ Pt) (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

theorem natLeavesLt_ofCrRaw {B : ℕ}
    {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
    (hr : NatLeavesLt B fig8CrRawT r) :
    NatLeavesLt B (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k => ?_, hγ, hcur, htc⟩
      change NatLeavesLt B (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

theorem ofCrRaw_vR_gt_tcur (r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (yps : _) (hy : (ofCrRaw r).map fig8StOfV = some yps) :
    ∀ k > yps.tcur, yps.vR k = none := by
  cases r with
  | none => cases hy
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only [ofCrRaw, Option.map] at hy
      cases hy
      intro k hk
      have htc : (fig8StOfV (ofCrRawSt (p, (rk, (vs?, (vrList, (γv, (cur?, tc)))))))).tcur = tc :=
        rfl
      rw [htc] at hk
      have hge : (vrList.take (tc + 1)).length ≤ k := by
        have := List.length_take_le (tc + 1) vrList; omega
      change (((vrList.take (tc + 1)).getD k none).map fsRecvStOfV) = none
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none, Option.map]

/-- Post-processing expression converting `fig8CrRawT` into `.opt fig8StT` by folding
`vrList.take (tc + 1)` from the right into a `.tbl (.opt fsRecvStT)`. -/
@[expose] def crPostExpr (cap : ℕ) :
    Expr (emptyOps (atomicSig ℓ Pt)) [fig8CrRawT (ℓ := ℓ) (Pt := Pt)]
      (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) :=
  .caseOpt (.var .zero)
    .none
    (let r : Expr (emptyOps (atomicSig ℓ Pt)) [fig8CrRawStT, fig8CrRawT] fig8CrRawStT := .var .zero
     let p := Expr.fst r
     let r1 := Expr.snd r
     let rk := Expr.fst r1
     let r2 := Expr.snd r1
     let vs := Expr.fst r2
     let r3 := Expr.snd r2
     let vrList := Expr.fst r3
     let r4 := Expr.snd r3
     let γv := Expr.fst r4
     let r5 := Expr.snd r4
     let cur := Expr.fst r5
     let tc := Expr.snd r5
     let tblE :=
       Expr.letE (.take (.add tc (.nat 1)) vrList)
         (.snd (.foldrB cap (.var .zero)
           (.pair (.len (.var .zero)) (.tconst .none))
           (.pair (.sub (.fst (.var (.succ .zero))) (.nat 1))
             (.tset (.snd (.var (.succ .zero)))
               (.sub (.fst (.var (.succ .zero))) (.nat 1))
               (.var .zero)))))
     .some (.pair p (.pair rk (.pair vs (.pair tblE (.pair γv (.pair cur tc)))))))

theorem crPostExpr_exprExtra (cap : ℕ) (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote) :
    exprExtra (loopBase (emptyOps (atomicSig ℓ Pt))) (crPostExpr cap) (.cons v .nil) = 0 := by
  cases v with
  | none => rfl
  | some s => simp [crPostExpr, exprExtra, Expr.eval, Option.elim, foldrX_zero]

private theorem foldr_step_tbl {α : Type} :
    ∀ (xs : List (Option α)) (m : ℕ), xs.length ≤ m →
      xs.foldr (fun x (acc : ℕ × (ℕ → Option α)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
        (m, fun _ => none) =
      (m - xs.length,
       fun j => if m - xs.length ≤ j ∧ j < m then xs.getD (j - (m - xs.length)) none else none)
  | [], m, _ => by
      apply Prod.ext
      · simp
      · funext j; dsimp only [List.foldr, List.length_nil]
        split
        · next h => omega
        · rfl
  | x :: xs, m, hle => by
      simp only [List.length_cons] at hle
      have ih := foldr_step_tbl xs m (by omega)
      simp only [List.foldr_cons, ih, List.length_cons]
      apply Prod.ext
      · omega
      · funext j; dsimp only
        split
        · next hj =>
          split
          · rw [show j - (m - (xs.length + 1)) = 0 by omega]; rfl
          · next h1 => omega
        · next hj =>
          split
          · next h2 =>
            split
            · rw [show j - (m - (xs.length + 1)) = (j - (m - xs.length)) + 1 by omega]; rfl
            · next h2' => omega
          · next h2 =>
            split
            · next h2' => omega
            · rfl

private theorem crPostExpr_eval {cap : ℕ} (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlen : match v with
      | none => True
      | some (_, (_, (_, (vrList, (_, (_, tc)))))) => (vrList.take (tc + 1)).length ≤ cap) :
    (crPostExpr cap).eval (.cons v .nil) = ofCrRaw v := by
  cases v with
  | none => rfl
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only at hlen
      let L := vrList.take (tc + 1)
      have htake : L.take cap = L := List.take_of_length_le hlen
      have hf := congrArg Prod.snd (foldr_step_tbl L L.length le_rfl)
      simp only [Nat.sub_self, Nat.zero_le, true_and, Nat.sub_zero] at hf
      have hf' : (L.foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
          (L.length, fun _ => none)).2 = fun k => L.getD k none := by
        rw [hf]; funext k
        by_cases hk : k < L.length
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte]
          simp [List.getD, List.getElem?_eq_none (show L.length ≤ k by omega)]
      have heval :
          (crPostExpr cap).eval
              (.cons (some (p, (rk, (vs?, (vrList, (γv, (cur?, tc))))))) .nil) =
            some (p, (rk, (vs?,
              (((L.take cap).foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
                  (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
                (L.length, fun _ => none)).2,
              (γv, (cur?, tc)))))) := rfl
      rw [heval, htake, hf']; rfl

private theorem crPostExpr_fitsW {w cap : ℕ} [BitCodec Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (htc : match v with
      | none => True
      | some (_, (_, (_, (_, (_, (_, tc)))))) => Fits w (tc + 1)) :
    exprFitsW w (aEnc ℓ Pt) (crPostExpr cap) (.cons v .nil) := by
  have h1 : Fits w 1 :=
    Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw0)
  cases v with
  | none => exact ⟨trivial, trivial⟩
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only at htc
      dsimp only [crPostExpr, exprFitsW, Expr.eval, Env.get]
      refine ⟨trivial, trivial, trivial, trivial, ⟨⟨⟨trivial, h1, htc⟩, trivial⟩,
        hcap, trivial, ⟨trivial, trivial⟩, fun _ _ _ =>
          ⟨⟨trivial, h1⟩, trivial, ⟨trivial, h1⟩, trivial⟩⟩,
        trivial, trivial, trivial⟩

private theorem crRaw_tc_and_len_le_cap {cap capNat : ℕ} [BitCodec Pt] [Zero Pt]
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    (match clampCrRaw capNat a with
      | none => True
      | some (_, (_, (_, (vrList', (_, (_, tc')))))) =>
          (vrList'.take (tc' + 1)).length ≤ cap ∧ tc' + 1 ≤ cap) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hgt := length_lt_layEncList (enc := aEnc ℓ Pt)
        (sLayPt ℓ Pt (.opt fsRecvStT) (adm_noTbl _ rfl)) ((List.range (tc + 1)).map vrTbl)
      simp only [List.length_map, List.length_range] at hgt
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLayPt_crRaw_len] at hlen; dsimp only at hlen
      have htcLe : min (tc : ℕ) capNat + 1 ≤ cap :=
        Nat.le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1)
          (Nat.le_trans (Nat.le_of_lt hgt) (Nat.le_trans (Nat.le_add_left _ _)
            (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hlen)))))
      exact ⟨le_trans (List.length_take_le _ _) htcLe, htcLe⟩

private theorem crRaw_valFitsW_of_len {w cap capNat : ℕ} [BitCodec Pt] [Zero Pt]
    (hcap : Fits w cap) (hcapNat : Fits w capNat)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    ValFitsW w (aEnc ℓ Pt) fig8CrRawT (clampCrRaw capNat a) :=
  valFitsW_clampNat hcapNat fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a) (fits_mono hcap hlen)

theorem crPost_fitsW_of_len {w cap capNat : ℕ} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hcap : Fits w cap)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (crPostExpr cap) (.cons (clampCrRaw capNat a) .nil) := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  refine crPostExpr_fitsW hw0 hcap (clampCrRaw capNat a) ?_
  cases hraw : clampCrRaw capNat a with
  | none => exact trivial
  | some s =>
      rcases s with ⟨_, _, _, _, _, _, _⟩
      rw [hraw] at hbnd
      exact fits_mono hcap hbnd.2

theorem crPost_eval_of_len {cap capNat : ℕ} [BitCodec Pt] [Zero Pt]
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    (crPostExpr cap).eval (.cons (clampCrRaw capNat a) .nil) = clampCr capNat a := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  refine crPostExpr_eval (clampCrRaw capNat a) ?_
  cases hraw : clampCrRaw capNat a with
  | none => exact trivial
  | some s =>
      rcases s with ⟨_, _, _, _, _, _, _⟩
      rw [hraw] at hbnd
      exact hbnd.1

private theorem crAns_pack {w cap capNat : ℕ} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    ValFitsW w (aEnc ℓ Pt) fig8CrRawT (clampCrRaw capNat a) ∧
    exprFitsW w (aEnc ℓ Pt) (crPostExpr cap) (.cons (clampCrRaw capNat a) .nil) ∧
    (crPostExpr cap).eval (.cons (clampCrRaw capNat a) .nil) = clampCr capNat a ∧
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw (clampCr capNat a))).length ≤ cap ∧
    ValFitsW w (aEnc ℓ Pt) (.opt fig8StT) (clampCr capNat a) ∧
    NatLeavesLt (capNat + 1) (.opt fig8StT) (clampCr capNat a) ∧
    (∀ yps, (clampCr capNat a).map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none) :=
  ⟨crRaw_valFitsW_of_len hcap hcapNat hlen,
   crPost_fitsW_of_len hw0 hcap hlen,
   crPost_eval_of_len hlen,
   le_trans (toCrRaw_clampCr_length_le a) hlen,
   valFitsW_ofCrRaw (crRaw_valFitsW_of_len hcap hcapNat hlen),
   natLeavesLt_ofCrRaw
     (natLeavesLt_clampNat capNat fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a)),
   ofCrRaw_vR_gt_tcur (clampCrRaw capNat a)⟩

end CrRaw

/-! ## 4. Per-Tag & Uniform Challenger `QueryCode`s (`FsG`, `Fig8G`, `Fig8DFG`) -/

/-- Default `.nat` saturation cap `2 ^ 58 - 1` for `FsG` (`NatLeavesLt (2 ^ 58)`). -/
@[expose] def fsCapNat : ℕ := 2 ^ 58 - 1

/-- Default `.nat` saturation cap `2 ^ 60 - 1` for `Fig8G` (`NatLeavesLt (2 ^ 60)`). -/
@[expose] def fig8CapNat : ℕ := 2 ^ 60 - 1

theorem fits_fsCapNat {w : ℕ} (hw58 : 58 ≤ w) : Fits w fsCapNat :=
  Nat.lt_of_lt_of_le (by decide : fsCapNat < 2 ^ 58) (Nat.pow_le_pow_right (by decide) hw58)

theorem fits_fig8CapNat {w : ℕ} (hw60 : 60 ≤ w) : Fits w fig8CapNat :=
  Nat.lt_of_lt_of_le (by decide : fig8CapNat < 2 ^ 60) (Nat.pow_le_pow_right (by decide) hw60)

section ChalCodecsBase

variable {ℓ : ℕ} {Pt : Type}

/-- Build the challenger `QueryCode I` with a per-tag wire-answer bit-length cap `capTag g₀`. -/
@[expose] def mkNativeChalQueryCodeCap_at [BitCodec Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀ : I.Tag, adm ℓ Pt (I.cod g₀) = true)
    (w : ℕ) (hw0 : 0 < w) (capTag : I.Tag → ℕ) (capNat : ℕ)
    (chalSer : (g₀ : I.Tag) → NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) :
    QueryCode I where
  gQ g₀ := codeQueryN (nwSerCode (chalSer g₀) regX) (pqLenGuardBlk (capTag g₀))
    (sLayPtDesCodeCap w hw0 capNat (I.cod g₀) (adm_noTbl _ (hadm g₀))) (5 + (chalSer g₀).len + 5) 5
  lQ g₀ := (5 + (chalSer g₀).len + 5) + 5 +
    sLayPtDesLenCap w hw0 capNat (I.cod g₀) (adm_noTbl _ (hadm g₀)) + 12
  rQ _ := 1
  XQ g₀ x :=
    let Lx := (BitCodec.encode (.inr (hI.toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length +
      capTag g₀
    2 * (5 + (chalSer g₀).time x + 5) + Lx + 4 +
      ndesTD (sLayPt ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) w Lx + 12

/-- Build the challenger `QueryCode I` for any table-free `adm` target interface `I` with `.nat`
leaves saturating at `capNat` (`sLayPtDesCodeCap`). -/
@[expose] def mkNativeChalQueryCodeCap [BitCodec Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀ : I.Tag, adm ℓ Pt (I.cod g₀) = true)
    (w : ℕ) (hw0 : 0 < w) (cap capNat : ℕ)
    (chalSer : (g₀ : I.Tag) → NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) :
    QueryCode I :=
  mkNativeChalQueryCodeCap_at hI hadm w hw0 (fun _ => cap) capNat chalSer

private theorem lpub_plain_sLay_layEnc [BitCodec Pt]
    (p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
      BitCodec.encode (lpubOfV p.1, p.2) := by
  rcases p with ⟨pv, m⟩
  rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl

theorem fsHdrAns_layEnc [BitCodec Pt] [SampleableType Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV
        (sLay_lct_layEnc _) y).symm
  | cs =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV
        (sLay_fsSendSt_layEnc _) y).symm
  | cr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod fsSendStT fsRecvStT)
        (adm_noTbl (.prod fsSendStT fsRecvStT) rfl)
        (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
        (fun ⟨ss, rs⟩ => by
          rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]; rfl) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT)) _
        (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) lpub_plain_sLay_layEnc) y).symm

theorem fig8Cod_adm_ne_cr [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr) :
    adm ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) = true := by
  cases g₀ with
  | tr | ch | dl | ij => rfl
  | cr => exact absurd rfl hne

theorem fig8SmAns_layEnc_ne_cr [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ) (.inr (fig8ToQ ℓ Pt g₀ x))
        (fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
        (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) lpub_plain_sLay_layEnc) y).symm
  | cr => exact absurd rfl hne

theorem fig8DFCod_adm_ne_cr [SampleableType Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr) :
    adm ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) = true := by
  cases g₀ with
  | tr | ch | dl | ij | df => rfl
  | cr => exact absurd rfl hne

private theorem fig8SmDFAns_layEnc_ne_cr [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ) (.inr (fig8DFToQ ℓ Pt g₀ x))
        (fig8DFAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ (fig8DFCod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
        (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij | df =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) lpub_plain_sLay_layEnc) y).symm
  | cr => exact absurd rfl hne

end ChalCodecsBase

section ChallCodecs

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem sessWireAnsA_of_bound {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {cap : ℕ} (g₀ : I.Tag) (x : (I.dom g₀).denote) (r : W.Range (hI.toQ g₀ x))
    (hlen : ((OracleRangeCodec.codec (G := W) (hI.toQ g₀ x)).encode r).length ≤ cap) :
    sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI cap (.inr (.inr g₀)) x (hI.ansBack g₀ x r) := by
  change ((OracleRangeCodec.codec (G := W) (hI.toQ g₀ x)).encode
    (hI.ansFwd g₀ x (hI.ansBack g₀ x r))).length ≤ cap
  rw [hI.fwd_back g₀ x r]; exact hlen

private theorem sessTag_primOKC_post {w cap capNat : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)} (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    {rawT : Ty (atomicSig ℓ Pt)} (haRaw : adm ℓ Pt rawT = true)
    (toRaw : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote →
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote → rawT.denote)
    (clamp : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote →
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote →
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).denote)
    (ePost : Expr (emptyOps (atomicSig ℓ Pt)) [rawT]
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps (atomicSig ℓ Pt))) ePost (.cons v .nil) = 0)
    (hPack : ∀ x a, sessWireAnsA hI cap g x a →
      ValFitsW w (aEnc ℓ Pt) rawT (clampNat capNat rawT (adm_noTbl _ haRaw) (toRaw x a)) ∧
      exprFitsW w (aEnc ℓ Pt) ePost
        (.cons (clampNat capNat rawT (adm_noTbl _ haRaw) (toRaw x a)) .nil) ∧
      ePost.eval (.cons (clampNat capNat rawT (adm_noTbl _ haRaw) (toRaw x a)) .nil) = clamp x a ∧
      A g x (clamp x a))
    (hA_imp : ∀ x a, A g x a → sessWireAnsA hI cap g x a ∧ clamp x a = a)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x a,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x a) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rawT (adm_noTbl _ haRaw)) (toRaw x a)) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    let hntRaw := adm_noTbl _ haRaw
    let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat rawT hntRaw)
        (compileExpr w E0 ePost) (5 + S0.len + 5) 5 (sLayPtDesLenCap w hw0 capNat rawT hntRaw))
      (((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat rawT hntRaw + 12) +
        exprLen E0 ePost + 6)
      (max 3 (exprReq E0 ePost + 2))
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt rawT hntRaw) w Lx + 12 + (w + 28) * ePost.cost + 6) := by
  intro J_base B J_re BR hntRaw E0
  let _ := BR.domCodec; let _ := BR.pairCodec
  exact queryPrimOKN_post
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := sessWireAnsA hI cap) (rawT := rawT)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y,
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rawT hntRaw) y ∧
      Fits w bs.length ∧ v = clampNat capNat rawT hntRaw y)
    hw0 (g : J_re.Tag) (fun x a => clampNat capNat rawT hntRaw (toRaw x a)) clamp ePost heZero
    (fun x a h => (hPack x a h).1) (fun x a h => (hPack x a h).2.1)
    (fun x a h => (hPack x a h).2.2.1) hA_imp (fun x a h => (hPack x a h).2.2.2)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat rawT hntRaw) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
        n = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    (fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ [])
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_clamp hw0 hcapNat hPt rawT haRaw M p o hb hblk)
    (fun x a ha0 =>
      ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x a),
        ⟨toRaw x a, hlay x a, fits_mono hcap ha0, rfl⟩,
        sessWire_pair_split hSplitW hI g x a⟩)
    (fun x a ha0 => by
      change (B.pairCodec.encode ⟨⟨g, x⟩, a⟩).length ≤ (BitCodec.encode (B.toQ g x)).length + cap
      rw [sessWire_pair_split hSplitW hI g x a, List.length_append]
      exact Nat.add_le_add_left ha0 _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt rawT hntRaw) w)

/-! ### `fsaeadHeaderIface` (`FsG Pt ℓ`) per-tag and uniform codecs -/

/-- Per-tag `AnsPred` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)` (`capPrim` on primitive tags,
`capTag g₀` on challenger tag `g₀`). -/
@[expose] def fsChalAnsA_at (w capPrim : ℕ) (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) :
    AnsPred (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
  | .inl o, x, y => sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr g₀), x, y =>
      sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g₀) y ∧
        NatLeavesLt (capNat + 1) ((fsaeadHeaderIface ℓ Pt).cod g₀) y

/-- Uniform-cap `AnsPred` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)`. -/
@[expose] def fsChalAnsA (w cap : ℕ) (capNat : ℕ := fsCapNat) :
    AnsPred (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  fsChalAnsA_at w cap (fun _ => cap) capNat

theorem fsChalAnsA_at_prim {w capPrim capNat : ℕ} (capTag : FSAEADTag → ℕ)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) capPrim g x y := by
  rcases g with o | (s | g₀)
  · rfl
  · rfl
  · exact absurd rfl (hne g₀)

theorem fsChalAnsA_prim {w cap capNat : ℕ}
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fsChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap capNat g x y ↔ sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) cap g x y :=
  fsChalAnsA_at_prim (fun _ => cap) g x y hne

theorem sharedWF_fs_imp_fsChalAnsA_at {w n q capPrim : ℕ} {capTag : FSAEADTag → ℕ}
    (g₀ : FSAEADTag) (hcap : fsAnsCap ℓ q n g₀ ≤ capTag g₀)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (r : (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g₀ x))
    (hwf : sharedWF_fs Pt ℓ w n q (fsHdrToQ ℓ Pt g₀ x) r) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fsCapNat (.inr (.inr g₀)) x (fsHdrAnsBack ℓ Pt g₀ x r) := by
  obtain ⟨hvf, hlen, hnl⟩ := hwf
  have hofQ : (fsHdrOfQ ℓ Pt (fsHdrToQ ℓ Pt g₀ x)).1 = g₀ :=
    congrArg Sigma.fst ((fsaeadHeaderWireBij ℓ Pt).ofQ_toQ g₀ x)
  rw [hofQ] at hlen
  exact ⟨sessWireAnsA_of_bound (fsaeadHeaderWireBij ℓ Pt) g₀ x r (le_trans hlen hcap),
    hvf g₀ x rfl, (show fsCapNat + 1 = 2 ^ 58 by decide).symm ▸ hnl g₀ x rfl⟩

theorem sharedWF_fs_imp_fsChalAnsA {w n q cap : ℕ}
    (g₀ : FSAEADTag) (hcap : fsAnsCap ℓ q n g₀ ≤ cap)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (r : (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g₀ x))
    (hwf : sharedWF_fs Pt ℓ w n q (fsHdrToQ ℓ Pt g₀ x) r) :
    fsChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap fsCapNat (.inr (.inr g₀)) x (fsHdrAnsBack ℓ Pt g₀ x r) :=
  sharedWF_fs_imp_fsChalAnsA_at (capTag := fun _ => cap) g₀ hcap x r hwf

omit [DecidableEq Pt] in
/-- Native challenger `QueryCode` for `fsaeadHeaderIface` (`FsG Pt ℓ`) with per-tag `capTag`. -/
@[expose] def fsChalQC_at (w : ℕ) (hw0 : 0 < w) (capTag : FSAEADTag → ℕ)
    (capNat : ℕ := fsCapNat) : QueryCode (fsaeadHeaderIface ℓ Pt) :=
  mkNativeChalQueryCodeCap_at (fsaeadHeaderWireBij ℓ Pt) fsaeadHeaderCod_adm w hw0 capTag capNat
    (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])

omit [DecidableEq Pt] in
/-- Native challenger `QueryCode` for `fsaeadHeaderIface` (`FsG Pt ℓ`) using `sLayPtDesCodeCap`. -/
@[expose] def fsChalQC (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (capNat : ℕ := fsCapNat) :
    QueryCode (fsaeadHeaderIface ℓ Pt) :=
  fsChalQC_at w hw0 (fun _ => cap) capNat

/-- Full `QueryCode` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def fsSessQueryCode_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : FSAEADTag → ℕ)
    (capNat : ℕ := fsCapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  mkSessQueryCodeOfChal (fsaeadHeaderWireBij ℓ Pt) w hw0 capPrim (fsChalQC_at w hw0 capTag capNat)

/-- Full `QueryCode` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)` (`FsG Pt ℓ`). -/
@[expose] def fsSessQueryCode (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (capNat : ℕ := fsCapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  fsSessQueryCode_at w hw0 cap (fun _ => cap) capNat

theorem fsChalQC_at_ok {w capPrim capNat B : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat) (fsChalQC_at w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec; let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
    exact PrimOKC.mono_time
      (sessTag_primOKC_capNat hw0 (hcapTag g₀) hcapNat hPt hL fsG_sigma_split
        (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
        (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl)
        (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
        (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) (fsHdrAns_layEnc g₀))
      (fun _ => Nat.le_add_left _ _)

theorem fsChalQC_ok {w cap capNat B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA w cap capNat) (fsChalQC w hw0 cap capNat) M :=
  fsChalQC_at_ok (capTag := fun _ => cap) hw0 (fun _ => hcap) hcapNat hLawfulPt hPt M

theorem fsSessQueryCode_at_okOn {w capPrim capNat B : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fsChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_at w hw0 capPrim capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_okOn_at hw0 hcapPrim hPt hL fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
    (fsChalAnsA_at_prim capTag) (fsChalQC_at w hw0 capTag capNat) M
    (fsChalQC_at_ok (B := B) hw0 hcapTag hcapNat hLawfulPt hPt M).chal_ok

theorem fsSessQueryCode_okOn {w cap capNat B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fsChalAnsA w cap capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode w hw0 cap capNat)) :=
  fsSessQueryCode_at_okOn (capTag := fun _ => cap) hw0 hcap (fun _ => hcap) hcapNat hLawfulPt hPt M

theorem fig8RedGenOK1_fs_at {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapPrim : Fits w capPrim)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_at w hw0 capPrim capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (fsaeadHeaderWireBij ℓ Pt)
    (fsSessQueryCode_at w hw0 capPrim capTag capNat) (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat f R₀)
    (fsSessQueryCode_at_okOn hw0 hcapPrim hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_fs {w cap capNat : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fsChalAnsA w cap capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) :=
  fig8RedGenOK1_fs_at (capTag := fun _ => cap) hw64 hw192 hcap (fun _ => hcap) hcapNat hLawfulPt
    hPt R₀ hOps

/-! ### `fig8SmIface` (`Fig8G Pt ℓ`) per-tag and uniform codecs -/

/-- Per-tag `AnsPred` on `sessBaseIface … (fig8SmIface ℓ Pt)` (`capPrim` on primitive tags,
`capTag g₀` on challenger tag `g₀`). -/
@[expose] def fig8ChalAnsA_at [Inhabited Pt] (w capPrim : ℕ) (capTag : SMTag → ℕ)
    (capNat : ℕ := fig8CapNat) :
    AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
  | .inl o, x, y => sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr .cr), x, y =>
      sessWireAnsA (fig8SmWireBij ℓ Pt) (capTag .cr) (.inr (.inr .cr)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .cr) y ∧
        NatLeavesLt (capNat + 1) ((fig8SmIface ℓ Pt).cod .cr) y ∧
        (∀ yps, (fig8SmWireBij ℓ Pt).ansFwd .cr x y = some yps → ∀ k > yps.tcur, yps.vR k = none)
  | .inr (.inr g₀), x, y =>
      sessWireAnsA (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod g₀) y ∧
        NatLeavesLt (capNat + 1) ((fig8SmIface ℓ Pt).cod g₀) y

/-- Uniform-cap `AnsPred` on `sessBaseIface … (fig8SmIface ℓ Pt)`. -/
@[expose] def fig8ChalAnsA [Inhabited Pt] (w cap : ℕ) (capNat : ℕ := fig8CapNat) :
    AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  fig8ChalAnsA_at w cap (fun _ => cap) capNat

section Fig8Thms1
variable [Inhabited Pt]

theorem fig8ChalAnsA_at_prim {w capPrim capNat : ℕ} (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim g x y := by
  rcases g with o | (s | g₀)
  · rfl
  · rfl
  · exact absurd rfl (hne g₀)

theorem sharedWF_f8_imp_fig8ChalAnsA_at {w n q capPrim : ℕ} {capTag : SMTag → ℕ}
    (g₀ : SMTag) (hcap : fig8AnsCap ℓ q n g₀ ≤ capTag g₀)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (r : (Fig8G Pt ℓ).Range (fig8ToQ ℓ Pt g₀ x))
    (hwf : sharedWF_f8 Pt ℓ w n q (fig8ToQ ℓ Pt g₀ x) r) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fig8CapNat (.inr (.inr g₀)) x (fig8AnsBack ℓ Pt g₀ x r) := by
  obtain ⟨hvf, hlen, hcr, hnl⟩ := hwf
  have hofQ : (fig8OfQ ℓ Pt (fig8ToQ ℓ Pt g₀ x)).1 = g₀ :=
    congrArg Sigma.fst ((fig8SmWireBij ℓ Pt).ofQ_toQ g₀ x)
  rw [hofQ] at hlen
  have hlen' := sessWireAnsA_of_bound (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) g₀ x r (le_trans hlen hcap)
  have h60 : fig8CapNat + 1 = 2 ^ 60 := by decide
  cases g₀ with
  | tr | ch | dl | ij => exact ⟨hlen', hvf _ x rfl, h60.symm ▸ hnl _ x rfl⟩
  | cr =>
      refine ⟨hlen', hvf .cr x rfl, h60.symm ▸ hnl .cr x rfl, fun yps hyps => ?_⟩
      change fig8AnsFwd ℓ Pt .cr x (fig8AnsBack ℓ Pt .cr x r) = some yps at hyps
      have hfb : fig8AnsFwd ℓ Pt .cr x (fig8AnsBack ℓ Pt .cr x r) = r :=
        (fig8SmWireBij ℓ Pt).fwd_back .cr x r
      rw [hfb] at hyps; subst hyps; exact hcr

theorem sharedWF_f8_imp_fig8ChalAnsA {w n q cap : ℕ}
    (g₀ : SMTag) (hcap : fig8AnsCap ℓ q n g₀ ≤ cap)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote)
    (r : (Fig8G Pt ℓ).Range (fig8ToQ ℓ Pt g₀ x))
    (hwf : sharedWF_f8 Pt ℓ w n q (fig8ToQ ℓ Pt g₀ x) r) :
    fig8ChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap fig8CapNat (.inr (.inr g₀)) x (fig8AnsBack ℓ Pt g₀ x r) :=
  sharedWF_f8_imp_fig8ChalAnsA_at (capTag := fun _ => cap) g₀ hcap x r hwf

end Fig8Thms1

omit [DecidableEq Pt] in
/-- Native challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`) with per-tag `capTag`. -/
@[expose] def f8ChalQC_at (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ)
    (capNat : ℕ := fig8CapNat) : QueryCode (fig8SmIface ℓ Pt) :=
  let nonCr (g₀ : SMTag) (hne : g₀ ≠ .cr) :
      Gen × ℕ × ℕ × (((fig8SmIface ℓ Pt).dom g₀).denote → ℕ) :=
    let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capTag g₀))
       (sLayPtDesCodeCap w hw0 capNat ((fig8SmIface ℓ Pt).cod g₀) hnt) (5 + S0.len + 5) 5,
     (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIface ℓ Pt).cod g₀) hnt + 12,
     1,
     fun x =>
       let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
         (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag g₀
       2 * (5 + S0.time x + 5) + Lx + 4 +
         ndesTD (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt) w Lx + 12)
  let entry : (g₀ : SMTag) → Gen × ℕ × ℕ × (((fig8SmIface ℓ Pt).dom g₀).denote → ℕ)
    | .tr => nonCr .tr (by decide)
    | .ch => nonCr .ch (by decide)
    | .dl => nonCr .dl (by decide)
    | .ij => nonCr .ij (by decide)
    | .cr =>
        let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
        let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
        let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
        let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)
        (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk (capTag .cr))
           (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw)
           (compileExpr w E0 ePost) (5 + S0.len + 5) 5
           (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw),
         ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) +
           exprLen E0 ePost + 6,
         max 3 (exprReq E0 ePost + 2),
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
             (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag .cr
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w Lx + 12 +
             (w + 28) * ePost.cost + 6)
  { gQ := fun g₀ => (entry g₀).1
    lQ := fun g₀ => (entry g₀).2.1
    rQ := fun g₀ => (entry g₀).2.2.1
    XQ := fun g₀ => (entry g₀).2.2.2 }

omit [DecidableEq Pt] in
/-- Native challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`) with uniform `cap`. -/
@[expose] def f8ChalQC (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIface ℓ Pt) :=
  f8ChalQC_at w hw0 (fun _ => cap) capNat

/-- Full `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def f8SessQueryCode_at [Inhabited Pt] (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeOfChal (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_at w hw0 capTag capNat)

/-- Full `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` (`Fig8G Pt ℓ`). -/
@[expose] def f8SessQueryCode [Inhabited Pt] (w : ℕ) (hw0 : 0 < w) (cap : ℕ)
    (capNat : ℕ := fig8CapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  f8SessQueryCode_at w hw0 cap (fun _ => cap) capNat

section Fig8Thms2
variable [Inhabited Pt]

theorem f8ChalQC_at_ok {w capPrim capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_at w capPrim capTag capNat) (f8ChalQC_at w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec; let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
    let hne (g₀ : SMTag) (h : g₀ ≠ .cr) :=
      PrimOKC.mono_time
        (sessTag_primOKC_capNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag g₀) hcapNat hPt hL fig8G_sigma_split
          (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
          (fig8Cod_adm_ne_cr g₀ h)
          (by cases g₀ <;> first | exact absurd rfl h | exact fun _ _ => Iff.rfl)
          (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
          (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
          (fig8SmAns_layEnc_ne_cr g₀ h))
        (fun _ => Nat.le_add_left _ (B * J_re.qCost (.inr (.inr g₀))))
    cases g₀ with
    | tr => exact hne .tr (by decide)
    | ch => exact hne .ch (by decide)
    | dl => exact hne .dl (by decide)
    | ij => exact hne .ij (by decide)
    | cr =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_post hw0 (hcapTag .cr) hcapNat hPt hL fig8G_sigma_split
            (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr .cr))
            fig8CrRawT_adm (fun _ a => toCrRaw a) (fun _ a => clampCr capNat a)
            (crPostExpr (capTag .cr)) (crPostExpr_exprExtra _)
            (fun _ a ha0 => by
              change (BitCodec.encode (a.map fig8StOfV)).length ≤ capTag .cr at ha0
              rw [fig8St_layEnc_toCrRaw a] at ha0
              obtain ⟨h1, h2, h3, hlen', hvf', hnl', hcr'⟩ := crAns_pack hw0 (hcapTag .cr) hcapNat ha0
              exact ⟨h1, h2, h3, by
                change (BitCodec.encode ((clampCr capNat a).map fig8StOfV)).length ≤ capTag .cr
                rw [fig8St_layEnc_toCrRaw]; exact hlen', hvf', hnl', hcr'⟩)
            (fun _ a ⟨ha0, _, hnl, hcr⟩ => ⟨ha0, clampCr_eq_self a hnl hcr⟩)
            (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
            (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr)
            (fun _ a => fig8St_layEnc_toCrRaw a))
          (fun _ => Nat.le_add_left _ _)

theorem fig8Tag_primOKC_ne_cr {w cap capNat B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (g₀ : SMTag) (hne : g₀ ≠ .cr) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fig8ChalAnsA w cap capNat)
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat ((fig8SmIface ℓ Pt).cod g₀) hnt) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIface ℓ Pt).cod g₀) hnt + 12) 1
      (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + cap
        B * J_re.qCost (.inr (.inr g₀)) +
          (2 * (5 + S0.time x + 5) + Lx + 4 +
            ndesTD (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt) w Lx + 12)) := by
  have h := (f8ChalQC_at_ok (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (B := B) (capPrim := cap) (capTag := fun _ => cap) hw0
    (fun _ => hcap) hcapNat hLawfulPt hPt M).chal_ok g₀
  cases g₀ with
  | tr | ch | dl | ij => exact h
  | cr => exact absurd rfl hne

/-- Tag-local `PrimOKC` on `.cr` of `fig8SmIface` (`Fig8G Pt ℓ`). -/
theorem fig8Tag_primOKC_cr {w cap capNat : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
    let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
    let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
    let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fig8ChalAnsA w cap capNat)
      (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw)
        (compileExpr w E0 ePost) (5 + S0.len + 5) 5
        (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw))
      (((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) +
        exprLen E0 ePost + 6)
      (max 3 (exprReq E0 ePost + 2))
      (d := J_re.dom (.inr (.inr .cr))) (u := J_re.cod (.inr (.inr .cr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w Lx + 12 +
          (w + 28) * ePost.cost + 6) := by
  intro f J_re BR S0 hntRaw E0 ePost
  let _ := BR.domCodec; let _ := BR.pairCodec
  exact PrimOKC.mono_time
    ((f8ChalQC_at_ok (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (B := 0) (capPrim := cap) (capTag := fun _ => cap) hw0
      (fun _ => hcap) hcapNat hLawfulPt hPt M).chal_ok .cr)
    (fun _ => by rw [Nat.zero_mul, Nat.zero_add]; exact le_rfl)

theorem f8ChalQC_ok {w cap capNat B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA w cap capNat) (f8ChalQC w hw0 cap capNat) M :=
  f8ChalQC_at_ok (capTag := fun _ => cap) hw0 (fun _ => hcap) hcapNat hLawfulPt hPt M

theorem f8SessQueryCode_at_okOn {w capPrim capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fig8ChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      (reSampQC f (f8SessQueryCode_at w hw0 capPrim capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_okOn_at hw0 hcapPrim hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
    (fig8ChalAnsA_at_prim capTag) (f8ChalQC_at w hw0 capTag capNat) M
    (f8ChalQC_at_ok (B := B) hw0 hcapTag hcapNat hLawfulPt hPt M).chal_ok

end Fig8Thms2

/-! ### `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`) challenger `QueryCode` (`dfChalQC`) for `OuterDF` -/

/-- `ValFitsW` + `NatLeavesLt`-relativized answer predicate on
`sessBaseIface … (fig8SmIfaceDF ℓ Pt)`. -/
@[expose] def fig8DFChalAnsA [Inhabited Pt] (w cap : ℕ) (capNat : ℕ := fig8CapNat) :
    AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
  | .inl o, x, y => sessWireAnsA (fig8SmDFWireBij ℓ Pt) cap (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fig8SmDFWireBij ℓ Pt) cap (.inr (.inl s)) x y
  | .inr (.inr .cr), x, y =>
      sessWireAnsA (fig8SmDFWireBij ℓ Pt) cap (.inr (.inr .cr)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .cr) y ∧
        NatLeavesLt (capNat + 1) ((fig8SmIfaceDF ℓ Pt).cod .cr) y ∧
        (∀ yps, (fig8SmDFWireBij ℓ Pt).ansFwd .cr x y = some yps → ∀ k > yps.tcur, yps.vR k = none)
  | .inr (.inr g₀), x, y =>
      sessWireAnsA (fig8SmDFWireBij ℓ Pt) cap (.inr (.inr g₀)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod g₀) y ∧
        NatLeavesLt (capNat + 1) ((fig8SmIfaceDF ℓ Pt).cod g₀) y

omit [DecidableEq Pt] in
/-- Native challenger `QueryCode` for `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`). -/
@[expose] def dfChalQC (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let nonCr (g₀ : SMTagDF) (hne : g₀ ≠ .cr) :
      Gen × ℕ × ℕ × (((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ) :=
    let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
       (sLayPtDesCodeCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt) (5 + S0.len + 5) 5,
     (5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt + 12,
     1,
     fun x =>
       let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
         (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + cap
       2 * (5 + S0.time x + 5) + Lx + 4 +
         ndesTD (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt) w Lx + 12)
  let entry : (g₀ : SMTagDF) → Gen × ℕ × ℕ × (((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ)
    | .tr => nonCr .tr (by decide)
    | .ch => nonCr .ch (by decide)
    | .dl => nonCr .dl (by decide)
    | .ij => nonCr .ij (by decide)
    | .df => nonCr .df (by decide)
    | .cr =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
        let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
        let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
        let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
        (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
           (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw)
           (compileExpr w E0 ePost) (5 + S0.len + 5) 5
           (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw),
         ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) +
           exprLen E0 ePost + 6,
         max 3 (exprReq E0 ePost + 2),
         fun x =>
           let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
             (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + cap
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w Lx + 12 +
             (w + 28) * ePost.cost + 6)
  { gQ := fun g₀ => (entry g₀).1
    lQ := fun g₀ => (entry g₀).2.1
    rQ := fun g₀ => (entry g₀).2.2.1
    XQ := fun g₀ => (entry g₀).2.2.2 }

/-- Full `QueryCode` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)` (`Fig8DFG Pt ℓ`). -/
@[expose] def dfSessQueryCode [Inhabited Pt] (w : ℕ) (hw0 : 0 < w) (cap : ℕ)
    (capNat : ℕ := fig8CapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeOfChal (fig8SmDFWireBij ℓ Pt) w hw0 cap (dfChalQC w hw0 cap capNat)

section Fig8DFThms
variable [Inhabited Pt]

theorem fig8DFChalAnsA_prim {w cap capNat : ℕ}
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).dom g).denote)
    (y : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap capNat g x y ↔ sessWireAnsA (fig8SmDFWireBij ℓ Pt) cap g x y := by
  rcases g with o | (s | g₀)
  · rfl
  · rfl
  · exact absurd rfl (hne g₀)

theorem sharedWF_df_imp_fig8DFChalAnsA {w n q cap : ℕ}
    (g₀ : SMTagDF) (hcap : fig8DFAnsCap ℓ q n g₀ ≤ cap)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote)
    (r : (Fig8DFG Pt ℓ).Range (fig8DFToQ ℓ Pt g₀ x))
    (hwf : sharedWF_df Pt ℓ w n q (fig8DFToQ ℓ Pt g₀ x) r) :
    fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap fig8CapNat (.inr (.inr g₀)) x (fig8DFAnsBack ℓ Pt g₀ x r) := by
  obtain ⟨hvf, hlen, hcr, hnl⟩ := hwf
  have hofQ : (fig8DFOfQ ℓ Pt (fig8DFToQ ℓ Pt g₀ x)).1 = g₀ :=
    congrArg Sigma.fst ((fig8SmDFWireBij ℓ Pt).ofQ_toQ g₀ x)
  rw [hofQ] at hlen
  have hlen' := sessWireAnsA_of_bound (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) g₀ x r (le_trans hlen hcap)
  have h60 : fig8CapNat + 1 = 2 ^ 60 := by decide
  cases g₀ with
  | tr | ch | dl | ij | df => exact ⟨hlen', hvf _ x rfl, h60.symm ▸ hnl _ x rfl⟩
  | cr =>
      refine ⟨hlen', hvf .cr x rfl, h60.symm ▸ hnl .cr x rfl, fun yps hyps => ?_⟩
      change fig8DFAnsFwd ℓ Pt .cr x (fig8DFAnsBack ℓ Pt .cr x r) = some yps at hyps
      have hfb : fig8DFAnsFwd ℓ Pt .cr x (fig8DFAnsBack ℓ Pt .cr x r) = r :=
        (fig8SmDFWireBij ℓ Pt).fwd_back .cr x r
      rw [hfb] at hyps; subst hyps; exact hcr

/-- **Closed `ChalTargetPrimOK` for `dfChalQC` (`Fig8DFG Pt ℓ`)**. -/
theorem dfChalQC_ok {w cap capNat B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmDFWireBij ℓ Pt)
      (fig8DFChalAnsA w cap capNat) (dfChalQC w hw0 cap capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec; let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
    let hne (g₀ : SMTagDF) (h : g₀ ≠ .cr) :=
      PrimOKC.mono_time
        (sessTag_primOKC_capNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 hcap hcapNat hPt hL fig8DFG_sigma_split
          (fig8SmDFWireBij ℓ Pt) (A := fig8DFChalAnsA w cap capNat) M (.inr (.inr g₀))
          (fig8DFCod_adm_ne_cr g₀ h)
          (by cases g₀ <;> first | exact absurd rfl h | exact fun _ _ => Iff.rfl)
          (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
          (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
          (fig8SmDFAns_layEnc_ne_cr g₀ h))
        (fun _ => Nat.le_add_left _ (B * J_re.qCost (.inr (.inr g₀))))
    cases g₀ with
    | tr => exact hne .tr (by decide)
    | ch => exact hne .ch (by decide)
    | dl => exact hne .dl (by decide)
    | ij => exact hne .ij (by decide)
    | df => exact hne .df (by decide)
    | cr =>
        exact PrimOKC.mono_time
          (sessTag_primOKC_post hw0 hcap hcapNat hPt hL fig8DFG_sigma_split
            (fig8SmDFWireBij ℓ Pt) (A := fig8DFChalAnsA w cap capNat) M (.inr (.inr .cr))
            fig8CrRawT_adm (fun _ a => toCrRaw a) (fun _ a => clampCr capNat a)
            (crPostExpr cap) (crPostExpr_exprExtra _)
            (fun _ a ha0 => by
              change (BitCodec.encode (a.map fig8StOfV)).length ≤ cap at ha0
              rw [fig8St_layEnc_toCrRaw a] at ha0
              obtain ⟨h1, h2, h3, hlen', hvf', hnl', hcr'⟩ := crAns_pack hw0 hcap hcapNat ha0
              exact ⟨h1, h2, h3, by
                change (BitCodec.encode ((clampCr capNat a).map fig8StOfV)).length ≤ cap
                rw [fig8St_layEnc_toCrRaw]; exact hlen', hvf', hnl', hcr'⟩)
            (fun _ a ⟨ha0, _, hnl, hcr⟩ => ⟨ha0, clampCr_eq_self a hnl hcr⟩)
            (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
            (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr)
            (fun _ a => fig8St_layEnc_toCrRaw a))
          (fun _ => Nat.le_add_left _ _)

/-- **Closed `QueryCodeOKOn` for `dfSessQueryCode` (`Fig8DFG Pt ℓ`)**. -/
theorem dfSessQueryCode_okOn {w cap capNat B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fig8DFChalAnsA w cap capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = true)
      (reSampQC f (dfSessQueryCode w hw0 cap capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_okOn_at hw0 hcap hPt hL fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt)
    fig8DFChalAnsA_prim (dfChalQC w hw0 cap capNat) M
    (dfChalQC_ok (B := B) hw0 hcap hcapNat hLawfulPt hPt M).chal_ok

end Fig8DFThms

end ChallCodecs

end Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
