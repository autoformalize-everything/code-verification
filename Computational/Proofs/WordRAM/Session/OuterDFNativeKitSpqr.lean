/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import re-exports QueryCode, QueryCodeOKOn, ChalTargetPrimOK, and sessBaseIface wiring
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import reuses sLayPt, ptBitsOf, sLayPtDesCode, and nativeQueryPrimOKNPt
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Native serializer for `.spqr .spqrChainAddEpoch`, nested list `KSerI`, and all-tag `QueryCodeOKOn`

**Not trusted.**

1. **Constant-free bit/blob/nat writer (`KSerI`)**: frees the constant registers `rONE`, `rZ`,
   `rWR` and `rI` across nested list/table serialization loops and restores
   `[.const rONE 1, .const rZ 0, .const rWR w]` on exit (`KSerI.toNSerI`), yielding standard
   `SerI.NSerI` instances with zero memory scratch and strictly linear `O(|bits|)` step bounds.
2. **`spqrChainAddEpochDomSer`**: exact `NSerI` for `.spqr .spqrChainAddEpoch` (the 32nd `SessOp`,
   whose `spqrChainT` argument contains nested `.list spqrEpochLinkT` and `.list spqrPrevEntryT`),
   completing `sessAllOpDomSer` across all 32 `SessOp`s.
3. **Normalized single-tag `queryPrimOKN_norm` and `mkSessQueryCodeAll`**: using `SessLayPt.sLayPt`
   (`sLayPtDesCode`), upgrades `QueryCodeOKOn` from `sessFlatTag` to all tags (`fun _ => True`)
   against any `AnsPred` agreeing with `sessWireAnsA` on primitive tags and satisfying
   `ChalTargetPrimOK` on challenger tags.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMCond RAMInstr
  RAMMacros RAMProgram bitsToNat natToBits packBits wordsFor writeWords)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec instBitCodecSessDom)
open ReductionDsl (AtomicSpqrKemOp B BV256 Comp CostedReduction Env GameCodec Iface Ops PK PtT
  Samplers Sig SigCodec Ty U32 U64 Var atomicSessionOps atomicSig spqrChainT spqrDirT
  spqrEpochLinkT spqrParamsT spqrPrevEntryT)

namespace Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (spqrIn)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind obind_assoc obind_congr obind_pure_some
  runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec CodeSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data goto_pc queryCfg queryIn
  queryOK spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred BlobAt FrameDiscipline Repr
  Slots ValFitsW ansGuard cellPtr gsupp guardRun numRegs regFp regHp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_update Safe SafeAll exec
  execs execs_cons execs_nil loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK JSpec WordsAt obind_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Codec (DesFPost SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time TailPost TailPre envHead
  envHead_cons framePre_head mem_gsupp_query qEnc qSeg1 qSeg1_exec qSeg1_length qSeg1_safe
  qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ runIn_none_of_block
  unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN codeQueryN_length
  qSeg3N qSeg3N_exec qSeg3N_length qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree det_ite_false det_ite_true
  det_of det_seq det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn fits_mono navFrom navFrom_append
  navIn_append nav_stable rC rD rI rN rONE rR rSB rT rWR rX rZ set_mem set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Native.Bits (and_two_pow_div bitsAt_zero_iff)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.Code (loopC loopC_length)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPost WrPre)
open Computational.Proofs.WordRAM.Native.BitsWrAux (bit_fits bitsToNat_append_single new_word
  new_word0 tailBits tailBits_length tailBits_nil tail_word tail_word_lt writeWords_packBits_snoc
  writeWords_self writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.BitsWr (and_one_bit fits_of_le_w fits_one lenR_ne
  loopC_parts natToBits_eq_nil natToBits_ne packBits_length_mono take_snoc_getD wordsFor_lt)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits grpOpDomSer
  grpOpDomSer_bits layNoNatTag lawful_wireBij_domCodec ptDecDomSer ptDecDomSer_bits ptEncDomSer
  ptEncDomSer_bits regQ_ge13 samplePtDomSer samplePtDomSer_bits sessDomIn sessDomSer sessDomSer_bits
  sessDomTy sessDom_bitCodec sessDom_noTbl sessOpFlat sessOpTagBits spqrFlatOpDomSer
  spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits tyFlat)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_desFOKN_of_fits sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Session.Fig8Compile (liftSessBaseRed reSampEC sessBaseIface
  sessBaseWireBij sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK pqLenGuardBlk_sessWireAnsA_ok
  primAddAnsBits reSampQC sessBaseExtCodeC sessPureExtCode sessRedGenOK1_of_queryCodeOKOn
  sessUnliftedOpB sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)

/-! ## 1. Variable-time deterministic counted loop (`det_loop_sum`) -/

section LoopSum

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Deterministic exit configuration of `K` counted loop iterations with per-step body exit `gB k`. -/
@[expose] def loopGSum (o e : Nat) (gB : Nat → RAMCfg r → RAMCfg r) :
    Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c e
  | k + 1, c => loopGSum o e gB k (goto (gB k (goto c (o + 1))) o)

/-- Additive time bound of `K` counted loop iterations where step `k + 1` takes `tB k` steps. -/
@[expose] def loopTSum (tB : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (tB k + 2) + loopTSum tB k

/-- Model of a counted loop with per-iteration body model `fB k`. -/
@[expose] def loopModelSum (o e : Nat)
    (fB : Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))) :
    Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))
  | 0, c => pure (some (goto c e))
  | k + 1, c => obind (fB k (goto c (o + 1))) (fun c' => loopModelSum o e fB k (goto c' o))

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem loopModelSum_det (o e : Nat) (gB : Nat → RAMCfg r → RAMCfg r) : ∀ (K : Nat) (c : RAMCfg r),
      loopModelSum (spec := spec) o e (fun k c => pure (some (gB k c))) K c = pure (some (loopGSum o e gB K c))
  | 0, _ => rfl
  | k + 1, c => by
      simp only [loopModelSum, obind_pure_some, loopGSum]
      exact loopModelSum_det o e gB k _

/-- **Variable-time deterministic counted loop**: iteration `k + 1` may have its own deterministic
exit function `gB k` and step budget `tB k`, yielding total budget `loopTSum tB K`. -/
theorem det_loop_sum {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop) {gB : Nat → RAMCfg r → RAMCfg r} {tB : Nat → Nat}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc')) (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (gB k) (fun _ c' => Inv k c') (tB k))
    (K : Nat) : DetB (spec := spec) w M p o (lb + 2) (Inv K) (loopGSum o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (loopTSum tB K) := by
  suffices hS : BlockSpec (spec := spec) w M p o (lb + 2) (Inv K) (fun _ c' => Inv 0 c')
      (loopTSum tB K) (loopModelSum o (o + lb + 2) (fun k c => pure (some (gB k c))) K) by
    exact det_of (hS.congr_f (fun c _ => loopModelSum_det o (o + lb + 2) gB K c))
  induction K with
  | zero =>
      have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
        (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1)
        (fun _ _ _ h => h) le_rfl
      have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
        (fun c c' ⟨hc, h0'⟩ h => by
          rw [h, hcnd0 c hc h0']; simp only [ite_true, goto_pc, InR]; omega)
      refine (h1.mono (fun _ h => h) ?_ (by simp [loopTSum])).congr_f ?_
      · rintro c c' ⟨hc, h0'⟩ rfl
        rw [hcnd0 c hc h0']
        exact ⟨by simp; omega, hInv 0 c _ h0'⟩
      · rintro c ⟨hc, h0'⟩
        simp [loopModelSum, hcnd0 c hc h0']
  | succ K ih =>
      have hBk : BlockSpec (spec := spec) w M p (o + 1) lb (Inv (K + 1))
          (fun _ c' => Inv K c') (tB K) (fun c => pure (some (gB K c))) :=
        (hB K).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
      have hBJ := jumpAfter hBk hj (by simp only [InR]; omega)
      have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ ih
        (fun c c' _ h => by
          obtain ⟨h1, c'', h2, rfl⟩ := h
          exact ⟨h1, hInv K c'' o h2⟩)
      have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
        (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1)
        (fun _ _ _ h => h) le_rfl
      refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h) ?_ ?_
      · rintro c c' ⟨hc, hK⟩ rfl
        rw [hcndS K c hc hK]
        exact ⟨by simp, hInv _ c _ hK⟩
      · rintro c ⟨hc, hK⟩
        simp only [hcndS K c hc hK, Bool.false_eq_true, ite_false, obind_pure_some, loopModelSum]
      · rintro _ _ _ ⟨_, -, _, -, h⟩
        exact h
      · simp only [loopTSum]; omega

end LoopSum

/-! ## 2. Constant-free bit, constant, `Nat`, and blob writers (`putBitK`, `wrConstK`, `wrNatK`, `wrBlobK`) -/

section NoConstWriters

/-- Address/remainder check of `putBitK`: `rX := lenR % w; rD := 0`. -/
@[expose] def preK (w : Nat) (lenR : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const rX w, .bin .mod rX lenR rX, .const rD 0]

/-- Fresh-word zeroing arm of `putBitK` (entered when `rX = 0`, `rD = 0`). -/
@[expose] def zeroArmK (w : Nat) (lenR : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const rX w, .bin .div rX lenR rX, .bin .add rX rX rC, .store rX rD, .const rX 0]

/-- Bit-insertion tail of `putBitK`: writes `(if b then 1 else 0) <<< (lenR % w)` into
`mem[rC + lenR / w]` and increments `lenR`. -/
@[expose] def tailK (w : Nat) (lenR : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const rD w, .bin .div rD lenR rD, .bin .add rD rD rC,
   .bin .shiftLeft rT rT rX, .load rX rD, .bin .or rX rX rT, .store rD rX,
   .const rT 1, .bin .add lenR lenR rT]

/-- **Constant-free `putBit`**: appends bit `rT` (`0`/`1`) to packed stream at `rC` with bit length
`lenR`, touching ONLY `{rD, rX, rT, lenR}` (never reading or writing `rONE`, `rZ`, `rWR`, `rI`). -/
@[expose] def putBitK (w : Nat) (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  preK w lenR ++ (iteC (.eq rX rD) (o + 3) (fun _ => []) (fun _ => zeroArmK w lenR) ++ tailK w lenR)

theorem putBitK_length (w : Nat) (lenR : Fin numRegs) (o : Nat) : (putBitK w lenR o).length = 19 := by
  simp [putBitK, preK, zeroArmK, tailK, iteC]

theorem qfree_putBitK (w : Nat) (lenR : Fin numRegs) (o : Nat) : QFree (putBitK w lenR o) := qfree_lit rfl

/-- Constant-free stream writer precondition (no `rONE`, `rZ`, `rWR` assumptions!). -/
structure KWrPre (w : Nat) (lenR : Fin numRegs) (acc : List Bool) (m : Nat)
    (c : RAMCfg numRegs) : Prop where
  wpos : 0 < w
  words : WordsAt c.data.mem (c.data.regs rC) (packBits w acc)
  len : c.data.regs lenR = acc.length
  fit : Fits w (c.data.regs rC + acc.length + m)

/-- Level-indexed register preservation predicate:
- `lvl = 0`: preserves everything outside `{rX, rT, rD, rN, rSB, lenR}` (so `rONE, rZ, rWR, rI` kept!)
- `lvl = 1`: additionally clobbers `rWR, rI` (so `rONE, rZ` kept!)
- `lvl ≥ 2`: additionally clobbers `rONE, rZ` (`rR, rC, regHp, regFp, r13..r15 \ {lenR}` kept!). -/
@[expose] def KKeep (lvl : Nat) (lenR i : Fin numRegs) : Prop :=
  i ≠ rX ∧ i ≠ rT ∧ i ≠ rD ∧ i ≠ rN ∧ i ≠ rSB ∧ i ≠ lenR ∧
    (1 ≤ lvl → i ≠ rWR ∧ i ≠ rI) ∧ (2 ≤ lvl → i ≠ rONE ∧ i ≠ rZ)

theorem kKeep_anti {l1 l2 : Nat} (hl : l1 ≤ l2) {lenR i : Fin numRegs} (h : KKeep l2 lenR i) : KKeep l1 lenR i :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   fun h1 => h.2.2.2.2.2.2.1 (by bound_solve), fun h2 => h.2.2.2.2.2.2.2 (by bound_solve)⟩

private theorem kKeep_mk {lvl : Nat} {lenR : Fin numRegs} (i : Fin numRegs)
    (h13 : 13 ≤ lenR.val) (hi13 : i.val < 13)
    (h0 : i ≠ rX ∧ i ≠ rT ∧ i ≠ rD ∧ i ≠ rN ∧ i ≠ rSB)
    (h1 : 1 ≤ lvl → i ≠ rWR ∧ i ≠ rI) (h2 : 2 ≤ lvl → i ≠ rONE ∧ i ≠ rZ) :
    KKeep lvl lenR i :=
  ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2, (lenR_ne h13 hi13).symm, h1, h2⟩

theorem kKeep_rC {lvl : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) : KKeep lvl lenR rC :=
  kKeep_mk rC h13 (by decide) (by decide) (fun _ => by decide) (fun _ => by decide)

theorem kKeep_rR {lvl : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) : KKeep lvl lenR rR :=
  kKeep_mk rR h13 (by decide) (by decide) (fun _ => by decide) (fun _ => by decide)

theorem kKeep0_rWR {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) : KKeep 0 lenR rWR :=
  kKeep_mk rWR h13 (by decide) (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

theorem kKeep0_rI {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) : KKeep 0 lenR rI :=
  kKeep_mk rI h13 (by decide) (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

theorem kKeep1_rONE {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) : KKeep 1 lenR rONE :=
  kKeep_mk rONE h13 (by decide) (by decide) (fun _ => by decide) (fun h => absurd h (by decide))

theorem kKeep1_rZ {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) : KKeep 1 lenR rZ :=
  kKeep_mk rZ h13 (by decide) (by decide) (fun _ => by decide) (fun h => absurd h (by decide))

/-- Exit condition at register-clobber level `lvl`. -/
@[expose] def KWrPost (lvl w : Nat) (lenR : Fin numRegs) (acc new : List Bool)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs lenR = (acc ++ new).length ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new)) ∧
    ∀ i, KKeep lvl lenR i → c'.data.regs i = c.data.regs i

/-- Loop invariant at level `0` (mirroring `BitsWr.WrInv` without constant registers). -/
structure KWrInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc new : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop where
  pre : KWrPre w lenR (acc ++ new) k c
  mem : c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ new))
  frame : ∀ i, KKeep 0 lenR i → c.data.regs i = r0 i

section KWrLemmas

variable {w : Nat} {lenR : Fin numRegs} {m0 : Nat → Nat} {r0 : Fin numRegs → Nat}
  {acc new : List Bool} {k : Nat}

theorem kWrPre_mono {m m' : Nat} {c : RAMCfg numRegs}
    (h : KWrPre w lenR acc m c) (hm : m' ≤ m) : KWrPre w lenR acc m' c :=
  { h with fit := fits_mono h.fit (by bound_solve) }

theorem kWrPre_goto {m : Nat} {c : RAMCfg numRegs} (pc : Nat)
    (h : KWrPre w lenR acc m c) : KWrPre w lenR acc m (goto c pc) :=
  ⟨h.wpos, h.words, h.len, h.fit⟩

theorem kWrPost_lift {l1 l2 : Nat} (hl : l1 ≤ l2) {c c' : RAMCfg numRegs}
    (h : KWrPost l1 w lenR acc new c c') : KWrPost l2 w lenR acc new c c' :=
  ⟨h.1, h.2.1, fun i hi => h.2.2 i (kKeep_anti hl hi)⟩

theorem kWrPost_data {lvl : Nat} {c d c' d' : RAMCfg numRegs} (hc : c.data = d.data) (hc' : c'.data = d'.data)
    (h : KWrPost lvl w lenR acc new d d') : KWrPost lvl w lenR acc new c c' := by
  simp only [KWrPost, hc, hc']
  exact h

theorem kWrPost_nil {lvl : Nat} (c : RAMCfg numRegs) (h : KWrPre w lenR acc 0 c) : KWrPost lvl w lenR acc [] c c :=
  ⟨by rw [List.append_nil]; exact h.len, by rw [List.append_nil, writeWords_self h.words], fun _ _ => rfl⟩

theorem kWrPre_after_post {lvl : Nat} (h13 : 13 ≤ lenR.val) {bs₁ : List Bool} {m₂ : Nat}
    {c c₁ : RAMCfg numRegs} (hpre : KWrPre w lenR acc (bs₁.length + m₂) c)
    (hp₁ : KWrPost lvl w lenR acc bs₁ c c₁) : KWrPre w lenR (acc ++ bs₁) m₂ c₁ := by
  obtain ⟨hlen, hmem, hregs⟩ := hp₁
  have hrC := hregs rC (kKeep_rC h13)
  refine ⟨hpre.wpos, ?_, hlen, ?_⟩
  · rw [hmem, hrC]; exact wordsAt_writeWords _ _ _
  · rw [hrC, List.length_append]; exact fits_mono hpre.fit (by bound_solve)

theorem kWrPost_trans {lvl : Nat} (h13 : 13 ≤ lenR.val) {bs₁ bs₂ : List Bool}
    {c c₁ c₂ : RAMCfg numRegs} (hw : 0 < w) (hp₁ : KWrPost lvl w lenR acc bs₁ c c₁)
    (hp₂ : KWrPost lvl w lenR (acc ++ bs₁) bs₂ c₁ c₂) : KWrPost lvl w lenR acc (bs₁ ++ bs₂) c c₂ := by
  obtain ⟨_, hmem₁, hregs₁⟩ := hp₁
  obtain ⟨hlen₂, hmem₂, hregs₂⟩ := hp₂
  have hrC := hregs₁ rC (kKeep_rC h13)
  refine ⟨by rw [hlen₂, List.append_assoc], ?_, fun i hi => ?_⟩
  · rw [hmem₂, hrC, hmem₁, List.append_assoc]
    exact writeWords_writeWords_le _ _ (packBits_length_mono hw (by simp))
  · rw [hregs₂ i hi, hregs₁ i hi]

theorem KWrInv.congr {c c' : RAMCfg numRegs} (h13 : 13 ≤ lenR.val)
    (h : KWrInv w lenR m0 r0 acc new k c) (hm : c'.data.mem = c.data.mem)
    (hr : ∀ i, i ≠ rX → i ≠ rT → i ≠ rD → i ≠ rN → i ≠ rSB → c'.data.regs i = c.data.regs i) :
    KWrInv w lenR m0 r0 acc new k c' := by
  have hC := hr rC (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL := hr lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide))
    (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide))
  refine ⟨⟨h.pre.wpos, ?_, ?_, ?_⟩, by rw [hm]; exact h.mem, fun i hi => ?_⟩
  · rw [hm, hC]; exact h.pre.words
  · rw [hL]; exact h.pre.len
  · rw [hC]; exact h.pre.fit
  · rw [hr i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1]; exact h.frame i hi

theorem KWrInv.mono {c : RAMCfg numRegs} {k' : Nat} (h : KWrInv w lenR m0 r0 acc new k c)
    (hk : k' ≤ k) : KWrInv w lenR m0 r0 acc new k' c :=
  ⟨{ h.pre with fit := fits_mono h.pre.fit (by omega) }, h.mem, h.frame⟩

theorem KWrInv.new_eq {c : RAMCfg numRegs} {new' : List Bool}
    (h : KWrInv w lenR m0 r0 acc new k c) (e : new = new') : KWrInv w lenR m0 r0 acc new' k c :=
  e ▸ h

theorem kWrInv_init {c : RAMCfg numRegs} (h : KWrPre w lenR acc k c) :
    KWrInv w lenR c.data.mem c.data.regs acc [] k c :=
  ⟨by rw [List.append_nil]; exact h, by rw [List.append_nil, writeWords_self h.words], fun _ _ => rfl⟩

theorem kWrPost_of_inv {c c' : RAMCfg numRegs}
    (h : KWrInv w lenR c.data.mem c.data.regs acc new k c') : KWrPost 0 w lenR acc new c c' :=
  ⟨h.pre.len, h.mem, h.frame⟩

theorem kWrInv_snoc {c c' : RAMCfg numRegs} {b : Bool} (h13 : 13 ≤ lenR.val)
    (h : KWrInv w lenR m0 r0 acc new (k + 1) c) (hl : c'.data.regs lenR = (acc ++ new).length + 1)
    (hm : c'.data.mem = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new ++ [b])))
    (hr : ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) :
    KWrInv w lenR m0 r0 acc (new ++ [b]) k c' := by
  have hw := h.pre.wpos
  have hC := hr rC (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have hC0 := h.frame rC (kKeep_rC h13)
  refine ⟨⟨hw, ?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [hm, hC, ← List.append_assoc]; exact wordsAt_writeWords _ _ _
  · rw [hl]; list_solve
  · rw [hC]
    have e : (acc ++ (new ++ [b])).length = (acc ++ new).length + 1 := by list_solve
    rw [e]; exact fits_mono h.pre.fit (by bound_solve)
  · rw [hm, h.mem, hC0, ← List.append_assoc]
    exact writeWords_writeWords_le _ _ (packBits_length_mono hw (by simp))
  · rw [hr i hi.2.2.1 hi.1 hi.2.1 hi.2.2.2.2.2.1]; exact h.frame i hi

end KWrLemmas

private theorem preK_safe {w : Nat} (hw : 0 < w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) : SafeAll w (preK w lenR) c := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hw2 : Fits w w := fits_of_le_w le_rfl
  have h0 : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  have hmod : Fits w (c.data.regs lenR % w) := lt_trans (Nat.mod_lt _ hw) Nat.lt_two_pow_self
  simp [preK, SafeAll, Safe, exec, RAMBinOp.eval, hLX, hw2, h0, hmod]

private theorem preK_facts (w : Nat) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (c : RAMCfg numRegs) :
    (execs (preK w lenR) c).data.mem = c.data.mem ∧ (execs (preK w lenR) c).data.regs rX = c.data.regs lenR % w ∧
    (execs (preK w lenR) c).data.regs rD = 0 ∧
    ∀ i, i ≠ rX → i ≠ rD → (execs (preK w lenR) c).data.regs i = c.data.regs i := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  refine ⟨by simp [preK, exec], ?_, by simp [preK, exec], fun i a b => ?_⟩
  · simp [preK, exec, RAMBinOp.eval, hLX]
  · simp [preK, exec, a, b]

private theorem zeroArmK_safe {w : Nat} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) (hfit : Fits w (c.data.regs rC + c.data.regs lenR)) : SafeAll w (zeroArmK w lenR) c := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hw2 : Fits w w := fits_of_le_w le_rfl
  have h0 : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  have hdiv : c.data.regs lenR / w ≤ c.data.regs lenR := Nat.div_le_self _ _
  have hf1 : Fits w (c.data.regs lenR / w) := fits_mono hfit (by omega)
  have hf2 : Fits w (c.data.regs lenR / w + c.data.regs rC) := fits_mono hfit (by omega)
  simp [zeroArmK, SafeAll, Safe, exec, RAMBinOp.eval, hLX, hw2, h0, hf1, hf2]

private theorem zeroArmK_facts (w : Nat) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) (hD0 : c.data.regs rD = 0) : (execs (zeroArmK w lenR) c).data.mem =
      Function.update c.data.mem (c.data.regs rC + c.data.regs lenR / w) 0 ∧
    (execs (zeroArmK w lenR) c).data.regs rX = 0 ∧
    ∀ i, i ≠ rX → (execs (zeroArmK w lenR) c).data.regs i = c.data.regs i := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  refine ⟨?_, by simp [zeroArmK, exec], fun i hi => by simp [zeroArmK, exec, hi]⟩
  simp [zeroArmK, exec, RAMBinOp.eval, hLX, hD0, Nat.add_comm]

private theorem tailK_safe {w : Nat} (hw : 0 < w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (b : Bool) (c : RAMCfg numRegs) (hT : c.data.regs rT = if b then 1 else 0) (hX : c.data.regs rX < w)
    (hor : Fits w (c.data.mem (c.data.regs rC + c.data.regs lenR / w) |||
      ((if b then 1 else 0) <<< c.data.regs rX)))
    (hfit : Fits w (c.data.regs rC + c.data.regs lenR + 1)) : SafeAll w (tailK w lenR) c := by
  have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have hw2 : Fits w w := fits_of_le_w le_rfl
  have h1 : Fits w 1 := fits_one hw
  have hdiv : c.data.regs lenR / w ≤ c.data.regs lenR := Nat.div_le_self _ _
  have hf1 : Fits w (c.data.regs lenR / w) := fits_mono hfit (by omega)
  have hf2 : Fits w (c.data.regs lenR / w + c.data.regs rC) := fits_mono hfit (by omega)
  have hf3 : Fits w ((if b then 1 else 0) <<< c.data.regs rX) := bit_fits b hX
  have hf4 : Fits w (c.data.regs lenR + 1) := fits_mono hfit (by omega)
  rw [Nat.add_comm (c.data.regs rC)] at hor
  simp [tailK, SafeAll, Safe, exec, RAMBinOp.eval, hLD, hLX, hLT, hT, hw2, h1, hf1, hf2, hf3, hor, hf4]

private theorem tailK_facts (w : Nat) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (c : RAMCfg numRegs) :
    (execs (tailK w lenR) c).data.mem = Function.update c.data.mem (c.data.regs rC + c.data.regs lenR / w)
        (c.data.mem (c.data.regs rC + c.data.regs lenR / w) ||| (c.data.regs rT <<< c.data.regs rX)) ∧
    (execs (tailK w lenR) c).data.regs lenR = c.data.regs lenR + 1 ∧ ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR →
      (execs (tailK w lenR) c).data.regs i = c.data.regs i := by
  have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  refine ⟨?_, ?_, fun i a b d e => ?_⟩
  · simp [tailK, exec, RAMBinOp.eval, hLD, Nat.add_comm]
  · simp [tailK, exec, RAMBinOp.eval, hLD, hLX, hLT]
  · simp [tailK, exec, a, b, d, e]

/-- Deterministic contract of `putBitK`: appends one bit in 19 steps, keeping all registers outside
`{rD, rX, rT, lenR}` (including `rONE`, `rZ`, `rWR`, `rI`). -/
theorem putBitK_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : Nat)
    (hb : BlockAt p o (putBitK w lenR o)) : ∃ g, DetB (spec := spec) w M p o 19
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, KWrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → KWrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 19 := by
  have hpre : BlockAt p o (preK w lenR) := hb.left
  have hite : BlockAt p (o + 3)
      (iteC (.eq rX rD) (o + 3) (fun _ => []) (fun _ => zeroArmK w lenR)) := hb.right.left
  have htail : BlockAt p (o + 3 + 7) (tailK w lenR) := hb.right.right
  obtain ⟨hbr, hj, hEb, hTb⟩ := iteC_parts hite
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
  refine det_param _ (fun c => decide (c.data.regs lenR % w = 0))
    (fun a c => (∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
      c.data.regs rT = if b then 1 else 0) ∧ decide (c.data.regs lenR % w = 0) = a) _
    (fun c hc => ⟨hc, rfl⟩) ?_
  have hA := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      (preK w lenR) o hpre) (rfl : (preK w lenR).length = 3)).mono'
    (Pre' := fun c => ∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
      c.data.regs rT = if b then 1 else 0)
    (Q' := fun _ _ => True)
    (fun c ⟨_, _, _, _, _, _, hW, _⟩ => preK_safe hW.pre.wpos lenR h13 c) (fun _ _ _ q => q) le_rfl
  have hC := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      (tailK w lenR) (o + 3 + 7) htail) (rfl : (tailK w lenR).length = 9)
  intro a
  cases a
  · -- Partial word: else branch `[]`
    have hI := det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := o + 3)
      (le := 0) (lt := 5) (.eq rX rD) (Pre := fun c => condHolds c (.eq rX rD) = false)
      hbr hj (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hEb)
      (fun _ _ h => h) (fun _ _ _ => trivial)
    have hI' := DetB.len_eq hI (rfl : 0 + 2 + 5 = 7)
    have hAI := det_seq (hA.mono'
      (Pre' := fun c => (∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) ∧ decide (c.data.regs lenR % w = 0) = false)
      (Q' := fun _ _ => True) (fun _ h => h.1) (fun _ _ _ q => q) le_rfl) hI'
      (fun c _ hc _ => by
        obtain ⟨_, rX1, rD1, _⟩ := preK_facts w lenR h13 c
        simp only [condHolds, rX1, rD1, hc.2])
    have hAll := det_seq hAI hC (fun c _ hc _ => by
      obtain ⟨⟨m0, r0, acc, new, k, b, hW, hT⟩, hd⟩ := hc
      obtain ⟨m1, rX1, _, ro1⟩ := preK_facts w lenR h13 c
      simp only [hW.pre.len, decide_eq_false_iff_not] at hd
      have rT1 : (execs (preK w lenR) c).data.regs rT = if b then 1 else 0 := by
        rw [ro1 rT (by decide) (by decide), hT]
      have rC1 : (execs (preK w lenR) c).data.regs rC = c.data.regs rC := ro1 rC (by decide) (by decide)
      have rL1 : (execs (preK w lenR) c).data.regs lenR = (acc ++ new).length := by
        rw [ro1 lenR hLX hLD, hW.pre.len]
      apply tailK_safe hW.pre.wpos lenR h13 b
      · simp [goto_data, execs_nil, rT1]
      · simp only [goto_data, execs_nil, rX1, hW.pre.len]
        exact Nat.mod_lt _ hW.pre.wpos
      · simp only [goto_data, execs_nil, m1, rC1, rL1, rX1, hW.pre.len]
        rw [new_word hW.pre.wpos b hW.pre.words hd]
        exact tail_word_lt hW.pre.wpos (acc ++ new) b
      · simp only [goto_data, execs_nil, rC1, rL1]
        exact fits_mono hW.pre.fit (by omega))
    refine ⟨_, DetB.len_eq (hAll.mono' (fun _ h => h) (fun c _ hc _ => ?_)
      (by simp only [preK, tailK, List.length_cons, List.length_nil]; omega))
      (by simp only [preK, tailK, List.length_cons, List.length_nil])⟩
    intro _ m0 r0 acc new k b hW hT
    have hd := hc.2
    simp only [hW.pre.len, decide_eq_false_iff_not] at hd
    obtain ⟨m1, rX1, _, ro1⟩ := preK_facts w lenR h13 c
    set mid := goto (execs [] (goto (execs (preK w lenR) c) (o + 3 + 1))) (o + 3 + (0 + 2 + 5))
    have hmidM : mid.data.mem = c.data.mem := by simp [mid, goto_data, execs_nil, m1]
    have hmidX : mid.data.regs rX = (acc ++ new).length % w := by simp [mid, goto_data, execs_nil, rX1, hW.pre.len]
    have hmidT : mid.data.regs rT = if b then 1 else 0 := by
      simp [mid, goto_data, execs_nil, ro1 rT (by decide) (by decide), hT]
    have hmidC : mid.data.regs rC = c.data.regs rC := by
      simp [mid, goto_data, execs_nil, ro1 rC (by decide) (by decide)]
    have hmidL : mid.data.regs lenR = (acc ++ new).length := by
      simp [mid, goto_data, execs_nil, ro1 lenR hLX hLD, hW.pre.len]
    obtain ⟨m2, rL2, ro2⟩ := tailK_facts w lenR h13 mid
    have hrOut : ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR →
        (execs (tailK w lenR) mid).data.regs i = c.data.regs i := by
      intro i i1 i2 i3 i4
      rw [ro2 i i1 i2 i3 i4]
      simp [mid, goto_data, execs_nil, ro1 i i2 i1]
    refine ⟨kWrInv_snoc h13 hW ?_ ?_ hrOut, hrOut⟩
    · rw [rL2, hmidL]
    · rw [m2, hmidM, hmidC, hmidL, hmidT, hmidX, writeWords_packBits_snoc hW.pre.wpos,
        writeWords_self hW.pre.words, new_word hW.pre.wpos b hW.pre.words hd]
  · -- Fresh word: then branch `zeroArmK w lenR`
    have hZ := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        (zeroArmK w lenR) _ hTb) (rfl : (zeroArmK w lenR).length = 5)
    have hI := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := o + 3) (le := 0) (lt := 5) (.eq rX rD)
      (Pre := fun c => condHolds c (.eq rX rD) = true ∧ Fits w (c.data.regs rC + c.data.regs lenR))
      hbr hj hZ (fun _ _ h => h.1)
      (fun c _ h => zeroArmK_safe lenR h13 (goto c _) (by simpa [goto_data] using h.2))
    have hI' := DetB.len_eq hI (rfl : 0 + 2 + 5 = 7)
    have hAI := det_seq (hA.mono'
      (Pre' := fun c => (∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) ∧ decide (c.data.regs lenR % w = 0) = true)
      (Q' := fun _ _ => True) (fun _ h => h.1) (fun _ _ _ q => q) le_rfl) hI'
      (fun c _ hc _ => by
        obtain ⟨⟨_, _, acc, new, k, _, hW, _⟩, hd⟩ := hc
        obtain ⟨_, rX1, rD1, ro1⟩ := preK_facts w lenR h13 c
        refine ⟨by simp [condHolds, rX1, rD1, hd], ?_⟩
        rw [ro1 rC (by decide) (by decide), ro1 lenR hLX hLD, hW.pre.len]
        exact fits_mono hW.pre.fit (by omega))
    have hAll := det_seq hAI hC (fun c _ hc _ => by
      obtain ⟨⟨m0, r0, acc, new, k, b, hW, hT⟩, hd⟩ := hc
      obtain ⟨m1, _, rD1, ro1⟩ := preK_facts w lenR h13 c
      simp only [hW.pre.len, decide_eq_true_eq] at hd
      set c1 := goto (execs (preK w lenR) c) (o + 3 + (0 + 2))
      have c1D : c1.data.regs rD = 0 := by simp [c1, goto_data, rD1]
      obtain ⟨mZ, rXZ, roZ⟩ := zeroArmK_facts w lenR h13 c1 c1D
      have rTZ : (execs (zeroArmK w lenR) c1).data.regs rT = if b then 1 else 0 := by
        rw [roZ rT (by decide)]; simp [c1, goto_data, ro1 rT (by decide) (by decide), hT]
      have rCZ : (execs (zeroArmK w lenR) c1).data.regs rC = c.data.regs rC := by
        rw [roZ rC (by decide)]; simp [c1, goto_data, ro1 rC (by decide) (by decide)]
      have rLZ : (execs (zeroArmK w lenR) c1).data.regs lenR = (acc ++ new).length := by
        rw [roZ lenR hLX]; simp [c1, goto_data, ro1 lenR hLX hLD, hW.pre.len]
      apply tailK_safe hW.pre.wpos lenR h13 b _ rTZ (by rw [rXZ]; exact hW.pre.wpos)
      · rw [mZ, rCZ, rLZ, rXZ]
        simp only [c1, goto_data, ro1 rC (by decide) (by decide), ro1 lenR hLX hLD, hW.pre.len,
          Function.update_self]
        have hw0 := new_word0 b hd; rw [hd] at hw0; rw [hw0]
        exact tail_word_lt hW.pre.wpos (acc ++ new) b
      · rw [rCZ, rLZ]
        exact fits_mono hW.pre.fit (by omega))
    refine ⟨_, DetB.len_eq (hAll.mono' (fun _ h => h) (fun c _ hc _ => ?_)
      (by simp only [preK, zeroArmK, tailK, List.length_cons, List.length_nil]; omega))
      (by simp only [preK, tailK, List.length_cons, List.length_nil])⟩
    intro _ m0 r0 acc new k b hW hT
    have hd := hc.2
    simp only [hW.pre.len, decide_eq_true_eq] at hd
    obtain ⟨m1, _, rD1, ro1⟩ := preK_facts w lenR h13 c
    set c1 := goto (execs (preK w lenR) c) (o + 3 + (0 + 2))
    have c1D : c1.data.regs rD = 0 := by simp [c1, goto_data, rD1]
    obtain ⟨mZ, rXZ, roZ⟩ := zeroArmK_facts w lenR h13 c1 c1D
    set mid := execs (zeroArmK w lenR) c1
    have hmidC : mid.data.regs rC = c.data.regs rC := by
      simp [mid, roZ rC (by decide), c1, goto_data, ro1 rC (by decide) (by decide)]
    have hmidL : mid.data.regs lenR = (acc ++ new).length := by
      simp [mid, roZ lenR hLX, c1, goto_data, ro1 lenR hLX hLD, hW.pre.len]
    have hmidT : mid.data.regs rT = if b then 1 else 0 := by
      simp [mid, roZ rT (by decide), c1, goto_data, ro1 rT (by decide) (by decide), hT]
    obtain ⟨m2, rL2, ro2⟩ := tailK_facts w lenR h13 mid
    have hrOut : ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR →
        (execs (tailK w lenR) mid).data.regs i = c.data.regs i := by
      intro i i1 i2 i3 i4
      rw [ro2 i i1 i2 i3 i4]
      simp [mid, roZ i i2, c1, goto_data, ro1 i i2 i1]
    refine ⟨kWrInv_snoc h13 hW ?_ ?_ hrOut, hrOut⟩
    · rw [rL2, hmidL]
    · rw [m2, hmidC, hmidL, hmidT, rXZ]
      simp only [mid, mZ, c1, goto_data, m1, ro1 rC (by decide) (by decide), ro1 lenR hLX hLD,
        hW.pre.len, Function.update_self, Function.update_idem]
      have hw0 := new_word0 b hd; rw [hd] at hw0
      rw [writeWords_packBits_snoc hW.pre.wpos, writeWords_self hW.pre.words, hw0]

/-- Constant-free single-bit emitter (`20` instructions, `20` steps). -/
@[expose] def wrConstK (w : Nat) (lenR : Fin numRegs) (b : Bool) (o : Nat) :
    List (RAMInstr numRegs) :=
  .const rT (if b then 1 else 0) :: putBitK w lenR (o + 1)

theorem wrConstK_length (w : Nat) (lenR : Fin numRegs) (b : Bool) (o : Nat) :
    (wrConstK w lenR b o).length = 20 := by
  simp [wrConstK, putBitK_length]

theorem qfree_wrConstK (w : Nat) (lenR : Fin numRegs) (b : Bool) (o : Nat) : QFree (wrConstK w lenR b o) :=
  QFree.cons rfl (qfree_putBitK w lenR (o + 1))

theorem wrConstK_inv {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : Nat)
    (hc : BlockAt p o (wrConstK w lenR b o)) : ∃ g, DetB (spec := spec) w M p o 20
      (fun c => ∃ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c →
        KWrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 20 := by
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p o ([RAMInstr.const rT (if b then 1 else 0)] ++ putBitK w lenR (o + 1)) from hc)
    rfl
  have h1 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rT (if b then 1 else 0)] o hc1) (rfl : _ = 1)).mono'
    (Pre' := fun c => ∃ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c)
    (Q' := fun _ _ => True)
    (fun _ ⟨_, _, _, _, _, hW⟩ => by
      cases b <;> simp [SafeAll, Safe, fits_one hW.pre.wpos, fits_of_le_w (Nat.zero_le w)])
    (fun _ _ _ q => q) le_rfl
  obtain ⟨g2, h2⟩ := putBitK_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1) hc2
  have h12 := det_seq h1 h2 (fun c _ ⟨m0, r0, acc, new, k, hW⟩ _ => by
    refine ⟨m0, r0, acc, new, k, b, ?_, by simp [exec]⟩
    exact hW.congr h13 (by simp [exec]) (fun i _ h2' _ _ _ => by simp [exec, h2']))
  refine ⟨_, DetB.len_eq (h12.mono' (fun _ h => h) (fun c _ _ hq => ?_) (by simp)) (by simp)⟩
  intro m0 r0 acc new k hW
  have hW1 : KWrInv w lenR m0 r0 acc new (k + 1) (execs [.const rT (if b then 1 else 0)] c) :=
    hW.congr h13 (by simp [exec]) (fun i _ h2' _ _ _ => by simp [exec, h2'])
  obtain ⟨hW2, hr2⟩ := hq.2 m0 r0 acc new k b hW1 (by simp [exec])
  refine ⟨hW2, fun i i1 i2 i3 i4 => ?_⟩
  rw [hr2 i i1 i2 i3 i4]
  simp [exec, i3]

theorem wrConstK_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (b : Bool) (acc : List Bool) (o : Nat) (hc : BlockAt p o (wrConstK w lenR b o)) :
    ∃ g, DetB (spec := spec) w M p o 20 (KWrPre w lenR acc 1) g
      (KWrPost 0 w lenR acc [b]) 20 := by
  obtain ⟨g, hg⟩ := wrConstK_inv (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hc
  exact ⟨g, hg.mono' (fun c hc' => ⟨c.data.mem, c.data.regs, acc, [], 0, kWrInv_init hc'⟩)
    (fun c _ hc' hq => kWrPost_of_inv (hq c.data.mem c.data.regs acc [] 0 (kWrInv_init hc')).1) le_rfl⟩

/-- Static bit sequence emitter built from `wrConstK`. -/
@[expose] def wrConstSeqK (w : Nat) (lenR : Fin numRegs) :
    List Bool → Nat → List (RAMInstr numRegs)
  | [], _ => []
  | b :: bs, o => wrConstK w lenR b o ++ wrConstSeqK w lenR bs (o + 20)

theorem wrConstSeqK_length (w : Nat) (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), (wrConstSeqK w lenR bs o).length = 20 * bs.length
  | [], _ => rfl
  | b :: bs, o => by
      simp only [wrConstSeqK, List.length_append, wrConstK_length, wrConstSeqK_length w lenR bs, List.length_cons]
      bound_solve

theorem qfree_wrConstSeqK (w : Nat) (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), QFree (wrConstSeqK w lenR bs o)
  | [], _ => QFree.nil
  | b :: bs, o => (qfree_wrConstK w lenR b o).append (qfree_wrConstSeqK w lenR bs (o + 20))

theorem wrConstSeqK_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    ∀ (bs acc : List Bool) (o : Nat), BlockAt p o (wrConstSeqK w lenR bs o) →
      ∃ g, DetB (spec := spec) w M p o (20 * bs.length) (KWrPre w lenR acc bs.length) g
        (KWrPost 0 w lenR acc bs) (20 * bs.length)
  | [], acc, o, _ => by
      have h0 := det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
        (fun i hi => by simp at hi)
      exact ⟨id, DetB.len_eq (h0.mono' (fun _ _ => trivial)
        (fun c _ hc _ => kWrPost_nil c hc) (by simp)) (by simp)⟩
  | b :: bs, acc, o, hc => by
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstK_length w lenR b o)
      obtain ⟨g1, h1⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 b acc o hb1
      have h1' := h1.mono' (Pre' := KWrPre w lenR acc (b :: bs).length)
        (fun _ hc' => kWrPre_mono hc' (by simp)) (fun _ _ _ hq => hq) le_rfl
      obtain ⟨g2, h2⟩ := wrConstSeqK_ok (spec := spec) lenR h13 bs (acc ++ [b]) (o + 20) hb2
      have h12 := det_seq h1' h2 (fun _ _ hc' hq1 => by
        have hlen : (b :: bs).length = [b].length + bs.length := by simp; omega
        exact kWrPre_after_post h13 (hlen ▸ hc') hq1)
      refine ⟨_, DetB.len_eq (h12.mono' (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => ?_)
        (by list_solve)) (by list_solve)⟩
      simpa using kWrPost_trans h13 hc'.wpos hq1 hq2

/-- Loop body of `wrNatK` (`43` instructions, `41` steps; never touches `rSB`). -/
@[expose] def natBodyK (w : Nat) (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  wrConstK w lenR true o' ++
    ([.const rT 1, .bin .and rT rN rT] ++ (putBitK w lenR (o' + 22) ++ [.const rT 1, .bin .shiftRight rN rN rT]))

theorem natBodyK_length (w : Nat) (lenR : Fin numRegs) (o' : Nat) : (natBodyK w lenR o').length = 43 := by
  simp [natBodyK, wrConstK_length, putBitK_length]

/-- Constant-free framed-`Nat` writer from `rN` (`86` instructions, clobbering only `lvl = 0`). -/
@[expose] def wrNatK (w : Nat) (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  .const rSB 0 ::
    (loopC (.eq rN rSB) (o + 1) (natBodyK w lenR) ++
      (wrConstK w lenR false (o + 46) ++ wrConstK w lenR false (o + 66)))

theorem wrNatK_length (w : Nat) (lenR : Fin numRegs) (o : Nat) : (wrNatK w lenR o).length = 86 := by
  simp [wrNatK, natBodyK_length, wrConstK_length]

theorem qfree_wrNatK (w : Nat) (lenR : Fin numRegs) (o : Nat) : QFree (wrNatK w lenR o) := qfree_lit rfl

private def KNatInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (acc : List Bool) (n j : Nat) (c : RAMCfg numRegs) : Prop :=
  ∃ pre : List Bool,
    pre ++ natToBits (c.data.regs rN) = natToBits n ∧
    (natToBits (c.data.regs rN)).length = j ∧ c.data.regs rN ≤ n ∧ Fits w n ∧ c.data.regs rSB = 0 ∧
    KWrInv w lenR m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * j + 2) c

theorem wrNatK_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (n : Nat) (acc : List Bool) (o : Nat) (hn : Fits w n) (hc : BlockAt p o (wrNatK w lenR o)) :
    ∃ g, DetB (spec := spec) w M p o 86
      (fun c => KWrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) g
      (KWrPost 0 w lenR acc (BitCodec.encode n)) (32 * (BitCodec.encode n).length + 40) := by
  have hlen : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
    change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
    have hfl : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [List.length_append, hfl]; simp
  obtain ⟨hc0, hrest⟩ := blockAt_app
    (show BlockAt p o ([RAMInstr.const rSB 0] ++ (loopC (.eq rN rSB) (o + 1) (natBodyK w lenR) ++
        (wrConstK w lenR false (o + 46) ++ wrConstK w lenR false (o + 66)))) from hc)
    (rfl : ([RAMInstr.const rSB 0]).length = 1)
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest
    (by simp [natBodyK_length] : (loopC (.eq rN rSB) (o + 1) (natBodyK w lenR)).length = 45)
  rw [show o + 1 + 45 = o + 46 by omega] at hfin
  obtain ⟨hb1, hb2⟩ := blockAt_app hfin (wrConstK_length w lenR false (o + 46))
  rw [show o + 46 + 20 = o + 66 by omega] at hb2
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  rw [natBodyK_length] at hbr hj
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (KWrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) ∧
      (c.data.mem, c.data.regs) = a) _ (fun c hc' => ⟨hc', rfl⟩) ?_
  rintro ⟨m0, r0⟩
  -- Decompose `natBodyK w lenR (o + 1 + 1)`
  set qb := o + 1 + 1
  obtain ⟨hB1, hBr1⟩ := blockAt_app hbody (wrConstK_length w lenR true qb)
  obtain ⟨hB2, hBr2⟩ := blockAt_app hBr1
    (rfl : ([RAMInstr.const rT 1, .bin .and rT rN rT]).length = 2)
  have hBr2' : BlockAt p (qb + 22) (putBitK w lenR (qb + 22) ++ [.const rT 1, .bin .shiftRight rN rN rT]) := by
    simpa [Nat.add_assoc] using hBr2
  obtain ⟨hB3, hB4⟩ := blockAt_app hBr2' (putBitK_length w lenR (qb + 22))
  obtain ⟨gC1, hC1⟩ := wrConstK_inv (spec := spec) (w := w) (M := M) (p := p) lenR h13 true qb hB1
  have hAnd := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.const rT 1, .bin .and rT rN rT] (qb + 20) hB2) (rfl : _ = 2)
  obtain ⟨gP, hP⟩ := putBitK_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (qb + 22) hB3
  have hShr := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.const rT 1, .bin .shiftRight rN rN rT] (qb + 22 + 19) hB4) (rfl : _ = 2)
  let gBody : RAMCfg numRegs → RAMCfg numRegs := fun c =>
    execs [RAMInstr.const rT 1, .bin .shiftRight rN rN rT]
      (gP (execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)))
  have hBody : ∀ k, DetB (spec := spec) w M p qb 43 (KNatInv w lenR m0 r0 acc n (k + 1)) gBody
      (fun _ c' => KNatInv w lenR m0 r0 acc n k c') 43 := by
    intro k
    have s1 := det_seq (hC1.mono' (Pre' := KNatInv w lenR m0 r0 acc n (k + 1))
      (Q' := fun c c' => ∀ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c →
        KWrInv w lenR m0 r0 acc (new ++ [true]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
      (fun _ ⟨pre, _, _, _, _, _, hW⟩ =>
        ⟨m0, r0, acc, pre.flatMap fun b => [true, b], 2 * k + 3,
          by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW⟩)
      (fun _ _ _ hq => hq) le_rfl) hAnd
      (fun c _ ⟨_, _, _, _, _, _, hW⟩ _ => by
        have h1 : Fits w 1 := fits_one hW.pre.wpos
        have hbit : Fits w ((gC1 c).data.regs rN &&& 1) := by
          rw [and_one_bit]; split <;> [exact h1; exact fits_of_le_w (Nat.zero_le w)]
        simp only [SafeAll, Safe, exec, set_regs, Function.update_self, RAMBinOp.eval, and_true]
        exact ⟨h1, hbit⟩)
    have s2 := det_seq s1 hP (fun c _ ⟨pre, _, _, _, _, _, hW⟩ ⟨hqC1, _⟩ => by
      obtain ⟨hW1, _⟩ := hqC1 m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * k + 3)
        (by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW)
      set d1 := execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)
      refine ⟨m0, r0, acc, (pre.flatMap fun b => [true, b]) ++ [true], 2 * k + 2,
        decide ((gC1 c).data.regs rN % 2 = 1), ?_, ?_⟩
      · exact hW1.congr h13 (by simp [d1, exec]) (fun i _ h2' _ _ _ => by simp [d1, exec, h2'])
      · simp [d1, exec, RAMBinOp.eval]; split <;> omega)
    have s3 := det_seq s2 hShr (fun c _ ⟨pre, _, _, hNle, hfN, _, hW⟩ ⟨⟨hqC1, _⟩, hqp⟩ => by
      obtain ⟨hW1, hr1⟩ := hqC1 m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * k + 3)
        (by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW)
      set d1 := execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)
      have hW1' : KWrInv w lenR m0 r0 acc ((pre.flatMap fun b => [true, b]) ++ [true]) ((2 * k + 2) + 1) d1 :=
        hW1.congr h13 (by simp [d1, exec]) (fun i _ h2' _ _ _ => by simp [d1, exec, h2'])
      have hT1 : d1.data.regs rT = if decide ((gC1 c).data.regs rN % 2 = 1) then 1 else 0 := by
        simp [d1, exec, RAMBinOp.eval]; split <;> omega
      obtain ⟨_, hr2⟩ := hqp m0 r0 acc _ (2 * k + 2) _ hW1' hT1
      set d2 := gP d1
      have hN2 : d2.data.regs rN = c.data.regs rN := by
        rw [hr2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
        simp [d1, exec, hr1 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
      have h1 : Fits w 1 := fits_one hW.pre.wpos
      have hsh : Fits w (d2.data.regs rN >>> 1) := by
        rw [hN2, Nat.shiftRight_eq_div_pow]
        exact fits_mono hfN (le_trans (Nat.div_le_self _ _) hNle)
      simp only [SafeAll, Safe, exec, set_regs, Function.update_self,
        Function.update_of_ne (by decide : rN ≠ rT), RAMBinOp.eval, and_true]
      exact ⟨h1, hsh⟩)
    refine DetB.len_eq (s3.mono' (fun _ h => h) (fun c _ hc' hq => ?_)
      (by simp only [List.length_cons, List.length_nil]; omega)) (by omega)
    obtain ⟨pre, hcat, hjL, hNle, hfN, hSB, hW⟩ := hc'
    obtain ⟨⟨⟨hqC1, _⟩, hqp⟩, _⟩ := hq
    obtain ⟨hW1, hr1⟩ := hqC1 m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * k + 3)
      (by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW)
    set d1 := execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)
    have hN1 : (gC1 c).data.regs rN = c.data.regs rN :=
      hr1 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have hW1' : KWrInv w lenR m0 r0 acc ((pre.flatMap fun b => [true, b]) ++ [true]) ((2 * k + 2) + 1) d1 :=
      hW1.congr h13 (by simp [d1, exec]) (fun i _ h2' _ _ _ => by simp [d1, exec, h2'])
    let bit := decide (c.data.regs rN % 2 = 1)
    have hT1 : d1.data.regs rT = if bit then 1 else 0 := by
      simp [d1, exec, RAMBinOp.eval, hN1, bit]; split <;> omega
    obtain ⟨hW2, hr2⟩ := hqp m0 r0 acc _ (2 * k + 2) bit hW1' hT1
    set d2 := gP d1
    have hN2 : d2.data.regs rN = c.data.regs rN := by
      rw [hr2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
      simp [d1, exec, hN1]
    have hSB2 : d2.data.regs rSB = 0 := by
      rw [hr2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
      simp [d1, exec, hr1 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, hSB]
    have hneN : c.data.regs rN ≠ 0 := by
      intro h0
      rw [h0, natToBits_eq_nil.mpr rfl] at hjL
      simp at hjL
    have hstep := natToBits_ne hneN
    set d3 := execs [RAMInstr.const rT 1, .bin .shiftRight rN rN rT] d2
    have hN3 : d3.data.regs rN = c.data.regs rN / 2 := by
      simp [d3, exec, RAMBinOp.eval, hN2, Nat.shiftRight_eq_div_pow]
    refine ⟨pre ++ [bit], ?_, ?_, ?_, hfN, ?_, ?_⟩
    · rw [hN3, List.append_assoc, List.singleton_append, ← hstep]
      exact hcat
    · rw [hN3]; rw [hstep, List.length_cons] at hjL; omega
    · rw [hN3]; omega
    · simp [d3, exec, hSB2]
    · have hW3 : KWrInv w lenR m0 r0 acc
          (((pre.flatMap fun b => [true, b]) ++ [true]) ++ [bit]) (2 * k + 2) d3 :=
        hW2.congr h13 (by simp [d3, exec]) (fun i _ h2' _ h4' _ => by simp [d3, exec, h2', h4'])
      refine hW3.new_eq ?_
      simp [List.flatMap_append]
  have hL := det_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o + 1) (lb := 43)
    (.eq rN rSB) (KNatInv w lenR m0 r0 acc n) (gB := fun _ => gBody) (tB := fun _ => 43)
    hbr hj
    (fun _ _ _ ⟨pre, h1', h2', h3', h4', hSB, hW⟩ =>
      ⟨pre, h1', h2', h3', h4', hSB, hW.congr h13 rfl (fun _ _ _ _ _ _ => rfl)⟩)
    (fun c _ ⟨_, _, hl, _, _, hSB, _⟩ => by
      have h0 : c.data.regs rN = 0 := natToBits_eq_nil.mp (List.eq_nil_of_length_eq_zero hl)
      simp [condHolds, h0, hSB])
    (fun _ c _ ⟨_, _, hl, _, _, hSB, _⟩ => by
      have h0 : c.data.regs rN ≠ 0 := by
        intro h0; rw [h0, natToBits_eq_nil.mpr rfl] at hl; simp at hl
      simp [condHolds, h0, hSB])
    hBody (natToBits n).length
  have htsum : ∀ K, loopTSum (fun _ => 43) K = 45 * K + 1 := by
    intro K; induction K with
    | zero => rfl
    | succ K ih => simp only [loopTSum, ih]; omega
  have hInit := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rSB 0] o hc0) (rfl : _ = 1)).mono'
    (Pre' := fun c => (KWrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) ∧
      (c.data.mem, c.data.regs) = (m0, r0))
    (Q' := fun _ _ => True)
    (fun _ ⟨⟨hpre, _⟩, _⟩ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)]) (fun _ _ _ q => q) le_rfl
  have hIL := det_seq hInit hL (fun c _ ⟨⟨hpre, hN⟩, hpar⟩ _ => by
    cases hpar
    refine ⟨[], by simp [exec, hN], by simp [exec, hN], by simp [exec, hN], hn, by simp [exec], ?_⟩
    rw [hlen] at hpre
    exact (kWrInv_init hpre).congr h13 (by simp [exec]) (fun i _ _ _ _ h5 => by simp [exec, h5]))
  obtain ⟨gF1, hF1⟩ := wrConstK_inv (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
    (o + 46) hb1
  obtain ⟨gF2, hF2⟩ := wrConstK_inv (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
    (o + 66) hb2
  have hIL1 := det_seq (DetB.len_eq hIL (rfl : 1 + (43 + 2) = 46)) hF1
    (fun _ _ _ ⟨_, _, _, _, _, _, _, hW⟩ => ⟨m0, r0, acc, _, 1, hW⟩)
  have hIL2 := det_seq (DetB.len_eq hIL1 (rfl : 46 + 20 = 66)) hF2
    (fun _ _ _ ⟨⟨_, _, _, _, _, _, _, hW⟩, hq1⟩ =>
      ⟨m0, r0, acc, _, 0, (hq1 m0 r0 acc _ 1 hW).1⟩)
  refine ⟨_, DetB.len_eq (hIL2.mono' (fun _ h => h) (fun _ _ hpar hq => ?_) ?_) (by omega)⟩
  · intro hp0
    cases hp0
    obtain ⟨⟨⟨_, pre, hf, hl, _, _, _, hW⟩, hq1⟩, hq2⟩ := hq
    have e : pre = natToBits n := by
      rw [List.eq_nil_of_length_eq_zero hl, List.append_nil] at hf
      exact hf
    have a := hq1 _ _ acc _ 1 hW
    have b := hq2 _ _ acc _ 0 a.1
    refine kWrPost_of_inv (b.1.new_eq ?_)
    subst e
    show _ = ((natToBits n).flatMap fun b => [true, b]) ++ [false, false]
    simp
  · simp only [List.length_singleton]; rw [htsum, hlen]; omega

/-- Constant-free bit reader from packed words at `rb` (`10` instructions, `10` steps). -/
@[expose] def rdBitK (w : Nat) (rb rc : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const rX w, .bin .mod rT rc rX, .const rD 1, .bin .shiftLeft rT rD rT,
   .bin .div rX rc rX, .bin .add rX rX rb, .load rX rX,
   .bin .and rX rX rT, .bin .div rT rX rT, .bin .add rc rc rD]

/-- Constant-free `rD := mem[rN - 1]` (`3` instructions). -/
@[expose] def blobLenK : List (RAMInstr numRegs) := [.const rD 1, .bin .sub rD rN rD, .load rD rD]

/-- Loop body of `wrBlobK` (`32` instructions, `31` steps). -/
@[expose] def blobBodyK (w : Nat) (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  rdBitK w rN rSB ++ (putBitK w lenR (o' + 10) ++ blobLenK)

/-- Constant-free blob writer (`40` instructions, clobbering only `lvl = 0`). -/
@[expose] def wrBlobK (w : Nat) (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  ([.const rD 1, .bin .add rN rN rD, .const rSB 0] ++ blobLenK) ++
    loopC (.eq rSB rD) (o + 6) (blobBodyK w lenR)

theorem wrBlobK_length (w : Nat) (lenR : Fin numRegs) (o : Nat) : (wrBlobK w lenR o).length = 40 := by
  simp [wrBlobK, blobBodyK, rdBitK, blobLenK, putBitK_length]

theorem qfree_wrBlobK (w : Nat) (lenR : Fin numRegs) (o : Nat) : QFree (wrBlobK w lenR o) := qfree_lit rfl

private theorem rdBitKN_safe {w : Nat} (hw0 : 0 < w) (c : RAMCfg numRegs)
    (hfit : Fits w (c.data.regs rN + c.data.regs rSB + 1)) : SafeAll w (rdBitK w rN rSB) c := by
  have hw2 : Fits w w := fits_of_le_w le_rfl
  have h1 : Fits w 1 := fits_one hw0
  have hk : c.data.regs rSB % w < w := Nat.mod_lt _ hw0
  have hmod : Fits w (c.data.regs rSB % w) := lt_trans hk Nat.lt_two_pow_self
  have hpk : 2 ^ (c.data.regs rSB % w) < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  have hdiv : c.data.regs rSB / w ≤ c.data.regs rSB := Nat.div_le_self _ _
  unfold Fits at hfit
  simp only [rdBitK, SafeAll, Safe, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, Fits]
  simp only [show (rT = rX) = False by decide, show (rD = rX) = False by decide,
    show (rD = rT) = False by decide, show (rSB = rX) = False by decide,
    show (rSB = rT) = False by decide, show (rSB = rD) = False by decide,
    show (rN = rX) = False by decide, show (rN = rT) = False by decide,
    show (rN = rD) = False by decide, show (rX = rT) = False by decide,
    show (rX = rD) = False by decide, show (rT = rD) = False by decide,
    ite_true, ite_false, Nat.one_shiftLeft, and_true, true_and]
  refine ⟨Nat.lt_two_pow_self, hmod, h1, hpk, by omega, by omega, ?_, ?_, by omega⟩
  · exact lt_of_le_of_lt Nat.and_le_right hpk
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_right hpk)

private theorem rdBitKN_facts (w : Nat) (c : RAMCfg numRegs) : (execs (rdBitK w rN rSB) c).data.mem = c.data.mem ∧
    (execs (rdBitK w rN rSB) c).data.regs rT =
      (if (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) then 1 else 0) ∧
    (execs (rdBitK w rN rSB) c).data.regs rSB = c.data.regs rSB + 1 ∧ ∀ i, i ≠ rX → i ≠ rT → i ≠ rD → i ≠ rSB →
      (execs (rdBitK w rN rSB) c).data.regs i = c.data.regs i := by
  refine ⟨by simp [rdBitK, exec], ?_, by simp [rdBitK, exec, RAMBinOp.eval], fun i a b d e => ?_⟩
  · simp [rdBitK, exec, RAMBinOp.eval, Nat.add_comm]
    rw [← and_two_pow_div, Nat.one_shiftLeft]
  · simp [rdBitK, exec, a, b, d, e]

private def KBlobInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (acc bs : List Bool) (hb hp x j : Nat) (c : RAMCfg numRegs) : Prop :=
  j ≤ bs.length ∧ c.data.regs rSB = bs.length - j ∧ c.data.regs rN = x + 1 ∧
    c.data.regs rD = bs.length ∧ BlobAt w m0 hb hp x bs ∧ hp ≤ r0 rC ∧
    Fits w (x + 1 + bs.length) ∧ KWrInv w lenR m0 r0 acc (bs.take (bs.length - j)) j c

theorem wrBlobK_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (hb hp x : Nat) (bs acc : List Bool) (o : Nat) (hc : BlockAt p o (wrBlobK w lenR o)) :
    ∃ g, DetB (spec := spec) w M p o 40
      (fun c => KWrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) g
      (KWrPost 0 w lenR acc bs) (48 * bs.length + 16) := by
  obtain ⟨hpre, hloop⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rD 1, .bin .add rN rN rD, .const rSB 0] ++ blobLenK).length = 6)
  simp only [blobLenK, List.length_append, List.length_cons, List.length_nil] at hloop
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  have hblen : (blobBodyK w lenR (o + 6 + 1)).length = 32 := by simp [blobBodyK, rdBitK, blobLenK, putBitK_length]
  rw [hblen] at hbr hj
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (KWrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
      BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) ∧
      (c.data.mem, c.data.regs) = a) _ (fun c hc' => ⟨hc', rfl⟩) ?_
  rintro ⟨m0, r0⟩
  set qb := o + 6 + 1
  obtain ⟨hbR, hbRest⟩ := blockAt_app hbody (rfl : (rdBitK w rN rSB).length = 10)
  obtain ⟨hbP, hbL⟩ := blockAt_app hbRest (putBitK_length w lenR (qb + 10))
  have h1 := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    (rdBitK w rN rSB) qb hbR) (rfl : _ = 10)
  obtain ⟨gP, h2⟩ := putBitK_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (qb + 10) hbP
  have h3 := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    blobLenK (qb + 10 + 19) hbL) (rfl : _ = 3)
  let gB : RAMCfg numRegs → RAMCfg numRegs := fun c => execs blobLenK (gP (execs (rdBitK w rN rSB) c))
  have hBody : ∀ j, DetB (spec := spec) w M p qb 32 (KBlobInv w lenR m0 r0 acc bs hb hp x (j + 1)) gB
      (fun _ c' => KBlobInv w lenR m0 r0 acc bs hb hp x j c') 32 := by
    intro j
    have rdStep : ∀ c, KBlobInv w lenR m0 r0 acc bs hb hp x (j + 1) c → SafeAll w (rdBitK w rN rSB) c ∧
        KWrInv w lenR m0 r0 acc (bs.take (bs.length - (j + 1))) (j + 1) (execs (rdBitK w rN rSB) c) ∧
        (execs (rdBitK w rN rSB) c).data.regs rT = (if bs.getD (bs.length - (j + 1)) false then 1 else 0) ∧
        (execs (rdBitK w rN rSB) c).data.regs rSB = bs.length - j ∧
        (execs (rdBitK w rN rSB) c).data.regs rN = x + 1 := by
      intro c ⟨hj1, hSB, hN, _, hBl, hpC, hF, hW⟩
      have hilt' : bs.length - (j + 1) < bs.length := by omega
      obtain ⟨hM, hT, hSB', hR⟩ := rdBitKN_facts w c
      have hw := hW.pre.wpos
      have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit
          (c.data.regs rSB % w) = bs.getD (bs.length - (j + 1)) false := by
        have hbits := (bitsAt_zero_iff hw m0 (x + 1) bs).mpr hBl.2.2.2
        have e1 := hbits _ hilt'
        simp only [Nat.zero_add] at e1
        have hlt := wordsFor_lt hw hilt'
        have hBl3 := hBl.2.2.1
        have hmem : c.data.mem (x + 1 + (bs.length - (j + 1)) / w) = m0 (x + 1 + (bs.length - (j + 1)) / w) := by
          rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
        rw [hN, hSB, hmem, e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt']
        rfl
      refine ⟨rdBitKN_safe hw c (by rw [hN, hSB]; exact fits_mono hF (by omega)),
        hW.congr h13 hM (fun i a b d _ e => hR i a b d e),
        by rw [hT, e2], by rw [hSB', hSB]; omega,
        by rw [hR rN (by decide) (by decide) (by decide) (by decide), hN]⟩
    have s1 := det_seq (h1.mono' (Pre' := KBlobInv w lenR m0 r0 acc bs hb hp x (j + 1))
        (Q' := fun _ _ => True) (fun c hc' => (rdStep c hc').1) (fun _ _ _ q => q) le_rfl) h2
      (fun c _ hc' _ => by
        obtain ⟨_, hW1, hT1, _, _⟩ := rdStep c hc'
        exact ⟨m0, r0, acc, _, j, _, hW1, hT1⟩)
    have s2 := det_seq s1 h3 (fun c _ hc' ⟨_, hqp⟩ => by
      have ⟨_, _, _, _, hBl, _, hF, hW⟩ := hc'
      obtain ⟨_, hW1, hT1, _, hN1⟩ := rdStep c hc'
      obtain ⟨_, hr2⟩ := hqp m0 r0 acc _ j _ hW1 hT1
      have hN2 : (gP (execs (rdBitK w rN rSB) c)).data.regs rN = x + 1 := by
        rw [hr2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
        exact hN1
      have h1' : Fits w 1 := fits_one hW.pre.wpos
      have hx' : Fits w x := fits_mono hF (by omega)
      simp [blobLenK, SafeAll, Safe, exec, RAMBinOp.eval, hN2, h1', hx'])
    refine DetB.len_eq (s2.mono' (fun _ h => h) (fun c _ hc' hq => ?_)
      (by simp only [rdBitK, blobLenK, List.length_cons, List.length_nil]; omega)) rfl
    have ⟨hj1, _, _, _, hBl, hpC, hF, _⟩ := hc'
    obtain ⟨_, hW1, hT1, hSB1, hN1⟩ := rdStep c hc'
    obtain ⟨hW2, hr2⟩ := hq.1.2 m0 r0 acc _ j _ hW1 hT1
    set d2 := gP (execs (rdBitK w rN rSB) c)
    have hN2 : d2.data.regs rN = x + 1 := by
      rw [hr2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]; exact hN1
    have hSB2 : d2.data.regs rSB = bs.length - j := by
      rw [hr2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]; exact hSB1
    have hxMem : d2.data.mem x = bs.length := by
      have hBl3 := hBl.2.2.1
      rw [hW2.mem, writeWords_below _ _ _ (by omega)]
      exact hBl.1
    set d3 := execs blobLenK d2
    refine ⟨by omega, ?_, ?_, ?_, hBl, hpC, hF, ?_⟩
    · simp [d3, blobLenK, exec, hSB2]
    · simp [d3, blobLenK, exec, hN2]
    · simp [d3, blobLenK, exec, RAMBinOp.eval, hN2, hxMem]
    · have hW3 := hW2.congr (c' := d3) h13 rfl
        (fun i _ _ h3' _ _ => by simp [d3, blobLenK, exec, h3'])
      refine hW3.new_eq ?_
      rw [take_snoc_getD bs (by omega : bs.length - (j + 1) < bs.length)]
      congr 1; omega
  have hL := det_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o + 6) (lb := 32)
    (.eq rSB rD) (KBlobInv w lenR m0 r0 acc bs hb hp x) (gB := fun _ => gB) (tB := fun _ => 32)
    hbr hj
    (fun _ _ _ ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ =>
      ⟨h1', h2', h3', h4', h5', h6', h7', h8'.congr h13 rfl (fun _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, hSB, _, hD, _⟩ => by simp [condHolds, hSB, hD])
    (fun _ _ _ ⟨hj1, hSB, _, hD, _⟩ => by simp only [condHolds, hSB, hD]; simp; omega) hBody bs.length
  have htsum : ∀ K, loopTSum (fun _ => 32) K = 34 * K + 1 := by
    intro K; induction K with
    | zero => rfl
    | succ K ih => simp only [loopTSum, ih]; omega
  have hA := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      ([RAMInstr.const rD 1, .bin .add rN rN rD, .const rSB 0] ++ blobLenK) o hpre)
      (rfl : _ = 6)).mono'
    (Pre' := fun c => (KWrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
      BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) ∧
      (c.data.mem, c.data.regs) = (m0, r0))
    (Q' := fun _ _ => True)
    (fun c ⟨⟨hwp, hN, _, _, hF⟩, _⟩ => by
      have h1' : Fits w 1 := fits_one hwp.wpos
      have h0' : Fits w 0 := fits_of_le_w (Nat.zero_le w)
      have hx1 : Fits w (x + 1) := fits_mono hF (by omega)
      have hx0 : Fits w x := fits_mono hF (by omega)
      simp [blobLenK, SafeAll, Safe, exec, RAMBinOp.eval, hN, h1', h0', hx1, hx0])
    (fun _ _ _ q => q) le_rfl
  have hAL := det_seq hA hL (fun c _ ⟨⟨hwp, hN, hBl, hpC, hF⟩, hpar⟩ _ => by
    cases hpar
    refine ⟨le_rfl, by simp [blobLenK, exec], by simp [blobLenK, exec, RAMBinOp.eval, hN],
      by simp [blobLenK, exec, RAMBinOp.eval, hN, hBl.1], hBl, hpC, hF, ?_⟩
    exact ((kWrInv_init hwp).new_eq (by simp)).congr h13 (by simp [blobLenK, exec])
      (fun i _ _ h3' h4' h5' => by simp [blobLenK, exec, h3', h4', h5']))
  refine ⟨_, DetB.len_eq (hAL.mono' (fun _ h => h) (fun _ _ _ hq => ?_) ?_) (by omega)⟩
  · intro hpar
    cases hpar
    obtain ⟨_, _, _, _, _, _, _, hW⟩ := hq.2
    exact kWrPost_of_inv (hW.new_eq (by simp))
  · simp only [blobLenK, List.length_append, List.length_cons, List.length_nil]
    rw [htsum]; omega

end NoConstWriters

/-! ## 3. Path-based `KSerI` combinators (including nested `.list`s) and `KSerI.toNSerI` -/

section KSerCombinators

/-- Constant-free path step: `false` loads `mem[rX]`; `true` loads `mem[rX + 1]` via `rD := 1`. -/
@[expose] def navStepK : Bool → List (RAMInstr numRegs)
  | false => [.load rX rX]
  | true => [.const rD 1, .bin .add rX rX rD, .load rX rX]

/-- Constant-free navigation from `rR` along `π` into `rX` (clobbering only `rX`, `rD`). -/
@[expose] def navCodeK (π : List Bool) : List (RAMInstr numRegs) := .copy rX rR :: π.flatMap navStepK

theorem qfree_navStepK (b : Bool) : QFree (navStepK b) := by
  cases b <;> exact qfree_lit rfl

theorem qfree_navStepsK : ∀ π : List Bool, QFree (π.flatMap navStepK)
  | [] => QFree.nil
  | b :: π => (qfree_navStepK b).append (qfree_navStepsK π)

theorem qfree_navCodeK (π : List Bool) : QFree (navCodeK π) := QFree.cons rfl (qfree_navStepsK π)

private theorem navStepsK_safe {w H : Nat} (hw : 0 < w) (hH : Fits w H) :
    ∀ (π : List Bool) (c : RAMCfg numRegs), NavIn c.data.mem H (c.data.regs rX) π →
      SafeAll w (π.flatMap navStepK) c
  | [], _, _ => trivial
  | false :: π, c, ⟨_, hrest⟩ => by
      simp only [List.flatMap_cons, navStepK, List.singleton_append, SafeAll, Safe, true_and]
      exact navStepsK_safe hw hH π (exec (.load rX rX) c) (by simpa [exec] using hrest)
  | true :: π, c, ⟨hlt, hrest⟩ => by
      have h1 : Fits w 1 := fits_one hw
      have hadd : Fits w (c.data.regs rX + 1) := fits_mono hH (by simpa using le_of_lt hlt)
      simp only [List.flatMap_cons, navStepK]
      have hhead : SafeAll w [.const rD 1, .bin .add rX rX rD, .load rX rX] c := by
        simp [SafeAll, Safe, exec, RAMBinOp.eval, h1, hadd]
      refine (Computational.Proofs.WordRAM.Compile.Prims.safeAll_append w _ _ c).2 ⟨hhead, ?_⟩
      exact navStepsK_safe hw hH π (execs [.const rD 1, .bin .add rX rX rD, .load rX rX] c)
        (by simpa [exec, RAMBinOp.eval] using hrest)

private theorem navStepsK_facts : ∀ (π : List Bool) (c : RAMCfg numRegs),
      (execs (π.flatMap navStepK) c).data.mem = c.data.mem ∧
      (execs (π.flatMap navStepK) c).data.regs rX = navFrom c.data.mem (c.data.regs rX) π ∧
      ∀ i, i ≠ rX → i ≠ rD → (execs (π.flatMap navStepK) c).data.regs i = c.data.regs i
  | [], c => ⟨rfl, rfl, fun _ _ _ => rfl⟩
  | false :: π, c => by
      simp only [List.flatMap_cons, navStepK, List.singleton_append, execs_cons]
      obtain ⟨hm, hx, hr⟩ := navStepsK_facts π (exec (.load rX rX) c)
      refine ⟨by simpa [exec] using hm, ?_, fun i a b => ?_⟩
      · simpa [exec, navFrom] using hx
      · rw [hr i a b]; simp [exec, a]
  | true :: π, c => by
      simp only [List.flatMap_cons, navStepK, Computational.Proofs.WordRAM.Compile.Prims.execs_append]
      set c1 := execs [.const rD 1, .bin .add rX rX rD, .load rX rX] c
      obtain ⟨hm, hx, hr⟩ := navStepsK_facts π c1
      refine ⟨by simpa [c1, exec] using hm, ?_, fun i a b => ?_⟩
      · simpa [c1, exec, RAMBinOp.eval, navFrom] using hx
      · rw [hr i a b]; simp [c1, exec, a, b]

theorem navCodeK_safe {w H : Nat} (hw : 0 < w) (hH : Fits w H) (π : List Bool)
    (c : RAMCfg numRegs) (hnav : NavIn c.data.mem H (c.data.regs rR) π) : SafeAll w (navCodeK π) c := by
  simp only [navCodeK, SafeAll, Safe, true_and]
  exact navStepsK_safe hw hH π (exec (.copy rX rR) c) (by simpa [exec] using hnav)

theorem navCodeK_facts (π : List Bool) (c : RAMCfg numRegs) : (execs (navCodeK π) c).data.mem = c.data.mem ∧
    (execs (navCodeK π) c).data.regs rX = navFrom c.data.mem (c.data.regs rR) π ∧
    ∀ i, i ≠ rX → i ≠ rD → (execs (navCodeK π) c).data.regs i = c.data.regs i := by
  simp only [navCodeK, execs_cons]
  obtain ⟨hm, hx, hr⟩ := navStepsK_facts π (exec (.copy rX rR) c)
  refine ⟨by simpa [exec] using hm, by simpa [exec] using hx, fun i a b => ?_⟩
  rw [hr i a b]; simp [exec, a]

/-- Precondition of a `KSerI` node (no `rONE`, `rZ`, `rWR` assumptions). -/
structure KSerPre {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (hb H R : Nat) (t : Ty S) (v : t.denote) (π : List Bool)
    (acc : List Bool) (m : Nat) (c : RAMCfg numRegs) : Prop where
  wrPre : KWrPre w lenR acc m c
  root : c.data.regs rR = R
  hpLeC : H ≤ c.data.regs rC
  navIn : NavIn c.data.mem H R π
  repr : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π)

section KSerPreLemmas

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

theorem KSerPre.fitsH {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (h : KSerPre w enc lenR hb H R t v π acc m c) : Fits w H :=
  fits_mono h.wrPre.fit (have := h.hpLeC; by omega)

theorem KSerPre.mono {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m m' : Nat}
    {c : RAMCfg numRegs} (h : KSerPre w enc lenR hb H R t v π acc m c) (hm : m' ≤ m) :
    KSerPre w enc lenR hb H R t v π acc m' c :=
  { h with wrPre := kWrPre_mono h.wrPre hm }

theorem KSerPre.goto_pc {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (pc : Nat) (h : KSerPre w enc lenR hb H R t v π acc m c) :
    KSerPre w enc lenR hb H R t v π acc m (goto c pc) :=
  ⟨kWrPre_goto pc h.wrPre, h.root, h.hpLeC, h.navIn, h.repr⟩

theorem mem_below_of_kWrPost {lvl H : Nat} {acc bs : List Bool} {c c' : RAMCfg numRegs}
    (hHC : H ≤ c.data.regs rC) (hp : KWrPost lvl w lenR acc bs c c') :
    ∀ a, a < H → c'.data.mem a = c.data.mem a := by
  intro a ha
  rw [hp.2.1]
  exact writeWords_below _ _ _ (by omega)

theorem kSerPre_after_post {lvl : Nat} (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S}
    {v : t.denote} {π acc bs₁ : List Bool} {m₂ : Nat} {c c₁ : RAMCfg numRegs}
    (hpre : KWrPre w lenR acc (bs₁.length + m₂) c) (hR : c.data.regs rR = R)
    (hHC : H ≤ c.data.regs rC) (hnav : NavIn c.data.mem H R π)
    (hrep : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π)) (hp₁ : KWrPost lvl w lenR acc bs₁ c c₁) :
    KSerPre w enc lenR hb H R t v π (acc ++ bs₁) m₂ c₁ := by
  have hm := mem_below_of_kWrPost hHC hp₁
  obtain ⟨eNav, hnav'⟩ := nav_stable hm R π hnav
  have hag : AgreeOn hb H c.data.mem c₁.data.mem := fun a _ ha => hm a ha
  have hrR := hp₁.2.2 rR (kKeep_rR h13)
  have hrC := hp₁.2.2 rC (kKeep_rC h13)
  refine ⟨kWrPre_after_post h13 hpre hp₁, hrR.trans hR, hrC ▸ hHC, hnav', ?_⟩
  rw [eNav]
  exact Repr_stable (w := w) (enc := enc) hag t v _ hrep

theorem det_after_navK {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {lvl : Nat} (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc new : List Bool} {m o L T : Nat} (hnav : BlockAt p o (navCodeK π)) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCodeK π).length) L
      (fun c => KSerPre w enc lenR hb H R t v π acc m c ∧ c.data.regs rX = navFrom c.data.mem R π) g
      (KWrPost lvl w lenR acc new) T) :
    DetB (spec := spec) w M p o ((navCodeK π).length + L) (KSerPre w enc lenR hb H R t v π acc m)
      (fun c => g (execs (navCodeK π) c))
      (KWrPost lvl w lenR acc new) ((navCodeK π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCodeK π) o hnav).mono'
    (Pre' := KSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun c hc => navCodeK_safe hc.wrPre.wpos hc.fitsH π c (hc.root ▸ hc.navIn)) (fun _ _ _ q => q) le_rfl
  refine (det_seq hA hrest (fun c _ hc _ => ?_)).mono' (fun _ h => h) (fun c _ _ hq => ?_) le_rfl
  · obtain ⟨hm, hx, hr⟩ := navCodeK_facts π c
    have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
    have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
    have hrC := hr rC (by decide) (by decide)
    have hrR := hr rR (by decide) (by decide)
    have hrL := hr lenR hLX hLD
    refine ⟨⟨⟨hc.wrPre.wpos, hm ▸ hrC ▸ hc.wrPre.words, hrL.trans hc.wrPre.len,
      hrC ▸ hc.wrPre.fit⟩, hrR.trans hc.root, hrC ▸ hc.hpLeC, hm ▸ hc.navIn, hm ▸ hc.repr⟩, ?_⟩
    rw [hx, hm, hc.root]
  · obtain ⟨hm, _, hr⟩ := navCodeK_facts π c
    obtain ⟨hl2, hm2, hr2⟩ := hq.2
    refine ⟨hl2, ?_, fun i hi => ?_⟩
    · rw [hm2, hm, hr rC (by decide) (by decide)]
    · rw [hr2 i hi, hr i hi.1 hi.2.2.1]

end KSerPreLemmas

/-- **Level-indexed path-based native bit-stream serializer** (`lvl = 0, 1, 2`). -/
structure KSerI {S : Sig} (lvl w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (t : Ty S) (π : List Bool) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  bits : t.denote → List Bool
  time : t.denote → Nat
  bits_le_time : ∀ v, (bits v).length ≤ time v
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool), BlockAt p o (code o) → ∃ g, DetB (spec := spec) w M p o len
      (KSerPre w enc lenR hb H R t v π acc (bits v).length) g
      (KWrPost lvl w lenR acc (bits v)) (time v)

section KCombinators

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

/-- Lift a `KSerI` from clobber level `l1` to `l2` (`l1 ≤ l2`). -/
@[expose] def KSerI.liftLvl {l1 l2 : Nat} (hl : l1 ≤ l2) {t : Ty S} {π : List Bool}
    (A : KSerI l1 w enc lenR t π) : KSerI l2 w enc lenR t π where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  bits := A.bits
  time := A.time
  bits_le_time := A.bits_le_time
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq => kWrPost_lift hl hq) le_rfl⟩

/-- Convert any `KSerI` (up to `lvl = 2`) into a standard `SerI.NSerI` by restoring
`[.const rONE 1, .const rZ 0, .const rWR w]` on exit. -/
@[expose] def KSerI.toNSerI {lvl : Nat} (hl : lvl ≤ 2) {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) (A : KSerI lvl w enc lenR t π) : NSerI w enc lenR t π where
  code o := A.code o ++ [.const rONE 1, .const rZ 0, .const rWR w]
  len := A.len + 3
  code_length o := by simp [A.code_length]
  qfree o := (A.qfree o).append (qfree_lit rfl)
  bits := A.bits
  time v := A.time v + 3
  bits_le_time v := by have := A.bits_le_time v; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hbA, hbR⟩ := blockAt_app hc (A.code_length o)
    obtain ⟨g1, h1⟩ := A.ok (spec := spec) M p o hb H R v acc hbA
    have h1' := h1.mono' (Pre' := NSerPre w enc lenR hb H R t v π acc (A.bits v).length)
      (fun _ hc' => ⟨⟨hc'.wrPre.wpos, hc'.wrPre.words, hc'.wrPre.len, hc'.wrPre.fit⟩,
        hc'.root, hc'.hpLeC, hc'.navIn, hc'.repr⟩)
      (fun _ _ _ hq => kWrPost_lift hl hq) le_rfl
    have h2 := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [.const rONE 1, .const rZ 0, .const rWR w] (o + A.len) hbR) (rfl : _ = 3)
    have h12 := det_seq h1' h2 (fun _ _ hc' _ => by
      have h1w : Fits w 1 := fits_one hc'.wrPre.wpos
      have h0w : Fits w 0 := fits_of_le_w (Nat.zero_le w)
      have hww : Fits w w := fits_of_le_w le_rfl
      simp [SafeAll, Safe, h1w, h0w, hww])
    refine ⟨_, h12.mono' (fun _ h => h) (fun c _ hc' ⟨hq1, _⟩ => ?_) le_rfl⟩
    obtain ⟨hlen, hmem, hregs⟩ := hq1
    have hL1 : lenR ≠ rONE := lenR_ne h13 (by decide)
    have hLZ : lenR ≠ rZ := lenR_ne h13 (by decide)
    have hLW : lenR ≠ rWR := lenR_ne h13 (by decide)
    refine ⟨by simp [exec, set_regs, hL1, hLZ, hLW, hlen],
      by simpa [exec] using hmem, fun i iX iT iI iD iN iSB iL => ?_⟩
    by_cases hO : i = rONE
    · subst hO; simp [exec, set_regs, hc'.wrPre.one]
    · by_cases hZ' : i = rZ
      · subst hZ'; simp [exec, set_regs, hc'.wrPre.zero]
      · by_cases hW' : i = rWR
        · subst hW'; simp [exec, set_regs, hc'.wrPre.wr]
        · have hk2 : KKeep 2 lenR i :=
            ⟨iX, iT, iD, iN, iSB, iL, fun _ => ⟨hW', iI⟩, fun _ => ⟨hO, hZ'⟩⟩
          simp [exec, set_regs, hO, hZ', hW', hregs i hk2]

/-- Prepend a static bit sequence `pre` before `A` at any clobber level `lvl`. -/
@[expose] def kserPrefixed {lvl : Nat} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (A : KSerI lvl w enc lenR t π) : KSerI lvl w enc lenR t π where
  code o := wrConstSeqK w lenR pre o ++ A.code (o + 20 * pre.length)
  len := 20 * pre.length + A.len
  code_length o := by simp [wrConstSeqK_length, A.code_length]
  qfree o := (qfree_wrConstSeqK w lenR pre o).append (A.qfree _)
  bits v := pre ++ A.bits v
  time v := 20 * pre.length + A.time v
  bits_le_time v := by have := A.bits_le_time v; list_solve
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeqK_length w lenR pre o)
    obtain ⟨g1, h1⟩ := wrConstSeqK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
    have h1' := h1.mono' (Pre' := KSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
      (fun _ hc' => kWrPre_mono hc'.wrPre (by simp))
      (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq) le_rfl
    obtain ⟨g2, h2⟩ := A.ok (spec := spec) M p (o + 20 * pre.length) hb H R v (acc ++ pre) hb2
    have h12 := det_seq h1' h2 (fun _ _ hc' hq1 => by
      have hlen : (pre ++ A.bits v).length = pre.length + (A.bits v).length := List.length_append
      exact kSerPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    exact ⟨_, h12.mono' (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => kWrPost_trans h13 hc'.wrPre.wpos hq1 hq2) le_rfl⟩

/-- `Unit` leaf (`lvl = 0`). -/
@[expose] def kserUnit (π : List Bool) : KSerI (S := S) 0 w enc lenR .unit π where
  code _ := []
  len := 0
  code_length _ := rfl
  qfree _ := QFree.nil
  bits _ := []
  time _ := 0
  bits_le_time _ := le_rfl
  ok {ι spec _ _} M p o _ _ _ _ acc _ := by
    have h0 := det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
      (fun i hi => by simp at hi)
    exact ⟨id, DetB.len_eq (h0.mono' (fun _ _ => trivial)
      (fun c _ hc _ => kWrPost_nil c hc.wrPre) le_rfl) (by simp)⟩

/-- `Bool` leaf (`lvl = 0`). -/
@[expose] def kserBool (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerI (S := S) 0 w enc lenR .bool π where
  code o := navCodeK π ++ (.copy rT rX :: putBitK w lenR (o + (navCodeK π).length + 1))
  len := (navCodeK π).length + 20
  code_length _ := by simp [putBitK_length]
  qfree _ := (qfree_navCodeK π).append (QFree.cons rfl (qfree_putBitK w lenR _))
  bits v := [v]
  time _ := (navCodeK π).length + 20
  bits_le_time _ := by simp
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hc1, hc2⟩ := blockAt_app
      (show BlockAt p (o + (navCodeK π).length)
        ([RAMInstr.copy rT rX] ++ putBitK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
    rw [Nat.add_assoc] at hc2
    have hA := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.copy rT rX] _ hc1) (rfl : _ = 1)).mono'
      (Pre' := fun c => KSerPre w enc lenR hb H R .bool v π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    obtain ⟨gB, hB⟩ := putBitK_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 _ hc2
    have hset : ∀ c, KSerPre w enc lenR hb H R .bool v π acc 1 c → c.data.regs rX = navFrom c.data.mem R π →
        KWrInv w lenR c.data.mem c.data.regs acc [] 1 (execs [RAMInstr.copy rT rX] c) ∧
        (execs [RAMInstr.copy rT rX] c).data.regs rT = if v then 1 else 0 := by
      intro c hc' hX
      have hrep : navFrom c.data.mem R π = if v then 1 else 0 := hc'.repr
      refine ⟨(kWrInv_init hc'.wrPre).congr h13 (by simp [exec]) (fun i _ h2 _ _ _ => by simp [exec, h2]), ?_⟩
      simp [exec, hX, hrep]
    have hAB := det_seq hA hB (fun c _ ⟨hc', hX⟩ _ =>
      ⟨c.data.mem, c.data.regs, acc, [], 0, v, hset c hc' hX⟩)
    have hAB' : DetB (spec := spec) w M p (o + (navCodeK π).length) 20
        (fun c => KSerPre w enc lenR hb H R .bool v π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
        _ (KWrPost 0 w lenR acc [v]) 20 :=
      DetB.len_eq (hAB.mono' (fun _ h => h) (fun c _ ⟨hc', hX⟩ hq => by
        have hs := hset c hc' hX
        exact kWrPost_of_inv (hq.2 c.data.mem c.data.regs acc [] 0 v hs.1 hs.2).1)
        (by decide)) (by decide)
    exact ⟨_, det_after_navK h13 hnav hAB'⟩

/-- Framed `Nat` leaf (`lvl = 0`). -/
@[expose] def kserNat (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerI (S := S) 0 w enc lenR .nat π where
  code o := navCodeK π ++ (.copy rN rX :: wrNatK w lenR (o + (navCodeK π).length + 1))
  len := (navCodeK π).length + 87
  code_length _ := by simp [wrNatK_length]
  qfree _ := (qfree_navCodeK π).append (QFree.cons rfl (qfree_wrNatK w lenR _))
  bits v := BitCodec.encode (v : Nat)
  time v := (navCodeK π).length + 1 + (32 * (BitCodec.encode (v : Nat)).length + 40)
  bits_le_time _ := by omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hc1, hc2⟩ := blockAt_app
      (show BlockAt p (o + (navCodeK π).length)
        ([RAMInstr.copy rN rX] ++ wrNatK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
    rw [Nat.add_assoc] at hc2
    have hA := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.copy rN rX] _ hc1) (rfl : _ = 1)).mono'
      (Pre' := fun c => KSerPre w enc lenR hb H R .nat v π acc
        (BitCodec.encode (v : Nat)).length c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    obtain ⟨gB, hB⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
      (o := o + (navCodeK π).length + 1) (len := 86)
      (t := 32 * (BitCodec.encode (v : Nat)).length + 40)
      (fun d => Fits w (v : Nat) ∧ KWrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧ d.data.regs rN = v)
      (fun _ => ())
      (fun _ d => Fits w (v : Nat) ∧ KWrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧ d.data.regs rN = v)
      (KWrPost 0 w lenR acc (BitCodec.encode (v : Nat)))
      (fun _ h => h)
      (fun _ => by
        by_cases hfv : Fits w (v : Nat)
        · obtain ⟨g, hg⟩ := wrNatK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 v acc _
            hfv hc2
          exact ⟨g, hg.mono' (fun _ h => h.2) (fun _ _ _ hq _ => hq) le_rfl⟩
        · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) _ 86 _ id
            (fun _ _ => False)).mono' (fun _ h => absurd h.1 hfv)
            (fun _ _ h _ => absurd h.1 hfv) le_rfl⟩)
    have hAB := det_seq hA hB (fun c _ ⟨hc', hX⟩ _ => by
      obtain ⟨hval, hfitV⟩ : navFrom c.data.mem R π = v ∧ Fits w (v : Nat) := hc'.repr
      have hneL : lenR ≠ rN := lenR_ne h13 (by decide)
      refine ⟨hfitV, ⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hX, hval]⟩)
    have hAB' : DetB (spec := spec) w M p (o + (navCodeK π).length) 87
        (fun c => KSerPre w enc lenR hb H R .nat v π acc
          (BitCodec.encode (v : Nat)).length c ∧ c.data.regs rX = navFrom c.data.mem R π)
        _ (KWrPost 0 w lenR acc (BitCodec.encode (v : Nat)))
        (1 + (32 * (BitCodec.encode (v : Nat)).length + 40)) :=
      DetB.len_eq (hAB.mono' (fun _ h => h) (fun c _ _ hq => by
        obtain ⟨hl, hm, hr⟩ := hq.2
        refine ⟨hl, by simpa [exec] using hm, fun i hi => ?_⟩
        rw [hr i hi]; simp [exec, set_regs, hi.2.2.2.1]) le_rfl) (by decide)
    exact ⟨_, (det_after_navK h13 hnav hAB').mono' (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- Base-sort blob leaf (`lvl = 0`). -/
@[expose] def kserBase (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    KSerI (S := S) 0 w enc lenR (.base b) π where
  code o := navCodeK π ++ (.copy rN rX :: wrBlobK w lenR (o + (navCodeK π).length + 1))
  len := (navCodeK π).length + 41
  code_length _ := by simp [wrBlobK_length]
  qfree _ := (qfree_navCodeK π).append (QFree.cons rfl (qfree_wrBlobK w lenR _))
  bits v := enc b v
  time v := (navCodeK π).length + 1 + (48 * (enc b v).length + 16)
  bits_le_time _ := by omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hc1, hc2⟩ := blockAt_app
      (show BlockAt p (o + (navCodeK π).length)
        ([RAMInstr.copy rN rX] ++ wrBlobK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
    rw [Nat.add_assoc] at hc2
    have hA := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.copy rN rX] _ hc1) (rfl : _ = 1)).mono'
      (Pre' := fun c => KSerPre w enc lenR hb H R (.base b) v π acc (enc b v).length c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    obtain ⟨gB, hB⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
      (o := o + (navCodeK π).length + 1) (len := 40)
      (t := 48 * (enc b v).length + 16)
      (fun d => ∃ x, KWrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
        BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
      (fun d => d.data.regs rN)
      (fun x d => KWrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
        BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
      (KWrPost 0 w lenR acc (enc b v))
      (fun _ ⟨x, h1, h2, h3, h4, h5⟩ => by subst h2; exact ⟨h1, rfl, h3, h4, h5⟩)
      (fun x => by
        obtain ⟨g, hg⟩ := wrBlobK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 hb H x (enc b v) acc _ hc2
        exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl⟩)
    have hAB := det_seq hA hB (fun c _ ⟨hc', hX⟩ _ => by
      let x := navFrom c.data.mem R π
      obtain ⟨_, _, hBl⟩ : 0 < x ∧ Fits w (enc b v).length ∧ BlobAt w c.data.mem hb H x (enc b v) := hc'.repr
      have hneL : lenR ≠ rN := lenR_ne h13 (by decide)
      have hxH : x + 1 ≤ H := by have := hBl.2.2.1; omega
      have hHC := hc'.hpLeC
      refine ⟨x, ⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hX, x], by simpa [exec] using hBl, by simpa [exec] using hHC,
        fits_mono hc'.wrPre.fit (by omega)⟩)
    have hAB' : DetB (spec := spec) w M p (o + (navCodeK π).length) 41
        (fun c => KSerPre w enc lenR hb H R (.base b) v π acc (enc b v).length c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        _ (KWrPost 0 w lenR acc (enc b v)) (1 + (48 * (enc b v).length + 16)) :=
      DetB.len_eq (hAB.mono' (fun _ h => h) (fun _ _ _ hq => by
        obtain ⟨hl, hm, hr⟩ := hq.2
        refine ⟨hl, by simpa [exec] using hm, fun i hi => ?_⟩
        rw [hr i hi]; simp [exec, set_regs, hi.2.2.2.1]) le_rfl) (by decide)
    exact ⟨_, (det_after_navK h13 hnav hAB').mono' (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- Product combinator at any clobber level `lvl`. -/
@[expose] def kserProd {lvl : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : KSerI lvl w enc lenR t (π ++ [false])) (B : KSerI lvl w enc lenR u (π ++ [true])) :
    KSerI lvl w enc lenR (.prod t u) π where
  code o := A.code o ++ B.code (o + A.len)
  len := A.len + B.len
  code_length o := by simp [A.code_length, B.code_length]
  qfree o := (A.qfree o).append (B.qfree _)
  bits v := A.bits v.1 ++ B.bits v.2
  time v := A.time v.1 + B.time v.2
  bits_le_time v := by
    have := A.bits_le_time v.1; have := B.bits_le_time v.2; list_solve
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
    obtain ⟨g1, h1⟩ := A.ok (spec := spec) M p o hb H R v.1 acc hb1
    have h1' := h1.mono' (Pre' := KSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
      (fun _ hc' => by
        obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
        refine ⟨kWrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
          navIn_append _ _ _ _ false hc'.navIn (by simp; omega), ?_⟩
        rw [navFrom_append]; simpa using hr1)
      (fun _ _ _ hq => hq) le_rfl
    obtain ⟨g2, h2⟩ := B.ok (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
    have h12 := det_seq h1' h2 (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact kSerPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    exact ⟨_, h12.mono' (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => kWrPost_trans h13 hc'.wrPre.wpos hq1 hq2) le_rfl⟩

/-- Shared tag-bit + child serializer step (`wrConstK b ++ X.code`), used by `kserOpt` and `kserSum`. -/
private theorem kserTagStep {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {lvl : Nat} {t t' : Ty S} {π : List Bool}
    {M : RAMMacros} {p : RAMProgram numRegs} (h13 : 13 ≤ lenR.val) (b : Bool) (dir : Bool)
    (X : KSerI lvl w enc lenR t' (π ++ [dir])) {o hb H R : Nat} {v : t.denote} {v' : t'.denote}
    {acc : List Bool}
    (hBlk : BlockAt p o (wrConstK w lenR b o ++ X.code (o + 20)))
    (hChild : ∀ {m0 : Nat → Nat}, Repr w enc hb H m0 t v (navFrom m0 R π) →
      navFrom m0 R π + (if dir then 2 else 1) ≤ H ∧
      Repr w enc hb H m0 t' v' (navFrom m0 (navFrom m0 R π) [dir])) :
    ∃ g, DetB (spec := spec) w M p o (20 + X.len)
      (KSerPre w enc lenR hb H R t v π acc (1 + (X.bits v').length)) g
      (KWrPost lvl w lenR acc (b :: X.bits v')) (20 + X.time v') := by
  obtain ⟨hE1, hE2⟩ := blockAt_app hBlk (wrConstK_length w lenR b o)
  obtain ⟨g1, h1⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 b acc o hE1
  have h1' := h1.mono' (Pre' := KSerPre w enc lenR hb H R t v π acc (1 + (X.bits v').length))
    (fun _ hc' => kWrPre_mono hc'.wrPre (by bound_solve))
    (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq) le_rfl
  obtain ⟨g2, h2⟩ := X.ok (spec := spec) M p (o + 20) hb H R v' (acc ++ [b]) hE2
  have h12 := det_seq h1' h2 (fun _ _ hc' hq1 => by
    obtain ⟨hxH, hr⟩ := hChild hc'.repr
    exact kSerPre_after_post h13
      (show KWrPre w lenR acc ([b].length + (X.bits v').length) _ from hc'.wrPre)
      hc'.root hc'.hpLeC (navIn_append _ _ _ _ dir hc'.navIn (by cases dir <;> simp at hxH ⊢ <;> omega))
      (by rw [navFrom_append]; exact hr) hq1)
  exact ⟨_, h12.mono' (fun _ h => h)
    (fun _ _ hc' ⟨hq1, hq2⟩ => kWrPost_trans h13 hc'.wrPre.wpos hq1 hq2) le_rfl⟩

/-- `Option` combinator at any clobber level `lvl`. -/
@[expose] def kserOpt {lvl : Nat} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : KSerI lvl w enc lenR t (π ++ [false])) : KSerI lvl w enc lenR (.opt t) π where
  code o :=
    navCodeK π ++ (.const rD 0 :: iteC (.eq rX rD) (o + (navCodeK π).length + 1)
      (fun o' => wrConstK w lenR true o' ++ A.code (o' + 20))
      (fun o' => wrConstK w lenR false o'))
  len := (navCodeK π).length + (1 + ((20 + A.len) + 2 + 20))
  code_length _ := by simp [iteC, wrConstK_length, A.code_length]; bound_solve
  qfree _ := (qfree_navCodeK π).append (QFree.cons rfl (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConstK w lenR true _).append (A.qfree _)) (fun _ => qfree_wrConstK w lenR false _)))
  bits
    | none => [false]
    | some a => true :: A.bits a
  time
    | none => (navCodeK π).length + 23
    | some a => (navCodeK π).length + 23 + A.time a
  bits_le_time
    | none => by simp
    | some a => by have := A.bits_le_time a; list_solve
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hZ0, hite⟩ := blockAt_app
      (show BlockAt p (o + (navCodeK π).length)
        ([RAMInstr.const rD 0] ++ iteC (.eq rX rD) (o + (navCodeK π).length + 1)
          (fun o' => wrConstK w lenR true o' ++ A.code (o' + 20))
          (fun o' => wrConstK w lenR false o')) from hrest) rfl
    rw [Nat.add_assoc] at hite
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    have hELen : ∀ o', (wrConstK w lenR true o' ++ A.code (o' + 20)).length = 20 + A.len := fun _ => by
      simp [wrConstK_length, A.code_length]
    have hTLen : ∀ o', (wrConstK w lenR false o').length = 20 := fun _ => wrConstK_length _ _ _ _
    set mBits : Nat := match v with | none => 1 | some a => 1 + (A.bits a).length
    have hSetZ := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rD 0] _ hZ0) (rfl : _ = 1)).mono'
      (Pre' := fun c => KSerPre w enc lenR hb H R (.opt t) v π acc mBits c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True)
      (fun _ _ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)])
      (fun _ _ _ q => q) le_rfl
    have hSetPre : ∀ c, KSerPre w enc lenR hb H R (.opt t) v π acc mBits c →
        c.data.regs rX = navFrom c.data.mem R π →
        KSerPre w enc lenR hb H R (.opt t) v π acc mBits (execs [RAMInstr.const rD 0] c) ∧
        (execs [RAMInstr.const rD 0] c).data.regs rX = navFrom c.data.mem R π ∧
        (execs [RAMInstr.const rD 0] c).data.regs rD = 0 := fun c hc' hX => by
      have hneL : lenR ≠ rD := lenR_ne h13 (by decide)
      exact ⟨⟨⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
        by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
        by simp [exec, hX], by simp [exec]⟩
    cases v with
    | none =>
        obtain ⟨g0, h0⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 false acc _ hT
        have hI := det_ite_true (.eq rX rD)
          (Pre := fun c => KSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
            c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rD = 0)
          hbr hj (DetB.len_eq (h0.mono' (fun _ h => h) (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq) le_rfl) (hTLen _).symm)
          (fun _ _ ⟨hc', hX, hD0⟩ => by have hrep : navFrom _ R π = 0 := hc'.repr; simp [condHolds, hX, hD0, hrep])
          (fun _ _ ⟨hc', _⟩ => kWrPre_goto _ hc'.wrPre)
        have hZI' : DetB (spec := spec) w M p (o + (navCodeK π).length) (1 + ((20 + A.len) + 2 + 20))
            (fun c => KSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
            _ (KWrPost lvl w lenR acc [false]) 23 :=
          DetB.len_eq ((det_seq hSetZ hI fun c _ ⟨hc', hX⟩ _ => hSetPre c hc' hX).mono' (fun _ h => h)
            (fun _ _ _ hq => by
              obtain ⟨hl, hm, hr⟩ := kWrPost_data (goto_data _ _).symm rfl hq.2
              exact ⟨hl, by simpa [exec] using hm, fun i hi => by rw [hr i hi]; simp [exec, set_regs, hi.2.2.1]⟩)
            (by simp)) (by simp [wrConstK_length, A.code_length])
        exact ⟨_, det_after_navK h13 hnav hZI'⟩
    | some a =>
        obtain ⟨g12, h12⟩ := kserTagStep (spec := spec) (t := .opt t) (hb := hb) (H := H) (R := R) (v := some a)
          h13 true false A hE (fun ⟨_, _, hxH, hr⟩ => ⟨by simp; omega, by simpa [navFrom] using hr⟩)
        have hI := det_ite_false (.eq rX rD)
          (Pre := fun c => KSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
            c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rD = 0)
          hbr hj (DetB.len_eq h12 (hELen _).symm)
          (fun _ _ ⟨hc', hX, hD0⟩ => by
            have hpos : 0 < navFrom _ R π := hc'.repr.1
            simp only [condHolds, decide_eq_false_iff_not, hX, hD0]; bound_solve)
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        have hZI' : DetB (spec := spec) w M p (o + (navCodeK π).length) (1 + ((20 + A.len) + 2 + 20))
            (fun c => KSerPre w enc lenR hb H R (.opt t) (some a) π acc
              (1 + (A.bits a).length) c ∧ c.data.regs rX = navFrom c.data.mem R π)
            _ (KWrPost lvl w lenR acc (true :: A.bits a)) (23 + A.time a) :=
          DetB.len_eq ((det_seq hSetZ hI fun c _ ⟨hc', hX⟩ _ => hSetPre c hc' hX).mono' (fun _ h => h)
            (fun _ _ _ hq => by
              obtain ⟨hl, hm, hr⟩ := kWrPost_data (goto_data _ _).symm (goto_data _ _) hq.2
              exact ⟨hl, by simpa [exec] using hm, fun i hi => by rw [hr i hi]; simp [exec, set_regs, hi.2.2.1]⟩)
            (by list_solve)) (by simp [wrConstK_length, A.code_length])
        exact ⟨_, (det_after_navK h13 hnav hZI').mono'
          (fun _ h => h.mono (by list_solve)) (fun _ _ _ hq => hq) (by dsimp only; bound_solve)⟩

/-- `Sum` combinator at any clobber level `lvl`. -/
@[expose] def kserSum {lvl : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : KSerI lvl w enc lenR t (π ++ [true])) (B : KSerI lvl w enc lenR u (π ++ [true])) :
    KSerI lvl w enc lenR (.sum t u) π where
  code o :=
    navCodeK π ++ ([.load rT rX, .const rD 0] ++ iteC (.eq rT rD) (o + (navCodeK π).length + 2)
        (fun o' => wrConstK w lenR true o' ++ B.code (o' + 20))
        (fun o' => wrConstK w lenR false o' ++ A.code (o' + 20)))
  len := (navCodeK π).length + (2 + ((20 + B.len) + 2 + (20 + A.len)))
  code_length _ := by simp [iteC, wrConstK_length, A.code_length, B.code_length]; bound_solve
  qfree _ := (qfree_navCodeK π).append ((qfree_lit rfl).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConstK w lenR true _).append (B.qfree _))
    (fun _ => (qfree_wrConstK w lenR false _).append (A.qfree _))))
  bits
    | .inl a => false :: A.bits a
    | .inr b => true :: B.bits b
  time
    | .inl a => (navCodeK π).length + 24 + A.time a
    | .inr b => (navCodeK π).length + 24 + B.time b
  bits_le_time
    | .inl a => by have := A.bits_le_time a; list_solve
    | .inr b => by have := B.bits_le_time b; list_solve
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hL, hite⟩ := blockAt_app
      (show BlockAt p (o + (navCodeK π).length) ([RAMInstr.load rT rX, .const rD 0] ++
          iteC (.eq rT rD) (o + (navCodeK π).length + 2) (fun o' => wrConstK w lenR true o' ++ B.code (o' + 20))
            (fun o' => wrConstK w lenR false o' ++ A.code (o' + 20))) from hrest) rfl
    rw [Nat.add_assoc] at hite
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    have hELen : ∀ o', (wrConstK w lenR true o' ++ B.code (o' + 20)).length = 20 + B.len := fun _ => by
      simp [wrConstK_length, B.code_length]
    have hTLen : ∀ o', (wrConstK w lenR false o' ++ A.code (o' + 20)).length = 20 + A.len := fun _ => by
      simp [wrConstK_length, A.code_length]
    set mBits : Nat := match v with | .inl a => 1 + (A.bits a).length | .inr b => 1 + (B.bits b).length
    have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rT rX, .const rD 0] _ hL) (rfl : _ = 2)).mono'
      (Pre' := fun c => KSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True)
      (fun _ _ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)])
      (fun _ _ _ q => q) le_rfl
    have hLoadPre : ∀ c, KSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
        c.data.regs rX = navFrom c.data.mem R π →
        KSerPre w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX, .const rD 0] c) ∧
        (execs [RAMInstr.load rT rX, .const rD 0] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧
        (execs [RAMInstr.load rT rX, .const rD 0] c).data.regs rD = 0 := fun c hc' hX => by
      have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
      have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
      exact ⟨⟨⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hLT, hLD, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
        by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
        by simp [exec, hX], by simp [exec]⟩
    cases v with
    | inl a =>
        obtain ⟨g12, h12⟩ := kserTagStep (spec := spec) (t := .sum t u) (hb := hb) (H := H) (R := R) (v := .inl a)
          h13 false true A hT (fun ⟨_, _, hxH, _, hr⟩ => ⟨by simp; omega, by simpa [navFrom] using hr⟩)
        have hI := det_ite_true (.eq rT rD)
          (Pre := fun c => KSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (1 + (A.bits a).length) c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧ c.data.regs rD = 0)
          hbr hj (DetB.len_eq h12 (hTLen _).symm)
          (fun _ _ ⟨hc', hT0, hD0⟩ => by have htag : _ = 0 := hc'.repr.2.2.2.1; simp [condHolds, hT0, hD0, htag])
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        have hLI' : DetB (spec := spec) w M p (o + (navCodeK π).length) (2 + ((20 + B.len) + 2 + (20 + A.len)))
            (fun c => KSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc
              (1 + (A.bits a).length) c ∧ c.data.regs rX = navFrom c.data.mem R π)
            _ (KWrPost lvl w lenR acc (false :: A.bits a)) (24 + A.time a) :=
          DetB.len_eq ((det_seq hLoad hI fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX).mono' (fun _ h => h)
            (fun _ _ _ hq => by
              obtain ⟨hl, hm, hr⟩ := kWrPost_data (goto_data _ _).symm rfl hq.2
              exact ⟨hl, by simpa [exec] using hm, fun i hi => by rw [hr i hi]; simp [exec, set_regs, hi.2.1, hi.2.2.1]⟩)
            (by list_solve)) (by simp [wrConstK_length, A.code_length, B.code_length])
        exact ⟨_, (det_after_navK h13 hnav hLI').mono'
          (fun _ h => h.mono (by list_solve)) (fun _ _ _ hq => hq) (by dsimp only; bound_solve)⟩
    | inr b =>
        obtain ⟨g12, h12⟩ := kserTagStep (spec := spec) (t := .sum t u) (hb := hb) (H := H) (R := R) (v := .inr b)
          h13 true true B hE (fun ⟨_, _, hxH, _, hr⟩ => ⟨by simp; omega, by simpa [navFrom] using hr⟩)
        have hI := det_ite_false (.eq rT rD)
          (Pre := fun c => KSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (1 + (B.bits b).length) c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧ c.data.regs rD = 0)
          hbr hj (DetB.len_eq h12 (hELen _).symm)
          (fun _ _ ⟨hc', hT0, hD0⟩ => by have htag : _ = 1 := hc'.repr.2.2.2.1; simp [condHolds, hT0, hD0, htag])
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        have hLI' : DetB (spec := spec) w M p (o + (navCodeK π).length) (2 + ((20 + B.len) + 2 + (20 + A.len)))
            (fun c => KSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc
              (1 + (B.bits b).length) c ∧ c.data.regs rX = navFrom c.data.mem R π)
            _ (KWrPost lvl w lenR acc (true :: B.bits b)) (24 + B.time b) :=
          DetB.len_eq ((det_seq hLoad hI fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX).mono' (fun _ h => h)
            (fun _ _ _ hq => by
              obtain ⟨hl, hm, hr⟩ := kWrPost_data (goto_data _ _).symm (goto_data _ _) hq.2
              exact ⟨hl, by simpa [exec] using hm, fun i hi => by rw [hr i hi]; simp [exec, set_regs, hi.2.1, hi.2.2.1]⟩)
            (by list_solve)) (by simp [wrConstK_length, A.code_length, B.code_length])
        exact ⟨_, (det_after_navK h13 hnav hLI').mono'
          (fun _ h => h.mono (by list_solve)) (fun _ _ _ hq => hq) (by dsimp only; bound_solve)⟩

/-! ### Generic list combinator (`kserListGen` → `kserListInner` at `lvl 1`, `kserListOuter` at `lvl 2`) -/

/-- Encoded bit sequence of a list under element bit function `eb`. -/
@[expose] def kListBits {α : Type} (eb : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: l => true :: (eb a ++ kListBits eb l)

/-- Additive step budget of the list loop over `l` under element step function `et`. -/
@[expose] def kListLoopT {α : Type} (et : α → Nat) : List α → Nat
  | [] => 1
  | a :: l => (et a + 27) + kListLoopT et l

theorem kListBits_eq_flatMap {α : Type} (eb : α → List Bool) :
    ∀ l : List α, kListBits eb l = (l.flatMap fun a => true :: eb a) ++ [false]
  | [] => rfl
  | a :: l => by
      simp only [kListBits, List.flatMap_cons, List.cons_append, List.append_assoc]
      rw [kListBits_eq_flatMap eb l]

theorem kListBits_eq_encode {α : Type} [BitCodec α] (eb : α → List Bool) (h : ∀ a, eb a = BitCodec.encode a) :
    ∀ l : List α, kListBits eb l = BitCodec.encode l
  | [] => rfl
  | a :: l => by
      change true :: (eb a ++ kListBits eb l) = true :: (BitCodec.encode a ++ BitCodec.encode l)
      rw [h a, kListBits_eq_encode eb h l]

theorem kListBits_le_loopT {α : Type} (eb : α → List Bool) (et : α → Nat) (hle : ∀ a, (eb a).length ≤ et a) :
    ∀ l : List α, (kListBits eb l).length ≤ kListLoopT et l + 19
  | [] => by simp [kListBits, kListLoopT]
  | a :: l => by
      have h1 := hle a; have ih := kListBits_le_loopT eb et hle l
      simp only [kListBits, kListLoopT]; list_solve

theorem kListLoopT_linear {α : Type} (eb : α → List Bool) (et : α → Nat) (C D : Nat)
    (hle : ∀ a, et a ≤ C * (eb a).length + D) :
    ∀ l : List α, kListLoopT et l ≤ (C + D + 27) * (kListBits eb l).length + 1
  | [] => by simp [kListBits, kListLoopT]
  | a :: l => by
      have h1 := hle a; have ih := kListLoopT_linear eb et C D hle l
      have hmul : C * (eb a).length ≤ (C + D + 27) * (eb a).length := Nat.mul_le_mul_right _ (by bound_solve)
      simp only [kListBits, kListLoopT, List.length_cons, List.length_append, Nat.mul_add, Nat.mul_one]
      bound_solve

/-- Loop body of `kserListGen`: emits `true`, runs `E` at `[false]` from `rR = curCell`, then
advances `rR := mem[rR + 1]`, decrements `sRem`, and resets `rSB := 0`. -/
@[expose] def listBodyK {lvlIn : Nat} {t : Ty S} (w : Nat) (lenR sRem : Fin numRegs)
    (E : KSerI lvlIn w enc lenR t [false]) (o' : Nat) : List (RAMInstr numRegs) :=
  wrConstK w lenR true o' ++
    (E.code (o' + 20) ++ [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0])

theorem listBodyK_length {lvlIn : Nat} {t : Ty S} (w : Nat) (lenR sRem : Fin numRegs)
    (E : KSerI lvlIn w enc lenR t [false]) (o' : Nat) : (listBodyK w lenR sRem E o').length = E.len + 25 := by
  simp [listBodyK, wrConstK_length, E.code_length]; omega

theorem qfree_listBodyK {lvlIn : Nat} {t : Ty S} (w : Nat) (lenR sRem : Fin numRegs)
    (E : KSerI lvlIn w enc lenR t [false]) (o' : Nat) : QFree (listBodyK w lenR sRem E o') :=
  (qfree_wrConstK w lenR true o').append ((E.qfree (o' + 20)).append (qfree_lit rfl))

/-- Full instruction list of `kserListGen`. -/
@[expose] def listCodeK {lvlIn : Nat} {t : Ty S} (w : Nat) (lenR sR sRem : Fin numRegs)
    (E : KSerI lvlIn w enc lenR t [false]) (π : List Bool) (o : Nat) : List (RAMInstr numRegs) :=
  let o1 := o + (navCodeK π).length
  navCodeK π ++
    ([.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0] ++
      (loopC (.eq sRem rSB) (o1 + 6) (listBodyK w lenR sRem E) ++
        (wrConstK w lenR false (o1 + 6 + (E.len + 27)) ++ [.copy rR sR])))

theorem listCodeK_length {lvlIn : Nat} {t : Ty S} (w : Nat) (lenR sR sRem : Fin numRegs)
    (E : KSerI lvlIn w enc lenR t [false]) (π : List Bool) (o : Nat) :
    (listCodeK w lenR sR sRem E π o).length = (navCodeK π).length + E.len + 54 := by
  simp [listCodeK, listBodyK_length, wrConstK_length]; omega

theorem qfree_listCodeK {lvlIn : Nat} {t : Ty S} (w : Nat) (lenR sR sRem : Fin numRegs)
    (E : KSerI lvlIn w enc lenR t [false]) (π : List Bool) (o : Nat) : QFree (listCodeK w lenR sR sRem E π o) :=
  (qfree_navCodeK π).append ((qfree_lit rfl).append
    (QFree.cons rfl ((qfree_listBodyK w lenR sRem E _).append (qfree_lit rfl)) |>.append
      ((qfree_wrConstK w lenR false _).append (qfree_lit rfl))))

private theorem cellPtr_step (mem : Nat → Nat) : ∀ (k p : Nat), mem (cellPtr mem p k + 1) = cellPtr mem p (k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_step mem k (mem (p + 1))

/-- Parameterized `.list t` combinator saving caller `rR` in `sR` and loop counter in `sRem`. -/
@[expose] def kserListGen {lvlIn lvlOut : Nat} (_hlvl : lvlIn ≤ lvlOut)
    (sR sRem : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (hsR_keep : KKeep lvlIn lenR sR) (hsRem_keep : KKeep lvlIn lenR sRem) (hs_ne : sR ≠ sRem)
    (hsR_disj : sR ≠ rR ∧ sR ≠ rC ∧ sR ≠ rX ∧ sR ≠ rT ∧ sR ≠ rD ∧ sR ≠ rN ∧ sR ≠ rSB ∧ sR ≠ lenR)
    (hsRem_disj : sRem ≠ rR ∧ sRem ≠ rC ∧ sRem ≠ rX ∧ sRem ≠ rT ∧ sRem ≠ rD ∧ sRem ≠ rN ∧ sRem ≠ rSB ∧ sRem ≠ lenR)
    (hOut : ∀ i, KKeep lvlOut lenR i → KKeep lvlIn lenR i ∧ i ≠ sR ∧ i ≠ sRem)
    {t : Ty S} (E : KSerI lvlIn w enc lenR t [false]) (π : List Bool) : KSerI lvlOut w enc lenR (.list t) π where
  code := listCodeK w lenR sR sRem E π
  len := (navCodeK π).length + E.len + 54
  code_length := listCodeK_length w lenR sR sRem E π
  qfree := qfree_listCodeK w lenR sR sRem E π
  bits l := kListBits E.bits l
  time l := (navCodeK π).length + 6 + kListLoopT E.time l + 21
  bits_le_time l := by
    have := kListBits_le_loopT E.bits E.time E.bits_le_time l
    omega
  ok {ι spec _ _} M p o hb H R l acc hc := by
    obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
    set o1 := o + (navCodeK π).length
    obtain ⟨hsetup, hrest1⟩ := blockAt_app
      (show BlockAt p o1
        ([.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0] ++
          (loopC (.eq sRem rSB) (o1 + 6) (listBodyK w lenR sRem E) ++
            (wrConstK w lenR false (o1 + 6 + (E.len + 27)) ++ [.copy rR sR]))) from hrest0)
      (rfl : ([RAMInstr.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD,
        .load rR rX, .const rSB 0]).length = 6)
    simp only [List.length_cons, List.length_nil] at hrest1
    obtain ⟨hloop, hepi⟩ := blockAt_app hrest1
      (by
        simp [listBodyK_length] :
        (loopC (.eq sRem rSB) (o1 + 6) (listBodyK w lenR sRem E)).length = E.len + 27)
    obtain ⟨hfalse, hrestR⟩ := blockAt_app hepi (wrConstK_length w lenR false (o1 + 6 + (E.len + 27)))
    obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
    rw [listBodyK_length] at hbr hj
    -- Parameterize by initial `(m0, r0)` after `navCodeK π`
    have hAfterNav : ∃ gAfter, DetB (spec := spec) w M p o1 (E.len + 54)
        (fun c => KSerPre w enc lenR hb H R (.list t) l π acc (kListBits E.bits l).length c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        gAfter (KWrPost lvlOut w lenR acc (kListBits E.bits l))
        (6 + kListLoopT E.time l + 21) := by
      refine det_param _ (fun c => (c.data.mem, c.data.regs))
        (fun a c => (KSerPre w enc lenR hb H R (.list t) l π acc (kListBits E.bits l).length c ∧
          c.data.regs rX = navFrom c.data.mem R π) ∧ (c.data.mem, c.data.regs) = a) _
        (fun c hc' => ⟨hc', rfl⟩) ?_
      rintro ⟨m0, r0⟩
      let x := navFrom m0 R π
      let doneBits : Nat → List Bool := fun k => (l.take k).flatMap fun a => true :: E.bits a
      let remBits : Nat → List Bool := fun k => ((l.drop k).flatMap fun a => true :: E.bits a) ++ [false]
      have hBitsSplit : ∀ k ≤ l.length, doneBits k ++ remBits k = kListBits E.bits l := by
        intro k _
        rw [kListBits_eq_flatMap, ← List.append_assoc, ← List.flatMap_append, List.take_append_drop]
      let LInv : Nat → RAMCfg numRegs → Prop := fun j c =>
        j ≤ l.length ∧
        0 < x ∧ hb ≤ x ∧ x + 2 ≤ H ∧ m0 x = l.length ∧ Fits w l.length ∧
        H ≤ r0 rC ∧ r0 rR = R ∧
        (∀ k (hk : k < l.length), hb ≤ cellPtr m0 (m0 (x + 1)) k ∧ cellPtr m0 (m0 (x + 1)) k + 2 ≤ H ∧
          Repr w enc hb H m0 t (l.get ⟨k, hk⟩) (m0 (cellPtr m0 (m0 (x + 1)) k))) ∧
        c.data.regs sR = R ∧
        c.data.regs sRem = j ∧
        c.data.regs rSB = 0 ∧
        c.data.regs rR = cellPtr m0 (m0 (x + 1)) (l.length - j) ∧
        KWrPre w lenR (acc ++ doneBits (l.length - j)) (remBits (l.length - j)).length c ∧
        c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ doneBits (l.length - j))) ∧
        (∀ i, KKeep lvlOut lenR i → i ≠ rR → c.data.regs i = r0 i)
      -- Body block decomposition
      set qb := o1 + 6 + 1
      obtain ⟨hbT, hbRest1⟩ := blockAt_app hbody (wrConstK_length w lenR true qb)
      obtain ⟨hbE, hbAdv⟩ := blockAt_app hbRest1 (E.code_length (qb + 20))
      -- Per-`j` body witness & spec via Classical choice
      have hBodyEx : ∀ j, ∃ gBj, ∃ tBj, (∀ (hj : j < l.length), tBj = E.time l[l.length - (j + 1)] + 25) ∧
          (¬ j < l.length → tBj = 0) ∧
          DetB (spec := spec) w M p qb (E.len + 25)
            (LInv (j + 1)) gBj (fun _ c' => LInv j c') tBj := by
        intro j
        by_cases hjlt : j < l.length
        · have hklt : l.length - (j + 1) < l.length := by omega
          set k := l.length - (j + 1)
          let elem := l[k]
          obtain ⟨gT, hT1⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 true
            (acc ++ doneBits k) qb hbT
          obtain ⟨gE, hE1⟩ := E.ok (spec := spec) M p (qb + 20) hb H
            (cellPtr m0 (m0 (x + 1)) k) elem ((acc ++ doneBits k) ++ [true]) hbE
          have hbAdv' : BlockAt p (qb + (20 + E.len))
              [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0] :=
            (show qb + 20 + E.len = qb + (20 + E.len) by omega) ▸ hbAdv
          have hAdv := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
            [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0]
            (qb + (20 + E.len)) hbAdv') (rfl : _ = 5)
          have hRemSplit : remBits k = true :: (E.bits elem ++ remBits (k + 1)) := by
            have hd : l.drop k = elem :: l.drop (k + 1) := List.drop_eq_getElem_cons hklt
            simp [remBits, hd, List.flatMap_cons, List.append_assoc]
          have hDoneNext : doneBits (k + 1) = doneBits k ++ (true :: E.bits elem) := by
            dsimp only [doneBits, elem]
            rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList, List.flatMap_append]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have s1 := det_seq (hT1.mono' (Pre' := LInv (j + 1))
            (Q' := fun c c' => LInv (j + 1) c ∧ KWrPost 0 w lenR (acc ++ doneBits k) [true] c c')
            (fun _ hI => kWrPre_mono hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hRemSplit]; simp))
            (fun c _ hI hq => ⟨hI, hq⟩) le_rfl) hE1
            (fun c _ hI ⟨_, hqT⟩ => by
              obtain ⟨_, _, _, _, _, _, hHC0, _, hCells, _, _, _, hRcur, hWpre, hMcur, hFr⟩ := hI
              have hrC0 : c.data.regs rC = r0 rC := hFr rC (kKeep_rC h13) (by decide)
              have hrR1 : (gT c).data.regs rR = cellPtr m0 (m0 (x + 1)) k :=
                (hqT.2.2 rR (kKeep_rR h13)).trans hRcur
              have hrC1 : (gT c).data.regs rC = r0 rC := (hqT.2.2 rC (kKeep_rC h13)).trans hrC0
              have hm1 : ∀ a < H, (gT c).data.mem a = m0 a := by
                intro a ha
                rw [hqT.2.1, hrC0, hMcur, writeWords_below _ _ _ (by omega), writeWords_below _ _ _ (by omega)]
              obtain ⟨_, hcur2, hrepK⟩ := hCells k hklt
              have hag : AgreeOn hb H m0 (gT c).data.mem := fun a _ ha => hm1 a ha
              refine ⟨kWrPre_after_post h13 (kWrPre_mono hWpre (by rw [hRemSplit]; simp; omega)) hqT,
                hrR1, hrC1 ▸ hHC0, ⟨by simp; omega, trivial⟩, ?_⟩
              change Repr w enc hb H (gT c).data.mem t elem ((gT c).data.mem (cellPtr m0 (m0 (x + 1)) k))
              rw [hm1 _ (by omega)]
              exact Repr_stable (w := w) (enc := enc) hag t elem _ (by simpa [elem] using hrepK))
          have s2 := det_seq s1 hAdv (fun c _ _ ⟨⟨hI, hqT⟩, hqE⟩ => by
            obtain ⟨_, _, _, _, _, hfL, hHC0, _, hCells, _, hRem, _, hRcur, hWpre, _, hFr⟩ := hI
            obtain ⟨_, hcur2, _⟩ := hCells k hklt
            set d2 := gE (gT c)
            have hrR2 : d2.data.regs rR = cellPtr m0 (m0 (x + 1)) k :=
              (hqE.2.2 rR (kKeep_rR h13)).trans ((hqT.2.2 rR (kKeep_rR h13)).trans hRcur)
            have hsRem2 : d2.data.regs sRem = j + 1 :=
              (hqE.2.2 sRem hsRem_keep).trans
                ((hqT.2.2 sRem (kKeep_anti (Nat.zero_le lvlIn) hsRem_keep)).trans hRem)
            have h1w : Fits w 1 := fits_one hWpre.wpos
            have h0w : Fits w 0 := fits_of_le_w (Nat.zero_le w)
            have hrC0 : c.data.regs rC = r0 rC := hFr rC (kKeep_rC h13) (by decide)
            have hcur1 : Fits w (cellPtr m0 (m0 (x + 1)) k + 1) := fits_mono hWpre.fit (by omega)
            have hjF : Fits w j := fits_mono hfL (by omega)
            simp only [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne hsRem_disj.1, Function.update_of_ne hsRem_disj.2.2.2.2.1,
              Function.update_of_ne (by decide : rR ≠ rD),
              Function.update_of_ne (by decide : rD ≠ rR), hrR2, hsRem2, Nat.add_sub_cancel,
              h1w, h0w, hcur1, hjF, and_self])
          refine ⟨_, E.time elem + 25, fun _ => rfl, fun h => absurd hjlt h,
            DetB.len_eq (s2.mono' (fun _ h => h) (fun c _ _ ⟨⟨⟨hI, hqT⟩, hqE⟩, _⟩ => ?_)
              (by simp only [List.length_cons, List.length_nil]; omega)) (by omega)⟩
          obtain ⟨_, hx0, hxhb, hxH, hm0x, hfL, hHC0, hr0R, hCells, hsR0, hsRem0, _, hRcur,
            hWpre, hMcur, hFr⟩ := hI
          obtain ⟨_, hcur2, _⟩ := hCells k hklt
          have hrC0 : c.data.regs rC = r0 rC := hFr rC (kKeep_rC h13) (by decide)
          set d1 := gT c
          set d2 := gE d1
          have hrC1 : d1.data.regs rC = r0 rC := (hqT.2.2 rC (kKeep_rC h13)).trans hrC0
          have hrC2 : d2.data.regs rC = r0 rC := (hqE.2.2 rC (kKeep_rC h13)).trans hrC1
          have hrR2 : d2.data.regs rR = cellPtr m0 (m0 (x + 1)) k :=
            (hqE.2.2 rR (kKeep_rR h13)).trans ((hqT.2.2 rR (kKeep_rR h13)).trans hRcur)
          have hsR2 : d2.data.regs sR = R :=
            (hqE.2.2 sR hsR_keep).trans ((hqT.2.2 sR (kKeep_anti (Nat.zero_le lvlIn) hsR_keep)).trans hsR0)
          have hsRem2 : d2.data.regs sRem = j + 1 :=
            (hqE.2.2 sRem hsRem_keep).trans
              ((hqT.2.2 sRem (kKeep_anti (Nat.zero_le lvlIn) hsRem_keep)).trans hsRem0)
          have hMem2 : d2.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ doneBits (k + 1))) := by
            rw [hqE.2.1, hrC1, hqT.2.1, hrC0, hMcur]
            dsimp only [k]
            have hSub1 : (acc ++ doneBits (l.length - (j + 1))).length ≤
                ((acc ++ doneBits (l.length - (j + 1))) ++ [true]).length := by simp
            have hSub2 : ((acc ++ doneBits (l.length - (j + 1))) ++ [true]).length ≤
                (((acc ++ doneBits (l.length - (j + 1))) ++ [true]) ++ E.bits elem).length := by
              simp
            rw [writeWords_writeWords_le _ _ (packBits_length_mono hWpre.wpos hSub2),
              writeWords_writeWords_le _ _ (packBits_length_mono hWpre.wpos (le_trans hSub1 hSub2))]
            have heqB : ((acc ++ doneBits k) ++ [true]) ++ E.bits elem = acc ++ doneBits (k + 1) := by
              rw [hDoneNext]; simp [List.append_assoc]
            exact congrArg (writeWords m0 (r0 rC) ∘ packBits w) heqB
          have hNextCell : d2.data.mem (cellPtr m0 (m0 (x + 1)) k + 1) = cellPtr m0 (m0 (x + 1)) (k + 1) := by
            rw [hMem2, writeWords_below _ _ _ (by omega)]
            exact cellPtr_step m0 k (m0 (x + 1))
          set d3 := execs [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0] d2
          have hk1 : l.length - j = k + 1 := by omega
          refine ⟨by omega, hx0, hxhb, hxH, hm0x, hfL, hHC0, hr0R, hCells, ?_, ?_, ?_, ?_,
            ?_, ?_, fun i hi hiR => ?_⟩
          · simp [d3, exec, set_regs, hsR_disj.2.2.2.2.1, hsR_disj.1, hs_ne, hsR_disj.2.2.2.2.2.2.1, hsR2]
          · simp [d3, exec, set_regs, RAMBinOp.eval, hsRem_disj.2.2.2.2.1, hsRem_disj.1,
              hsRem_disj.2.2.2.2.2.2.1, hsRem2]
          · simp [d3, exec, set_regs]
          · rw [hk1]
            simp [d3, exec, set_regs, RAMBinOp.eval, hsRem_disj.1.symm, hrR2, hNextCell]
          · rw [hk1]
            have hL3 : d3.data.regs lenR = (acc ++ doneBits (k + 1)).length := by
              have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
              have hLR : lenR ≠ rR := lenR_ne h13 (by decide)
              have hLSB : lenR ≠ rSB := lenR_ne h13 (by decide)
              have hEq3 : d3.data.regs lenR = d2.data.regs lenR := by
                simp [d3, exec, set_regs, hLD, hLR, hsRem_disj.2.2.2.2.2.2.2.symm, hLSB]
              rw [hEq3, hqE.1, hDoneNext]
              simp [List.append_assoc]
            have hC3 : d3.data.regs rC = r0 rC := by simp [d3, exec, set_regs, hsRem_disj.2.1.symm, hrC2]
            have hM3 : d3.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ doneBits (k + 1))) := by
              simpa [d3, exec] using hMem2
            refine ⟨hWpre.wpos, ?_, hL3, ?_⟩
            · rw [hM3, hC3]; exact wordsAt_writeWords _ _ _
            · rw [hC3]
              have hSum : (acc ++ doneBits (k + 1)).length + (remBits (k + 1)).length =
                  (acc ++ doneBits (l.length - (j + 1))).length +
                    (remBits (l.length - (j + 1))).length := by
                change (acc ++ doneBits (k + 1)).length + (remBits (k + 1)).length =
                  (acc ++ doneBits k).length + (remBits k).length
                rw [hDoneNext, hRemSplit]; simp [List.length_append]; omega
              rw [Nat.add_assoc, hSum, ← Nat.add_assoc, ← hrC0]; exact hWpre.fit
          · rw [hk1]; simpa [d3, exec] using hMem2
          · obtain ⟨hiIn, hiSR, hiSRem⟩ := hOut i hi
            have hiD : i ≠ rD := hi.2.2.1
            have hiSB : i ≠ rSB := hi.2.2.2.2.1
            have h32 : d3.data.regs i = d2.data.regs i := by simp [d3, exec, hiD, hiR, hiSRem, hiSB]
            rw [h32, hqE.2.2 i hiIn, hqT.2.2 i (kKeep_anti (Nat.zero_le lvlIn) hiIn), hFr i hi hiR]
        · refine ⟨id, 0, fun h => absurd h hjlt, fun _ => rfl, ?_⟩
          exact (det_vac (spec := spec) (w := w) (M := M) (p := p) _ (E.len + 25) 0 id
            (fun _ c' => LInv j c')).mono'
            (fun _ hI => absurd (Nat.lt_of_succ_le hI.1) hjlt)
            (fun _ _ hI _ => absurd (Nat.lt_of_succ_le hI.1) hjlt) le_rfl
      choose gBj tBj htBj_lt htBj_ge hBj using hBodyEx
      have hLoop := det_loop_sum (spec := spec) (w := w) (M := M) (p := p)
        (o := o1 + 6) (lb := E.len + 25) (.eq sRem rSB) LInv
        hbr hj
        (fun _ _ pc' hI => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13', h14, h15, h16⟩ := hI
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13', kWrPre_goto pc' h14, h15, h16⟩)
        (fun _ _ hI => by simp [condHolds, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1])
        (fun _ _ _ hI => by
          simp [condHolds, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1])
        hBj l.length
      have hLoopTime : loopTSum tBj l.length = kListLoopT E.time l := by
        have hdrop : ∀ j ≤ l.length, loopTSum tBj j = kListLoopT E.time (l.drop (l.length - j)) := by
          intro j hjle
          induction j with
          | zero => simp [loopTSum, kListLoopT]
          | succ j ih =>
              have hjlt : j < l.length := Nat.lt_of_succ_le hjle
              have hklt : l.length - (j + 1) < l.length := by omega
              have hd : l.drop (l.length - (j + 1)) = l[l.length - (j + 1)] :: l.drop (l.length - j) := by
                rw [show l.length - j = (l.length - (j + 1)) + 1 by omega]
                exact List.drop_eq_getElem_cons hklt
              rw [loopTSum, htBj_lt j hjlt, ih (by omega), hd, kListLoopT]
        simpa using hdrop l.length le_rfl
      -- Setup (`6` instrs)
      have hSet := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0]
        o1 hsetup) (rfl : _ = 6)).mono'
        (Pre' := fun c => (KSerPre w enc lenR hb H R (.list t) l π acc (kListBits E.bits l).length c ∧
          c.data.regs rX = navFrom c.data.mem R π) ∧ (c.data.mem, c.data.regs) = (m0, r0))
        (Q' := fun _ _ => True)
        (fun c ⟨⟨hc', hX⟩, hpar⟩ => by
          cases hpar
          obtain ⟨_, _, hxH, _⟩ := hc'.repr
          have h1w : Fits w 1 := fits_one hc'.wrPre.wpos
          have h0w : Fits w 0 := fits_of_le_w (Nat.zero_le w)
          have hx1 : Fits w (navFrom c.data.mem R π + 1) := fits_mono hc'.fitsH (by omega)
          simp [SafeAll, Safe, exec, RAMBinOp.eval, hsR_disj.2.2.1.symm, hsRem_disj.2.2.1.symm, hX, h1w, h0w, hx1])
        (fun _ _ _ q => q) le_rfl
      have hSL := det_seq hSet hLoop (fun c _ ⟨⟨hc', hX⟩, hpar⟩ _ => by
        cases hpar
        obtain ⟨hx0, hxhb, hxH, hm0x, hfL, hCells⟩ := hc'.repr
        set cs := execs [.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0] c
        have hLC : cs.data.regs lenR = acc.length := by
          have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
          have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
          have hLR : lenR ≠ rR := lenR_ne h13 (by decide)
          have hLSB : lenR ≠ rSB := lenR_ne h13 (by decide)
          simp [cs, exec, hsR_disj.2.2.2.2.2.2.2.symm, hsRem_disj.2.2.2.2.2.2.2.symm,
            hLD, hLX, hLR, hLSB, hc'.wrPre.len]
        have hCC : cs.data.regs rC = c.data.regs rC := by simp [cs, exec, hsR_disj.2.1.symm, hsRem_disj.2.1.symm]
        refine ⟨le_rfl, hx0, hxhb, hxH, hm0x, hfL, hc'.hpLeC, hc'.root, hCells, ?_, ?_,
          by simp [cs, exec], ?_, ?_, ?_, fun i hi hiR => ?_⟩
        · simp [cs, exec, set_regs, hs_ne, hsR_disj.2.2.2.2.1,
            hsR_disj.2.2.1, hsR_disj.1, hsR_disj.2.2.2.2.2.2.1, hc'.root]
        · simp [cs, exec, set_regs, hsRem_disj.2.2.2.2.1, hsRem_disj.2.2.1,
            hsRem_disj.1, hsRem_disj.2.2.2.2.2.2.1, hsR_disj.2.2.1.symm, hX, hm0x]
        · simp [cs, exec, set_regs, RAMBinOp.eval, hsR_disj.2.2.1.symm, hsRem_disj.2.2.1.symm, hX, cellPtr, x]
        · simp only [Nat.sub_self, doneBits, List.take_zero, List.flatMap_nil, List.append_nil,
            remBits, List.drop_zero, ← kListBits_eq_flatMap]
          have hmCS : cs.data.mem = c.data.mem := by simp [cs, exec]
          exact ⟨hc'.wrPre.wpos, by rw [hmCS, hCC]; exact hc'.wrPre.words, hLC, by rw [hCC]; exact hc'.wrPre.fit⟩
        · simp only [Nat.sub_self, doneBits, List.take_zero, List.flatMap_nil, List.append_nil]
          simpa [cs, exec] using (writeWords_self hc'.wrPre.words).symm
        · obtain ⟨_, hiSR, hiSRem⟩ := hOut i hi
          simp [cs, exec, set_regs, hiSR, hiSRem, hi.2.2.1, hi.1, hiR, hi.2.2.2.2.1])
      -- Epilogue: `wrConstK w lenR false` + `[.copy rR sR]`
      have hfalse' : BlockAt p (o1 + (6 + (E.len + 27))) (wrConstK w lenR false (o1 + (6 + (E.len + 27)))) := by
        simpa [Nat.add_assoc] using hfalse
      have hrestR' : BlockAt p (o1 + ((6 + (E.len + 27)) + 20)) [RAMInstr.copy rR sR] := by
        simpa [Nat.add_assoc] using hrestR
      obtain ⟨gF, hF⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
        (acc ++ doneBits l.length) (o1 + (6 + (E.len + 27))) hfalse'
      have hRestR := DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.copy rR sR] (o1 + ((6 + (E.len + 27)) + 20)) hrestR') (rfl : _ = 1)
      have hSLF := det_seq (DetB.len_eq hSL (by omega : 6 + (E.len + 25 + 2) = 6 + (E.len + 27)))
        hF (fun _ _ _ ⟨_, hI0⟩ =>
          kWrPre_mono (by simpa only [Nat.sub_zero] using hI0.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (by simp [remBits]))
      have hSLFR := det_seq hSLF hRestR
        (fun _ _ _ _ => by simp [SafeAll, Safe])
      refine ⟨_, DetB.len_eq (hSLFR.mono' (fun _ h => h) (fun c _ _ ⟨⟨⟨_, hI0⟩, hqF⟩, _⟩ => ?_)
        (by simp only [List.length_cons, List.length_nil]; rw [hLoopTime])) (by omega)⟩
      intro hpar
      cases hpar
      obtain ⟨_, _, _, _, _, _, _, hr0R, _, hsR0, _, _, _, hW0, hM0, hFr0⟩ := hI0
      simp only [Nat.sub_zero] at hW0 hM0
      set e1 := gF (loopGSum (o1 + 6) (o1 + 6 + (E.len + 25) + 2) gBj l.length
        (execs [.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0] c))
      have hsRe1 : e1.data.regs sR = R := (hqF.2.2 sR (kKeep_anti (Nat.zero_le lvlIn) hsR_keep)).trans hsR0
      have hrC0 : (loopGSum (o1 + 6) (o1 + 6 + (E.len + 25) + 2) gBj l.length
        (execs [.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD,
          .load rR rX, .const rSB 0] c)).data.regs rC = c.data.regs rC :=
        hFr0 rC (kKeep_rC h13) (by decide)
      set e2 := execs [RAMInstr.copy rR sR] e1
      have hBitsEq : (acc ++ doneBits l.length) ++ [false] = acc ++ kListBits E.bits l := by
        rw [List.append_assoc, kListBits_eq_flatMap]
        simp [doneBits]
      refine ⟨?_, ?_, fun i hi => ?_⟩
      · have hLR : lenR ≠ rR := lenR_ne h13 (by decide)
        simp [e2, exec, set_regs, hLR, hqF.1, hBitsEq]
      · change e1.data.mem = _
        rw [hqF.2.1, hrC0, hM0, writeWords_writeWords_le _ _ (packBits_length_mono hW0.wpos (by simp)), hBitsEq]
      · by_cases hiR : i = rR
        · subst hiR; simp [e2, exec, set_regs, hsRe1, hr0R]
        · obtain ⟨hiIn, _, _⟩ := hOut i hi
          have he21 : e2.data.regs i = e1.data.regs i := by simp [e2, exec, set_regs, hiR]
          rw [he21, hqF.2.2 i (kKeep_anti (Nat.zero_le lvlIn) hiIn), hFr0 i hi hiR]
    obtain ⟨gAfter, hAfter⟩ := hAfterNav
    exact ⟨_, (det_after_navK h13 hnav hAfter).mono' (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- **Inner (`lvl = 1`) `.list t` combinator**: uses `rWR` and `rI` (preserving `rONE`, `rZ`). -/
@[expose] def kserListInner (h13 : 13 ≤ lenR.val) {t : Ty S}
    (E : KSerI 0 w enc lenR t [false]) (π : List Bool) : KSerI 1 w enc lenR (.list t) π :=
  kserListGen (Nat.zero_le 1) rWR rI h13 (kKeep0_rWR h13) (kKeep0_rI h13) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, (lenR_ne h13 (by decide)).symm⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, (lenR_ne h13 (by decide)).symm⟩
    (fun _ hi => ⟨kKeep_anti (Nat.zero_le 1) hi, (hi.2.2.2.2.2.2.1 le_rfl).1, (hi.2.2.2.2.2.2.1 le_rfl).2⟩) E π

/-- **Outer (`lvl = 2`) `.list t` combinator**: uses `rONE` and `rZ` around any `lvl ≤ 1` element
serializer (including one containing `kserListInner`!). -/
@[expose] def kserListOuter (h13 : 13 ≤ lenR.val) {t : Ty S}
    (E : KSerI 1 w enc lenR t [false]) (π : List Bool) : KSerI 2 w enc lenR (.list t) π :=
  kserListGen (by decide : 1 ≤ 2) rONE rZ h13 (kKeep1_rONE h13) (kKeep1_rZ h13) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, (lenR_ne h13 (by decide)).symm⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, (lenR_ne h13 (by decide)).symm⟩
    (fun _ hi => ⟨kKeep_anti (by decide : 1 ≤ 2) hi, (hi.2.2.2.2.2.2.2 le_rfl).1, (hi.2.2.2.2.2.2.2 le_rfl).2⟩) E π

/-- Structural `lvl = 0` serializer for any `tyFlat` type (mirrors `SessQuerySer.flatSer`). -/
@[expose] def kFlatSer (h13 : 13 ≤ lenR.val) :
    (t : Ty S) → tyFlat t = true → (π : List Bool) → KSerI 0 w enc lenR t π
  | .base b, _, π => kserBase h13 b π
  | .unit, _, π => kserUnit π
  | .bool, _, π => kserBool h13 π
  | .nat, _, π => kserNat h13 π
  | .opt t, h, π => kserOpt h13 (kFlatSer h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      kserProd h13 (kFlatSer h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
        (kFlatSer h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π =>
      kserSum h13 (kFlatSer h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
        (kFlatSer h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ => Bool.noConfusion h
  | .tbl _, h, _ => Bool.noConfusion h

theorem kFlatSer_bits {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      (kFlatSer (w := w) (enc := sEnc) h13 t h π).bits v =
        (t.bitCodec (Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat_noTbl t h)).encode v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _
  | .opt _, _, _, none => rfl
  | .opt t, h, π, some a => by
      simp only [kFlatSer, kserOpt]
      rw [kFlatSer_bits h13 t h (π ++ [false]) a]; rfl
  | .prod t u, h, π, v => by
      simp only [kFlatSer, kserProd]
      rw [kFlatSer_bits h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1,
        kFlatSer_bits h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2]; rfl
  | .sum t _, h, π, .inl a => by
      simp only [kFlatSer, kserSum]
      rw [kFlatSer_bits h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a]; rfl
  | .sum _ u, h, π, .inr b => by
      simp only [kFlatSer, kserSum]
      rw [kFlatSer_bits h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b]; rfl
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

@[expose] def kFlatTimeConst {S : Sig} : Ty S → List Bool → Nat
  | .unit, _ => 0
  | .bool, π => (navCodeK π).length + 20
  | .nat, π => (navCodeK π).length + 41
  | .base _, π => (navCodeK π).length + 17
  | .opt t, π => (navCodeK π).length + 23 + kFlatTimeConst t (π ++ [false])
  | .prod t u, π => kFlatTimeConst t (π ++ [false]) + kFlatTimeConst u (π ++ [true])
  | .sum t u, π =>
      (navCodeK π).length + 24 + max (kFlatTimeConst t (π ++ [true])) (kFlatTimeConst u (π ++ [true]))
  | .list _, _ | .tbl _, _ => 0

theorem kFlatSer_time_le {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {w : Nat}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) : ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      (kFlatSer (w := w) (enc := enc) h13 t h π).time v ≤
        48 * ((kFlatSer (w := w) (enc := enc) h13 t h π).bits v).length + kFlatTimeConst t π
  | .base _, _, π, _ | .unit, _, π, _ | .bool, _, π, _ | .nat, _, π, _
  | .opt _, _, π, none => by
      simp only [kFlatSer, kserBase, kserUnit, kserBool, kserNat, kserOpt, kFlatTimeConst]; list_solve
  | .opt t, h, π, some a => by
      have ih := kFlatSer_time_le (enc := enc) (w := w) h13 t h (π ++ [false]) a
      simp only [kFlatSer, kserOpt, kFlatTimeConst]; list_solve
  | .prod t u, h, π, v => by
      have ih1 := kFlatSer_time_le (enc := enc) (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1
      have ih2 := kFlatSer_time_le (enc := enc) (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2
      simp only [kFlatSer, kserProd, kFlatTimeConst]; list_solve
  | .sum t u, h, π, .inl a => by
      have ih := kFlatSer_time_le (enc := enc) (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a
      simp only [kFlatSer, kserSum, kFlatTimeConst, List.length_cons]; bound_solve
  | .sum t u, h, π, .inr b => by
      have ih := kFlatSer_time_le (enc := enc) (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b
      simp only [kFlatSer, kserSum, kFlatTimeConst, List.length_cons]; bound_solve
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

end KCombinators

end KSerCombinators

/-! ## 4. `spqrChainAddEpochDomSer` (32nd `SessOp`) and `sessAllOpDomSer` -/

section SpqrChainAddEpoch

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- `KSerI 1` serializer for `spqrDirT = .prod U32 (.prod (B 32) (.prod (.list spqrPrevEntryT) (B 35)))`. -/
@[expose] def spqrDirKSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerI 1 w (aEnc ℓ Pt) lenR (spqrDirT (ℓ := ℓ) (Pt := Pt)) π :=
  kserProd h13
    ((kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 U32 rfl (π ++ [false])).liftLvl (Nat.zero_le 1))
    (kserProd h13 ((kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 (B 32) rfl ((π ++ [true]) ++ [false])).liftLvl
        (Nat.zero_le 1))
      (kserProd h13 (kserListInner h13 (kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 spqrPrevEntryT rfl [false])
          (((π ++ [true]) ++ [true]) ++ [false]))
        ((kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 (B 35) rfl
            (((π ++ [true]) ++ [true]) ++ [true])).liftLvl (Nat.zero_le 1))))

/-- `KSerI 1` serializer for `spqrEpochLinkT = .prod (.opt spqrDirT) (.opt spqrDirT)`. -/
@[expose] def spqrEpochLinkKSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (π : List Bool) : KSerI 1 w (aEnc ℓ Pt) lenR (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) π :=
  kserProd h13
    (kserOpt h13 (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 ((π ++ [false]) ++ [false])))
    (kserOpt h13 (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 ((π ++ [true]) ++ [false])))

/-- `KSerI 2` serializer for `spqrChainT`. -/
@[expose] def spqrChainKSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (π : List Bool) : KSerI 2 w (aEnc ℓ Pt) lenR (spqrChainT (ℓ := ℓ) (Pt := Pt)) π :=
  kserProd h13
    ((kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 U32 rfl (π ++ [false])).liftLvl (Nat.zero_le 2))
    (kserProd h13 ((kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 U64 rfl ((π ++ [true]) ++ [false])).liftLvl
        (Nat.zero_le 2))
      (kserProd h13 (kserListOuter h13 (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 [false])
          (((π ++ [true]) ++ [true]) ++ [false]))
        ((kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 (.prod (B 32) (.prod U64 (.opt spqrParamsT))) rfl
            (((π ++ [true]) ++ [true]) ++ [true])).liftLvl (Nat.zero_le 2))))

/-- **`NSerI` query serializer for `.spqr .spqrChainAddEpoch`** (the 32nd `SessOp`). -/
@[expose] def spqrChainAddEpochDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) : NSerI w (aEnc ℓ Pt) lenR (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) [] :=
  (kserPrefixed h13 (pre ++ sessOpTagBits (.spqr .spqrChainAddEpoch)) (kserProd h13
      (spqrChainKSer (ℓ := ℓ) (Pt := Pt) w h13 [false])
      ((kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 (.prod U64 BV256) rfl [true]).liftLvl
        (Nat.zero_le 2)))).toNSerI le_rfl h13

private theorem kFlatSer_bits_aEnc {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty (atomicSig ℓ Pt)) (h : tyFlat t = true) (π : List Bool) (v : t.denote) :
    (kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 t h π).bits v =
      (t.bitCodec (Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat_noTbl t h)).encode v := by
  have henc : aEnc ℓ Pt = (sEnc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool) := by
    funext b x; cases b <;> rfl
  rw [henc]
  exact kFlatSer_bits h13 t h π v

private theorem spqrDirKSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (π : List Bool) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits d =
      ((spqrDirT (ℓ := ℓ) (Pt := Pt)).bitCodec (by trivial)).encode d := by
  rcases d with ⟨u, b1, prevs, b2⟩
  simp only [spqrDirKSer, kserProd, KSerI.liftLvl, kserListInner, kserListGen]
  rw [kFlatSer_bits_aEnc h13 U32 rfl _ u, kFlatSer_bits_aEnc h13 (B 32) rfl _ b1,
    kFlatSer_bits_aEnc h13 (B 35) rfl _ b2]
  let _ : BitCodec (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote :=
    (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).bitCodec (by trivial)
  rw [kListBits_eq_encode _ (fun e => kFlatSer_bits_aEnc h13 spqrPrevEntryT rfl [false] e) prevs]
  rfl

private theorem spqrEpochLinkKSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (π : List Bool) (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) :
    (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits lk =
      ((spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).bitCodec (by trivial)).encode lk := by
  rcases lk with ⟨d1, d2⟩
  cases d1 <;> cases d2 <;>
    simp only [spqrEpochLinkKSer, kserProd, kserOpt, spqrDirKSer_bits] <;> rfl

/-- Exact `.bits` theorem for `spqrChainAddEpochDomSer`, matching `BitCodec.encode` of
`SessPrimQuery`. -/
theorem spqrChainAddEpochDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x =
      pre ++ BitCodec.encode
        (⟨.spqr .spqrChainAddEpoch, sessDomIn ℓ Pt (.spqr .spqrChainAddEpoch) x⟩ :
          SessPrimQuery ℓ Pt) := by
  rcases x with ⟨⟨v0, e0, links, next, e1, params⟩, ep, sec⟩
  have hDom : ((sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).bitCodec
      (sessDom_noTbl (.spqr .spqrChainAddEpoch))).encode
      ((v0, (e0, (links, (next, (e1, params))))), (ep, sec)) =
      (instBitCodecSessDom ℓ Pt (.spqr .spqrChainAddEpoch)).encode
        (sessDomIn ℓ Pt (.spqr .spqrChainAddEpoch) ((v0, (e0, (links, (next, (e1, params))))), (ep, sec))) :=
    sessDom_bitCodec (.spqr .spqrChainAddEpoch) _ _
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, spqrChainKSer,
    KSerI.liftLvl, kserListOuter, kserListGen]
  rw [kFlatSer_bits_aEnc h13 U32 rfl _ v0, kFlatSer_bits_aEnc h13 U64 rfl _ e0,
    kFlatSer_bits_aEnc h13 (.prod (B 32) (.prod U64 (.opt spqrParamsT))) rfl _ (next, (e1, params)),
    kFlatSer_bits_aEnc h13 (.prod U64 BV256) rfl _ (ep, sec)]
  let _ : BitCodec (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote :=
    (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).bitCodec (by trivial)
  rw [kListBits_eq_encode _ (fun lk => spqrEpochLinkKSer_bits w h13 [false] lk) links, List.append_assoc]
  exact congrArg (pre ++ ·) (congrArg (sessOpTagBits (.spqr .spqrChainAddEpoch) ++ ·) hDom)

theorem spqrChainAddEpochDomSer_bits_add {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain]
    (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false]).bits x =
      BitCodec.encode
        (.inl ⟨.spqr .spqrChainAddEpoch, sessDomIn ℓ Pt (.spqr .spqrChainAddEpoch) x⟩ :
          (sessPrimSpec ℓ Pt + W).Domain) :=
  spqrChainAddEpochDomSer_bits w h13 [false] x

/-- Linear `O(|bits|)` step bound for `spqrChainAddEpochDomSer`. -/
theorem spqrChainAddEpochDomSer_time_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).time x ≤
      2048 * ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x).length + 16384 := by
  rcases x with ⟨⟨v0, e0, links, tailCh⟩, epSec⟩
  have hPrev : ∀ (e : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote),
      (kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 spqrPrevEntryT rfl [false]).time e ≤
        48 * ((kFlatSer (w := w) (enc := aEnc ℓ Pt) h13 spqrPrevEntryT rfl [false]).bits e).length +
          50 := by
    intro e
    have h := kFlatSer_time_le (w := w) (enc := aEnc ℓ Pt) h13 spqrPrevEntryT rfl [false] e
    have hc : kFlatTimeConst (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) [false] ≤ 50 := by
      simp [kFlatTimeConst, navCodeK, navStepK]
    omega
  have hDir : ∀ (π : List Bool) (hπ : (navCodeK π).length ≤ 10) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote),
      (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).time d ≤
        130 * ((spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits d).length + 220 := by
    intro π hπ ⟨u, b1, prevs, b2⟩
    have hu := kFlatSer_time_le (w := w) (enc := aEnc ℓ Pt) h13 U32 rfl (π ++ [false]) u
    have hb1 := kFlatSer_time_le (w := w) (enc := aEnc ℓ Pt) h13 (B 32) rfl ((π ++ [true]) ++ [false]) b1
    have hb2 := kFlatSer_time_le (w := w) (enc := aEnc ℓ Pt) h13 (B 35) rfl
      (((π ++ [true]) ++ [true]) ++ [true]) b2
    have hpl := kListLoopT_linear _ _ 48 50 hPrev prevs
    have hnavLen : ∀ (q s : List Bool),
        (navCodeK (q ++ s)).length = (navCodeK q).length + (s.flatMap navStepK).length := by
      intro q s; simp only [navCodeK, List.flatMap_append, List.length_cons, List.length_append]
      omega
    have hcU : kFlatTimeConst (U32 (ℓ := ℓ) (Pt := Pt)) (π ++ [false]) ≤ 30 := by
      dsimp only [U32, kFlatTimeConst]; rw [hnavLen]; simp [navStepK]; omega
    have hcB1 : kFlatTimeConst (B 32 (ℓ := ℓ) (Pt := Pt)) ((π ++ [true]) ++ [false]) ≤ 35 := by
      dsimp only [B, kFlatTimeConst]; rw [hnavLen, hnavLen]; simp [navStepK]; omega
    have hcB2 : kFlatTimeConst (B 35 (ℓ := ℓ) (Pt := Pt))
        (((π ++ [true]) ++ [true]) ++ [true]) ≤ 40 := by
      dsimp only [B, kFlatTimeConst]; rw [hnavLen, hnavLen, hnavLen]; simp [navStepK]; omega
    have hcLP : (navCodeK (((π ++ [true]) ++ [true]) ++ [false])).length ≤ 18 := by
      rw [hnavLen, hnavLen, hnavLen]; simp [navStepK]; omega
    simp only [spqrDirKSer, kserProd, KSerI.liftLvl, kserListInner, kserListGen, List.length_append]
    omega
  have hLink : ∀ (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote),
      (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 [false]).time lk ≤
        130 * ((spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 [false]).bits lk).length + 800 := by
    rintro ⟨d1, d2⟩
    have hπ1 : (navCodeK (([false] ++ [false]) ++ [false])).length ≤ 10 := by decide
    have hπ2 : (navCodeK (([false] ++ [true]) ++ [false])).length ≤ 10 := by decide
    have hπ01 : (navCodeK ([false] ++ [false])).length ≤ 5 := by decide
    have hπ02 : (navCodeK ([false] ++ [true])).length ≤ 6 := by decide
    cases d1 with
    | none => cases d2 with
      | none => simp only [spqrEpochLinkKSer, kserProd, kserOpt]; list_solve
      | some d2' => have := hDir _ hπ2 d2'; simp only [spqrEpochLinkKSer, kserProd, kserOpt]; list_solve
    | some d1' =>
      have := hDir _ hπ1 d1'
      cases d2 with
      | none => simp only [spqrEpochLinkKSer, kserProd, kserOpt]; list_solve
      | some d2' => have := hDir _ hπ2 d2'; simp only [spqrEpochLinkKSer, kserProd, kserOpt]; list_solve
  have hLinks := kListLoopT_linear _ _ 130 800 hLink links
  have hv0 := kFlatSer_time_le (w := w) (enc := aEnc ℓ Pt) h13 U32 rfl ([false] ++ [false]) v0
  have he0 := kFlatSer_time_le (w := w) (enc := aEnc ℓ Pt) h13 U64 rfl (([false] ++ [true]) ++ [false]) e0
  have htc := kFlatSer_time_le (w := w) (enc := aEnc ℓ Pt) h13 (.prod (B 32) (.prod U64 (.opt spqrParamsT))) rfl
    ((([false] ++ [true]) ++ [true]) ++ [true]) tailCh
  have hep := kFlatSer_time_le (w := w) (enc := aEnc ℓ Pt) h13 (.prod U64 BV256) rfl [true] epSec
  have hc0 : kFlatTimeConst (U32 (ℓ := ℓ) (Pt := Pt)) ([false] ++ [false]) ≤ 30 := by
    simp [kFlatTimeConst, navCodeK, navStepK]
  have hc1 : kFlatTimeConst (U64 (ℓ := ℓ) (Pt := Pt)) (([false] ++ [true]) ++ [false]) ≤ 30 := by
    simp [kFlatTimeConst, navCodeK, navStepK]
  have hc2 : kFlatTimeConst (.prod (B 32) (.prod U64 (.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt)))))
      ((([false] ++ [true]) ++ [true]) ++ [true]) ≤ 350 := by
    simp [kFlatTimeConst, navCodeK, navStepK]
  have hc3 : kFlatTimeConst (.prod (U64 (ℓ := ℓ) (Pt := Pt)) BV256) [true] ≤ 60 := by
    simp [kFlatTimeConst, navCodeK, navStepK]
  have hcL : (navCodeK ((([false] ++ [true]) ++ [true]) ++ [false])).length ≤ 10 := by decide
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, spqrChainKSer,
    KSerI.liftLvl, kserListOuter, kserListGen, List.length_append]
  omega

/-- Unified `NSerI` query serializer covering **all 32 `SessOp`s** (31 flat + `.spqrChainAddEpoch`). -/
@[expose] def sessAllOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (o : SessOp) : NSerI w (aEnc ℓ Pt) lenR (sessDomTy ℓ Pt o) [] :=
  if ho : sessOpFlat o = true then
    sessDomSer w h13 pre o ho
  else
    match o, ho with
    | .spqr .spqrChainAddEpoch, _ => spqrChainAddEpochDomSer w h13 pre

end SpqrChainAddEpoch

/-! ## 5. Shared `queryTailN_base` / `queryPrimOKN_core`, `queryPrimOKN_norm`, and `mkSessQueryCodeAll` -/

section NormalizedQueryPrim

open Classical in
/-- Shared `guardC + qSeg3N + desC + storeSlot` tail block for `queryPrimOKN_norm` and
`OuterDFChalAt.queryTailN_post` (generalized to any single-tag guard predicate `L_ok`). -/
theorem queryTailN_base {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ} {rawT : Ty S}
    {Keep : Fin numRegs → Prop} {In : List Bool → rawT.denote → Prop}
    (hw : 0 < w) (g : I.Tag) (L_ok : (I.dom g).denote → (I.cod g).denote → Prop)
    (x : (I.dom g).denote) (a : (I.cod g).denote) (v : rawT.denote) (hL_ok : L_ok x a)
    (hG : ∃ gG : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG lG
        (fun c => Computational.Proofs.WordRAM.Compile.SpecG.AnsBits w regC regT c
            (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)) ∧
          c.data.regs regQ = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length)
        (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
          c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
          c'.data.regs regQ = c.data.regs regQ)
        (tG (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length)
        (fun c => pure (if L_ok x a then some (gG c) else none)))
    (hS3 : BlockAt p (oG + lG) qSeg3N) (hKfp : Keep regFp)
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs v)
    (heP : eP = BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc rawT v eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit]; list_solve
  have hPk : (packBits w eP).length ≤ eP.length := packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG
  rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [hL_ok]))
    (Pre' := TailPre w eP eQ hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun _ _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hG1
    (straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3)
    fun _ _ _ _ ⟨_, ⟨_, _, _⟩, _, _, _, _, _, hFit⟩ =>
      qSeg3N_safe _ (by bound_solve) (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by bound_solve) hFit)
  obtain ⟨gD, hDB⟩ := hD eQ bs v hIn
  have h123 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12 hDB
    fun c _ _ _ ⟨⟨⟨_, hm, _, _, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, _, _⟩ => by
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      exact ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; bound_solve,
        by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW,
        by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; bound_solve, hb0,
        by rw [hHp3, hC, hT]; bound_solve, by rw [hHp3, hC, hT, hTl]; exact hFit⟩
  have h1234 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h123
    (straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4)
    fun c _ _ _ ⟨⟨⟨⟨_, _, hfp, _, _, _, _⟩, _, _, _, _, _, _, hFit⟩, _, _⟩, _, _, _, _, _, _, hK⟩ => by
      obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      refine qSeg4_safe dst _ ?_
      rw [hK _ hKfp, hFp3, hfp]
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by bound_solve) hFit
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [qSeg3N, storeSlot])⟩
  rintro c c' - ⟨⟨hTl, _, _⟩, _, _, _, _, _, _⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, _, hC, hT, _⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, _, _, -, hFp3, hM3⟩ := qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
    rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], by rw [hHp4]; rw [hHp3, hC, hT] at hle; bound_solve,
    by rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; bound_solve,
    by rw [hHp4, hM4, hfp3, Function.update_self]
       exact Repr_update w enc (Or.inl (by bound_solve)) _ _ _ hR,
    fun i hi hne => by
      rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; bound_solve), hM3, hm]⟩

open Classical in
/-- Shared core `PrimOKC` theorem unifying `queryPrimOKN_norm` (`tExtra = 0`) and
`OuterDFChalAt.queryPrimOKN_post_bPost` (`tExtra = TPost + 6`, post-processing tail). -/
theorem queryPrimOKN_core {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hw : 0 < w) (g : I.Tag) (gen : Gen) {lS lG lTail rReq tExtra : ℕ}
    (hGenLen : ∀ offs dst o, (gen offs dst o).length = 4 + lS + 1 + lTail)
    (hlGLe : lG ≤ lTail) (hrReq : 1 ≤ rReq)
    (L_ok : (I.dom g).denote → (I.cod g).denote → Prop)
    (norm : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ x y, A g x y → L_ok x y) (hNorm_id : ∀ x y, A g x y → norm x y = y)
    (hNorm_A : ∀ x y, L_ok x y → A g x (norm x y))
    {serC guardC : ℕ → List (RAMInstr numRegs)} {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      ∀ x y, ∃ gG : RAMCfg numRegs → RAMCfg numRegs,
        BlockSpec (spec := wireSpec I) w M p o lG
          (fun c => Computational.Proofs.WordRAM.Compile.SpecG.AnsBits w regC regT c (BitCodec.encode
              (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)) ∧
            c.data.regs regQ = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length)
          (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
            c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
            c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
            c'.data.regs regQ = c.data.regs regQ)
          (tG (BitCodec.encode
            (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length)
          (fun c => pure (if L_ok x y then some (gG c) else none)))
    (hParts : ∀ p offs dst room o, rReq ≤ room → BlockAt p o (gen offs dst o) →
      BlockAt p o (qSeg1 (offs.headD 0)) ∧ BlockAt p (o + 4) (serC (o + 4)) ∧
      BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] ∧
      BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) ∧
      ∀ (x : (I.dom g).denote) (hb : ℕ) (a : (I.cod g).denote), L_ok x a →
        ∃ (bs : List Bool) (gK : RAMCfg numRegs → RAMCfg numRegs),
          Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a = qEnc I g x ++ bs ∧
          BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) lTail
            (fun c =>
              TailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) (qEnc I g x)
                hb dst (tD bs.length + tExtra) c ∧
              c.data.regs regFp + dst + room ≤ hb)
            (fun c c' => c' = gK c ∧
              c'.data.regs regFp = c.data.regs regFp ∧
              c.data.regs regHp ≤ c'.data.regs regHp ∧
              c'.data.regs regHp ≤ c.data.regs regC +
                (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length +
                (tD bs.length + tExtra) ∧
              Repr w enc hb (c'.data.regs regHp) c'.data.mem (I.cod g) (norm x a)
                (c'.data.mem (c'.data.regs regFp + dst)) ∧
              ∀ i < c.data.regs regHp,
                (i < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ i) →
                c'.data.mem i = c.data.mem i)
            (tG (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + 4 +
              tD bs.length + 3 + tExtra)
            (fun c => pure (some (gK c))))
    (hL : ∀ x y, L_ok x y → (BitCodec.encode
      (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A gen (4 + lS + 1 + lTail) rReq
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + tExtra) := by
  refine ⟨hGenLen, fun Δ => ⟨fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) +
    tG (L (envHead ρ)) + tD (L (envHead ρ)) + 12 + tExtra, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  cases ρ with | cons x ρ' =>
  simp only [envHead_cons]
  obtain ⟨hB1, hBS, hBQ, hBG, hTailOf⟩ := hParts p offs dst room o hroom hblk
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * tS x + L x + tG (L x) + tD (L x) + 12 + tExtra := ⟨_, rfl⟩
  rw [← hY]
  have keyK : ∀ a : (I.cod g).denote,
      ∃ (bs : List Bool) (gK : RAMCfg numRegs → RAMCfg numRegs), L_ok x a →
        Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a = qEnc I g x ++ bs ∧
        BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) lTail
          (fun c =>
            TailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) (qEnc I g x)
              hb dst (tD bs.length + tExtra) c ∧
            c.data.regs regFp + dst + room ≤ hb)
          (fun c c' => c' = gK c ∧
            c'.data.regs regFp = c.data.regs regFp ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
            c'.data.regs regHp ≤ c.data.regs regC +
              (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + (tD bs.length + tExtra) ∧
            Repr w enc hb (c'.data.regs regHp) c'.data.mem (I.cod g) (norm x a)
              (c'.data.mem (c'.data.regs regFp + dst)) ∧
            ∀ i < c.data.regs regHp,
              (i < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ i) →
              c'.data.mem i = c.data.mem i)
          (tG (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + 4 +
            tD bs.length + 3 + tExtra) (fun c => pure (some (gK c))) := fun a =>
    if ha : L_ok x a then let ⟨bs, gK, h⟩ := hTailOf x hb a ha; ⟨bs, gK, fun _ => h⟩
    else ⟨[], id, fun h => absurd h ha⟩
  choose bsf gK hKey using keyK
  have hLa : ∀ a, L_ok x a → (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length ≤ L x :=
    fun a ha => hL x a ha
  have hbsL : ∀ a, L_ok x a → (bsf a).length ≤ L x := fun a ha => by
    have h1 := congrArg List.length (hKey a ha).1; have := hLa a ha; list_solve
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
  have hH := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq
    (block_mono hH1 (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, _⟩ := framePre_head hc; obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
        exact qSeg1_safe _ c (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by bound_solve) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    fun c _ hc _ _ => by
      obtain ⟨hR, _⟩ := framePre_head hc; obtain ⟨_, _, _, _, _, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by bound_solve) hfit⟩
  have hHead := JSpec.ofDet x (fun c => gS (execs (qSeg1 (offs.headD 0)) c))
    (block_mono hH (fun _ _ h => h) (Post' := fun c c' =>
        c' = gS (execs (qSeg1 (offs.headD 0)) c) ∧
        (FramePre w enc (Env.cons x ρ') offs hb dst room Y c ∧
          SerFPost regC regQ KeepS (tS x) OutS x (execs (qSeg1 (offs.headD 0)) c) c'))
      (fun _ _ _ hc _ h => ⟨h.2.1, hc, h.2.2⟩) le_rfl)
  obtain ⟨PreQ, hPreQ⟩ : ∃ PreQ : RAMCfg numRegs → Prop, ∀ c, PreQ c ↔
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧ c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = (qEnc I g x).length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
      (packBits w (qEnc I g x)).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst + room ≤ hb ∧ Fits w (c.data.regs regHp + Y) := ⟨_, fun _ => Iff.rfl⟩
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQT := Computational.Proofs.WordRAM.Compile.QueryG.JSpec.queryThen
    (spec := wireSpec I) (o := o + (4 + lS)) (lK := lTail)
    (tK := tG (L x) + 4 + tD (L x) + 3 + tExtra)
    (t := 1 + tS x + L x + (tG (L x) + 4 + tD (L x) + 3 + tExtra))
    (Pre := PreQ) (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ
    (fun c hc => by
      obtain ⟨-, hQ, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by bound_solve) hF)
    (fun c hc => by
      obtain ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
      obtain ⟨hws, hn⟩ := hOut _ _ _ hO
      refine ⟨[], ?_⟩; unfold queryIn
      rw [hm, unpackWords_writeWords_take _ _ _ (by rw [hQ, ← packBits_length hw, hws]), hws, hn]
      obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
      rw [he]; simpa using hdec x)
    (fun a => L_ok x a)
    (fun c a hc ha => by
      obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
      have := hLa a ha
      have := packBits_length_le hw (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
      exact ⟨Computational.Proofs.WordRAM.Compile.Phase.fits_mono
          (show (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length ≤ _ by omega) hF,
        Computational.Proofs.WordRAM.Compile.Phase.fits_mono
          (show c.data.regs regC +
            (packBits w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)).length ≤ _ by
            omega) hF⟩)
    (fun a ha => (JSpec.ofDet (norm x a) (gK a) (hKey a ha).2).mono (fun _ h => h) (fun _ _ _ _ h => h)
      (by have := hmG (hLa a ha); have := hmD (hbsL a ha); bound_solve))
    (fun c a _ hc ha => by
      obtain ⟨-, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
      have := hLa a ha
      have := packBits_length_le hw (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
      have := hmD (hbsL a ha)
      refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]
        exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by bound_solve) hF
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
      · rw [hne c a regHp (by decide)]; exact hbhp
      · rw [hne c a regFp (by decide)]; bound_solve
      · rw [hne c a regC (by decide)]
        exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hF
      · rw [hne c a regFp (by decide)]; exact hfd)
    (fun c a hpc hc ha hok' T' => by
      obtain ⟨-, hQ, -⟩ := (hPreQ c).1 hc
      obtain ⟨_, hGB⟩ := hG p _ hBG x a
      refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha]))
        (Nat.add_le_add_left hlGLe _) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_⟩ T'
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]; exact hok'.2
      · rw [hne c a regQ (by decide)]; exact hQ)
    (fun c hc => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc; rw [hQ, ← packBits_length hw]; bound_solve)
    (fun c a hc ha => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]
      have := packBits_length_le hw (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
      have := hLa a ha; dsimp only [Computational.Proofs.WordRAM.Compile.QueryG.aEnc] at *; omega)
  have hAll := JSpec.bind hHead (fun _ => hQT) fun c _ c₁ _ _ _ hD' => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD'
    obtain ⟨-, _, h0, hwin, hbhp, hfit', -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    obtain ⟨hws, hn⟩ := hOut _ _ _ hO
    have hwslen : ws.length = (packBits w (qEnc I g x)).length := congrArg List.length hws
    subst hc₁
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
      rw [hhp, hHp1]
    refine (hPreQ _).2 ⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn,
      by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
      by rw [hhp']; exact hbhp, by rw [hfp]; exact hwin, by rw [hhp']; exact hfit'⟩
  rw [show 4 + lS + 1 + lTail = 4 + lS + (1 + lTail) by omega]
  refine ⟨_, fun c => ?_, hAll.mono (fun _ h => h.1) ?_ (by rw [hY]; omega)⟩
  · simp only [obind_pure_some]
    change _ = (simulateQ (ansGuard I A) (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
      OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run
    simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
    simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
    refine bind_congr fun a => ?_
    by_cases hAa : A g x a
    · simp [hAa, hA_imp x a hAa, hNorm_id x a hAa]; rfl
    · simp [hAa]; rfl
  · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha, -, hva, _, hTfp, hTle, hTle', hTR, hTbelow⟩
    subst hva; obtain ⟨hws, _⟩ := hOut _ _ _ hO
    have hwslen : ws.length = (packBits w (qEnc I g x)).length := congrArg List.length hws
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    subst hc₁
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
    have : (packBits w (qEnc I g x)).length ≤ tS x := by rw [← hwslen]; exact hwsl
    refine ⟨⟨by rw [hTfp, hqfp, hfp], by rw [hqhp, hhp'] at hTle; exact hTle,
      by rw [hqC, hcC] at hTle'; omega, by rw [hTfp, hqfp, hfp] at hTR; exact hTR, fun i hi hout => ?_⟩,
      mem_gsupp_query A g x (norm x a) (hNorm_A x a ha)⟩
    rw [hTbelow i (by rw [hqhp, hhp']; exact hi) (by rw [hqfp, hfp]; exact hout)]
    show writeWords _ _ _ i = _
    rw [writeWords_below _ _ _ (by rw [hcC]; omega), hm,
      writeWords_below _ _ _ (by rw [hC1]; exact hi), hM1]

open Classical in
/-- **Single-tag native `query` primitive with answer normalization (`queryPrimOKN_norm`)**:
generalizes `QueryGN.queryPrimOKN` to any answer predicate `A : AnsPred I` with single-tag
guard `L_ok` and normalizer `norm`. -/
theorem queryPrimOKN_norm {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (L_ok : (I.dom g).denote → (I.cod g).denote → Prop)
    (norm : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote) (hA_imp : ∀ x y, A g x y → L_ok x y)
    (hNorm_id : ∀ x y, A g x y → norm x y = y) (hNorm_A : ∀ x y, L_ok x y → A g x (norm x y))
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x → ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      ∀ x y, ∃ gG : RAMCfg numRegs → RAMCfg numRegs,
        BlockSpec (spec := wireSpec I) w M p o lG
          (fun c => Computational.Proofs.WordRAM.Compile.SpecG.AnsBits w regC regT c (BitCodec.encode
                (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)) ∧
            c.data.regs regQ =
              (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length)
          (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
            c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
            c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
            c'.data.regs regQ = c.data.regs regQ)
          (tG (BitCodec.encode
            (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length)
          (fun c => pure (if L_ok x y then some (gG c) else none)))
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, L_ok x y → ∃ bs, In bs (norm x y) ∧ BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, L_ok x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) := by
  have hLenEq : lS + lG + lD + 12 = 4 + lS + 1 + (lG + 4 + lD + 3) := by omega
  rw [hLenEq]
  refine PrimOKC.mono_time (queryPrimOKN_core (O := O) (tExtra := 0) hw g (codeQueryN serC guardC desC lS lG)
    (fun offs dst o => by rw [codeQueryN_length hlS hlG hlD]; omega) (by omega) le_rfl
    L_ok norm hA_imp hNorm_id hNorm_A hKS2 hS hOut hdec hG ?_ hL hmG hmD) (fun _ => by omega)
  intro p offs dst room o hroom hblk
  simp only [codeQueryN] at hblk
  rw [show o + 4 + lS + 1 = o + (4 + lS) + 1 by omega] at hblk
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
  refine ⟨hB1, hBS, hBQ, hBG, fun x hb a ha => ?_⟩
  obtain ⟨bs, hIn, hsp⟩ := hsplitN x a ha
  obtain ⟨gK, hTB⟩ := queryTailN_base hw g L_ok x a (norm x a) ha (hG p _ hBG x a) hB3 hKD
    (hD p _ hb hBD) hB4 _ _ bs hIn rfl rfl hsp
  refine ⟨bs, gK, hsp, block_mono hTB (fun _ _ h => by simpa only [Nat.add_zero] using h.1) ?_
    (by dsimp only [Computational.Proofs.WordRAM.Compile.QueryG.aEnc]; omega)⟩
  rintro c c' - ⟨⟨_, _, hcC, _⟩, _⟩ - ⟨hEq, hfp, hle, hle', hR, hbel⟩
  exact ⟨hEq, hfp, hle, by omega, hfp.symm ▸ hR, fun i hi hout => hbel i (by omega) (by omega)⟩

/-- Per-tag native query code on `sessBaseIface` built directly from **`SessLayPt.sLayPtDesCode`**
(`ptBitsOf Pt`, avoiding `Fig8ExtCode.sLayK`). -/
@[expose] def mkSessPrimTagCodePt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (w : ℕ) (hw0 : 0 < w) (cap : ℕ)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag} (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    Gen × ℕ × ℕ × (((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → ℕ) :=
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  let codT := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g
  (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap) (sLayPtDesCode w hw0 codT hcod) (5 + S0.len + 5) 5,
   (5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 codT hcod + 12,
   1,
   fun x =>
     let Lx := (BitCodec.encode (B.toQ g x)).length + cap
     2 * (5 + S0.time x + 5) + Lx + 4 +
       ndesTD (sLayPt ℓ Pt codT hcod) w Lx + 12)

/-- Single-tag `PrimOKC` on `reSampI (sessBaseIface …) f` using `SessLayPt.sLayPt` against **any**
`A : AnsPred` agreeing with `sessWireAnsA hI cap` at tag `g`! -/
theorem sessTagPt_primOKC_of_iff {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain) (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hA_iff : ∀ x y, A g x y ↔ sessWireAnsA hI cap g x y)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true) (hno : layNoNatTag
      (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) =
      true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x = BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y, primAddAnsBits ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha))
          y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw0 (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w Lx + 12) := by
  intro J_base B J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hnoPt : layNoNatTag (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) = true :=
    (layNoNatTag_sLayPt (J_base.cod g) (adm_noTbl _ ha)).trans hno
  have hdec : ∀ x : (J_re.dom g).denote, BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  exact queryPrimOKN_norm (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) (tG := fun _ => 4)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) v ∧
        Fits w bs.length)
    hw0 (g : J_re.Tag) (sessWireAnsA hI cap g) (fun _ y => y)
    (fun x y hA => (hA_iff x y).1 hA) (fun _ _ _ => rfl) (fun x y hL' => (hA_iff x y).2 hL')
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCode_length w hw0 (J_base.cod g) (adm_noTbl _ ha)) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk) (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧ n = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk x y =>
      pqLenGuardBlk_sessWireAnsA_ok
        hw0 hcap hSplitW hI M p o hblk (g : J_re.Tag) x y (spec := wireSpec J_re))
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw0 hPt (J_base.cod g) ha hnoPt M p o hb hblk) (fun x y hy =>
      ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
       ⟨(hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) (adm_noTbl _ ha) y).symm, fits_mono hcap hy⟩,
       sessWire_pair_split hSplitW hI g x y⟩)
    (fun x y hy => by
      have hsp := sessWire_pair_split hSplitW hI g x y
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤ (BitCodec.encode (B.toQ g x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w)

/-- **Complete all-tag `QueryCode` on `sessBaseIface`** covering **all 32 `SessOp`s** (including
`.spqr .spqrChainAddEpoch`!), `.samplePt`, and `chalQC`, using `SessLayPt.sLayPt`! -/
@[expose] def mkSessQueryCodeAll {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (primCap : ℕ) (chalQC : QueryCode I) :
    QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let entry : (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
      Gen × ℕ × ℕ × (((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → ℕ)
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        mkSessPrimTagCodePt hI w hw0 primCap (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        mkSessPrimTagCodePt hI w hw0 primCap
          (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        mkSessPrimTagCodePt hI w hw0 primCap
          (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        mkSessPrimTagCodePt hI w hw0 primCap (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        mkSessPrimTagCodePt hI w hw0 primCap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        mkSessPrimTagCodePt hI w hw0 primCap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          mkSessPrimTagCodePt hI w hw0 primCap (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          match o, ho with
          | .spqrChainAddEpoch, _ =>
              mkSessPrimTagCodePt hI w hw0 primCap
                (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
                (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        mkSessPrimTagCodePt hI w hw0 primCap (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr g₀) => (chalQC.gQ g₀, chalQC.lQ g₀, chalQC.rQ g₀, chalQC.XQ g₀)
  { gQ := fun g => (entry g).1
    lQ := fun g => (entry g).2.1
    rQ := fun g => (entry g).2.2.1
    XQ := fun g => (entry g).2.2.2 }


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- **Universal all-tag (`fun _ => True`) `QueryCodeOKOn` theorem for `mkSessQueryCodeAll`**,
handling all 32 `SessOp`s (including `.spqr .spqrChainAddEpoch` for `simFig8` and `simDeliverForge`!),
`.samplePt`, and any `ChalTargetPrimOK` challenger `QueryCode`! -/
theorem mkSessQueryCodeAll_ok {primCap B : ℕ}
 (hw0 : 0 < w) (hprimCap : Fits w primCap)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
 [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
 (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
 (hSplitW : ∀ (q : W.Domain) (a : W.Range q), BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
 BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
 (hI : WireBij W I)
 (A : AnsPred (sBaseI))
 (hAprimL : ∀ g₁ x y, A (.inl g₁) x y ↔ sessWireAnsA hI primCap (.inl g₁) x y)
 (hAprimR : ∀ g₂ x y, A (.inr (.inl g₂)) x y ↔ sessWireAnsA hI primCap (.inr (.inl g₂)) x y)
 (chalQC : QueryCode I) (M : RAMMacros)
 (hChal : ChalTargetPrimOK (B := B) hw0 hI A chalQC M) :
    let f := sReFn hw0
    let J_re := reSampI (sBaseI) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := aSessOps) (I := J_re) w M (sEnc) A B (fun _ => True)
      (reSampQC f (mkSessQueryCodeAll hI w hw0 primCap chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have mkP : ∀ (g : (sBaseI).Tag), (∀ x y, A g x y ↔ sessWireAnsA hI primCap g x y) →
      (ha : adm ℓ Pt ((sBaseI).cod g) = true) →
      layNoNatTag (sLay ℓ Pt ((sBaseI).cod g) (adm_noTbl _ ha)) = true →
      (S0 : NSerI w sEnc regQ ((sBaseI).dom g) []) →
      (∀ x, S0.bits x = BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)) →
      (∀ x y, primAddAnsBits ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc sEnc (sLay ℓ Pt ((sBaseI).cod g) (adm_noTbl _ ha)) y) →
      let e := mkSessPrimTagCodePt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 primCap S0 (adm_noTbl _ ha)
      PrimOKC (O := aSessOps) (I := J_re) w M sEnc A e.1 e.2.1 e.2.2.1
        (d := J_re.dom g) (u := J_re.cod g) (fun _ => Comp.query (I := J_re) g (.var .zero))
        (fun x => B * J_re.qCost g + e.2.2.2 x) := fun g hA ha hno S0 hbits hlay =>
    PrimOKC.mono_time (sessTagPt_primOKC_of_iff (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI A M g
      hA ha hno S0 hbits hlay) (fun _ => Nat.le_add_left _ _)
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) _
  · exact nomatch h
  · exact mkP (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) (hAprimL _) rfl rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (fun _ y => (sLay_layEnc PK _ y).symm)
  · exact mkP (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) (hAprimL _) (symCod_adm o) (by cases o <;> rfl)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (fun _ y => (symCod_layEnc o _ y).symm)
  · exact mkP (.inl ⟨.inl (.inl (.inr o)), h⟩) (hAprimL _) (grpCod_adm o) (by cases o <;> rfl)
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (fun _ y => (grpCod_layEnc o _ y).symm)
  · exact mkP (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) (hAprimL _) rfl rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm)
  · cases o with
    | decEncCheck =>
        exact mkP (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) (hAprimL _) rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (fun _ y => (sLay_layEnc .bool _ y).symm)
    | checkRatchetKeyOnCurve =>
        exact mkP (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) (hAprimL _) rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (fun _ y => (sLay_layEnc .bool _ y).symm)
  · by_cases ho : spqrOpFlat o = true
    · have hE := mkP (.inl ⟨.inr o, h⟩) (hAprimL _) (spqrCod_adm o) (by cases o <;> rfl)
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
        (fun _ y => (spqrCod_layEnc o _ y).symm)
      simpa only [reSampQC, mkSessQueryCodeAll, ho, ↓reduceDIte] using hE
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      exact mkP (.inl ⟨.inr .spqrChainAddEpoch, h⟩) (hAprimL _) (spqrCod_adm .spqrChainAddEpoch) rfl
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (spqrCod_layEnc .spqrChainAddEpoch _ y).symm)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact mkP (.inr (.inl ⟨.base .pt, h⟩)) (hAprimR _) rfl rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
        (fun _ y => (sLay_layEnc PtT _ y).symm)
  · exact hChal.chal_ok g₀

/-- **Closed all-tag `RedGenOK1` at `B = 35`, `RAMMacros.none` (`64 ≤ w ≤ 192`)** for ANY
`atomicSessionOps` reduction (including `simFig8` and `simDeliverForge`, which use
`.spqr .spqrChainAddEpoch`!) given `ChalTargetPrimOK` on the target interface! -/
theorem sessRedGenOK1_allTags {primCap : ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hprimCap : Fits w primCap)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
 [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
 (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
 (hSplitW : ∀ (q : W.Domain) (a : W.Range q), BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
 BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
 (hI : WireBij W I)
 (A : AnsPred (sBaseI))
 (hAprimL : ∀ g₁ x y, A (.inl g₁) x y ↔ sessWireAnsA hI primCap (.inl g₁) x y)
 (hAprimR : ∀ g₂ x y, A (.inr (.inl g₂)) x y ↔ sessWireAnsA hI primCap (.inr (.inl g₂)) x y)
 (chalQC : QueryCode I)
 (hChal : ChalTargetPrimOK (w := w) (B := 35)
 (Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64) hI A chalQC RAMMacros.none)
 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {rIn aIn aOut out : Ty (sSig)}
 (R : CostedReduction (aSessOps) (withAtomicSmp I) G Cd rIn aIn aOut out)
 (hOps : RedOps (fun o => sessUnliftedOpB o = true) R) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
    let f := sReFn hw0
    let J_re := reSampI (sBaseI) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    @RedGenOK1 _ (aSessOps) _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (sEnc) A
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (mkSessQueryCodeAll hI w hw0 primCap chalQC)))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  intro hw0 f
  have hAllU : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {Γ' : List (Ty S')} {t' : Ty S'} (cm : Comp O' I' Γ' t'),
      QueriesIn (fun _ : I'.Tag => True) cm := by
    intro _ _ _ _ _ _ _ cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => trivial
    | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | foldM _ _ _ _ ih => exact ih
    | consumeFirstM _ _ _ _ ih => exact ih
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 hI (mkSessQueryCodeAll hI w hw0 primCap chalQC) (fun _ => True)
    R hOps
    ⟨hAllU _, hAllU _, hAllU _⟩
    (mkSessQueryCodeAll_ok hw0 hprimCap hPt hLawful hSplitW hI A hAprimL hAprimR chalQC RAMMacros.none hChal)

end AutoVars

end NormalizedQueryPrim

end Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
