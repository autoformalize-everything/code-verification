/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore -- proof-setup: allow-public-import FB3AParams, FB3ACapCls, MPrimBlock, fb3aCapPred, kiCapHubCore, mprimGuardQueryCode, relocR2Unit, relocR2BodyLen, r2MPrimBlocksAux appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import CfgQueryBudget, ProgAt, liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import InstrAllowed, ProgAllowed appear in public signatures
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import ProofLib.Solvers

/-!
# Parametric Unconditional 6-Cap `QueryBounded` & `AllGameQueriesFit` (`FlatBank3AbortCaps`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides the shared parametric syntactic 6-cap budget framework (`Bank3CapLayout` /
`Bank3CapLayoutValid`) covering both Bank-`0..3` flat linked machines (`FB3AParams` and
`FlatModel1Params`), establishing unconditional `CfgQueryBudget` across all 6 query classes
(`mp`, `tot`, `ro`, `send`, `recv`, `on`), `AllGameQueriesFit`, `KeyIndMPrimProgQueryBounded`,
and `AllMPrimKeyIndQueriesFit`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep evalOracleRAM ramLoad
  ramRunPhase ramRunWithin ramStep ramStepWithin unpackWords)
open _root_.SignalPqxdh (KeyIndAdversary KeyIndQuery QueryBounded QueryBudget Setup isGameQuery
  isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndRoQuery isKeyIndSendQuery keyIndSpec primImpl)
open CryptoVerification.E2E.Abstract (AllMPrimKeyIndQueriesFit KeyIndMPrimProgQueryBounded MPrimGA
  ModelPrimBundle isMPrimKeyIndQuery simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allQ_bind allQ_liftM_probComp
  allQ_query allQ_query_bind_iff allQ_simulateQ)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt ProgAt.split_append
  binTreeAux isQueryBoundP_evalOracleRAM_of_cfgBudget isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (concatPackToACode fA fR linkRegs
  queryAddrPre queryAddrPre_length ramLoadAtBankCode regALen regAOut regAPtr regBank regBankSz
  regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3
  regW regZero relocHaltCode streamAppendCode sysReg sysReg_ne sysReg_ne_fR unpackWords_getElem
  unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispBasePC
  binTreeAux_progAllowed compileAdvUnit_progAllowed concatPackToACode_progAllowed
  progAllowed_append ramLoadAtBankCode_progAllowed streamAppendCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStub compileCallHStubsAux
  compileCallQStub compileCallQStubsAux extractBoolBitCode idxTableCode idxTableCode_progAllowed
  loadBoolAtBankCode qRouter2Code regHubCaller wordShiftLeft1Code wordShiftRight1PackCode)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage hrChain rChain
  regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callDispLeaves2 callOff2
  compileCallBodyAux2 compileCallInstr2 relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank stagePhaseRouterCode)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3ACapCls FB3AParams
  MPrimBlock decodeEncodeLenLe_keyIndQuery fb3aCapPred fb3aJ0 fb3aJ1 fbBhTot fbCapOn fbCapR1Mp
  fbCapR2Mp fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbKindGuardCode fbMaxKiLen
  isAnyProtectedReg isAnyProtectedReg_fA isAnyProtectedReg_fR_of_range isAnyProtectedReg_sys_of_ge3
  isCapGuardReg isGuardConstReg kiCapHubCore kiSubCls ki_mask_classify mprimGuardQueryCode
  mprimGuardQueryCode_length r2MPrimBlock r2MPrimBlock_core_ok r2MPrimBlocksAux
  r2MPrimBlocksAux_disjoint r2MPrimBlocksAux_gap r2MPrimBlocksAux_mem_bounds
  r2MPrimBlocksAux_ne_off r2ThreeBlocks r2ThreeBlocks_gap_eq r2ThreeBlocks_mem_cases
  r2ThreeBlocks_split relocR2BodyAux relocR2BodyLen relocR2BodyLen_le_unitLen relocR2Body_length
  relocR2Disp relocR2DispLeaves relocR2DispPC relocR2Instr relocR2InstrLen relocR2Instr_length
  relocR2Off_le_bodyLen relocR2QueryCode relocR2Target relocR2Unit)

local notation:max "CReg " rA:arg => Fin (linkRegs rChain rA)
local notation:max "CProg " rA:arg => RAMProgram (linkRegs rChain rA)
local notation:max "CCfg " rA:arg => RAMCfg (linkRegs rChain rA)
local notation:max "WKI " ℓ:arg Pt:arg S:arg => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "OComp " sp:arg => OracleComp (unifSpec + sp)

/-! ## §1. Local Step Inversion, Bit-0 Sum Decode & Register Helpers -/

section StepHelpers

private def evalCond {r : ℕ} : RAMCond r → (Fin r → ℕ) → Bool
  | .eq i j, regs => decide (regs i = regs j)
  | .lt i j, regs => decide (regs i < regs j)

private theorem next_of_ramStepWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c))
    (hp : p[c.pc]? = some instr) :
    match instr with
    | .const d v => Fits w v ∧ c'.pc = c.pc + 1 ∧ c'.data = c.data.set d v
    | .copy d s => c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (c.data.regs s)
    | .bin op d i j =>
        Fits w (op.eval (c.data.regs i) (c.data.regs j)) ∧
        c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (op.eval (c.data.regs i) (c.data.regs j))
    | .load d a => c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (c.data.mem (c.data.regs a))
    | .store a s =>
        c'.pc = c.pc + 1 ∧ c'.data.regs = c.data.regs ∧
        c'.data.mem = Function.update c.data.mem (c.data.regs a) (c.data.regs s)
    | .jump t => c'.pc = t ∧ c'.data = c.data
    | .branch cnd t =>
        c'.pc = (if evalCond cnd c.data.regs then t else c.pc + 1) ∧ c'.data = c.data
    | .rand d _ => ∃ v, Fits w v ∧ c'.pc = c.pc + 1 ∧ c'.data = c.data.set d v
    | .query ptr len _ outLen =>
        ∃ q rem nBits m', BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) ∧
          c'.pc = c.pc + 1 ∧ c'.data = ⟨Function.update c.data.regs outLen nBits, m'⟩
    | .macro _ _ _ _ _ => False
    | .halt _ _ => False := by
  unfold ramStepWithin at hst; simp only [hp] at hst
  split_ifs at hst with hpre
  · rw [mem_support_bind_iff] at hst
    obtain ⟨s, hs0, hs1⟩ := hst
    unfold ramStep at hs0; rw [hp] at hs0
    have hNextEq : ∀ {c₁ : RAMCfg r},
        RAMStep.next c' ∈ support ((if c₁.time ≤ maxTime then pure (RAMStep.next c₁) else pure RAMStep.fault) :
          OComp spec (RAMStep r)) → c' = c₁ := fun h => by
      split_ifs at h <;> simp at h; exact h
    cases instr with
    | const d v | bin op d i j =>
        dsimp only at hs0 ⊢; split_ifs at hs0 with hF
        · simp at hs0; subst hs0; obtain rfl := hNextEq hs1; exact ⟨hF, rfl, rfl⟩
        · simp at hs0; subst hs0; simp at hs1
    | copy d src | load d a | jump t =>
        simp at hs0; subst hs0; obtain rfl := hNextEq hs1; exact ⟨rfl, rfl⟩
    | store a src => simp at hs0; subst hs0; obtain rfl := hNextEq hs1; exact ⟨rfl, rfl, rfl⟩
    | branch cnd t =>
        cases cnd <;> {
          dsimp only [evalCond] at hs0 ⊢
          split_ifs at hs0 with hcnd <;> {
            simp at hs0; subst hs0; obtain rfl := hNextEq hs1; exact ⟨by simp [hcnd], rfl⟩
          }
        }
    | rand d src =>
        dsimp only at hs0 ⊢; rw [mem_support_bind_iff] at hs0; obtain ⟨v, -, hv⟩ := hs0
        split_ifs at hv with hF
        · simp at hv; subst hv; obtain rfl := hNextEq hs1; exact ⟨v.val, hF, rfl, rfl⟩
        · simp at hv; subst hv; simp at hs1
    | query ptr len outR outLen =>
        dsimp only at hs0 ⊢; split_ifs at hs0 with hFA
        · cases hDec : BitCodec.decode (α := spec.Domain)
              (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
          | none => simp [hDec] at hs0; subst hs0; simp at hs1
          | some qr =>
              rw [hDec, mem_support_bind_iff] at hs0; obtain ⟨ans, -, hans⟩ := hs0
              split_ifs at hans with hFO
              · simp at hans; subst hans; obtain rfl := hNextEq hs1; exact ⟨qr.1, qr.2, _, _, by simp, rfl, rfl⟩
              · simp at hans; subst hans; simp at hs1
        · simp at hs0; subst hs0; simp at hs1
    | «macro» _ _ _ _ _ =>
        dsimp only at hs0; split_ifs at hs0 <;> simp [RAMMacros.none] at hs0 <;> subst hs0 <;> simp at hs1
    | halt _ _ =>
        dsimp only at hs0; split_ifs at hs0 <;> simp at hs0 <;> subst hs0 <;> dsimp only at hs1 <;> (try split_ifs at hs1) <;> simp at hs1
  · simp at hst

private theorem and_one_eq_zero_iff (x : ℕ) : x &&& 1 = 0 ↔ x.testBit 0 = false := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]; simp only [decide_eq_false_iff_not]; omega

private theorem and_one_eq_zero_of_ne_one (x : ℕ) (h : x &&& 1 ≠ 1) : x &&& 1 = 0 := by
  rw [Nat.and_one_is_mod] at h ⊢; omega

private theorem decode_sum_and_one {α β : Type} [BitCodec α] [BitCodec β]
    {w : ℕ} (hw : 1 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ} {q : α ⊕ β} {rem : List Bool}
    (hDec : BitCodec.decode (α := α ⊕ β) (unpackWords w mem addr len) = some (q, rem)) :
    1 ≤ len ∧
    (∀ a, q = .inl a → mem addr &&& 1 = 0 ∧ ∃ rest, unpackWords w mem addr len = false :: rest ∧
        BitCodec.decode (α := α) rest = some (a, rem)) ∧
    (∀ b, q = .inr b → mem addr &&& 1 ≠ 0 ∧ ∃ rest, unpackWords w mem addr len = true :: rest ∧
        BitCodec.decode (α := β) rest = some (b, rem)) := by
  rcases hbs : unpackWords w mem addr len with _ | ⟨b0, rest⟩
  · rw [hbs] at hDec; simp [BitCodec.decode] at hDec
  have hLenEq : (b0 :: rest).length = len :=
    hbs ▸ unpackWords_length (w := w) (by omega) mem addr len
  have hPos : 1 ≤ len := by simp at hLenEq; omega
  have hBit0 : (mem addr).testBit 0 = b0 := by
    have hG := unpackWords_getElem (w := w) (by omega) mem addr len 0 hPos
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, hbs, List.getElem_cons_zero] at hG
    exact hG.symm
  rw [hbs] at hDec
  cases b0
  · have hAnd0 : mem addr &&& 1 = 0 := (and_one_eq_zero_iff _).2 hBit0
    change ((BitCodec.decode (α := α) rest).map fun (a, t) => (Sum.inl a, t)) = some (q, rem) at hDec
    rw [Option.map_eq_some_iff] at hDec
    obtain ⟨⟨a0, rem0⟩, hSub, hEq⟩ := hDec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hPos, (fun a ha => by cases ha; exact ⟨hAnd0, rest, rfl, hSub⟩), (fun _ hb => by cases hb)⟩
  · have hAndNe : mem addr &&& 1 ≠ 0 := fun h0 => by
      have := (and_one_eq_zero_iff _).1 h0; rw [hBit0] at this; cases this
    change ((BitCodec.decode (α := β) rest).map fun (b, t) => (Sum.inr b, t)) = some (q, rem) at hDec
    rw [Option.map_eq_some_iff] at hDec
    obtain ⟨⟨b1, rem1⟩, hSub, hEq⟩ := hDec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hPos, (fun _ ha => by cases ha), (fun b hb => by cases hb; exact ⟨hAndNe, rest, rfl, hSub⟩)⟩

private theorem set_regs_eq {r : ℕ} (d : RAMData r) (rg : Fin r) (v : ℕ) :
    (d.set rg v).regs = Function.update d.regs rg v := rfl

private theorem set_mem_eq {r : ℕ} (d : RAMData r) (rg : Fin r) (v : ℕ) :
    (d.set rg v).mem = d.mem := rfl

private theorem upd_ne_val {r : ℕ} {regs : Fin r → ℕ} {a b : Fin r} {v : ℕ}
    (h : b.val ≠ a.val) : Function.update regs a v b = regs b :=
  Function.update_of_ne (fun heq => h (congrArg Fin.val heq)) v regs

private theorem update_not_prot {r_A : ℕ} {regs : CReg r_A → ℕ} {d rg : CReg r_A} {v : ℕ}
    (hNP : isAnyProtectedReg d = false) (hP : isAnyProtectedReg rg = true) :
    Function.update regs d v rg = regs rg :=
  Function.update_of_ne (fun h => by rw [h] at hP; rw [hP] at hNP; cases hNP) v regs

theorem isAnyProtectedReg_false_of_val {r_A : ℕ} (rg : CReg r_A)
    (h : 3 ≤ rg.val ∧ (rg.val < 62 ∨ 70 ≤ rg.val)) : isAnyProtectedReg rg = false :=
  FlatBank3AbortCore.isAnyProtectedReg_false_of_val rg h

theorem not_prot_sys {r_A : ℕ} (k : ℕ) (hk : k < 22) (h3 : 3 ≤ k) :
    (!isAnyProtectedReg (sysReg (r_R := rChain) (r_A := r_A) k hk)) = true := by
  simp [isAnyProtectedReg_sys_of_ge3 k hk h3]

theorem not_prot_fR {r_A : ℕ} (j : Fin rChain) (hj : j.val < 40 ∨ 48 ≤ j.val) :
    (!isAnyProtectedReg (fR (r_A := r_A) j)) = true := by
  simp [isAnyProtectedReg_fR_of_range j hj]

theorem not_prot_fA {r_A : ℕ} (j : Fin r_A) :
    (!isAnyProtectedReg (fA (r_R := rChain) j)) = true := by
  simp [isAnyProtectedReg_fA j]

theorem progAllowed_getElem {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {prog seg : RAMProgram r} {basePC pc : ℕ}
    (hAt : ProgAt prog basePC seg) (hAll : ProgAllowed regOK tgtOK seg)
    (hlo : basePC ≤ pc) (hhi : pc < basePC + seg.length) :
    ∃ ins, prog[pc]? = some ins ∧ InstrAllowed regOK tgtOK ins := by
  have hk : pc - basePC < seg.length := by omega
  have h0 := hAt (pc - basePC) hk
  rw [show basePC + (pc - basePC) = pc by omega] at h0
  exact ⟨seg[pc - basePC]'hk, h0, hAll _ (List.getElem_mem hk)⟩

theorem foldl_update_eq_of_not_mem {r : ℕ} :
    ∀ (xs : List (Fin r × ℕ)) (f : Fin r → ℕ) (k : Fin r), k ∉ xs.map Prod.fst →
      xs.foldl (fun acc kv => Function.update acc kv.1 kv.2) f k = f k
  | [], _, _, _ => rfl
  | (a, b) :: xs, f, k, hNM => by
      simp only [List.map_cons, List.mem_cons, not_or] at hNM
      rw [List.foldl_cons, foldl_update_eq_of_not_mem xs _ k hNM.2]
      exact Function.update_of_ne hNM.1 b f

theorem bootConsts_nodup_of_vals {r : ℕ} (cs : List (Fin r × ℕ))
    (h : (cs.map fun kv => kv.1.val).Nodup) : (cs.map Prod.fst).Nodup :=
  List.Nodup.of_map Fin.val (by simpa [List.map_map, Function.comp_def] using h)

theorem foldl_update_eq_of_mem_nodup {r : ℕ} :
    ∀ (xs : List (Fin r × ℕ)) (f : Fin r → ℕ) (k : Fin r) (v : ℕ),
      (k, v) ∈ xs → (xs.map Prod.fst).Nodup →
      xs.foldl (fun acc kv => Function.update acc kv.1 kv.2) f k = v
  | [], _, _, _, hMem, _ => by cases hMem
  | (a, b) :: xs, f, k, v, hMem, hNd => by
      simp only [List.map_cons, List.nodup_cons] at hNd
      simp only [List.mem_cons] at hMem
      rcases hMem with hEq | hTail
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [List.foldl_cons, foldl_update_eq_of_not_mem xs _ k hNd.1]
        exact Function.update_self k v f
      · rw [List.foldl_cons]
        exact foldl_update_eq_of_mem_nodup xs _ k v hTail hNd.2

private theorem upd_consts_of_not_prot {w n_ki r_A : ℕ}
    {regs : CReg r_A → ℕ} {d : CReg r_A} {v : ℕ} (hNP : isAnyProtectedReg d = false)
    (hZ : regs regZero = 0) (h1 : regs regOne = 1) (hW : regs regW = w)
    (hM : regs fbMaxKiLen = min (n_ki + 1) (2 ^ w - 1)) :
    Function.update regs d v regZero = 0 ∧ Function.update regs d v regOne = 1 ∧
    Function.update regs d v regW = w ∧
    Function.update regs d v fbMaxKiLen = min (n_ki + 1) (2 ^ w - 1) :=
  ⟨(update_not_prot hNP (by simp [isAnyProtectedReg, isGuardConstReg])).trans hZ,
   (update_not_prot hNP (by simp [isAnyProtectedReg, isGuardConstReg])).trans h1,
   (update_not_prot hNP (by simp [isAnyProtectedReg, isGuardConstReg])).trans hW,
   (update_not_prot hNP (by simp [isAnyProtectedReg, isGuardConstReg])).trans hM⟩

end StepHelpers

/-! ## §2. Parametric `Bank3CapLayout` & Shared `relocR2Unit` Inert Classification -/

section ParametricCapLayout

/-- Parametric Bank-`0..3` syntactic 6-cap layout unifying `FB3AParams` (2-stage CLI) and
`FlatModel1Params` (1-stage Model). -/
structure Bank3CapLayout where
  w : ℕ
  n_ki : ℕ
  r_A : ℕ
  abortPC : ℕ
  kiHubPC : ℕ
  c_R1_cap : ℕ
  c_R2_cap : ℕ
  q_ro_cap : ℕ
  q_send_cap : ℕ
  q_recv_cap : ℕ
  q_on_cap : ℕ
  q_tot_cap : ℕ
  bootConsts : List (CReg r_A × ℕ)
  bootJumpPC : ℕ
  prog : CProg r_A
  allMPrimBlocks : List (MPrimBlock r_A)

namespace Bank3CapLayout

abbrev regs (L : Bank3CapLayout) : ℕ := linkRegs rChain L.r_A

abbrev bootLen (L : Bank3CapLayout) : ℕ := L.bootConsts.length + 1

@[expose] def bootSeg (L : Bank3CapLayout) : RAMProgram L.regs :=
  (L.bootConsts.map fun kv => RAMInstr.const kv.1 kv.2) ++ [.jump L.bootJumpPC]

@[expose] def findMPrimBlock (L : Bank3CapLayout) (pc : ℕ) : Option (MPrimBlock L.r_A) :=
  L.allMPrimBlocks.find? fun b => decide (b.startPC ≤ pc ∧ pc ≤ b.startPC + 6)

@[expose] def SafeJumpTarget (L : Bank3CapLayout) (t : ℕ) : Prop := L.bootLen ≤ t ∧
  ¬ (L.kiHubPC + 1 ≤ t ∧ t ≤ L.kiHubPC + 36) ∧
  ∀ b ∈ L.allMPrimBlocks, ¬ (b.startPC + 1 ≤ t ∧ t ≤ b.startPC + 6)

@[expose] def capInit (L : Bank3CapLayout) : FB3ACapCls → ℕ
  | .mp => L.c_R1_cap + L.c_R2_cap
  | .tot => L.q_tot_cap
  | .ro => L.q_ro_cap
  | .send => L.q_send_cap
  | .recv => L.q_recv_cap
  | .on => L.q_on_cap

theorem findMPrimBlock_some_mem {L : Bank3CapLayout} {pc : ℕ} {b : MPrimBlock L.r_A}
    (h : L.findMPrimBlock pc = some b) :
    b ∈ L.allMPrimBlocks ∧ b.startPC ≤ pc ∧ pc ≤ b.startPC + 6 := by
  unfold findMPrimBlock at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [decide_eq_true_eq] at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem findMPrimBlock_eq_some_of_gap {L : Bank3CapLayout}
    (hGap : ∀ b₁ ∈ L.allMPrimBlocks, ∀ b₂ ∈ L.allMPrimBlocks,
      b₁ = b₂ ∨ b₁.startPC + 14 ≤ b₂.startPC ∨ b₂.startPC + 14 ≤ b₁.startPC)
    {b : MPrimBlock L.r_A} (hb : b ∈ L.allMPrimBlocks)
    {pc : ℕ} (h1 : b.startPC ≤ pc) (h2 : pc ≤ b.startPC + 6) :
    L.findMPrimBlock pc = some b := by
  cases hF : L.findMPrimBlock pc with
  | none =>
      unfold findMPrimBlock at hF
      rw [List.find?_eq_none] at hF
      exact absurd (by simp [h1, h2]) (hF b hb)
  | some b' =>
      obtain ⟨hb', h1', h2'⟩ := findMPrimBlock_some_mem hF
      rcases hGap b' hb' b hb with rfl | hG | hG <;> [rfl; omega; omega]

end Bank3CapLayout

@[expose] def capLiveReg {r_A : ℕ} (cls : FB3ACapCls) (regs : CReg r_A → ℕ) : ℕ :=
  match cls with
  | .mp => regs fbCapR1Mp + regs fbCapR2Mp
  | .tot => regs fbCapTot
  | .ro => regs fbCapRo
  | .send => regs fbCapSend
  | .recv => regs fbCapRecv
  | .on => regs fbCapOn

@[expose] def pendingKiHub (cls : FB3ACapCls) (off w0 : ℕ) : ℕ :=
  match cls with
  | .mp => 0
  | .tot => if 14 ≤ off then 1 else 0
  | .ro => if off = 35 ∨ (off = 36 ∧ w0 &&& 2047 = 431) then 1 else 0
  | .on => if (20 ≤ off ∧ off ≤ 32) ∨ (off = 36 ∧ w0 &&& 2047 ≠ 431) then 1 else 0
  | .send => if off = 29 ∨ (off = 36 ∧ w0 &&& 2047 ≠ 431 ∧ w0 &&& 507 = 107) then 1 else 0
  | .recv => if off = 32 ∨ (off = 36 ∧ w0 &&& 2047 ≠ 431 ∧ w0 &&& 507 = 123) then 1 else 0

@[expose] def Bank3CapLayout.pendingAt (L : Bank3CapLayout) (cls : FB3ACapCls) (pc : ℕ)
    (regs : Fin L.regs → ℕ) : ℕ :=
  if L.kiHubPC ≤ pc ∧ pc ≤ L.kiHubPC + 36 then
    pendingKiHub cls (pc - L.kiHubPC) (regs regCur)
  else match L.findMPrimBlock pc with
    | some b => if cls = .mp ∧ pc = b.startPC + 6 then 1 else 0
    | none => 0

@[expose] def Bank3CapLayout.cfgCapB (L : Bank3CapLayout) (cls : FB3ACapCls)
    (c : RAMCfg L.regs) : ℕ :=
  if c.pc < L.bootLen then L.capInit cls
  else capLiveReg cls c.data.regs + L.pendingAt cls c.pc c.data.regs

/-- Pure `(regALen, regAPtr, regCur, mem)` invariant core indexed by stage `0..12`,
automatically preserved by any write outside `{regALen, regAPtr, regCur}`. -/
@[expose] def kiCoreOf (w n_ki : ℕ) (stage len ptr cur : ℕ) (mem : ℕ → ℕ) : Prop :=
  let s3 := len ≠ 0 ∧ cur = mem ptr ∧ cur &&& 1 ≠ 0
  let s4 := s3 ∧ len ≤ min (n_ki + 1) (2 ^ w - 1)
  let s5 := s4 ∧ cur &&& 682 ≠ 682
  let s6 := s5 ∧ cur &&& 426 ≠ 170
  let s7 := s6 ∧ cur &&& 2047 ≠ 431
  match stage with
  | 0 => True
  | 1 => len ≠ 0
  | 2 => len ≠ 0 ∧ cur = mem ptr
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | 6 => s6
  | 7 => s7
  | 8 => s7 ∧ cur &&& 507 ≠ 107
  | 9 => s7 ∧ cur &&& 507 ≠ 107 ∧ cur &&& 507 ≠ 123
  | 10 => s7 ∧ cur &&& 507 = 107
  | 11 => s7 ∧ cur &&& 507 = 123
  | 12 => s6 ∧ cur &&& 2047 = 431
  | _ => False

@[expose] def KiCore (w n_ki : ℕ) {r_A : ℕ} (stage : ℕ)
    (d : RAMData (linkRegs rChain r_A)) : Prop :=
  kiCoreOf w n_ki stage (d.regs regALen) (d.regs regAPtr) (d.regs regCur) d.mem

/-- Per-offset invariant inside a 7-instruction MPrimGA block (`off = pc - b.startPC ∈ 0..6`). -/
@[expose] def MPrimBlkInv {r_A : ℕ} (b : MPrimBlock r_A) (off : ℕ)
    (d : RAMData (linkRegs rChain r_A)) : Prop :=
  let c2 := d.regs b.rLen ≠ 0 ∧ d.regs regCur = d.mem (d.regs b.rPtr)
  let c4 := c2 ∧ d.regs regCur &&& 1 = 0
  match off with
  | 0 => True
  | 1 => d.regs b.rLen ≠ 0
  | 2 => c2
  | 3 => c2 ∧ d.regs regTmp3 = d.regs regCur &&& 1
  | 4 | 6 => c4
  | 5 => c4 ∧ 1 ≤ d.regs b.capR
  | _ => False

/-- Core verified `KeyIndQuery` header invariant inside `kiCapHubCore` (`off ≥ 12`). -/
@[expose] def KiBase12 (w n_ki : ℕ) {r_A : ℕ} (d : RAMData (linkRegs rChain r_A)) : Prop :=
  KiCore w n_ki 6 d

/-- Per-offset invariant inside the 37-instruction `kiCapHubCore` (`off = pc - kiHubPC ∈ 0..36`). -/
@[expose] def KiHubBlkInv (w n_ki : ℕ) {r_A : ℕ} (off : ℕ)
    (d : RAMData (linkRegs rChain r_A)) : Prop :=
  match off with
  | 0 => True
  | 1 => KiCore w n_ki 1 d
  | 2 => KiCore w n_ki 2 d
  | 3 => KiCore w n_ki 2 d ∧ d.regs regTmp3 = d.regs regCur &&& 1
  | 4 => KiCore w n_ki 3 d
  | 5 => KiCore w n_ki 4 d
  | 6 => KiCore w n_ki 4 d ∧ d.regs regTmp3 = 682
  | 7 => KiCore w n_ki 4 d ∧ d.regs regTmp3 = 682 ∧ d.regs regSrcB = d.regs regCur &&& 682
  | 8 => KiCore w n_ki 5 d
  | 9 => KiCore w n_ki 5 d ∧ d.regs regTmp3 = 426
  | 10 => KiCore w n_ki 5 d ∧ d.regs regSrcB = d.regs regCur &&& 426
  | 11 => KiCore w n_ki 5 d ∧ d.regs regSrcB = d.regs regCur &&& 426 ∧ d.regs regTmp3 = 170
  | 12 | 14 | 36 => KiCore w n_ki 6 d
  | 13 => KiCore w n_ki 6 d ∧ 1 ≤ d.regs fbCapTot
  | 15 => KiCore w n_ki 6 d ∧ d.regs regTmp3 = 2047
  | 16 => KiCore w n_ki 6 d ∧ d.regs regSrcB = d.regs regCur &&& 2047
  | 17 => KiCore w n_ki 6 d ∧ d.regs regSrcB = d.regs regCur &&& 2047 ∧ d.regs regTmp3 = 431
  | 18 | 20 => KiCore w n_ki 7 d
  | 19 => KiCore w n_ki 7 d ∧ 1 ≤ d.regs fbCapOn
  | 21 => KiCore w n_ki 7 d ∧ d.regs regTmp3 = 507
  | 22 => KiCore w n_ki 7 d ∧ d.regs regSrcB = d.regs regCur &&& 507
  | 23 => KiCore w n_ki 7 d ∧ d.regs regSrcB = d.regs regCur &&& 507 ∧ d.regs regTmp3 = 107
  | 24 => KiCore w n_ki 8 d ∧ d.regs regSrcB = d.regs regCur &&& 507
  | 25 => KiCore w n_ki 8 d ∧ d.regs regSrcB = d.regs regCur &&& 507 ∧ d.regs regTmp3 = 123
  | 26 => KiCore w n_ki 9 d
  | 27 | 29 => KiCore w n_ki 10 d
  | 28 => KiCore w n_ki 10 d ∧ 1 ≤ d.regs fbCapSend
  | 30 | 32 => KiCore w n_ki 11 d
  | 31 => KiCore w n_ki 11 d ∧ 1 ≤ d.regs fbCapRecv
  | 33 | 35 => KiCore w n_ki 12 d
  | 34 => KiCore w n_ki 12 d ∧ 1 ≤ d.regs fbCapRo
  | _ => False

/-- Parametric syntactic configuration invariant for any `Bank3CapLayout`. -/
@[expose] def Bank3CapLayout.CapInv (L : Bank3CapLayout) (c : RAMCfg L.regs) : Prop :=
  if c.pc < L.bootLen then
    c.data.regs = (L.bootConsts.take c.pc).foldl (fun acc kv => Function.update acc kv.1 kv.2) (fun _ => 0)
  else
    c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 ∧
    c.data.regs regW = L.w ∧ c.data.regs fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1) ∧
    (L.kiHubPC ≤ c.pc ∧ c.pc ≤ L.kiHubPC + 36 → KiHubBlkInv L.w L.n_ki (c.pc - L.kiHubPC) c.data) ∧
    (∀ b, L.findMPrimBlock c.pc = some b → MPrimBlkInv b (c.pc - b.startPC) c.data)

/-- Proof obligations certifying a `Bank3CapLayout` for unconditional 6-cap budget preservation. -/
structure Bank3CapLayoutValid (L : Bank3CapLayout) : Prop where
  bootLen_le_kiHub : L.bootLen ≤ L.kiHubPC
  boot_progAt : ProgAt L.prog 0 L.bootSeg
  bootJump_safe : L.SafeJumpTarget L.bootJumpPC
  bootConsts_final :
    let r := L.bootConsts.foldl (fun acc kv => Function.update acc kv.1 kv.2) (fun _ => 0)
    r regZero = 0 ∧ r regOne = 1 ∧ r regW = L.w ∧
    r fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1) ∧
    r fbCapR1Mp ≤ L.c_R1_cap ∧ r fbCapR2Mp ≤ L.c_R2_cap ∧
    r fbCapRo ≤ L.q_ro_cap ∧ r fbCapSend ≤ L.q_send_cap ∧
    r fbCapRecv ≤ L.q_recv_cap ∧ r fbCapOn ≤ L.q_on_cap ∧ r fbCapTot ≤ L.q_tot_cap
  abort_safe : L.SafeJumpTarget L.abortPC
  kiHubExit_safe : L.SafeJumpTarget (L.kiHubPC + 37)
  kiHubCore_progAt : ProgAt L.prog L.kiHubPC (kiCapHubCore L.abortPC L.kiHubPC)
  kiHub_disjoint_mprim : ∀ b ∈ L.allMPrimBlocks,
    b.startPC + 7 < L.kiHubPC ∨ L.kiHubPC + 36 < b.startPC
  mprim_ge_boot : ∀ b ∈ L.allMPrimBlocks, L.bootLen ≤ b.startPC
  mprim_gap : ∀ b₁ ∈ L.allMPrimBlocks, ∀ b₂ ∈ L.allMPrimBlocks,
    b₁ = b₂ ∨ b₁.startPC + 14 ≤ b₂.startPC ∨ b₂.startPC + 14 ≤ b₁.startPC
  mprim_progAt : ∀ b ∈ L.allMPrimBlocks, ProgAt L.prog b.startPC
      (mprimGuardQueryCode b.rPtr b.rLen b.rOut b.rOutLen b.capR L.abortPC b.elsePC) ∧
    (b.capR = fbCapR1Mp ∨ b.capR = fbCapR2Mp) ∧
    b.rPtr ≠ regZero ∧ b.rPtr ≠ regOne ∧ b.rPtr ≠ regCur ∧ b.rPtr ≠ regTmp3 ∧
    b.rPtr ≠ fbCapR1Mp ∧ b.rPtr ≠ fbCapR2Mp ∧
    b.rLen ≠ regZero ∧ b.rLen ≠ regOne ∧ b.rLen ≠ regCur ∧ b.rLen ≠ regTmp3 ∧
    b.rLen ≠ fbCapR1Mp ∧ b.rLen ≠ fbCapR2Mp ∧
    b.rOutLen ≠ regZero ∧ b.rOutLen ≠ regOne ∧ b.rOutLen ≠ regW ∧ b.rOutLen ≠ fbMaxKiLen ∧
    isAnyProtectedReg b.rOutLen = false ∧ L.SafeJumpTarget b.elsePC
  classify_inert : ∀ {pc : ℕ}, L.bootLen ≤ pc → pc < L.prog.length →
    ¬ (L.kiHubPC ≤ pc ∧ pc ≤ L.kiHubPC + 36) → L.findMPrimBlock pc = none →
    ∃ ins, L.prog[pc]? = some ins ∧
      InstrAllowed (fun rg => !isAnyProtectedReg rg) L.SafeJumpTarget ins

private theorem binTreeAux_progAllowed_range {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regRet regTmp regVal : Fin r) (hTmp : regOK regTmp = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      (∀ p ∈ leaves, regOK p.1 = true ∧ tgtOK p.2) →
      (∀ t, basePC ≤ t → t < basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length →
        tgtOK t) →
      ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | 0, _, _, [], _, _ | _ + 1, _, _, [], _, _ => by simp [binTreeAux, InstrAllowed]
  | 0, _, _, [(o, t)], hL, _ | _ + 1, _, _, [(o, t)], hL, _ => by
      have := hL (o, t) (by simp); simp [binTreeAux, InstrAllowed, this.1, this.2]
  | 0, _, _, _ :: _ :: _, _, _ => by simp [binTreeAux, InstrAllowed]
  | fuel + 1, idxBase, basePC, a :: b :: rest, hL, hRange => by
      let ls := a :: b :: rest
      let m := ls.length / 2
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (ls.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (ls.take m)
      have hEq : binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ls =
          [.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL := rfl
      have hLenEq : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ls).length =
          2 + codeR.length + codeL.length := by
        rw [hEq]; simp [List.length_append]; omega
      have hCodeLPos : 0 < codeL.length := by
        dsimp only [codeL]
        cases hT : ls.take m with
        | nil => simp [binTreeAux]
        | cons _ xs =>
            cases xs with
            | nil => cases fuel <;> simp [binTreeAux]
            | cons _ _ => cases fuel <;> simp [binTreeAux, List.length_append]
      have hLeftOK : tgtOK leftPC :=
        hRange leftPC (by dsimp [leftPC]; omega) (by rw [hLenEq]; dsimp [leftPC]; omega)
      change ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ls)
      rw [hEq]
      refine progAllowed_append (progAllowed_append ?_ ?_) ?_
      · simp [ProgAllowed, InstrAllowed, hTmp, hLeftOK]
      · exact binTreeAux_progAllowed_range regRet regTmp regVal hTmp fuel (idxBase + m) (basePC + 2)
          (ls.drop m) (fun p hp => hL p (List.mem_of_mem_drop hp))
          (fun t ht1 ht2 => hRange t (by omega)
            (by rw [hLenEq]; change t < basePC + 2 + codeR.length at ht2; omega))
      · exact binTreeAux_progAllowed_range regRet regTmp regVal hTmp fuel idxBase leftPC
          (ls.take m) (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t ht1 ht2 => hRange t (by dsimp [leftPC] at ht1; omega)
            (by rw [hLenEq]; change t < leftPC + codeL.length at ht2; dsimp [leftPC] at ht2; omega))

private theorem relocR2Target_safeJumpTarget (L : Bank3CapLayout) {r₂ : ℕ}
    (p₂ : RAMProgram r₂) (basePC : ℕ)
    (hBoot : L.bootLen ≤ basePC) (hKiLt : L.kiHubPC + 36 < basePC)
    (hAbSafe : L.SafeJumpTarget L.abortPC)
    (hSp : ∀ b ∈ L.allMPrimBlocks, b.startPC + 6 < basePC ∨
      basePC + relocR2BodyLen p₂ ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux basePC p₂, b.startPC = x.1)
    (t : ℕ) : L.SafeJumpTarget (relocR2Target p₂ basePC L.abortPC t) := by
  unfold relocR2Target; split_ifs with ht
  · refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
    have hOffLe := relocR2Off_le_bodyLen p₂ t
    rcases hSp b hb with hlt | hge | ⟨x, hx, hxEq⟩
    · omega
    · omega
    · rw [hxEq] at hIn
      exact r2MPrimBlocksAux_ne_off basePC p₂ x t hx ht hIn
  · exact hAbSafe

private theorem relocR2BodyAux_nonBlock_ok (L : Bank3CapLayout) {r₂ : ℕ} (hr₂ : r₂ ≤ 256)
    (p₂ : RAMProgram r₂) (phIdx basePC exitPC : ℕ)
    (hBoot : L.bootLen ≤ basePC) (hKiLt : L.kiHubPC + 36 < basePC)
    (hKiSafe : L.SafeJumpTarget L.kiHubPC) (hEx : L.SafeJumpTarget exitPC)
    (hTgt : ∀ t, L.SafeJumpTarget (relocR2Target p₂ basePC L.abortPC t))
    (hFind : ∀ b ∈ L.allMPrimBlocks, ∀ pc, b.startPC ≤ pc → pc ≤ b.startPC + 6 →
      L.findMPrimBlock pc = some b)
    (hOther : ∀ b ∈ L.allMPrimBlocks, b.startPC + 6 < basePC ∨
      basePC + relocR2BodyLen p₂ ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux basePC p₂, b.startPC = x.1) :
    ∀ (curPC qIdx : ℕ) (rem : RAMProgram r₂) (pc : ℕ), basePC ≤ curPC →
      curPC + (rem.map relocR2InstrLen).sum = basePC + relocR2BodyLen p₂ →
      (∀ y ∈ r2MPrimBlocksAux basePC p₂, y.1 + 14 ≤ curPC ∨ y ∈ r2MPrimBlocksAux curPC rem) →
      (∀ y ∈ r2MPrimBlocksAux curPC rem, ∃ b ∈ L.allMPrimBlocks, b.startPC = y.1) →
      ProgAt L.prog curPC
        (relocR2BodyAux hr₂ p₂ phIdx basePC exitPC L.kiHubPC L.abortPC curPC qIdx rem) →
      curPC ≤ pc → pc < curPC + (rem.map relocR2InstrLen).sum → L.findMPrimBlock pc = none →
      ∃ ins, L.prog[pc]? = some ins ∧
        InstrAllowed (fun rg => !isAnyProtectedReg rg) L.SafeJumpTarget ins := by
  intro curPC qIdx rem
  induction rem generalizing curPC qIdx with
  | nil => intro pc _ _ _ _ _ h1 h2; simp at h2; omega
  | cons x xs ih =>
      intro pc hBaseLe hEndEq hSub hInAll hAt hlo hhi hNone
      have hEmbF : ∀ i : Fin r₂,
          isAnyProtectedReg (fR (r_A := L.r_A) (embStage fb3aJ1 hr₂ i)) = false := fun i =>
        isAnyProtectedReg_fR_of_range _ (Or.inr (by simp [embStage, fb3aJ1]; omega))
      dsimp only [relocR2BodyAux] at hAt
      obtain ⟨hHead, hTail⟩ := ProgAt.split_append hAt
      rw [relocR2Instr_length] at hTail
      simp only [List.map_cons, List.sum_cons] at hhi hEndEq
      by_cases hInHead : pc < curPC + relocR2InstrLen x
      · have hNoCur : ∀ y ∈ r2MPrimBlocksAux (curPC + relocR2InstrLen x) xs,
            curPC + relocR2InstrLen x + 7 ≤ y.1 := fun y hy =>
          (r2MPrimBlocksAux_mem_bounds (curPC + relocR2InstrLen x) xs y hy).1
        cases x with
        | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
            have hPC0 : pc = curPC := by simp [relocR2InstrLen] at hInHead; omega
            subst hPC0; have h0 := hHead 0 (by simp [relocR2Instr]); rw [Nat.add_zero] at h0
            exact ⟨_, h0, by simp [relocR2Instr, InstrAllowed, hEmbF d]⟩
        | load d _ =>
            refine progAllowed_getElem hHead ?_ hlo (by rw [relocR2Instr_length]; exact hInHead)
            simp [relocR2Instr, ProgAllowed, InstrAllowed, hEmbF d, regTmp1,
              isAnyProtectedReg_sys_of_ge3 16 (by decide) (by decide)]
        | store _ _ =>
            refine progAllowed_getElem hHead ?_ hlo (by rw [relocR2Instr_length]; exact hInHead)
            simp [relocR2Instr, ProgAllowed, InstrAllowed, regTmp1,
              isAnyProtectedReg_sys_of_ge3 16 (by decide) (by decide)]
        | jump t | branch _ t =>
            have hPC0 : pc = curPC := by simp [relocR2InstrLen] at hInHead; omega
            subst hPC0; have h0 := hHead 0 (by simp [relocR2Instr]); rw [Nat.add_zero] at h0
            exact ⟨_, h0, by simp [relocR2Instr, InstrAllowed, hTgt t]⟩
        | «macro» _ _ _ _ _ =>
            have hPC0 : pc = curPC := by simp [relocR2InstrLen] at hInHead; omega
            subst hPC0; have h0 := hHead 0 (by simp [relocR2Instr]); rw [Nat.add_zero] at h0
            exact ⟨_, h0, by simp [relocR2Instr, InstrAllowed]⟩
        | halt _ _ =>
            have hSafe3 : L.SafeJumpTarget (curPC + 3) := by
              refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
              rcases hOther b hb with hlt | hge | ⟨y, hy, hyEq⟩
              · omega
              · simp [relocR2InstrLen] at hEndEq; omega
              · rw [hyEq] at hIn
                rcases hSub y hy with hB | hH
                · omega
                · simp [r2MPrimBlocksAux] at hH
                  have := hNoCur y hH; simp [relocR2InstrLen] at this; omega
            refine progAllowed_getElem hHead ?_ hlo (by rw [relocR2Instr_length]; exact hInHead)
            simp [relocR2Instr, relocHaltCode, ProgAllowed, InstrAllowed, hEx, hSafe3,
              regOutPtr, regOutLen, isAnyProtectedReg_sys_of_ge3 14 (by decide) (by decide),
              isAnyProtectedReg_sys_of_ge3 15 (by decide) (by decide)]
        | query ptr len outR outLen =>
            simp only [relocR2InstrLen] at hInHead hEndEq
            have hMemCur : (curPC + 7, len, outLen) ∈
                r2MPrimBlocksAux curPC (.query ptr len outR outLen :: xs) := by
              simp [r2MPrimBlocksAux]
            obtain ⟨bCur, hbCurMem, hbCurStart⟩ := hInAll _ hMemCur
            have hNotInMp : ¬ (curPC + 7 ≤ pc ∧ pc ≤ curPC + 13) := fun hMp => by
              have hEq := hFind bCur hbCurMem pc (by omega) (by omega)
              rw [hNone] at hEq; simp at hEq
            have hSafeWithin : ∀ t, (t = curPC + 3 ∨ t = curPC + 6 ∨ t = curPC + 7 ∨ t = curPC + 21) →
                L.SafeJumpTarget t := fun t ht => by
              refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
              rcases hOther b hb with hlt | hge | ⟨y, hy, hyEq⟩
              · omega
              · omega
              · rw [hyEq] at hIn
                rcases hSub y hy with hB | hH
                · omega
                · simp only [r2MPrimBlocksAux, List.mem_cons] at hH
                  rcases hH with rfl | hTl
                  · rcases ht with rfl | rfl | rfl | rfl <;> omega
                  · have := hNoCur y hTl; simp [relocR2InstrLen] at this
                    rcases ht with rfl | rfl | rfl | rfl <;> omega
            dsimp only [relocR2Instr, relocR2QueryCode] at hHead
            obtain ⟨h12, hTailQ⟩ := ProgAt.split_append hHead
            obtain ⟨hPre, _⟩ := ProgAt.split_append h12
            rw [List.length_append, queryAddrPre_length, mprimGuardQueryCode_length] at hTailQ
            by_cases hPreCase : pc < curPC + 7
            · refine progAllowed_getElem hPre ?_ hlo (by rw [queryAddrPre_length]; exact hPreCase)
              simp [queryAddrPre, ProgAllowed, InstrAllowed, regTmp1, regTmp2,
                isAnyProtectedReg_sys_of_ge3 16 (by decide) (by decide),
                isAnyProtectedReg_sys_of_ge3 17 (by decide) (by decide),
                hSafeWithin _ (Or.inl rfl), hSafeWithin _ (Or.inr (Or.inl rfl)),
                hSafeWithin _ (Or.inr (Or.inr (Or.inl rfl)))]
            · refine progAllowed_getElem hTailQ ?_ (by omega) (by simp; omega)
              simp [ProgAllowed, InstrAllowed, hSafeWithin _ (Or.inr (Or.inr (Or.inr rfl))),
                hKiSafe, regAPtr, regALen, regAOut, regRetIdx, regHubCaller,
                isAnyProtectedReg_sys_of_ge3 10 (by decide) (by decide),
                isAnyProtectedReg_sys_of_ge3 11 (by decide) (by decide),
                isAnyProtectedReg_sys_of_ge3 12 (by decide) (by decide),
                isAnyProtectedReg_sys_of_ge3 13 (by decide) (by decide),
                isAnyProtectedReg_fR_of_range (j := (0 : Fin rChain)) (Or.inl (by decide))]
      · have hSub' : ∀ y ∈ r2MPrimBlocksAux basePC p₂, y.1 + 14 ≤ curPC + relocR2InstrLen x ∨
            y ∈ r2MPrimBlocksAux (curPC + relocR2InstrLen x) xs := fun y hy => by
          rcases hSub y hy with hB | hH
          · left; omega
          · cases x with
            | query _ _ _ _ =>
                simp only [r2MPrimBlocksAux, List.mem_cons, relocR2InstrLen] at hH ⊢
                rcases hH with rfl | hTl
                · left; omega
                · exact Or.inr hTl
            | _ => exact Or.inr hH
        have hInAll' : ∀ y ∈ r2MPrimBlocksAux (curPC + relocR2InstrLen x) xs,
            ∃ b ∈ L.allMPrimBlocks, b.startPC = y.1 := fun y hy => by
          apply hInAll y
          cases x with
          | query _ _ _ _ => exact List.mem_cons_of_mem _ (by simpa [relocR2InstrLen] using hy)
          | _ => simpa [r2MPrimBlocksAux, relocR2InstrLen] using hy
        cases x with
        | query _ _ _ _ =>
            exact ih (curPC + 21) (qIdx + 1) pc (by omega) (by simp only [relocR2InstrLen] at hEndEq; omega)
              hSub' hInAll' (by simpa [relocR2InstrLen] using hTail)
              (by simp [relocR2InstrLen] at hInHead; omega) (by simp [relocR2InstrLen] at hhi; omega) hNone
        | _ =>
            exact ih (curPC + relocR2InstrLen _) qIdx pc (by omega) (by omega)
              hSub' hInAll' hTail (by omega) (by omega) hNone

/-- Shared inert-instruction classifier for any `relocR2Unit` embedded in a `Bank3CapLayout`. -/
theorem relocR2Unit_classify_inert (L : Bank3CapLayout) {r₂ : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC unitLen : ℕ) (p₂ : RAMProgram r₂)
    (hBoot : L.bootLen ≤ basePC) (hKiLt : L.kiHubPC + 36 < basePC)
    (hKiSafe : L.SafeJumpTarget L.kiHubPC) (hAbSafe : L.SafeJumpTarget L.abortPC)
    (hEx : L.SafeJumpTarget exitPC)
    (hFind : ∀ b ∈ L.allMPrimBlocks, ∀ pc, b.startPC ≤ pc → pc ≤ b.startPC + 6 →
      L.findMPrimBlock pc = some b)
    (hSp : ∀ b ∈ L.allMPrimBlocks, b.startPC + 6 < basePC ∨
      basePC + relocR2BodyLen p₂ ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux basePC p₂, b.startPC = x.1)
    (hInAll : ∀ y ∈ r2MPrimBlocksAux basePC p₂, ∃ b ∈ L.allMPrimBlocks, b.startPC = y.1)
    (hNo : ∀ b ∈ L.allMPrimBlocks,
      b.startPC + 6 < basePC + relocR2BodyLen p₂ ∨ basePC + unitLen ≤ b.startPC)
    (hUnit : ProgAt L.prog basePC
      (relocR2Unit (r_A := L.r_A) hr₂ phIdx basePC exitPC L.kiHubPC L.abortPC p₂))
    (hLen : (relocR2Unit (r_A := L.r_A) hr₂ phIdx basePC exitPC L.kiHubPC L.abortPC p₂).length = unitLen)
    {pc : ℕ} (hlo : basePC ≤ pc) (hhi : pc < basePC + unitLen) (hMp : L.findMPrimBlock pc = none) :
    ∃ ins, L.prog[pc]? = some ins ∧
      InstrAllowed (fun rg => !isAnyProtectedReg rg) L.SafeJumpTarget ins := by
  have hTgt := relocR2Target_safeJumpTarget L p₂ basePC hBoot hKiLt hAbSafe hSp
  unfold relocR2Unit at hUnit hLen
  obtain ⟨hBody, hDisp⟩ := ProgAt.split_append hUnit
  rw [relocR2Body_length] at hDisp
  rw [List.length_append, relocR2Body_length] at hLen
  by_cases hb : pc < basePC + relocR2BodyLen p₂
  · exact relocR2BodyAux_nonBlock_ok L hr₂ p₂ phIdx basePC exitPC hBoot hKiLt hKiSafe hEx hTgt
      hFind hSp basePC 0 p₂ pc le_rfl rfl (fun _ hy => Or.inr hy) hInAll hBody hlo
      (by unfold relocR2BodyLen at hb; omega) hMp
  · refine progAllowed_getElem hDisp ?_ (by omega) (by omega)
    refine binTreeAux_progAllowed_range regRetIdx regTmp1 regOutLen
      (not_prot_sys 16 (by decide) (by decide)) _ 0 _ _ ?_ fun t ht1 ht2 => ?_
    · intro x hx; simp only [relocR2DispLeaves, List.mem_map] at hx
      obtain ⟨site, _, rfl⟩ := hx
      exact ⟨not_prot_fR _ (Or.inr (by simp [embStage, fb3aJ1]; omega)), hTgt (site.1 + 1)⟩
    · unfold relocR2Disp at hLen; dsimp only [relocR2DispPC] at hLen ht1 ht2
      refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
      rcases hNo b hb with h1 | h2 <;> omega

/-- Shared 3-phase `R₂` MPrim-block validity proof (reused by both `FB3AParams` and `FlatModel1Params`). -/
theorem r2ThreeBlocks_mprim_valid (L : Bank3CapLayout) {r₂ : ℕ} (hr₂ : r₂ ≤ 256)
    {b0 b1 b2 e0 e1 e2 : ℕ} {p0 p1 p2 : RAMProgram r₂}
    (hBoot : L.bootLen ≤ b0) (hKi : L.kiHubPC + 36 < b0)
    (h01 : b0 + relocR2BodyLen p0 ≤ b1) (h12 : b1 + relocR2BodyLen p1 ≤ b2)
    (hU0 : ProgAt L.prog b0 (relocR2Unit hr₂ 0 b0 e0 L.kiHubPC L.abortPC p0))
    (hU1 : ProgAt L.prog b1 (relocR2Unit hr₂ 1 b1 e1 L.kiHubPC L.abortPC p1))
    (hU2 : ProgAt L.prog b2 (relocR2Unit hr₂ 2 b2 e2 L.kiHubPC L.abortPC p2))
    (hGap : ∀ b₁ ∈ L.allMPrimBlocks, ∀ b₂ ∈ L.allMPrimBlocks,
      b₁ = b₂ ∨ b₁.startPC + 14 ≤ b₂.startPC ∨ b₂.startPC + 14 ≤ b₁.startPC)
    {b : MPrimBlock L.r_A} (hbAll : b ∈ L.allMPrimBlocks)
    (hb3 : b ∈ r2ThreeBlocks (r_A := L.r_A) hr₂ b0 b1 b2 p0 p1 p2) :
    ProgAt L.prog b.startPC
      (mprimGuardQueryCode b.rPtr b.rLen b.rOut b.rOutLen b.capR L.abortPC b.elsePC) ∧
    (b.capR = fbCapR1Mp ∨ b.capR = fbCapR2Mp) ∧
    b.rPtr ≠ regZero ∧ b.rPtr ≠ regOne ∧ b.rPtr ≠ regCur ∧ b.rPtr ≠ regTmp3 ∧
    b.rPtr ≠ fbCapR1Mp ∧ b.rPtr ≠ fbCapR2Mp ∧
    b.rLen ≠ regZero ∧ b.rLen ≠ regOne ∧ b.rLen ≠ regCur ∧ b.rLen ≠ regTmp3 ∧
    b.rLen ≠ fbCapR1Mp ∧ b.rLen ≠ fbCapR2Mp ∧
    b.rOutLen ≠ regZero ∧ b.rOutLen ≠ regOne ∧ b.rOutLen ≠ regW ∧ b.rOutLen ≠ fbMaxKiLen ∧
    isAnyProtectedReg b.rOutLen = false ∧ L.SafeJumpTarget b.elsePC := by
  have hBnd := r2ThreeBlocks_mem_cases hr₂ hb3
  have hElseSafe : ∀ {x : ℕ × Fin r₂ × Fin r₂}, b = r2MPrimBlock hr₂ x →
      L.SafeJumpTarget b.elsePC := fun hEq => by
    have hE8 : b.elsePC = b.startPC + 8 := by rw [hEq]; rfl
    refine ⟨by rcases hBnd with h | h | h <;> omega, by rcases hBnd with h | h | h <;> omega,
      fun b' hb' hIn => by rcases hGap b hbAll b' hb' with rfl | h | h <;> omega⟩
  simp only [r2ThreeBlocks, List.mem_append, List.mem_map] at hb3
  rcases hb3 with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  all_goals
    first
      | have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := r2MPrimBlock_core_ok hr₂ hU0 hx
      | have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := r2MPrimBlock_core_ok hr₂ hU1 hx
      | have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := r2MPrimBlock_core_ok hr₂ hU2 hx
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hElseSafe rfl⟩

/-- Shared 3-phase `R₂` inert-instruction classifier covering `[b0, b3)` (`b1 = b0 + u0`,
`b2 = b1 + u1`, `b3 = b2 + u2`) in one call for both `FB3AParams` and `FlatModel1Params`. -/
theorem r2ThreePhases_classify_inert (L : Bank3CapLayout) {r₂ : ℕ} (hr₂ : r₂ ≤ 256)
    {b0 u0 u1 u2 e0 e1 e2 : ℕ} {p0 p1 p2 : RAMProgram r₂}
    (hBoot : L.bootLen ≤ b0) (hKi : L.kiHubPC + 36 < b0)
    (hL0 : relocR2BodyLen p0 ≤ u0) (hL1 : relocR2BodyLen p1 ≤ u1) (_hL2 : relocR2BodyLen p2 ≤ u2)
    (hSKi : L.SafeJumpTarget L.kiHubPC) (hSAb : L.SafeJumpTarget L.abortPC)
    (hSE0 : L.SafeJumpTarget e0) (hSE1 : L.SafeJumpTarget e1) (hSE2 : L.SafeJumpTarget e2)
    (hFind : ∀ b ∈ L.allMPrimBlocks, ∀ pc, b.startPC ≤ pc → pc ≤ b.startPC + 6 →
      L.findMPrimBlock pc = some b)
    (hSub : ∀ b ∈ r2ThreeBlocks (r_A := L.r_A) hr₂ b0 (b0 + u0) (b0 + u0 + u1) p0 p1 p2,
      b ∈ L.allMPrimBlocks)
    (hOther : ∀ b ∈ L.allMPrimBlocks,
      b.startPC + 6 < b0 ∨ b ∈ r2ThreeBlocks (r_A := L.r_A) hr₂ b0 (b0 + u0) (b0 + u0 + u1) p0 p1 p2)
    (hU0 : ProgAt L.prog b0 (relocR2Unit hr₂ 0 b0 e0 L.kiHubPC L.abortPC p0))
    (hU1 : ProgAt L.prog (b0 + u0) (relocR2Unit hr₂ 1 (b0 + u0) e1 L.kiHubPC L.abortPC p1))
    (hU2 : ProgAt L.prog (b0 + u0 + u1) (relocR2Unit hr₂ 2 (b0 + u0 + u1) e2 L.kiHubPC L.abortPC p2))
    (hLen0 : (relocR2Unit (r_A := L.r_A) hr₂ 0 b0 e0 L.kiHubPC L.abortPC p0).length = u0)
    (hLen1 : (relocR2Unit (r_A := L.r_A) hr₂ 1 (b0 + u0) e1 L.kiHubPC L.abortPC p1).length = u1)
    (hLen2 : (relocR2Unit (r_A := L.r_A) hr₂ 2 (b0 + u0 + u1) e2 L.kiHubPC L.abortPC p2).length = u2)
    {pc : ℕ} (hlo : b0 ≤ pc) (hhi : pc < b0 + u0 + u1 + u2) (hMp : L.findMPrimBlock pc = none) :
    ∃ ins, L.prog[pc]? = some ins ∧
      InstrAllowed (fun rg => !isAnyProtectedReg rg) L.SafeJumpTarget ins := by
  obtain ⟨hSp0, hSp1, hSp2⟩ := r2ThreeBlocks_split (r_A := L.r_A) hr₂
    (b0 := b0) (b1 := b0 + u0) (b2 := b0 + u0 + u1) (p0 := p0) (p1 := p1) (p2 := p2)
    (by omega) (by omega)
  have hMemB : ∀ b ∈ L.allMPrimBlocks, b.startPC + 6 < b0 ∨
      (b0 + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ b0 + relocR2BodyLen p0) ∨
      (b0 + u0 + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ b0 + u0 + relocR2BodyLen p1) ∨
      (b0 + u0 + u1 + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ b0 + u0 + u1 + relocR2BodyLen p2) :=
    fun b hb => (hOther b hb).imp_right (r2ThreeBlocks_mem_cases hr₂)
  by_cases c0 : pc < b0 + u0
  · exact relocR2Unit_classify_inert L hr₂ 0 b0 e0 u0 p0 hBoot hKi hSKi hSAb hSE0 hFind
      (fun b hb => (hOther b hb).elim Or.inl (hSp0 b))
      (fun y hy => ⟨r2MPrimBlock hr₂ y, hSub _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hy))), rfl⟩)
      (fun b hb => by
        rcases hMemB b hb with h | h | h | h
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega))
      hU0 hLen0 hlo c0 hMp
  · by_cases c1 : pc < b0 + u0 + u1
    · exact relocR2Unit_classify_inert L hr₂ 1 (b0 + u0) e1 u1 p1 (by omega) (by omega) hSKi hSAb hSE1 hFind
        (fun b hb => (hOther b hb).elim (fun h => Or.inl (by omega)) (hSp1 b))
        (fun y hy => ⟨r2MPrimBlock hr₂ y, hSub _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hy))), rfl⟩)
        (fun b hb => by
          rcases hMemB b hb with h | h | h | h
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
        hU1 hLen1 (by omega) c1 hMp
    · exact relocR2Unit_classify_inert L hr₂ 2 (b0 + u0 + u1) e2 u2 p2 (by omega) (by omega) hSKi hSAb hSE2 hFind
        (fun b hb => (hOther b hb).elim (fun h => Or.inl (by omega)) (hSp2 b))
        (fun y hy => ⟨r2MPrimBlock hr₂ y, hSub _ (List.mem_append_right _ (List.mem_map_of_mem hy)), rfl⟩)
        (fun b hb => by rcases hMemB b hb with h | h | h | h <;> exact Or.inl (by omega))
        hU2 hLen2 (by omega) hhi hMp

/-- Shared inert-instruction classifier for the 7-instruction `idxTableCode` tail of `kiCapHubSeg`. -/
theorem kiCapHubSeg_idx_inert (L : Bank3CapLayout) {d0 d1 d2 : ℕ}
    (hSeg : ProgAt L.prog L.kiHubPC (kiCapHubCore L.abortPC L.kiHubPC ++
        idxTableCode (regHubCaller hrChain) regTmp1 0 [d0, d1, d2] L.abortPC))
    (hSAb : L.SafeJumpTarget L.abortPC)
    (hD0 : L.SafeJumpTarget d0) (hD1 : L.SafeJumpTarget d1) (hD2 : L.SafeJumpTarget d2)
    {pc : ℕ} (hlo : L.kiHubPC + 37 ≤ pc) (hhi : pc < L.kiHubPC + 44) :
    ∃ ins, L.prog[pc]? = some ins ∧
      InstrAllowed (fun rg => !isAnyProtectedReg rg) L.SafeJumpTarget ins := by
  obtain ⟨_, hIdx⟩ := ProgAt.split_append hSeg
  refine progAllowed_getElem hIdx ?_ (by simp; omega) (by simp; omega)
  refine idxTableCode_progAllowed _ _ (not_prot_sys 16 (by decide) (by decide)) hSAb _ _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

/-- Shared `ProgAllowed` for compiled `advSeg` placed at `advBasePC`. -/
theorem advSeg_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    {advBasePC advQPC advHaltPC abortPC : ℕ} {p_A : RAMProgram r_A}
    (hQ : tgtOK advQPC) (hH : tgtOK advHaltPC) (hAb : tgtOK abortPC)
    (hGe : ∀ t, advBasePC ≤ t → tgtOK t) :
    ProgAllowed (fun rg => !isAnyProtectedReg rg) tgtOK
      (Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvUnit (fA (r_R := rChain))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB advBasePC advQPC advHaltPC abortPC p_A) :=
  compileAdvUnit_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ not_prot_fA
    (not_prot_sys 10 (by decide) (by decide)) (not_prot_sys 11 (by decide) (by decide))
    (not_prot_sys 12 (by decide) (by decide)) (not_prot_sys 13 (by decide) (by decide))
    (not_prot_sys 16 (by decide) (by decide)) hQ hH hAb hGe

end ParametricCapLayout

/-! ## §3. Parametric 6-Class Step Preservation & `CfgQueryBudget` -/

section ParametricStepAndBudget

namespace Bank3CapLayoutValid

theorem findMPrimBlock_eq_some_of_mem {L : Bank3CapLayout} (V : Bank3CapLayoutValid L)
    {b : MPrimBlock L.r_A} (hb : b ∈ L.allMPrimBlocks)
    {pc : ℕ} (h1 : b.startPC ≤ pc) (h2 : pc ≤ b.startPC + 6) :
    L.findMPrimBlock pc = some b :=
  L.findMPrimBlock_eq_some_of_gap V.mprim_gap hb h1 h2

theorem findMPrimBlock_none_of_kiHub {L : Bank3CapLayout} (V : Bank3CapLayoutValid L)
    {pc : ℕ} (h1 : L.kiHubPC ≤ pc) (h2 : pc ≤ L.kiHubPC + 36) :
    L.findMPrimBlock pc = none := by
  unfold Bank3CapLayout.findMPrimBlock
  rw [List.find?_eq_none]
  intro b hb hDec
  simp only [decide_eq_true_eq] at hDec
  rcases V.kiHub_disjoint_mprim b hb with h | h <;> omega

private theorem capLive_update_not_prot {r_A : ℕ} (cls : FB3ACapCls)
    (regs : CReg r_A → ℕ) (d : CReg r_A) (v : ℕ)
    (hNP : isAnyProtectedReg d = false) :
    capLiveReg cls (Function.update regs d v) = capLiveReg cls regs := by
  have hU : ∀ rg : CReg r_A,
      isAnyProtectedReg rg = true → Function.update regs d v rg = regs rg :=
    fun _ hP => update_not_prot hNP hP
  cases cls <;> simp only [capLiveReg]
  · rw [hU fbCapR1Mp (by simp [isAnyProtectedReg, isCapGuardReg]),
        hU fbCapR2Mp (by simp [isAnyProtectedReg, isCapGuardReg])]
  all_goals exact hU _ (by simp [isAnyProtectedReg, isCapGuardReg])

private theorem capLive_update_sub1 {r_A : ℕ} (regs : CReg r_A → ℕ)
    (capCls : FB3ACapCls) (capR : CReg r_A) (hPos : 1 ≤ regs capR)
    (hCap : match capCls with
      | .mp => capR = fbCapR1Mp ∨ capR = fbCapR2Mp
      | .tot => capR = fbCapTot
      | .ro => capR = fbCapRo
      | .send => capR = fbCapSend
      | .recv => capR = fbCapRecv
      | .on => capR = fbCapOn) :
    ∀ cls, capLiveReg cls (Function.update regs capR (regs capR - 1)) +
      (if cls = capCls then 1 else 0) = capLiveReg cls regs := by
  intro cls
  cases capCls
  · rcases hCap with rfl | rfl <;>
      (cases cls <;> simp only [capLiveReg, reduceCtorEq, ↓reduceIte, Function.update_self] <;>
        (repeat rw [upd_ne_val (by simp [fbCapR1Mp, fbCapR2Mp, fbCapTot, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fR])]) <;>
        omega)
  all_goals
    subst hCap
    cases cls <;> simp only [capLiveReg, reduceCtorEq, ↓reduceIte, Function.update_self] <;>
      (repeat rw [upd_ne_val (by simp [fbCapR1Mp, fbCapR2Mp, fbCapTot, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fR])]) <;>
      omega

private theorem kiCore_set {w n_ki r_A : ℕ} {stage : ℕ} {d : RAMData (linkRegs rChain r_A)}
    {rg : CReg r_A} {v : ℕ} (hB : KiCore w n_ki stage d)
    (h10 : rg.val ≠ 10) (h11 : rg.val ≠ 11) (h19 : rg.val ≠ 19) :
    KiCore w n_ki stage (d.set rg v) := by
  unfold KiCore at hB ⊢
  rw [set_regs_eq, set_mem_eq, upd_ne_val (b := regALen) (by simp [regALen, sysReg]; omega),
    upd_ne_val (b := regAPtr) (by simp [regAPtr, sysReg]; omega),
    upd_ne_val (b := regCur) (by simp [regCur, sysReg]; omega)]
  exact hB

private theorem postBoot_at_safeTarget {L : Bank3CapLayout} {t : ℕ} (hT : L.SafeJumpTarget t)
    (d : RAMData L.regs)
    (hZ : d.regs regZero = 0) (h1 : d.regs regOne = 1) (hW : d.regs regW = L.w)
    (hM : d.regs fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1)) :
    L.CapInv ⟨t, d, 0, 0, ∅⟩ ∧ ∀ cls, L.pendingAt cls t d.regs = 0 := by
  obtain ⟨hBoot, hNoKi, hNoMp⟩ := hT
  have hGe : ¬ t < L.bootLen := by omega
  refine ⟨?_, fun cls => ?_⟩
  · unfold Bank3CapLayout.CapInv; simp only [hGe, ↓reduceIte]
    refine ⟨hZ, h1, hW, hM, fun hKi => ?_, fun b hb => ?_⟩
    · have ht0 : t = L.kiHubPC := by omega
      rw [ht0, Nat.sub_self]; simp [KiHubBlkInv]
    · obtain ⟨hMem, _, _⟩ := L.findMPrimBlock_some_mem hb
      have h0 : t = b.startPC := by have := hNoMp b hMem; omega
      rw [h0, Nat.sub_self]; simp [MPrimBlkInv]
  · unfold Bank3CapLayout.pendingAt
    split_ifs with hKi
    · have ht0 : t = L.kiHubPC := by omega
      rw [ht0, Nat.sub_self]; cases cls <;> simp [pendingKiHub]
    · cases hF : L.findMPrimBlock t with
      | none => rfl
      | some b =>
          obtain ⟨hMem, _, _⟩ := L.findMPrimBlock_some_mem hF
          have h0 : t = b.startPC := by have := hNoMp b hMem; omega
          simp [h0]

private theorem capInv_of_eq_pc_data (L : Bank3CapLayout) {c₁ c₂ : RAMCfg L.regs}
    (h : L.CapInv c₁) (hpc : c₁.pc = c₂.pc) (hd : c₁.data = c₂.data) :
    L.CapInv c₂ := by
  unfold Bank3CapLayout.CapInv at h ⊢; rwa [← hpc, ← hd]

private theorem cfgCapB_ge_boot (L : Bank3CapLayout) (cls : FB3ACapCls) {c : RAMCfg L.regs}
    (h : L.bootLen ≤ c.pc) :
    L.cfgCapB cls c = capLiveReg cls c.data.regs + L.pendingAt cls c.pc c.data.regs := by
  unfold Bank3CapLayout.cfgCapB; simp [show ¬ c.pc < L.bootLen by omega]

/-- Universal step preservation inside `bootSeg` (`c.pc < L.bootLen`), with zero case-splitting! -/
private theorem boot_step_capInv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) {maxTime : ℕ} {c c' : RAMCfg L.regs}
    (hpcB : c.pc < L.bootLen) (hInv : L.CapInv c)
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec)
      L.w RAMMacros.none maxTime L.prog c)) :
    L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c := by
  unfold Bank3CapLayout.CapInv at hInv; simp only [hpcB, ↓reduceIte] at hInv
  have hB0 : ∀ cls, L.cfgCapB cls c = L.capInit cls := fun cls => by
    unfold Bank3CapLayout.cfgCapB; simp [hpcB]
  have hBoot := V.boot_progAt
  unfold Bank3CapLayout.bootSeg at hBoot
  obtain ⟨hConstsAt, hJumpAt⟩ := ProgAt.split_append hBoot
  by_cases hEnd : c.pc = L.bootConsts.length
  · have hp : L.prog[c.pc]? = some (.jump L.bootJumpPC) := by
      have := hJumpAt 0 (by simp)
      simpa [hEnd] using this
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    have hRegsFinal : c.data.regs =
        L.bootConsts.foldl (fun acc kv => Function.update acc kv.1 kv.2) (fun _ => 0) := by
      simpa [hEnd] using hInv
    obtain ⟨hZ, h1, hW, hM, hR1, hR2, hRo, hSe, hRe, hOn, hTo⟩ := V.bootConsts_final
    rw [← hRegsFinal] at hZ h1 hW hM hR1 hR2 hRo hSe hRe hOn hTo
    obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget V.bootJump_safe c.data hZ h1 hW hM
    refine ⟨capInv_of_eq_pc_data L hCI hpc'.symm hd'.symm, fun cls => ?_⟩
    rw [hB0 cls, cfgCapB_ge_boot L cls (by rw [hpc']; exact V.bootJump_safe.1),
      hpc', hd', hP0 cls, Nat.add_zero]
    cases cls <;> simp only [capLiveReg, Bank3CapLayout.capInit] <;> omega
  · dsimp only [Bank3CapLayout.bootLen] at hpcB
    have hlt : c.pc < L.bootConsts.length := by omega
    have hp : L.prog[c.pc]? = some (.const (L.bootConsts[c.pc]'hlt).1 (L.bootConsts[c.pc]'hlt).2) := by
      have := hConstsAt c.pc (by simp [hlt])
      simpa using this
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    have hltB' : c'.pc < L.bootLen := by dsimp only [Bank3CapLayout.bootLen]; omega
    refine ⟨?_, fun cls => by rw [hB0 cls]; unfold Bank3CapLayout.cfgCapB; simp [hltB']⟩
    unfold Bank3CapLayout.CapInv; simp only [hltB', ↓reduceIte]
    rw [hpc', hd', set_regs_eq, hInv, List.take_succ_eq_append_getElem hlt, List.foldl_append]
    rfl

private theorem inert_step_capInv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) {maxTime : ℕ} {c c' : RAMCfg L.regs}
    {ins : RAMInstr L.regs}
    (hGeB : L.bootLen ≤ c.pc) (hNotKi : ¬ (L.kiHubPC ≤ c.pc ∧ c.pc ≤ L.kiHubPC + 36))
    (hNone : L.findMPrimBlock c.pc = none) (hp : L.prog[c.pc]? = some ins)
    (hAll : InstrAllowed (fun rg => !isAnyProtectedReg rg) L.SafeJumpTarget ins)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = L.w)
    (hM : c.data.regs fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1))
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec)
      L.w RAMMacros.none maxTime L.prog c)) :
    L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c := by
  have hPendC : ∀ cls, L.pendingAt cls c.pc c.data.regs = 0 := fun cls => by
    unfold Bank3CapLayout.pendingAt; simp [hNotKi, hNone]
  have hNextSafe : L.SafeJumpTarget (c.pc + 1) :=
    ⟨by omega, by omega, fun b hb hIn => by
      have hEq := V.findMPrimBlock_eq_some_of_mem hb (pc := c.pc) (by omega) (by omega)
      rw [hNone] at hEq; simp at hEq⟩
  have mkNext : ∀ {t : ℕ} {d' : RAMData L.regs}, c'.pc = t → c'.data = d' → L.SafeJumpTarget t →
      d'.regs regZero = 0 → d'.regs regOne = 1 → d'.regs regW = L.w →
      d'.regs fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1) →
      (∀ cls, capLiveReg cls d'.regs = capLiveReg cls c.data.regs) →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c := by
    intro t d' hpc' hd' hST hZ' h1' hW' hM' hLive
    obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget hST d' hZ' h1' hW' hM'
    refine ⟨capInv_of_eq_pc_data L hCI hpc'.symm hd'.symm, fun cls => ?_⟩
    rw [cfgCapB_ge_boot L cls (by rw [hpc']; exact hST.1), cfgCapB_ge_boot L cls hGeB,
      hpc', hd', hP0 cls, hPendC cls, hLive cls]
  have mkSet : ∀ {d : Fin L.regs} {v : ℕ}, (!isAnyProtectedReg d) = true →
      c'.pc = c.pc + 1 → c'.data = c.data.set d v →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c := by
    intro d v hOK hpc' hd'
    have hNP : isAnyProtectedReg d = false := by cases h : isAnyProtectedReg d <;> simp [h] at hOK ⊢
    obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot (v := v) hNP hZ h1 hW hM
    exact mkNext hpc' hd' hNextSafe hZ' h1' hW' hM' (fun cls => capLive_update_not_prot cls _ _ _ hNP)
  cases ins with
  | const _ _ | bin _ _ _ _ => obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact mkSet hAll hpc' hd'
  | copy _ _ | load _ _ => obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact mkSet hAll hpc' hd'
  | store _ _ =>
      obtain ⟨hpc', hregs', _⟩ := next_of_ramStepWithin hst hp
      exact mkNext hpc' rfl hNextSafe (by rw [hregs']; exact hZ) (by rw [hregs']; exact h1)
        (by rw [hregs']; exact hW) (by rw [hregs']; exact hM) (fun _ => by rw [hregs'])
  | jump _ =>
      obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
      exact mkNext hpc' hd' hAll hZ h1 hW hM (fun _ => rfl)
  | branch cnd _ =>
      obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
      by_cases hC : evalCond cnd c.data.regs = true
      · simp only [hC, ↓reduceIte] at hpc'; exact mkNext hpc' hd' hAll hZ h1 hW hM (fun _ => rfl)
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc'
        exact mkNext hpc' hd' hNextSafe hZ h1 hW hM (fun _ => rfl)
  | rand _ _ => obtain ⟨_, _, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact mkSet hAll hpc' hd'
  | query _ _ _ _ => exact False.elim hAll
  | «macro» _ _ _ _ _ | halt _ _ => exact False.elim (next_of_ramStepWithin hst hp)

private theorem mprimBlk_step_capInv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) {maxTime : ℕ}
    {c : RAMCfg L.regs} {b : MPrimBlock L.r_A} (hFM : L.findMPrimBlock c.pc = some b)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = L.w)
    (hM : c.data.regs fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1))
    (hBInv : MPrimBlkInv b (c.pc - b.startPC) c.data) :
    (∀ {c' : RAMCfg L.regs},
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c) ∧
    (∀ {qPtr qLen qOut qOutLen : Fin L.regs},
      L.prog[c.pc]? = some (.query qPtr qLen qOut qOutLen) →
      qPtr = b.rPtr ∧ qLen = b.rLen ∧ L.bootLen ≤ c.pc ∧
      c.data.regs regCur = c.data.mem (c.data.regs b.rPtr) ∧ c.data.regs regCur &&& 1 = 0 ∧
      L.pendingAt .mp c.pc c.data.regs = 1 ∧ ∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
        L.cfgCapB .mp c' = capLiveReg .mp c.data.regs) := by
  obtain ⟨hbMem, hlo, hhi⟩ := L.findMPrimBlock_some_mem hFM
  obtain ⟨hAtB, hCapDisj, hPtrZ, hPtr1, hPtrCur, hPtrT3, hPtrMp1, hPtrMp2,
    hLenZ, hLen1, hLenCur, hLenT3, hLenMp1, hLenMp2,
    hOLZ, hOL1, hOLW, hOLM, hOLNP, hElseSafe⟩ := V.mprim_progAt b hbMem
  have hbBoot : L.bootLen ≤ b.startPC := V.mprim_ge_boot b hbMem
  have hNotKiRange : ∀ u, u ≤ 7 → ¬ (L.kiHubPC ≤ b.startPC + u ∧ b.startPC + u ≤ L.kiHubPC + 36) :=
    fun u hu hIn => by rcases V.kiHub_disjoint_mprim b hbMem with h | h <;> omega
  have hNotKiC : ¬ (L.kiHubPC ≤ c.pc ∧ c.pc ≤ L.kiHubPC + 36) := by
    have := hNotKiRange (c.pc - b.startPC) (by omega)
    rwa [show b.startPC + (c.pc - b.startPC) = c.pc by omega] at this
  have hSafe7 : L.SafeJumpTarget (b.startPC + 7) :=
    ⟨by omega, fun h => hNotKiRange 7 le_rfl ⟨by omega, h.2⟩, fun b' hb' hIn => by
      rcases V.mprim_gap b hbMem b' hb' with rfl | h | h <;> omega⟩
  have hPendC : ∀ cls, L.pendingAt cls c.pc c.data.regs =
      if cls = .mp ∧ c.pc = b.startPC + 6 then 1 else 0 := fun cls => by
    unfold Bank3CapLayout.pendingAt; simp [hNotKiC, hFM]
  have mkSafe : ∀ {c' : RAMCfg L.regs} {t : ℕ}, c'.pc = t → c'.data = c.data → L.SafeJumpTarget t →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c := by
    intro c' t hpc' hd' hST
    obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget hST c.data hZ h1 hW hM
    refine ⟨capInv_of_eq_pc_data L hCI hpc'.symm hd'.symm, fun cls => ?_⟩
    rw [cfgCapB_ge_boot L cls (by rw [hpc']; exact hST.1), cfgCapB_ge_boot L cls (by omega),
      hpc', hd', hP0 cls, hPendC cls]; omega
  have stepMp : ∀ {c' : RAMCfg L.regs} (u : ℕ) (_ : u ≤ 6), c'.pc = b.startPC + u →
      c'.data.regs regZero = 0 → c'.data.regs regOne = 1 → c'.data.regs regW = L.w →
      c'.data.regs fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1) → MPrimBlkInv b u c'.data →
      (∀ cls, capLiveReg cls c'.data.regs + (if cls = .mp ∧ u = 6 then 1 else 0) ≤
        capLiveReg cls c.data.regs + (if cls = .mp ∧ c.pc = b.startPC + 6 then 1 else 0)) →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c := by
    intro c' u hu hpc' hz' h1' hw' hm' hMI' hLe
    have hFMU := V.findMPrimBlock_eq_some_of_mem hbMem (pc := b.startPC + u) (by omega) (by omega)
    have hNKU := hNotKiRange u (by omega)
    have hGeU : ¬ b.startPC + u < L.bootLen := by omega
    have hCI : L.CapInv ⟨b.startPC + u, c'.data, 0, 0, ∅⟩ := by
      unfold Bank3CapLayout.CapInv; simp only [hGeU, ↓reduceIte]
      refine ⟨hz', h1', hw', hm', fun h => absurd h hNKU, fun b' hb' => ?_⟩
      rw [hFMU] at hb'; obtain ⟨rfl⟩ := Option.some.inj hb'
      simpa [Nat.add_sub_cancel_left] using hMI'
    refine ⟨capInv_of_eq_pc_data L hCI hpc'.symm rfl, fun cls => ?_⟩
    rw [cfgCapB_ge_boot L cls (by omega), cfgCapB_ge_boot L cls (by omega), hpc',
      show L.pendingAt cls (b.startPC + u) c'.data.regs = if cls = .mp ∧ u = 6 then 1 else 0 by
        unfold Bank3CapLayout.pendingAt; simp [hNKU, hFMU], hPendC cls]
    exact hLe cls
  let QGoal : Prop :=
    ∀ {qPtr qLen qOut qOutLen : Fin L.regs},
      L.prog[c.pc]? = some (.query qPtr qLen qOut qOutLen) →
      qPtr = b.rPtr ∧ qLen = b.rLen ∧ L.bootLen ≤ c.pc ∧
      c.data.regs regCur = c.data.mem (c.data.regs b.rPtr) ∧
      c.data.regs regCur &&& 1 = 0 ∧ L.pendingAt .mp c.pc c.data.regs = 1 ∧
      ∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
        L.cfgCapB .mp c' = capLiveReg .mp c.data.regs
  have noQ : ∀ {ins : RAMInstr L.regs}, L.prog[c.pc]? = some ins →
      (∀ p l o ol, ins ≠ .query p l o ol) → QGoal := fun hp hne p l o ol hpQ => by
    rw [hp] at hpQ; exact False.elim (hne p l o ol (Option.some.inj hpQ))
  have hNPCur : isAnyProtectedReg (regCur (r_R := rChain) (r_A := L.r_A)) = false :=
    isAnyProtectedReg_sys_of_ge3 19 (by decide) (by decide)
  have hNPT3 : isAnyProtectedReg (regTmp3 (r_R := rChain) (r_A := L.r_A)) = false :=
    isAnyProtectedReg_sys_of_ge3 18 (by decide) (by decide)
  have stepBranch : ∀ (u : ℕ) (hu : u ≤ 4) (cnd : RAMCond L.regs) (tgt : ℕ),
      c.pc = b.startPC + u →
      (mprimGuardQueryCode b.rPtr b.rLen b.rOut b.rOutLen b.capR L.abortPC b.elsePC)[u]'(by simp; omega) =
        .branch cnd tgt →
      L.SafeJumpTarget tgt → (evalCond cnd c.data.regs = false → MPrimBlkInv b (u + 1) c.data) →
      (∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
        L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c) ∧ QGoal := by
    intro u hu cnd tgt hpcU hIns hST hNext
    have hp : L.prog[c.pc]? = some (.branch cnd tgt) := by
      rw [hpcU]; exact (hAtB u (by simp; omega)).trans (congrArg some hIns)
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    by_cases hC : evalCond cnd c.data.regs = true
    · simp only [hC, ↓reduceIte] at hpc'; exact mkSafe hpc' hd' hST
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc'
      exact stepMp (u + 1) (by omega) (by omega) (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
        (by rw [hd']; exact hW) (by rw [hd']; exact hM)
        (by rw [hd']; exact hNext (Bool.eq_false_iff.mpr hC))
        (fun cls => by rw [hd']; simp [show u + 1 ≠ 6 by omega])
  have stepUnprot : ∀ (u : ℕ) (_ : u ≤ 6) {d : Fin L.regs} {v : ℕ} {ins : RAMInstr L.regs},
      L.prog[c.pc]? = some ins → (∀ p l o ol, ins ≠ .query p l o ol) → isAnyProtectedReg d = false →
      (∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
        c'.pc = b.startPC + u ∧ c'.data = c.data.set d v) →
      MPrimBlkInv b u (c.data.set d v) → u ≠ 6 → (∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
        L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c) ∧ QGoal := by
    intro u hu d v ins hp hne hNP hStep hMI' hu6
    refine ⟨fun {c'} hst => ?_, noQ hp hne⟩
    obtain ⟨hpc', hd'⟩ := hStep hst
    obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot (v := v) hNP hZ h1 hW hM
    exact stepMp u hu hpc' (by rw [hd', set_regs_eq]; exact hZ') (by rw [hd', set_regs_eq]; exact h1')
      (by rw [hd', set_regs_eq]; exact hW') (by rw [hd', set_regs_eq]; exact hM') (hd' ▸ hMI')
      (fun cls => by rw [hd', set_regs_eq, capLive_update_not_prot cls _ _ _ hNP]; simp [hu6])
  let off := c.pc - b.startPC
  have hpcEq : c.pc = b.startPC + off := by omega
  change MPrimBlkInv b off c.data at hBInv
  match hoff : off with
  | 0 =>
      exact stepBranch 0 (by decide) _ _ (by omega) rfl V.abort_safe fun hC => by
        simpa [MPrimBlkInv, evalCond, hZ] using hC
  | 1 =>
      have hp : L.prog[c.pc]? = some (.load regCur b.rPtr) := by
        rw [show c.pc = b.startPC + 1 by omega]; exact hAtB 1 (by simp)
      simp only [MPrimBlkInv] at hBInv
      exact stepUnprot 2 (by decide) (v := c.data.mem (c.data.regs b.rPtr)) hp (by simp) hNPCur
        (fun hst => by obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact ⟨by omega, hd'⟩)
        (by simp only [MPrimBlkInv, set_regs_eq, set_mem_eq, Function.update_of_ne hLenCur,
              Function.update_of_ne hPtrCur, Function.update_self]; exact ⟨hBInv, trivial⟩) (by decide)
  | 2 =>
      have hp : L.prog[c.pc]? = some (.bin .and regTmp3 regCur regOne) := by
        rw [show c.pc = b.startPC + 2 by omega]; exact hAtB 2 (by simp)
      simp only [MPrimBlkInv] at hBInv
      exact stepUnprot 3 (by decide) (v := RAMBinOp.and.eval (c.data.regs regCur) (c.data.regs regOne)) hp (by simp) hNPT3
        (fun hst => by obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact ⟨by omega, hd'⟩)
        (by simp only [MPrimBlkInv, set_regs_eq, set_mem_eq, Function.update_of_ne hLenT3,
              Function.update_of_ne hPtrT3,
              Function.update_of_ne (sysReg_ne (by decide) : (regCur : Fin L.regs) ≠ regTmp3),
              Function.update_self, RAMBinOp.eval, h1]; exact ⟨hBInv, trivial⟩) (by decide)
  | 3 =>
      simp only [MPrimBlkInv] at hBInv
      exact stepBranch 3 (by decide) _ _ (by omega) rfl hElseSafe fun hC =>
        ⟨hBInv.1, and_one_eq_zero_of_ne_one _ (by
          have : c.data.regs regTmp3 ≠ 1 := by simpa [evalCond, h1] using hC
          rwa [← hBInv.2])⟩
  | 4 =>
      simp only [MPrimBlkInv] at hBInv
      exact stepBranch 4 (by decide) _ _ (by omega) rfl V.abort_safe fun hC =>
        ⟨hBInv, Nat.one_le_iff_ne_zero.mpr (by simpa [evalCond, hZ] using hC)⟩
  | 5 =>
      have hp : L.prog[c.pc]? = some (.bin .sub b.capR b.capR regOne) := by
        rw [show c.pc = b.startPC + 5 by omega]; exact hAtB 5 (by simp)
      refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
      obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
      simp only [MPrimBlkInv] at hBInv
      have hCapVal : b.capR.val = 63 ∨ b.capR.val = 64 := by
        rcases hCapDisj with h | h <;> (rw [h]; simp [fbCapR1Mp, fbCapR2Mp, fR])
      have hLenNeCap : b.rLen ≠ b.capR := by rcases hCapDisj with h | h <;> rw [h] <;> assumption
      have hPtrNeCap : b.rPtr ≠ b.capR := by rcases hCapDisj with h | h <;> rw [h] <;> assumption
      exact stepMp 6 (by decide) (by omega)
        (by rw [hd', set_regs_eq, upd_ne_val (by simp [regZero, sysReg]; omega)]; exact hZ)
        (by rw [hd', set_regs_eq, upd_ne_val (by simp [regOne, sysReg]; omega)]; exact h1)
        (by rw [hd', set_regs_eq, upd_ne_val (by simp [regW, sysReg]; omega)]; exact hW)
        (by rw [hd', set_regs_eq, upd_ne_val (by simp [fbMaxKiLen, fR]; omega)]; exact hM)
        (by simp only [MPrimBlkInv]; rw [hd', set_regs_eq, set_mem_eq,
              Function.update_of_ne hLenNeCap, Function.update_of_ne hPtrNeCap,
              upd_ne_val (by simp [regCur, sysReg]; omega)]
            exact hBInv.1)
        (fun cls => by
          rw [hd', set_regs_eq, RAMBinOp.eval, h1]
          have hSub := capLive_update_sub1 c.data.regs .mp b.capR hBInv.2 hCapDisj cls
          simp only [and_true, show c.pc ≠ b.startPC + 6 by omega, and_false, ↓reduceIte, Nat.add_zero]
          exact le_of_eq hSub)
  | 6 =>
      have hpc6 : c.pc = b.startPC + 6 := by omega
      have hp : L.prog[c.pc]? = some (.query b.rPtr b.rLen b.rOut b.rOutLen) := by
        rw [hpc6]; exact hAtB 6 (by simp)
      simp only [MPrimBlkInv] at hBInv
      have hStep6 : ∀ {c' : RAMCfg L.regs},
          RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
          L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' = capLiveReg cls c.data.regs := by
        intro c' hst
        obtain ⟨_, _, _, _, _, hpc', hd'⟩ := next_of_ramStepWithin hst hp
        obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget hSafe7 c'.data
          (by rw [hd']; exact (Function.update_of_ne hOLZ.symm _ _).trans hZ)
          (by rw [hd']; exact (Function.update_of_ne hOL1.symm _ _).trans h1)
          (by rw [hd']; exact (Function.update_of_ne hOLW.symm _ _).trans hW)
          (by rw [hd']; exact (Function.update_of_ne hOLM.symm _ _).trans hM)
        have hpc7 : c'.pc = b.startPC + 7 := by omega
        refine ⟨capInv_of_eq_pc_data L hCI hpc7.symm rfl, fun cls => ?_⟩
        rw [cfgCapB_ge_boot L cls (by omega), hpc7, hP0 cls, Nat.add_zero, hd']
        exact capLive_update_not_prot cls _ _ _ hOLNP
      refine ⟨fun {c'} hst => ⟨(hStep6 hst).1, fun cls => by
          rw [(hStep6 hst).2 cls, cfgCapB_ge_boot L cls (by omega), hPendC cls]; omega⟩,
        fun {qPtr qLen qOut qOutLen} hpQ => by
          rw [hp] at hpQ
          obtain ⟨rfl, rfl, rfl, rfl⟩ := RAMInstr.query.inj (Option.some.inj hpQ).symm
          exact ⟨rfl, rfl, by omega, hBInv.1.2, hBInv.2,
            by rw [hPendC .mp, hpc6]; simp, fun hst => (hStep6 hst).2 .mp⟩⟩
  | _ + 7 => omega

private theorem kiHub_step_capInv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) {maxTime : ℕ} {c : RAMCfg L.regs}
    (off : ℕ) (hoff37 : off < 37) (hpcEq : c.pc = L.kiHubPC + off)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = L.w)
    (hM : c.data.regs fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1))
    (hKInv : KiHubBlkInv L.w L.n_ki off c.data) :
    (∀ {c' : RAMCfg L.regs},
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c) ∧
    (∀ {qPtr qLen qOut qOutLen : Fin L.regs},
      L.prog[c.pc]? = some (.query qPtr qLen qOut qOutLen) →
      qPtr = regAPtr ∧ qLen = regALen ∧ L.bootLen ≤ c.pc ∧ KiBase12 L.w L.n_ki c.data ∧
      (∀ cls, L.pendingAt cls c.pc c.data.regs = pendingKiHub cls 36 (c.data.regs regCur)) ∧
      ∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
        ∀ cls, L.cfgCapB cls c' = capLiveReg cls c.data.regs) := by
  have hBootKi := V.bootLen_le_kiHub
  have hCore := V.kiHubCore_progAt
  have hCoreLen : (kiCapHubCore (r_A := L.r_A) L.abortPC L.kiHubPC).length = 37 := rfl
  have hAt : ∀ (u : ℕ) (hu : u < 37), off = u →
      L.prog[c.pc]? = some ((kiCapHubCore L.abortPC L.kiHubPC)[u]'hu) :=
    fun u hu h => by rw [hpcEq, h]; exact hCore u hu
  have hPendC : ∀ cls, L.pendingAt cls c.pc c.data.regs = pendingKiHub cls off (c.data.regs regCur) :=
    fun cls => by
      unfold Bank3CapLayout.pendingAt
      simp [hpcEq, show L.kiHubPC ≤ L.kiHubPC + off ∧ L.kiHubPC + off ≤ L.kiHubPC + 36 by omega]
  have stepKH : ∀ {c' : RAMCfg L.regs} (u : ℕ) (_ : u < 37), c'.pc = L.kiHubPC + u →
      c'.data.regs regZero = 0 → c'.data.regs regOne = 1 → c'.data.regs regW = L.w →
      c'.data.regs fbMaxKiLen = min (L.n_ki + 1) (2 ^ L.w - 1) →
      KiHubBlkInv L.w L.n_ki u c'.data →
      (∀ cls, capLiveReg cls c'.data.regs + pendingKiHub cls u (c'.data.regs regCur) ≤
        capLiveReg cls c.data.regs + pendingKiHub cls off (c.data.regs regCur)) →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c := by
    intro c' u hu hpc' hz' h1' hw' hm' hKI' hLe
    have hGe : ¬ L.kiHubPC + u < L.bootLen := by omega
    have hNone := V.findMPrimBlock_none_of_kiHub (pc := L.kiHubPC + u) (by omega) (by omega)
    have hCI : L.CapInv ⟨L.kiHubPC + u, c'.data, 0, 0, ∅⟩ := by
      unfold Bank3CapLayout.CapInv; simp only [hGe, ↓reduceIte]
      refine ⟨hz', h1', hw', hm', fun _ => by simpa [Nat.add_sub_cancel_left] using hKI',
        fun b hb => by rw [hNone] at hb; cases hb⟩
    refine ⟨capInv_of_eq_pc_data L hCI hpc'.symm rfl, fun cls => ?_⟩
    rw [cfgCapB_ge_boot L cls (by omega), cfgCapB_ge_boot L cls (by omega), hpc',
      show L.pendingAt cls (L.kiHubPC + u) c'.data.regs = pendingKiHub cls u (c'.data.regs regCur) by
        unfold Bank3CapLayout.pendingAt
        simp [show L.kiHubPC ≤ L.kiHubPC + u ∧ L.kiHubPC + u ≤ L.kiHubPC + 36 by omega], hPendC cls]
    exact hLe cls
  let QGoal : Prop :=
    ∀ {qPtr qLen qOut qOutLen : Fin L.regs},
      L.prog[c.pc]? = some (.query qPtr qLen qOut qOutLen) →
      qPtr = regAPtr ∧ qLen = regALen ∧ L.bootLen ≤ c.pc ∧ KiBase12 L.w L.n_ki c.data ∧
      (∀ cls, L.pendingAt cls c.pc c.data.regs = pendingKiHub cls 36 (c.data.regs regCur)) ∧
      ∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
        ∀ cls, L.cfgCapB cls c' = capLiveReg cls c.data.regs
  let FullGoal : Prop :=
    (∀ {c' : RAMCfg L.regs},
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c) ∧ QGoal
  have noQ : ∀ {ins : RAMInstr L.regs}, L.prog[c.pc]? = some ins →
      (∀ p l o ol, ins ≠ .query p l o ol) → QGoal := fun hp hne p l o ol hpQ => by
    rw [hp] at hpQ; exact False.elim (hne p l o ol (Option.some.inj hpQ))
  have hPendStep : ∀ (k : ℕ) (w0 : ℕ),
      (k < 13 ∨ (14 ≤ k ∧ k ≤ 18) ∨ (20 ≤ k ∧ k ≤ 25) ∨ k = 27 ∨ k = 30 ∨ k = 33) →
      ∀ cls, pendingKiHub cls (k + 1) w0 ≤ pendingKiHub cls k w0 := fun k w0 hk cls => by
    cases cls <;> simp only [pendingKiHub] <;> cond_solve!
  have stepUnprot : ∀ (u : ℕ) (_ : u < 37) {d : Fin L.regs} {v : ℕ} {ins : RAMInstr L.regs},
      L.prog[c.pc]? = some ins → (∀ p l o ol, ins ≠ .query p l o ol) →
      isAnyProtectedReg d = false → (∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
        c'.pc = L.kiHubPC + u ∧ c'.data = c.data.set d v) →
      KiHubBlkInv L.w L.n_ki u (c.data.set d v) →
      (∀ cls, pendingKiHub cls u ((c.data.set d v).regs regCur) ≤
        pendingKiHub cls off (c.data.regs regCur)) → FullGoal := by
    intro u hu d v ins hp hne hNP hStep hKI' hPend
    refine ⟨fun {c'} hst => ?_, noQ hp hne⟩
    obtain ⟨hpc', hd'⟩ := hStep hst
    obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot (v := v) hNP hZ h1 hW hM
    exact stepKH u hu hpc' (by rw [hd', set_regs_eq]; exact hZ') (by rw [hd', set_regs_eq]; exact h1')
      (by rw [hd', set_regs_eq]; exact hW') (by rw [hd', set_regs_eq]; exact hM') (hd' ▸ hKI')
      (fun cls => by rw [hd', set_regs_eq, capLive_update_not_prot cls _ _ _ hNP]; exact Nat.add_le_add_left (hPend cls) _)
  have stepTmp : ∀ (k : ℕ) (hk : k + 1 < 37) (heq : off = k) (d : Fin L.regs) (v : ℕ) (ins : RAMInstr L.regs),
      (kiCapHubCore L.abortPC L.kiHubPC)[k]'(by rw [hCoreLen]; omega) = ins →
      (ins = .const d v ∨ ∃ j, ins = .bin .and d regCur j ∧ v = c.data.regs regCur &&& c.data.regs j) →
      (d = regTmp3 ∨ d = regSrcB) → (k < 13 ∨ (14 ≤ k ∧ k ≤ 18) ∨ (20 ≤ k ∧ k ≤ 25)) →
      KiHubBlkInv L.w L.n_ki (k + 1) (c.data.set d v) → FullGoal := by
    intro k hk heq d v ins hIns hKind hd hkIn hKI'
    have hp : L.prog[c.pc]? = some ins := (hAt k (by omega) heq).trans (congrArg some hIns)
    have hNP : isAnyProtectedReg d = false := by
      rcases hd with rfl | rfl
      · exact isAnyProtectedReg_sys_of_ge3 18 (by decide) (by decide)
      · exact isAnyProtectedReg_sys_of_ge3 20 (by decide) (by decide)
    have hNeCur : d ≠ regCur := by rcases hd with rfl | rfl <;> exact sysReg_ne (by decide)
    refine stepUnprot (k + 1) hk hp (by rcases hKind with rfl | ⟨_, rfl, _⟩ <;> simp) hNP (fun hst => ?_) hKI'
      (fun cls => by rw [set_regs_eq, Function.update_of_ne hNeCur.symm, heq]; exact hPendStep k _ (by omega) cls)
    rcases hKind with rfl | ⟨j, rfl, rfl⟩
    · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact ⟨by omega, hd'⟩
    · obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact ⟨by omega, hd'⟩
  have stepBranchAb : ∀ (k : ℕ) (hk : k + 1 < 37) (heq : off = k) (cnd : RAMCond L.regs),
      (kiCapHubCore L.abortPC L.kiHubPC)[k]'(by rw [hCoreLen]; omega) = .branch cnd L.abortPC →
      (k < 13 ∨ k = 18 ∨ k = 27 ∨ k = 30 ∨ k = 33) →
      (evalCond cnd c.data.regs = false → KiHubBlkInv L.w L.n_ki (k + 1) c.data) → FullGoal := by
    intro k hk heq cnd hIns hkIn hKI'
    have hp : L.prog[c.pc]? = some (.branch cnd L.abortPC) := (hAt k (by omega) heq).trans (congrArg some hIns)
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    by_cases hC : evalCond cnd c.data.regs = true
    · simp only [hC, ↓reduceIte] at hpc'
      obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget V.abort_safe c.data hZ h1 hW hM
      refine ⟨capInv_of_eq_pc_data L hCI hpc'.symm hd'.symm, fun cls => ?_⟩
      rw [cfgCapB_ge_boot L cls (by rw [hpc']; exact V.abort_safe.1),
        cfgCapB_ge_boot L cls (by omega), hpc', hd', hP0 cls, hPendC cls]; omega
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc'
      exact stepKH (k + 1) hk (by omega) (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
        (by rw [hd']; exact hW) (by rw [hd']; exact hM) (hd' ▸ hKI' (Bool.eq_false_iff.mpr hC))
        (fun cls => by rw [hd', heq]; exact Nat.add_le_add_left (hPendStep k _ (by omega) cls) _)
  have stepBranchInt : ∀ (k tgt : ℕ) (hk : k + 1 < 37) (htgt : tgt < 37) (heq : off = k),
      (kiCapHubCore L.abortPC L.kiHubPC)[k]'(by rw [hCoreLen]; omega) = .branch (.eq regSrcB regTmp3) (L.kiHubPC + tgt) →
      (c.data.regs regSrcB = c.data.regs regTmp3 → KiHubBlkInv L.w L.n_ki tgt c.data) →
      (c.data.regs regSrcB ≠ c.data.regs regTmp3 → KiHubBlkInv L.w L.n_ki (k + 1) c.data) →
      (∀ cls, pendingKiHub cls tgt (c.data.regs regCur) ≤ pendingKiHub cls k (c.data.regs regCur)) →
      (∀ cls, pendingKiHub cls (k + 1) (c.data.regs regCur) ≤ pendingKiHub cls k (c.data.regs regCur)) → FullGoal := by
    intro k tgt hk htgt heq hIns hT hF hPT hPF
    have hp : L.prog[c.pc]? = some (.branch (.eq regSrcB regTmp3) (L.kiHubPC + tgt)) :=
      (hAt k (by omega) heq).trans (congrArg some hIns)
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    by_cases hC : evalCond (.eq regSrcB regTmp3) c.data.regs = true
    · simp only [hC, ↓reduceIte] at hpc'
      exact stepKH tgt htgt hpc' (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
        (by rw [hd']; exact hW) (by rw [hd']; exact hM) (hd' ▸ hT (by simpa [evalCond] using hC))
        (fun cls => by rw [hd', heq]; exact Nat.add_le_add_left (hPT cls) _)
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc'
      exact stepKH (k + 1) hk (by omega) (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
        (by rw [hd']; exact hW) (by rw [hd']; exact hM) (hd' ▸ hF (by simpa [evalCond] using hC))
        (fun cls => by rw [hd', heq]; exact Nat.add_le_add_left (hPF cls) _)
  have stepCapDec : ∀ (k : ℕ) (hk : k + 1 < 37) (heq : off = k) (capCls : FB3ACapCls) (capR : Fin L.regs) (st : ℕ),
      (kiCapHubCore L.abortPC L.kiHubPC)[k]'(by rw [hCoreLen]; omega) = .bin .sub capR capR regOne →
      KiCore L.w L.n_ki st c.data → 1 ≤ c.data.regs capR → (match capCls with
        | .mp => capR = fbCapR1Mp ∨ capR = fbCapR2Mp | .tot => capR = fbCapTot | .ro => capR = fbCapRo
        | .send => capR = fbCapSend | .recv => capR = fbCapRecv | .on => capR = fbCapOn) →
      63 ≤ capR.val ∧ capR.val ≤ 69 →
      (KiCore L.w L.n_ki st (c.data.set capR (c.data.regs capR - 1)) →
        KiHubBlkInv L.w L.n_ki (k + 1) (c.data.set capR (c.data.regs capR - 1))) →
      (∀ cls, pendingKiHub cls (k + 1) (c.data.regs regCur) ≤
        pendingKiHub cls k (c.data.regs regCur) + (if cls = capCls then 1 else 0)) → FullGoal := by
    intro k hk heq capCls capR st hIns hCoreSt hPos hCap hVal hKI' hPend
    have hp : L.prog[c.pc]? = some (.bin .sub capR capR regOne) := (hAt k (by omega) heq).trans (congrArg some hIns)
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    exact stepKH (k + 1) hk (by omega)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regZero, sysReg]; omega)]; exact hZ)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regOne, sysReg]; omega)]; exact h1)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regW, sysReg]; omega)]; exact hW)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [fbMaxKiLen, fR]; omega)]; exact hM)
      (by rw [hd', RAMBinOp.eval, h1]; exact hKI' (kiCore_set hCoreSt (by omega) (by omega) (by omega)))
      (fun cls => by
        rw [hd', set_regs_eq, RAMBinOp.eval, h1, upd_ne_val (by simp [regCur, sysReg]; omega), heq]
        have hSub := capLive_update_sub1 c.data.regs capCls capR hPos hCap cls; have hP := hPend cls; omega)
  have stepJump36 : ∀ (k : ℕ) (hk : k < 37) (heq : off = k),
      (kiCapHubCore (r_A := L.r_A) L.abortPC L.kiHubPC)[k]'hk = .jump (L.kiHubPC + 36) → KiCore L.w L.n_ki 6 c.data →
      (∀ cls, pendingKiHub cls 36 (c.data.regs regCur) ≤ pendingKiHub cls k (c.data.regs regCur)) → FullGoal := by
    intro k hk heq hIns hBase hPend
    have hp : L.prog[c.pc]? = some (.jump (L.kiHubPC + 36)) := (hAt k hk heq).trans (congrArg some hIns)
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    exact stepKH 36 (by decide) hpc' (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
      (by rw [hd']; exact hW) (by rw [hd']; exact hM) (by rw [hd']; exact hBase)
      (fun cls => by rw [hd', heq]; exact Nat.add_le_add_left (hPend cls) _)
  have hKC_T3 : ∀ {st v}, KiCore L.w L.n_ki st c.data → KiCore L.w L.n_ki st (c.data.set regTmp3 v) :=
    fun h => kiCore_set h (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg])
  have hKC_SB : ∀ {st v}, KiCore L.w L.n_ki st c.data → KiCore L.w L.n_ki st (c.data.set regSrcB v) :=
    fun h => kiCore_set h (by simp [regSrcB, sysReg]) (by simp [regSrcB, sysReg]) (by simp [regSrcB, sysReg])
  have hT3_SB : ∀ {v}, (c.data.set regSrcB v).regs regTmp3 = c.data.regs regTmp3 :=
    fun {_} => by rw [set_regs_eq, upd_ne_val (by simp [regTmp3, regSrcB, sysReg])]
  have hSB_T3 : ∀ {v}, (c.data.set regTmp3 v).regs regSrcB = c.data.regs regSrcB :=
    fun {_} => by rw [set_regs_eq, upd_ne_val (by simp [regTmp3, regSrcB, sysReg])]
  have hCur_T3 : ∀ {v}, (c.data.set regTmp3 v).regs regCur = c.data.regs regCur :=
    fun {_} => by rw [set_regs_eq, upd_ne_val (by simp [regTmp3, regCur, sysReg])]
  have hCur_SB : ∀ {v}, (c.data.set regSrcB v).regs regCur = c.data.regs regCur :=
    fun {_} => by rw [set_regs_eq, upd_ne_val (by simp [regSrcB, regCur, sysReg])]
  have stepConst : ∀ (k : ℕ) (hk : k + 1 < 37) (heq : off = k) (v : ℕ),
      (kiCapHubCore (r_A := L.r_A) L.abortPC L.kiHubPC)[k]'(by rw [hCoreLen]; omega) = .const regTmp3 v →
      (k < 13 ∨ (14 ≤ k ∧ k ≤ 18) ∨ (20 ≤ k ∧ k ≤ 25)) →
      KiHubBlkInv L.w L.n_ki (k + 1) (c.data.set regTmp3 v) → FullGoal :=
    fun k hk heq v hIns hkIn hKI' => stepTmp k hk heq regTmp3 v _ hIns (Or.inl rfl) (Or.inl rfl) hkIn hKI'
  have stepAndSrcB : ∀ (k : ℕ) (hk : k + 1 < 37) (heq : off = k),
      (kiCapHubCore (r_A := L.r_A) L.abortPC L.kiHubPC)[k]'(by rw [hCoreLen]; omega) = .bin .and regSrcB regCur regTmp3 →
      (k < 13 ∨ (14 ≤ k ∧ k ≤ 18) ∨ (20 ≤ k ∧ k ≤ 25)) →
      KiHubBlkInv L.w L.n_ki (k + 1) (c.data.set regSrcB (c.data.regs regCur &&& c.data.regs regTmp3)) → FullGoal :=
    fun k hk heq hIns hkIn hKI' =>
      stepTmp k hk heq regSrcB _ _ hIns (Or.inr ⟨regTmp3, rfl, rfl⟩) (Or.inr rfl) hkIn hKI'
  have hAndVal : ∀ {m : ℕ}, c.data.regs regTmp3 = m →
      (c.data.set regSrcB (c.data.regs regCur &&& c.data.regs regTmp3)).regs regSrcB =
        (c.data.set regSrcB (c.data.regs regCur &&& c.data.regs regTmp3)).regs regCur &&& m :=
    fun hm => by rw [set_regs_eq, Function.update_self, upd_ne_val (by simp [sysReg]), hm]
  have stepCapZ : ∀ (k : ℕ) (hk : k + 1 < 37) (heq : off = k) (capR : Fin L.regs),
      (kiCapHubCore L.abortPC L.kiHubPC)[k]'(by rw [hCoreLen]; omega) = .branch (.eq capR regZero) L.abortPC →
      (k = 12 ∨ k = 18 ∨ k = 27 ∨ k = 30 ∨ k = 33) →
      (1 ≤ c.data.regs capR → KiHubBlkInv L.w L.n_ki (k + 1) c.data) → FullGoal :=
    fun k hk heq capR hIns hkIn hKI' =>
      stepBranchAb k hk heq _ hIns (by omega)
        (fun hC => hKI' (Nat.one_le_iff_ne_zero.mpr (by simpa [evalCond, hZ] using hC)))
  match hoff : off with
  | 0 => exact stepBranchAb 0 (by decide) hoff _ rfl (by omega) fun hC => by simpa [KiHubBlkInv, KiCore, kiCoreOf, evalCond, hZ] using hC
  | 1 =>
      simp only [hoff, KiHubBlkInv, KiCore, kiCoreOf] at hKInv
      have hp : L.prog[c.pc]? = some (.load regCur regAPtr) := hAt 1 (by decide) hoff
      exact stepUnprot 2 (by decide) hp (by simp) (isAnyProtectedReg_sys_of_ge3 19 (by decide) (by decide))
        (fun hst => by obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact ⟨by omega, hd'⟩)
        ⟨by rw [set_regs_eq, upd_ne_val (by simp [sysReg])]; exact hKInv,
         by rw [set_regs_eq, set_mem_eq, Function.update_self, upd_ne_val (by simp [sysReg])]⟩
        (fun cls => by cases cls <;> simp [pendingKiHub])
  | 2 =>
      simp only [hoff, KiHubBlkInv] at hKInv
      exact stepTmp 2 (by decide) hoff regTmp3 _ _ rfl (Or.inr ⟨regOne, rfl, rfl⟩) (Or.inl rfl) (by omega)
        ⟨hKC_T3 hKInv, by rw [set_regs_eq, Function.update_self, upd_ne_val (by simp [sysReg]), h1]⟩
  | 3 =>
      simp only [hoff, KiHubBlkInv] at hKInv
      exact stepBranchAb 3 (by decide) hoff _ rfl (by omega) fun hC =>
        ⟨hKInv.1.1, hKInv.1.2, by have h0 : c.data.regs regTmp3 ≠ 0 := (by simpa [evalCond, hZ] using hC); rwa [hKInv.2] at h0⟩
  | 4 =>
      simp only [hoff, KiHubBlkInv] at hKInv
      exact stepBranchAb 4 (by decide) hoff _ rfl (by omega) fun hC =>
        ⟨hKInv, by have h0 : ¬ c.data.regs fbMaxKiLen < c.data.regs regALen := (by simpa [evalCond] using hC); omega⟩
  | 5 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepConst 5 (by decide) hoff 682 rfl (by omega) ⟨hKC_T3 hKInv, by simp [set_regs_eq]⟩
  | 6 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepAndSrcB 6 (by decide) hoff rfl (by omega) ⟨hKC_SB hKInv.1, hT3_SB.trans hKInv.2, hAndVal hKInv.2⟩
  | 7 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepBranchAb 7 (by decide) hoff _ rfl (by omega) fun hC => ⟨hKInv.1, by have h0 : c.data.regs regSrcB ≠ c.data.regs regTmp3 := (by simpa [evalCond] using hC); rwa [hKInv.2.1, hKInv.2.2] at h0⟩
  | 8 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepConst 8 (by decide) hoff 426 rfl (by omega) ⟨hKC_T3 hKInv, by simp [set_regs_eq]⟩
  | 9 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepAndSrcB 9 (by decide) hoff rfl (by omega) ⟨hKC_SB hKInv.1, hAndVal hKInv.2⟩
  | 10 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepConst 10 (by decide) hoff 170 rfl (by omega) ⟨hKC_T3 hKInv.1, by rw [hSB_T3, hCur_T3]; exact hKInv.2, by simp [set_regs_eq]⟩
  | 11 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepBranchAb 11 (by decide) hoff _ rfl (by omega) fun hC => ⟨hKInv.1, by have h0 : c.data.regs regSrcB ≠ c.data.regs regTmp3 := (by simpa [evalCond] using hC); rwa [hKInv.2.1, hKInv.2.2] at h0⟩
  | 12 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapZ 12 (by decide) hoff fbCapTot rfl (by omega) (fun h => ⟨hKInv, h⟩)
  | 13 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapDec 13 (by decide) hoff .tot fbCapTot 6 rfl hKInv.1 hKInv.2 rfl (by simp [fbCapTot, fR]) id (fun cls => by cases cls <;> simp [pendingKiHub])
  | 14 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepConst 14 (by decide) hoff 2047 rfl (by omega) ⟨hKC_T3 hKInv, by simp [set_regs_eq]⟩
  | 15 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepAndSrcB 15 (by decide) hoff rfl (by omega) ⟨hKC_SB hKInv.1, hAndVal hKInv.2⟩
  | 16 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepConst 16 (by decide) hoff 431 rfl (by omega) ⟨hKC_T3 hKInv.1, by rw [hSB_T3, hCur_T3]; exact hKInv.2, by simp [set_regs_eq]⟩
  | 17 =>
      simp only [hoff, KiHubBlkInv] at hKInv
      exact stepBranchInt 17 33 (by decide) (by decide) hoff rfl
        (fun hEq => ⟨hKInv.1, by rwa [hKInv.2.1, hKInv.2.2] at hEq⟩)
        (fun hNe => ⟨hKInv.1, by rwa [hKInv.2.1, hKInv.2.2] at hNe⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub]) (hPendStep 17 _ (by omega))
  | 18 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapZ 18 (by decide) hoff fbCapOn rfl (by omega) (fun h => ⟨hKInv, h⟩)
  | 19 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapDec 19 (by decide) hoff .on fbCapOn 7 rfl hKInv.1 hKInv.2 rfl (by simp [fbCapOn, fR]) id (fun cls => by cases cls <;> simp [pendingKiHub])
  | 20 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepConst 20 (by decide) hoff 507 rfl (by omega) ⟨hKC_T3 hKInv, by simp [set_regs_eq]⟩
  | 21 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepAndSrcB 21 (by decide) hoff rfl (by omega) ⟨hKC_SB hKInv.1, hAndVal hKInv.2⟩
  | 22 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepConst 22 (by decide) hoff 107 rfl (by omega) ⟨hKC_T3 hKInv.1, by rw [hSB_T3, hCur_T3]; exact hKInv.2, by simp [set_regs_eq]⟩
  | 23 =>
      simp only [hoff, KiHubBlkInv] at hKInv
      exact stepBranchInt 23 27 (by decide) (by decide) hoff rfl
        (fun hEq => ⟨hKInv.1, by rwa [hKInv.2.1, hKInv.2.2] at hEq⟩)
        (fun hNe => ⟨⟨hKInv.1, by rwa [hKInv.2.1, hKInv.2.2] at hNe⟩, hKInv.2.1⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub]) (hPendStep 23 _ (by omega))
  | 24 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepConst 24 (by decide) hoff 123 rfl (by omega) ⟨hKC_T3 hKInv.1, by rw [hSB_T3, hCur_T3]; exact hKInv.2, by simp [set_regs_eq]⟩
  | 25 =>
      simp only [hoff, KiHubBlkInv] at hKInv
      exact stepBranchInt 25 30 (by decide) (by decide) hoff rfl
        (fun hEq => ⟨hKInv.1.1, by rwa [hKInv.2.1, hKInv.2.2] at hEq⟩)
        (fun hNe => ⟨hKInv.1.1, hKInv.1.2, by rwa [hKInv.2.1, hKInv.2.2] at hNe⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub]) (hPendStep 25 _ (by omega))
  | 26 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepJump36 26 (by decide) hoff rfl hKInv.1.1 (fun cls => by cases cls <;> simp [pendingKiHub, hKInv.1.2, hKInv.2.1, hKInv.2.2])
  | 27 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapZ 27 (by decide) hoff fbCapSend rfl (by omega) (fun h => ⟨hKInv, h⟩)
  | 28 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapDec 28 (by decide) hoff .send fbCapSend 10 rfl hKInv.1 hKInv.2 rfl (by simp [fbCapSend, fR]) id (fun cls => by cases cls <;> simp [pendingKiHub])
  | 29 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepJump36 29 (by decide) hoff rfl hKInv.1.1 (fun cls => by cases cls <;> simp [pendingKiHub, hKInv.1.2, hKInv.2])
  | 30 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapZ 30 (by decide) hoff fbCapRecv rfl (by omega) (fun h => ⟨hKInv, h⟩)
  | 31 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapDec 31 (by decide) hoff .recv fbCapRecv 11 rfl hKInv.1 hKInv.2 rfl (by simp [fbCapRecv, fR]) id (fun cls => by cases cls <;> simp [pendingKiHub])
  | 32 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepJump36 32 (by decide) hoff rfl hKInv.1.1 (fun cls => by cases cls <;> simp [pendingKiHub, hKInv.1.2, hKInv.2])
  | 33 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapZ 33 (by decide) hoff fbCapRo rfl (by omega) (fun h => ⟨hKInv, h⟩)
  | 34 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepCapDec 34 (by decide) hoff .ro fbCapRo 12 rfl hKInv.1 hKInv.2 rfl (by simp [fbCapRo, fR]) id (fun cls => by cases cls <;> simp [pendingKiHub])
  | 35 => simp only [hoff, KiHubBlkInv] at hKInv; exact stepJump36 35 (by decide) hoff rfl hKInv.1 (fun cls => by cases cls <;> simp [pendingKiHub, hKInv.2])
  | 36 =>
      simp only [hoff, KiHubBlkInv] at hKInv
      have hp : L.prog[c.pc]? = some (.query regAPtr regALen regAOut regOutLen) := hAt 36 (by decide) hoff
      have hNPOL : isAnyProtectedReg (regOutLen (r_R := rChain) (r_A := L.r_A)) = false :=
        isAnyProtectedReg_sys_of_ge3 15 (by decide) (by decide)
      have hStep36 : ∀ {c' : RAMCfg L.regs},
          RAMStep.next c' ∈ support (ramStepWithin (spec := spec) L.w RAMMacros.none maxTime L.prog c) →
          L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' = capLiveReg cls c.data.regs := by
        intro c' hst
        obtain ⟨_, _, nBits, _, _, hpc', hd'⟩ := next_of_ramStepWithin hst hp
        obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot (v := nBits) hNPOL hZ h1 hW hM
        obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget V.kiHubExit_safe c'.data
          (by rw [hd']; exact hZ') (by rw [hd']; exact h1') (by rw [hd']; exact hW') (by rw [hd']; exact hM')
        have hpcExit : c'.pc = L.kiHubPC + 37 := by omega
        refine ⟨capInv_of_eq_pc_data L hCI hpcExit.symm rfl, fun cls => ?_⟩
        rw [cfgCapB_ge_boot L cls (by omega), hpcExit, hP0 cls, Nat.add_zero, hd']
        exact capLive_update_not_prot cls _ _ _ hNPOL
      refine ⟨fun {c'} hst => ⟨(hStep36 hst).1, fun cls => by
          rw [(hStep36 hst).2 cls, cfgCapB_ge_boot L cls (by omega)]; omega⟩,
        fun {qPtr qLen qOut qOutLen} hpQ => by
          rw [hp] at hpQ
          obtain ⟨rfl, rfl, rfl, rfl⟩ := RAMInstr.query.inj (Option.some.inj hpQ).symm
          exact ⟨rfl, rfl, by omega, hKInv, fun cls => by rw [hPendC cls, hoff], fun hst => (hStep36 hst).2⟩⟩
  | _ + 37 => omega

/-- Master parametric step theorem for any valid `Bank3CapLayout`. -/
theorem step_capInv_and_budget {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) (hw11 : 11 ≤ L.w) (maxTime : ℕ) :
    (∀ {c c' : RAMCfg L.regs}, L.CapInv c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := WKI ℓ Pt S) L.w RAMMacros.none maxTime L.prog c) →
      L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c) ∧
    (∀ {c : RAMCfg L.regs} {ptr len outR outLen : Fin L.regs} {q : (WKI ℓ Pt S).Domain} {rem : List Bool},
      L.CapInv c → L.prog[c.pc]? = some (.query ptr len outR outLen) →
      BitCodec.decode (α := (WKI ℓ Pt S).Domain)
        (unpackWords L.w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
      (∀ kq, q = .inr kq → (BitCodec.encode kq).length ≤ L.n_ki) ∧
      ∀ cls, fb3aCapPred S ℓ Pt cls q = true → 1 ≤ L.cfgCapB cls c ∧ ∀ {c' : RAMCfg L.regs},
          RAMStep.next c' ∈ support (ramStepWithin (spec := WKI ℓ Pt S) L.w RAMMacros.none maxTime L.prog c) →
          L.cfgCapB cls c' + 1 ≤ L.cfgCapB cls c) := by
  have hBoth : ∀ {c : RAMCfg L.regs}, L.CapInv c → (∀ {c' : RAMCfg L.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := WKI ℓ Pt S) L.w RAMMacros.none maxTime L.prog c) →
        L.CapInv c' ∧ ∀ cls, L.cfgCapB cls c' ≤ L.cfgCapB cls c) ∧
      (∀ {ptr len outR outLen : Fin L.regs} {q : (WKI ℓ Pt S).Domain} {rem : List Bool},
        L.prog[c.pc]? = some (.query ptr len outR outLen) →
        BitCodec.decode (α := (WKI ℓ Pt S).Domain)
          (unpackWords L.w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
        (∀ kq, q = .inr kq → (BitCodec.encode kq).length ≤ L.n_ki) ∧
        ∀ cls, fb3aCapPred S ℓ Pt cls q = true → 1 ≤ L.cfgCapB cls c ∧ ∀ {c' : RAMCfg L.regs},
            RAMStep.next c' ∈ support (ramStepWithin (spec := WKI ℓ Pt S) L.w RAMMacros.none maxTime L.prog c) →
            L.cfgCapB cls c' + 1 ≤ L.cfgCapB cls c) := by
    intro c hInv
    by_cases hpcB : c.pc < L.bootLen
    · refine ⟨fun hst => boot_step_capInv V hpcB hInv hst, fun {ptr len outR outLen _ _} hpQ _ => ?_⟩
      have hBoot := V.boot_progAt
      have hMem : RAMInstr.query ptr len outR outLen ∈ L.bootSeg := by
        have hp := hBoot c.pc (by simp [Bank3CapLayout.bootSeg]; dsimp only [Bank3CapLayout.bootLen] at hpcB; omega)
        rw [Nat.zero_add, hpQ] at hp
        exact Option.some.inj hp ▸ List.getElem_mem _
      simp [Bank3CapLayout.bootSeg] at hMem
    · by_cases hpcLt : c.pc < L.prog.length
      · unfold Bank3CapLayout.CapInv at hInv; simp only [hpcB, ↓reduceIte] at hInv
        obtain ⟨hZ, h1, hW, hM, hKH, hMP⟩ := hInv
        by_cases hKi : L.kiHubPC ≤ c.pc ∧ c.pc ≤ L.kiHubPC + 36
        · obtain ⟨hN, hQ36⟩ := kiHub_step_capInv (spec := WKI ℓ Pt S)
            V (c.pc - L.kiHubPC) (by omega) (by omega) hZ h1 hW hM (hKH hKi)
          refine ⟨hN, fun {ptr len outR outLen q rem} hpQ hDec => ?_⟩
          obtain ⟨rfl, rfl, hGeB, hBase, hPend36, hCapDrop⟩ := hQ36 hpQ
          obtain ⟨_, hInl, hInr⟩ := decode_sum_and_one (by omega) hDec
          obtain ⟨⟨⟨⟨_, hCurEq, hBit1⟩, hLenLe⟩, h682⟩, h426⟩ := hBase
          have hNotInl : ∀ mp, q ≠ .inl mp := fun mp hq => by
            obtain ⟨h0, _⟩ := hInl mp hq; rw [← hCurEq] at h0; exact hBit1 h0
          have hFitKi : ∀ kq, q = .inr kq → (BitCodec.encode kq).length ≤ L.n_ki := by
            intro kq hq
            obtain ⟨_, rest, hbs, hSub⟩ := hInr kq hq
            have hLenN : c.data.regs regALen ≤ L.n_ki + 1 := hLenLe.trans (Nat.min_le_left _ _)
            have hRestLen : rest.length + 1 = c.data.regs regALen := by
              have := unpackWords_length (w := L.w) (by omega) c.data.mem
                (c.data.regs regAPtr) (c.data.regs regALen)
              rw [hbs] at this; simpa using this
            have hEnc := decodeEncodeLenLe_keyIndQuery S hSub; omega
          refine ⟨hFitKi, fun cls hPr => ?_⟩
          rcases q with mp | kq
          · exact absurd rfl (hNotInl mp)
          · have h682m : c.data.mem (c.data.regs regAPtr) &&& 682 ≠ 682 := by rwa [← hCurEq]
            have h426m : c.data.mem (c.data.regs regAPtr) &&& 426 ≠ 170 := by rwa [← hCurEq]
            obtain ⟨hRoIff, hSendIff, hRecvIff⟩ := ki_mask_classify hw11 hDec h682m h426m
            rw [← hCurEq] at hRoIff hSendIff hRecvIff
            have hDrop : ∀ {cls}, L.pendingAt cls c.pc c.data.regs = 1 → 1 ≤ L.cfgCapB cls c ∧
                ∀ {c' : RAMCfg L.regs},
                  RAMStep.next c' ∈ support (ramStepWithin (spec := WKI ℓ Pt S) L.w RAMMacros.none maxTime L.prog c) →
                  L.cfgCapB cls c' + 1 ≤ L.cfgCapB cls c := fun hP1 =>
              ⟨by rw [cfgCapB_ge_boot L _ hGeB, hP1]; omega, fun hst => by
                rw [hCapDrop hst _, cfgCapB_ge_boot L _ hGeB, hP1]⟩
            cases cls <;> simp only [fb3aCapPred, decide_eq_true_eq] at hPr
            · cases hPr
            · exact hDrop (by rw [hPend36 .tot]; simp [pendingKiHub])
            · exact hDrop (by rw [hPend36 .ro]; simp [pendingKiHub, hRoIff.2 hPr])
            · have hNe431 : c.data.regs regCur &&& 2047 ≠ 431 := fun h => by have := hRoIff.1 h; omega
              exact hDrop (by rw [hPend36 .send]; simp [pendingKiHub, hNe431, hSendIff.2 hPr])
            · have hNe431 : c.data.regs regCur &&& 2047 ≠ 431 := fun h => by have := hRoIff.1 h; omega
              exact hDrop (by rw [hPend36 .recv]; simp [pendingKiHub, hNe431, hRecvIff.2 hPr])
            · have hNe431 : c.data.regs regCur &&& 2047 ≠ 431 := fun h => hPr (hRoIff.1 h)
              exact hDrop (by rw [hPend36 .on]; simp [pendingKiHub, hNe431])
        · cases hFM : L.findMPrimBlock c.pc with
          | some b =>
              obtain ⟨hN, hQM⟩ := mprimBlk_step_capInv (spec := WKI ℓ Pt S)
                V hFM hZ h1 hW hM (hMP b hFM)
              refine ⟨hN, fun {ptr len outR outLen q rem} hpQ hDec => ?_⟩
              obtain ⟨rfl, rfl, hGeB, hCurEq, hBit0, hPend1, hCapDrop⟩ := hQM hpQ
              obtain ⟨_, _, hInr⟩ := decode_sum_and_one (by omega) hDec
              have hNotInr : ∀ kq, q ≠ .inr kq := fun kq hq => by
                obtain ⟨hNe0, _⟩ := hInr kq hq; rw [← hCurEq] at hNe0; exact hNe0 hBit0
              refine ⟨fun kq hq => absurd hq (hNotInr kq), fun cls hPr => ?_⟩
              rcases q with mp | kq
              · cases cls <;> simp only [fb3aCapPred, beq_iff_eq] at hPr
                · exact ⟨by rw [cfgCapB_ge_boot L .mp hGeB, hPend1]; omega, fun hst => by
                    rw [hCapDrop hst, cfgCapB_ge_boot L .mp hGeB, hPend1]⟩
                all_goals cases hPr
              · exact absurd rfl (hNotInr kq)
          | none =>
              obtain ⟨ins, hpIns, hAll⟩ := V.classify_inert (by omega) hpcLt hKi hFM
              refine ⟨fun hst => inert_step_capInv V (by omega) hKi hFM hpIns hAll hZ h1 hW hM hst,
                fun hpQ _ => by rw [hpIns] at hpQ; obtain ⟨rfl⟩ := Option.some.inj hpQ; exact False.elim hAll⟩
      · have hpNone : L.prog[c.pc]? = none := List.getElem?_eq_none (by omega)
        refine ⟨fun hst => by unfold ramStepWithin at hst; simp [hpNone] at hst,
          fun hpQ _ => by rw [hpNone] at hpQ; cases hpQ⟩
  exact ⟨fun hI hst => (hBoth hI).1 hst, fun hI hpQ hDec => (hBoth hI).2 hpQ hDec⟩

theorem cfgQueryBudget_prog {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) (hw11 : 11 ≤ L.w)
    (maxTime : ℕ) (cls : FB3ACapCls) :
    CfgQueryBudget (WKI ℓ Pt S) L.w L.prog maxTime
      (fb3aCapPred S ℓ Pt cls) L.CapInv (L.cfgCapB cls) := by
  obtain ⟨hNext, hQ⟩ := V.step_capInv_and_budget (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime
  exact {
    inv_next := fun hI hst => (hNext hI hst).1
    budget_mono := fun hI hst => (hNext hI hst).2 cls
    query_dec := fun hI hp _ _ hDec hPr => (hQ hI hp hDec).2 cls hPr }

theorem capInv_of_ramLoad {L : Bank3CapLayout} {bs : List Bool} {c₀ : RAMCfg L.regs}
    (hL : ramLoad L.w (RAMSnapshot.empty L.regs) bs = some c₀) :
    L.CapInv c₀ ∧ ∀ cls, L.cfgCapB cls c₀ = L.capInit cls := by
  unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL
  have h0 : 0 < L.bootLen := Nat.succ_pos _
  exact ⟨by unfold Bank3CapLayout.CapInv; simp [h0, RAMSnapshot.empty, MainSecurity.RAMData.zero],
         fun cls => by unfold Bank3CapLayout.cfgCapB; simp [h0]⟩

theorem isQueryBoundP_evalOracleRAM_cls {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) (hw11 : 11 ≤ L.w) (maxTime : ℕ)
    (cls : FB3ACapCls) (dOut : Out) (x : In) :
    IsQueryBoundP (evalOracleRAM (spec := WKI ℓ Pt S) L.w RAMMacros.none L.prog dOut maxTime x)
      (fun t => liftPred (fb3aCapPred S ℓ Pt cls) t = true) (L.capInit cls) := by
  refine isQueryBoundP_evalOracleRAM_of_cfgBudget (V.cfgQueryBudget_prog hw11 maxTime cls) ?_
  intro c₀ hL
  obtain ⟨hI, hB⟩ := capInv_of_ramLoad (L := L) hL
  exact ⟨hI, (hB cls).le⟩

end Bank3CapLayoutValid

end ParametricStepAndBudget

/-! ## §4. Parametric `AllGameQueriesFit`, `KeyIndMPrimProgQueryBounded` & Master Certs -/

section MasterCerts

private def fitKi2 (S : Setup) (ι₁ : Type) (n : ℕ) : ℕ ⊕ (ι₁ ⊕ KeyIndQuery S) → Prop
  | .inr (.inr kq) => (BitCodec.encode kq).length ≤ n
  | _ => True

private def fitKi1 (S : Setup) (n : ℕ) : ℕ ⊕ KeyIndQuery S → Prop
  | .inr kq => (BitCodec.encode kq).length ≤ n
  | .inl _ => True

private theorem allGameQueriesFit_of_allQ_fitKi1 {S : Setup} (n : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (h : AllQ (fitKi1 S n) oa) :
    AllGameQueriesFit n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t k ih =>
      have ⟨ht, hk⟩ := (allQ_query_bind_iff (fitKi1 S n) t k).1 h
      rcases t with u | kq
      · exact fun v => ih v (hk v)
      · exact ⟨ht, fun v => ih v (hk v)⟩

private theorem allMPrimKeyIndQueriesFit_of_allQ_fitKi2 {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] (n : ℕ) {α : Type} (oa : OComp (WKI ℓ Pt S) α)
    (h : AllQ (fitKi2 S (MPrimGA ℓ Pt).Domain n) oa) :
    AllMPrimKeyIndQueriesFit ℓ Pt S n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t k ih =>
      have ⟨ht, hk⟩ := (allQ_query_bind_iff (fitKi2 S (MPrimGA ℓ Pt).Domain n) t k).1 h
      rcases t with u | (mp | kq)
      · exact fun v => ih v (hk v)
      · exact fun v => ih v (hk v)
      · exact ⟨ht, fun v => ih v (hk v)⟩

private theorem allQ_bind_of_mem_support {ι : Type} {T : OracleSpec ι} {α β : Type}
    (Pr : ι → Prop) (oa : OracleComp T α) (f : α → OracleComp T β)
    (h1 : AllQ Pr oa) (h2 : ∀ a ∈ support oa, AllQ Pr (f a)) : AllQ Pr (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact h2 a (by simp)
  | query_bind q k ih =>
      obtain ⟨hq, hk⟩ := (allQ_query_bind_iff Pr q k).1 h1
      exact (allQ_query_bind_iff Pr q _).2 ⟨hq, fun u =>
        ih u (hk u) fun a ha => h2 a (by simp only [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)⟩

private theorem allQ_evalOracleRAM_of_step_inv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {In Out : Type} [BitCodec In] [BitCodec Out] {x : In}
    {w maxTime : ℕ} {p : RAMProgram r} {Inv : RAMCfg r → Prop} {Pr : ℕ ⊕ spec.Domain → Prop}
    (hCoin : ∀ u, Pr (.inl u))
    (hInit : ∀ c₀, ramLoad w (RAMSnapshot.empty r) (BitCodec.encode (α := In) x) = some c₀ → Inv c₀)
    (hNext : ∀ {c c' : RAMCfg r}, Inv c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) → Inv c')
    (hQ : ∀ {c : RAMCfg r} {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool},
      Inv c → p[c.pc]? = some (.query ptr len outR outLen) → BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
      Pr (.inr q))
    (dOut : Out) :
    AllQ Pr (evalOracleRAM (spec := spec) w RAMMacros.none p dOut maxTime x) := by
  have hRun : ∀ (fuel : ℕ) {c : RAMCfg r}, Inv c →
      AllQ Pr (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) := by
    intro fuel
    induction fuel with
    | zero => intro _ _; simp [ramRunWithin]
    | succ fuel ih =>
        intro c hInv
        simp only [ramRunWithin]
        have hStepAllQ : AllQ Pr (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
          unfold ramStepWithin
          rcases hp : p[c.pc]? with _ | instr
          · simp
          · dsimp only; split_ifs with hpre
            · refine allQ_bind Pr _ _ ?_ (fun s => by cases s <;> dsimp only <;> (try split_ifs) <;> simp)
              unfold ramStep; simp only [hp]
              cases instr with
              | const _ _ | bin _ _ _ _ | halt _ _ => dsimp only; split_ifs <;> simp
              | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ => simp
              | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
              | rand _ _ =>
                  dsimp only
                  refine (allQ_query_bind_iff Pr (.inl _) _).2 ⟨hCoin _, fun _ => by split_ifs <;> simp⟩
              | query ptr len _ _ =>
                  dsimp only; split_ifs with hFA
                  · cases hDec : BitCodec.decode (α := spec.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                    | none => simp
                    | some qr =>
                        exact (allQ_query_bind_iff Pr (.inr qr.1) _).2 ⟨hQ hInv hp hDec, fun _ => by split_ifs <;> simp⟩
                  · simp
            · simp
        exact allQ_bind_of_mem_support Pr _ _ hStepAllQ fun s hs => by
          cases s with
          | halt _ _ | fault => simp
          | next c' => exact ih (hNext hInv hs)
  unfold evalOracleRAM ramRunPhase
  refine allQ_bind Pr _ _ ?_ fun o => by cases o with | none => simp | some oc => dsimp; split <;> simp
  cases hL : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) with
  | none => simp
  | some c₀ => exact hRun maxTime (hInit c₀ hL)

private theorem allQ_fitKi2_evalOracleRAM {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) (hw11 : 11 ≤ L.w)
    (maxTime : ℕ) (dOut : Out) (x : In) :
    AllQ (fitKi2 S (MPrimGA ℓ Pt).Domain L.n_ki)
      (evalOracleRAM (spec := WKI ℓ Pt S) L.w RAMMacros.none L.prog dOut maxTime x) := by
  obtain ⟨hNext, hQ⟩ := V.step_capInv_and_budget (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime
  refine allQ_evalOracleRAM_of_step_inv (x := x) (Inv := L.CapInv)
    (Pr := fitKi2 S (MPrimGA ℓ Pt).Domain L.n_ki) (fun _ => trivial)
    (fun _ hL => (Bank3CapLayoutValid.capInv_of_ramLoad (L := L) hL).1)
    (fun hI hst => (hNext hI hst).1) (fun {c ptr len outR outLen q rem} hI hp hDec => ?_) dOut
  rcases hq : q with _ | kq
  · trivial
  · exact (hQ hI hp hDec).1 kq hq

private theorem isQueryBoundP_liftM_probComp_zero {ι : Type} {G : OracleSpec ι}
    {Pr : ℕ ⊕ ι → Prop} [DecidablePred Pr] (hCoin : ∀ u, ¬ Pr (.inl u))
    {α : Type} (mx : ProbComp α) (n : ℕ) :
    IsQueryBoundP (liftM mx : OracleComp (unifSpec + G) α) Pr n := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u k ih =>
      change IsQueryBoundP ((liftM ((unifSpec + G).query (.inl u)) :
        OracleComp (unifSpec + G) _) >>= fun v => liftM (k v)) Pr n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hCoin u), fun v => by simp [hCoin u, ih v]⟩

private theorem isQueryBoundP_simMPrimAdv_of_cls {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {cls : FB3ACapCls} {Pr : ℕ ⊕ KeyIndQuery S → Prop} [DecidablePred Pr]
    (hCoin : ∀ u, ¬ Pr (.inl u)) (hMp : ∀ mp, fb3aCapPred S ℓ Pt cls (.inl mp) = false)
    (hKi : ∀ kq, Pr (.inr kq) ↔ fb3aCapPred S ℓ Pt cls (.inr kq) = true)
    {α : Type} (X : OComp (WKI ℓ Pt S) α) {cap : ℕ}
    (hB : IsQueryBoundP X (fun t => liftPred (fb3aCapPred S ℓ Pt cls) t = true) cap) :
    IsQueryBoundP (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) X) Pr cap := by
  induction X using OracleComp.inductionOn generalizing cap with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hB
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      rcases t with u | (mp | kq)
      · change IsQueryBoundP ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) :
            OracleComp (unifSpec + keyIndSpec S) _) >>= _) Pr cap
        rw [isQueryBoundP_query_bind_iff]
        have hLiftU : liftPred (fb3aCapPred S ℓ Pt cls) (.inl u) = false := rfl
        refine ⟨Or.inl (hCoin u), fun v => ?_⟩
        simp only [hCoin u, ↓reduceIte]
        exact ih v (by simpa only [hLiftU, Bool.false_eq_true, ↓reduceIte] using hB.2 v)
      · have hLiftM : liftPred (fb3aCapPred S ℓ Pt cls) (.inr (.inl mp)) = false := hMp mp
        rcases mp with p | p <;> {
          dsimp only [simMPrimAdv]
          refine isQueryBoundP_mono_nat (isQueryBoundP_bind (n := 0) (m := cap)
              (isQueryBoundP_liftM_probComp_zero hCoin _ 0) fun v _ => ?_)
            (Nat.zero_add cap).le
          exact ih v (by simpa only [hLiftM, Bool.false_eq_true, ↓reduceIte] using hB.2 v)
        }
      · change IsQueryBoundP ((liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
            OracleComp (unifSpec + keyIndSpec S) _) >>= _) Pr cap
        rw [isQueryBoundP_query_bind_iff]
        have hIff := hKi kq
        refine ⟨hB.1.imp_left fun hNot hp => hNot (hIff.1 hp), fun v => ?_⟩
        by_cases hp : Pr (.inr kq)
        · have hTrue : liftPred (fb3aCapPred S ℓ Pt cls) (.inr (.inr kq)) = true := hIff.1 hp
          simp only [hp, ↓reduceIte]; exact ih v (by simpa only [hTrue, ↓reduceIte] using hB.2 v)
        · have hFalse : ¬ liftPred (fb3aCapPred S ℓ Pt cls) (.inr (.inr kq)) = true := fun ht => hp (hIff.2 ht)
          simp only [hp, ↓reduceIte]; exact ih v (by simpa only [hFalse, Bool.false_eq_true, ↓reduceIte] using hB.2 v)

/-- Parametric master unconditional 6-cap `QueryBounded`, `AllGameQueriesFit`,
`KeyIndMPrimProgQueryBounded`, and `AllMPrimKeyIndQueriesFit` certificate for any valid
`Bank3CapLayout`. -/
theorem Bank3CapLayoutValid.queryBounded_and_fit_prog_direct {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) (MP : ModelPrimBundle ℓ Pt)
    (b_ki : QueryBudget) (hw11 : 11 ≤ L.w)
    (hCaps : L.q_ro_cap ≤ b_ki.q_ro ∧ L.q_send_cap ≤ S.N_send_tot ∧
      L.q_recv_cap ≤ S.N_recv_tot ∧ L.q_tot_cap ≤ b_ki.q_total ∧ L.q_on_cap ≤ b_ki.q_on)
    (maxTime : ℕ) :
    let g : Unit → OComp (WKI ℓ Pt S) Bool :=
      fun x => evalOracleRAM L.w RAMMacros.none L.prog false maxTime x
    let oa := simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())
    QueryBounded (⟨oa⟩ : KeyIndAdversary S) b_ki ∧ AllGameQueriesFit L.n_ki oa ∧
    KeyIndMPrimProgQueryBounded ℓ Pt S b_ki (L.c_R1_cap + L.c_R2_cap) (g ()) ∧
    AllMPrimKeyIndQueriesFit ℓ Pt S L.n_ki (g ()) := by
  intro g oa
  have hCls := fun cls => V.isQueryBoundP_evalOracleRAM_cls (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime cls false ()
  have mkKi : ∀ (cls : FB3ACapCls) {Pr : ℕ ⊕ KeyIndQuery S → Prop} [DecidablePred Pr] {cap : ℕ},
      (∀ u, ¬ Pr (.inl u)) → (∀ mp, fb3aCapPred S ℓ Pt cls (.inl mp) = false) →
      (∀ kq, Pr (.inr kq) ↔ fb3aCapPred S ℓ Pt cls (.inr kq) = true) →
      L.capInit cls ≤ cap → IsQueryBoundP oa Pr cap := by
    intro cls _ _ _ hC hM hK hLe
    exact isQueryBoundP_mono_nat
      (isQueryBoundP_simMPrimAdv_of_cls MP (cls := cls) hC hM hK (g ()) (hCls cls)) hLe
  have hRo : IsQueryBoundP oa isKeyIndRoQuery b_ki.q_ro :=
    mkKi .ro (fun _ h => h) (fun _ => rfl) (fun kq => by cases kq <;> simp [isKeyIndRoQuery, fb3aCapPred, kiSubCls]) hCaps.1
  have hSend : IsQueryBoundP oa isKeyIndSendQuery S.N_send_tot :=
    mkKi .send (fun _ h => h) (fun _ => rfl) (fun kq => by cases kq <;> simp [isKeyIndSendQuery, fb3aCapPred, kiSubCls]) hCaps.2.1
  have hRecv : IsQueryBoundP oa isKeyIndRecvQuery S.N_recv_tot :=
    mkKi .recv (fun _ h => h) (fun _ => rfl) (fun kq => by cases kq <;> simp [isKeyIndRecvQuery, fb3aCapPred, kiSubCls]) hCaps.2.2.1
  have hTot : IsQueryBoundP oa (fun q => isGameQuery q = true) b_ki.q_total :=
    mkKi .tot (fun _ h => by simp [isGameQuery] at h) (fun _ => rfl) (fun _ => by simp [isGameQuery, fb3aCapPred]) hCaps.2.2.2.1
  have hOn : IsQueryBoundP oa isKeyIndOnlineQuery b_ki.q_on :=
    mkKi .on (fun _ h => h) (fun _ => rfl) (fun kq => by cases kq <;> simp [isKeyIndOnlineQuery, fb3aCapPred, kiSubCls]) hCaps.2.2.2.2
  have hAllQ2 := allQ_fitKi2_evalOracleRAM V (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime false ()
  have hFit : AllGameQueriesFit L.n_ki oa := by
    refine allGameQueriesFit_of_allQ_fitKi1 L.n_ki oa ?_
    refine allQ_simulateQ (fitKi2 S (MPrimGA ℓ Pt).Domain L.n_ki) (fitKi1 S L.n_ki) _
      (fun t ht => ?_) (g ()) hAllQ2
    rcases t with u | (p | p) | kq
    · simpa [simMPrimAdv] using allQ_query (T := unifSpec + keyIndSpec S) (fitKi1 S L.n_ki) (.inl u) trivial
    · simpa [simMPrimAdv] using allQ_liftM_probComp (W := keyIndSpec S) (fitKi1 S L.n_ki) (fun _ => trivial) (primImpl MP.P p)
    · simpa [simMPrimAdv] using allQ_liftM_probComp (W := keyIndSpec S) (fitKi1 S L.n_ki) (fun _ => trivial) _
    · simpa [simMPrimAdv] using allQ_query (T := unifSpec + keyIndSpec S) (fitKi1 S L.n_ki) (.inr kq) ht
  have mkDirect : ∀ (cls : FB3ACapCls) {Pr : ℕ ⊕ (WKI ℓ Pt S).Domain → Prop}
      [DecidablePred Pr] {cap : ℕ}, (∀ q, Pr q ↔ liftPred (fb3aCapPred S ℓ Pt cls) q = true) →
      L.capInit cls ≤ cap → IsQueryBoundP (g ()) Pr cap := by
    intro cls Pr _ cap hEq hLe
    refine isQueryBoundP_mono_nat ?_ hLe
    have hFun : Pr = (fun q => liftPred (fb3aCapPred S ℓ Pt cls) q = true) :=
      funext fun q => propext (hEq q)
    convert hCls cls using 1
  have mkDirectKi : ∀ (cls : FB3ACapCls) (_ : cls ≠ .mp) {Pr : ℕ ⊕ KeyIndQuery S → Prop} [DecidablePred Pr] {cap : ℕ},
      (∀ kq, Pr (.inr kq) ↔ fb3aCapPred S ℓ Pt cls (.inr kq) = true) →
      L.capInit cls ≤ cap → IsQueryBoundP (g ()) (isMPrimKeyIndQuery ℓ Pt Pr) cap := fun cls hNe _ _ _ hEq hLe =>
    mkDirect cls (fun q => by
      rcases q with _ | (_ | kq)
      · simp [isMPrimKeyIndQuery, liftPred]
      · simp [isMPrimKeyIndQuery, liftPred, fb3aCapPred, hNe]
      · simp [isMPrimKeyIndQuery, liftPred, hEq kq]) hLe
  have hDirect : KeyIndMPrimProgQueryBounded ℓ Pt S b_ki (L.c_R1_cap + L.c_R2_cap) (g ()) :=
    ⟨mkDirectKi .ro (by decide) (fun kq => by cases kq <;> simp [isKeyIndRoQuery, fb3aCapPred, kiSubCls]) hCaps.1,
     mkDirectKi .send (by decide) (fun kq => by cases kq <;> simp [isKeyIndSendQuery, fb3aCapPred, kiSubCls]) hCaps.2.1,
     mkDirectKi .recv (by decide) (fun kq => by cases kq <;> simp [isKeyIndRecvQuery, fb3aCapPred, kiSubCls]) hCaps.2.2.1,
     mkDirect .tot (fun q => by rcases q with _ | (_ | _) <;> simp [liftPred, fb3aCapPred]) hCaps.2.2.2.1,
     mkDirectKi .on (by decide) (fun kq => by cases kq <;> simp [isKeyIndOnlineQuery, fb3aCapPred, kiSubCls]) hCaps.2.2.2.2,
     mkDirect .mp (fun q => by rcases q with _ | (_ | _) <;> simp [liftPred, fb3aCapPred]) le_rfl⟩
  exact ⟨⟨hRo, hSend, hRecv, hTot, hOn⟩, hFit, hDirect, allMPrimKeyIndQueriesFit_of_allQ_fitKi2 L.n_ki (g ()) hAllQ2⟩

theorem Bank3CapLayoutValid.queryBounded_and_fit_prog {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {L : Bank3CapLayout} (V : Bank3CapLayoutValid L) (MP : ModelPrimBundle ℓ Pt)
    (b_ki : QueryBudget) (hw11 : 11 ≤ L.w)
    (hCaps : L.q_ro_cap ≤ b_ki.q_ro ∧ L.q_send_cap ≤ S.N_send_tot ∧
      L.q_recv_cap ≤ S.N_recv_tot ∧ L.q_tot_cap ≤ b_ki.q_total ∧ L.q_on_cap ≤ b_ki.q_on)
    (maxTime : ℕ) :
    let g : Unit → OComp (WKI ℓ Pt S) Bool :=
      fun x => evalOracleRAM L.w RAMMacros.none L.prog false maxTime x
    let oa := simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())
    QueryBounded (⟨oa⟩ : KeyIndAdversary S) b_ki ∧ AllGameQueriesFit L.n_ki oa ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) b_ki.q_total ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) (L.c_R1_cap + L.c_R2_cap) := by
  obtain ⟨hQB, hFit, hDir, _⟩ := V.queryBounded_and_fit_prog_direct MP b_ki hw11 hCaps maxTime
  refine ⟨hQB, hFit, ?_, ?_⟩
  · convert hDir.2.2.2.1 using 1; funext q; rcases q with _ | (_ | _) <;> rfl
  · convert hDir.2.2.2.2.2 using 1; funext q; rcases q with _ | (_ | _) <;> rfl

end MasterCerts

/-! ## §5. `FB3AParams` Instantiation & Compatibility Wrappers -/

section FB3AInstance

private theorem compileCallBodyAux2_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hEmb : ∀ i, regOK (fR (emb i)) = true) (hT1 : regOK regTmp1 = true)
    (hFault : tgtOK faultPC) (hQGe : basePC ≤ qStubsBase) (hHGe : basePC ≤ hStubsBase)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ∀ (qIdx hIdx : ℕ) (rem : RAMProgram r₀), ProgAllowed regOK tgtOK
        (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC
          p₀ qIdx hIdx rem)
  | _, _, [] => by simp [compileCallBodyAux2, InstrAllowed, hFault]
  | qIdx, hIdx, instr :: rest => by
      have recCall := fun q' h' =>
        compileCallBodyAux2_progAllowed_gen emb bankReg basePC qStubsBase hStubsBase faultPC p₀
          hEmb hT1 hFault hQGe hHGe hGe q' h' rest
      cases instr with
      | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hEmb d]) (recCall qIdx hIdx)
      | load d _ =>
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hT1, hEmb d]) (recCall qIdx hIdx)
      | store _ _ =>
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hT1]) (recCall qIdx hIdx)
      | «macro» _ _ _ _ _ =>
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hFault]) (recCall qIdx hIdx)
      | jump t | branch _ t =>
          have hT : tgtOK (if t < p₀.length then basePC + callOff2 p₀ t else faultPC) := by
            split_ifs with ht <;> [exact hGe _ (by omega); exact hFault]
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hT]) (recCall qIdx hIdx)
      | query _ _ _ _ =>
          exact progAllowed_append
            (by simp [compileCallInstr2, InstrAllowed, hGe (qStubsBase + 11 * qIdx) (by omega)])
            (recCall (qIdx + 1) hIdx)
      | halt _ _ =>
          exact progAllowed_append
            (by simp [compileCallInstr2, InstrAllowed, hGe (hStubsBase + 5 * hIdx) (by omega)])
            (recCall qIdx (hIdx + 1))

private theorem compileCallQStubsAux_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase bankSize qCallPC : ℕ)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true)
    (hAO : regOK regAOut = true) (hRI : regOK regRetIdx = true) (hT1 : regOK regTmp1 = true)
    (hQCall : tgtOK qCallPC) :
    ∀ (stubPC k : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      (∀ t, stubPC ≤ t → tgtOK t) → ProgAllowed regOK tgtOK
        (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC stubPC k sites)
  | _, _, [], _ => by simp [compileCallQStubsAux]
  | stubPC, k, (_, _, _, _, _) :: rest, hGe => by
      simp only [compileCallQStubsAux]
      refine progAllowed_append ?_
        (compileCallQStubsAux_progAllowed_gen emb bankBase bankSize qCallPC hAP hAL hAO hRI hT1 hQCall
          (stubPC + 11) (k + 1) rest fun t ht => hGe t (by omega))
      simp [compileCallQStub, InstrAllowed, hAP, hAL, hAO, hRI, hT1, hQCall,
        hGe (stubPC + 4) (by omega), hGe (stubPC + 8) (by omega), hGe (stubPC + 9) (by omega)]

private theorem compileCallHStubsAux_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase exitPC : ℕ)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true) (hExit : tgtOK exitPC) :
    ∀ (stubPC : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)), (∀ t, stubPC ≤ t → tgtOK t) →
      ProgAllowed regOK tgtOK (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC stubPC sites)
  | _, [], _ => by simp [compileCallHStubsAux]
  | stubPC, (_, _, _) :: rest, hGe => by
      simp only [compileCallHStubsAux]
      refine progAllowed_append ?_
        (compileCallHStubsAux_progAllowed_gen emb bankBase exitPC hAP hAL hExit (stubPC + 5) rest
          fun t ht => hGe t (by omega))
      simp [compileCallHStub, InstrAllowed, hAP, hAL, hExit, hGe (stubPC + 4) (by omega)]

private theorem relocCallUnit2_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hEmb : ∀ i, regOK (fR (emb i)) = true)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true)
    (hAO : regOK regAOut = true) (hRI : regOK regRetIdx = true) (hT1 : regOK regTmp1 = true)
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed regOK tgtOK
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀) := by
  dsimp only [relocCallUnit2]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · exact compileCallBodyAux2_progAllowed_gen emb bankReg basePC _ _ faultPC p₀
      hEmb hT1 hFault (by omega) (by omega) hGe 0 0 p₀
  · exact compileCallQStubsAux_progAllowed_gen emb bankBase bankSize qCallPC
      hAP hAL hAO hRI hT1 hQCall _ 0 _ fun t ht => hGe t (by omega)
  · exact compileCallHStubsAux_progAllowed_gen emb bankBase exitPC
      hAP hAL hExit _ _ fun t ht => hGe t (by omega)
  · refine binTreeAux_progAllowed regRetIdx regTmp1 regOutLen hT1 _ 0 _ _ ?_
      fun t ht => hGe t (by omega)
    intro x hx; dsimp only [callDispLeaves2] at hx
    obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨hEmb outLen, hGe _ (by omega)⟩

private theorem allMPrimBlocks_gap_eq (P : FB3AParams) {b₁ b₂ : MPrimBlock P.r_A}
    (h1 : b₁ ∈ P.allMPrimBlocks) (h2 : b₂ ∈ P.allMPrimBlocks) :
    b₁ = b₂ ∨ b₁.startPC + 14 ≤ b₂.startPC ∨ b₂.startPC + 14 ≤ b₁.startPC := by
  have hPC := P.pcEqs
  have hL0 := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.initP
  have hL1 := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.handleP
  rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
  · exact Or.inl rfl
  · rcases r2ThreeBlocks_mem_cases P.hr₂ h2' with h | h | h <;> exact Or.inr (Or.inl (by dsimp only; omega))
  · rcases r2ThreeBlocks_mem_cases P.hr₂ h1' with h | h | h <;> exact Or.inr (Or.inr (by dsimp only; omega))
  · exact r2ThreeBlocks_gap_eq P.hr₂ (by dsimp [FB3AParams.u2Init] at *; omega)
      (by dsimp [FB3AParams.u2Handle] at *; omega) h1' h2'

/-- `Bank3CapLayout` instance for `FB3AParams`. -/
@[expose] def fb3aCapLayout (P : FB3AParams) : Bank3CapLayout :=
  { w := P.w, n_ki := P.n_ki, r_A := P.r_A, abortPC := P.abortPC, kiHubPC := P.kiCapHubPC
    c_R1_cap := P.c_R1_cap, c_R2_cap := P.c_R2_cap, q_ro_cap := P.q_ro_cap
    q_send_cap := P.q_send_cap, q_recv_cap := P.q_recv_cap, q_on_cap := P.q_on_cap
    q_tot_cap := P.q_tot_cap, bootConsts := P.bootConsts, bootJumpPC := P.r2InitPC
    prog := P.prog, allMPrimBlocks := P.allMPrimBlocks }

private theorem fb3aSafe_of_ge_r1InitPC (P : FB3AParams) {t : ℕ} (ht : P.r1InitPC ≤ t) :
    (fb3aCapLayout P).SafeJumpTarget t := by
  have hPC := P.pcEqs
  have := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.initP
  have := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.handleP
  have := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.finishP
  have hBL : (fb3aCapLayout P).bootLen = 19 := rfl
  have hKH : (fb3aCapLayout P).kiHubPC = 36 := rfl
  refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
  rcases P.allMPrimBlocks_mem_cases hb with h | h | h | h <;>
    (dsimp only [FB3AParams.u2Init, FB3AParams.u2Handle, FB3AParams.u2Fin] at *; omega)

private theorem fb3aSafe_le_36 (P : FB3AParams) {t : ℕ} (h19 : 19 ≤ t) (h36 : t ≤ 36)
    (hNotHub : ¬ (23 ≤ t ∧ t ≤ 28)) : (fb3aCapLayout P).SafeJumpTarget t := by
  have hPC := P.pcEqs; have hBL : (fb3aCapLayout P).bootLen = 19 := rfl
  have hKH : (fb3aCapLayout P).kiHubPC = 36 := rfl
  exact ⟨by omega, by omega, fun b hb hIn => by rcases P.allMPrimBlocks_mem_cases hb with h | h | h | h <;> omega⟩

local macro "fb3a_not_prot" : tactic =>
  `(tactic| (
    with_reducible apply isAnyProtectedReg_false_of_val
    simp only [sysReg, fR, regZero, regOne, regW, regBank, regBankSz, regStage, regPaused,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
      regCur, regSrcB, regHubCaller, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen,
      sBank, sFuel1, sSaveOut, sSaveRet, sSaveQLen, sSavePh, sBit,
      fbBhTot, fbKindCnt0, fbKindCnt1, fb3aJ0, fb3aJ1, hrChain, Fin.val_mk]
    decide))

local macro "fb3a_pa_simp" : tactic =>
  `(tactic| (
    simp only [ProgAllowed, List.forall_mem_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true,
      InstrAllowed, Bool.not_eq_true', and_true, true_and]
    repeat (first | with_reducible assumption | trivial | fb3a_not_prot | (with_reducible apply fb3aSafe_of_ge_r1InitPC; omega) | with_reducible apply And.intro)))

theorem haltBridge_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (regBit : CReg r_A) (basePC bankBase targetPC : ℕ) (hBit : isAnyProtectedReg regBit = false)
    (hEnd : tgtOK (basePC + 5)) (hTgt : tgtOK targetPC) :
    ProgAllowed (fun rg => !isAnyProtectedReg rg) tgtOK
      (extractBoolBitCode regBit basePC ++ [.const regBank bankBase] ++
        loadBoolAtBankCode regBit ++ [.jump targetPC]) := by
  have hB : isAnyProtectedReg (regBank (r_R := rChain) (r_A := r_A)) = false :=
    isAnyProtectedReg_false_of_val _ (by simp [regBank, sysReg])
  have hT1 : isAnyProtectedReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false :=
    isAnyProtectedReg_false_of_val _ (by simp [regTmp1, sysReg])
  simp [ProgAllowed, extractBoolBitCode, loadBoolAtBankCode, InstrAllowed, hBit, hB, hT1, hEnd, hTgt]

private theorem advQSeg_progAllowed (P : FB3AParams) :
    ProgAllowed (fun rg => !isAnyProtectedReg rg) (fb3aCapLayout P).SafeJumpTarget P.advQSeg := by
  have hPC := P.pcEqs
  have hSAb := fb3aSafe_le_36 P (t := P.abortPC) (by omega) (by omega) (by omega)
  have hSGe : ∀ t, P.r1InitPC ≤ t → (fb3aCapLayout P).SafeJumpTarget t := fun _ ht => fb3aSafe_of_ge_r1InitPC P ht
  unfold FB3AParams.advQSeg
  refine progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append ?_ ?_) ?_) ?_) ?_
  · fb3a_pa_simp
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _
      (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 19 (by decide) (by decide))
      (not_prot_sys 16 (by decide) (by decide)) (not_prot_sys 17 (by decide) (by decide))
      (not_prot_sys 18 (by decide) (by decide))
      (hSGe _ (by omega)) (hSGe _ (by omega)) (hSGe _ (by omega)) (hSGe _ (by omega))
  · fb3a_pa_simp
  · exact ramLoadAtBankCode_progAllowed _ _ _
      (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 15 (by decide) (by decide))
      (not_prot_sys 19 (by decide) (by decide)) (not_prot_sys 16 (by decide) (by decide))
      (not_prot_sys 17 (by decide) (by decide)) (not_prot_sys 18 (by decide) (by decide))
      fun t ht _ => hSGe t (by omega)
  · fb3a_pa_simp

private theorem advQRetSeg_progAllowed (P : FB3AParams) :
    ProgAllowed (fun rg => !isAnyProtectedReg rg) (fb3aCapLayout P).SafeJumpTarget P.advQRetSeg := by
  have hPC := P.pcEqs
  have hSAb := fb3aSafe_le_36 P (t := P.abortPC) (by omega) (by omega) (by omega)
  have hSGe : ∀ t, P.r1InitPC ≤ t → (fb3aCapLayout P).SafeJumpTarget t := fun _ ht => fb3aSafe_of_ge_r1InitPC P ht
  unfold FB3AParams.advQRetSeg
  refine progAllowed_append (progAllowed_append ?_ ?_) ?_
  · fb3a_pa_simp
  · exact concatPackToACode_progAllowed _
      (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 19 (by decide) (by decide))
      (not_prot_sys 16 (by decide) (by decide)) (not_prot_sys 17 (by decide) (by decide))
      (not_prot_sys 18 (by decide) (by decide)) fun t ht _ => hSGe t (by omega)
  · fb3a_pa_simp
    exact hSGe P.advDispPC (by dsimp only [FB3AParams.advDispPC]; unfold advDispBasePC; omega)

private theorem r1QSeg_progAllowed (P : FB3AParams) :
    ProgAllowed (fun rg => !isAnyProtectedReg rg) (fb3aCapLayout P).SafeJumpTarget P.r1QSeg := by
  have hPC := P.pcEqs
  have hSR1H := fb3aSafe_le_36 P (t := P.r1MPrimHubPC) (by omega) (by omega) (by omega)
  unfold FB3AParams.r1QSeg stagePhaseRouterCode qRouter2Code
  fb3a_pa_simp

private theorem r1GameQSeg_progAllowed (P : FB3AParams)
    (hSR2H : (fb3aCapLayout P).SafeJumpTarget P.r2HandlePC) :
    ProgAllowed (fun rg => !isAnyProtectedReg rg) (fb3aCapLayout P).SafeJumpTarget P.r1GameQSeg := by
  have hPC := P.pcEqs
  have hSAb := fb3aSafe_le_36 P (t := P.abortPC) (by omega) (by omega) (by omega)
  have hSGe : ∀ t, P.r1InitPC ≤ t → (fb3aCapLayout P).SafeJumpTarget t := fun _ ht => fb3aSafe_of_ge_r1InitPC P ht
  unfold FB3AParams.r1GameQSeg wordShiftRight1PackCode fbKindGuardCode
  refine progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · fb3a_pa_simp
  · fb3a_pa_simp
  · fb3a_pa_simp
  · fb3a_pa_simp
  · fb3a_pa_simp
  · exact ramLoadAtBankCode_progAllowed _ _ _
      (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 15 (by decide) (by decide))
      (not_prot_sys 19 (by decide) (by decide)) (not_prot_sys 16 (by decide) (by decide))
      (not_prot_sys 17 (by decide) (by decide)) (not_prot_sys 18 (by decide) (by decide))
      fun t ht _ => hSGe t (by omega)
  · fb3a_pa_simp

private theorem r1GameRetSeg_progAllowed (P : FB3AParams) :
    ProgAllowed (fun rg => !isAnyProtectedReg rg) (fb3aCapLayout P).SafeJumpTarget P.r1GameRetSeg := by
  have hPC := P.pcEqs
  have hSAb := fb3aSafe_le_36 P (t := P.abortPC) (by omega) (by omega) (by omega)
  have hSGe : ∀ t, P.r1InitPC ≤ t → (fb3aCapLayout P).SafeJumpTarget t := fun _ ht => fb3aSafe_of_ge_r1InitPC P ht
  unfold FB3AParams.r1GameRetSeg wordShiftLeft1Code
  refine progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_
  · fb3a_pa_simp
  · exact concatPackToACode_progAllowed _
      (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 19 (by decide) (by decide))
      (not_prot_sys 16 (by decide) (by decide)) (not_prot_sys 17 (by decide) (by decide))
      (not_prot_sys 18 (by decide) (by decide)) fun t ht _ => hSGe t (by omega)
  · fb3a_pa_simp
  · fb3a_pa_simp
  · fb3a_pa_simp
  · refine idxTableCode_progAllowed _ _ (not_prot_sys 16 (by decide) (by decide)) hSAb _ _ ?_
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      exact hSGe _ (by
        dsimp only [FB3AParams.r1InitDisp, FB3AParams.r1HandleDisp, FB3AParams.r1FinDisp]
        unfold relocCallDispPC2; omega)

private theorem fb3a_classify_inert (P : FB3AParams) {pc : ℕ}
    (h19 : 19 ≤ pc) (hlt : pc < P.prog.length)
    (hKi : ¬ (36 ≤ pc ∧ pc ≤ 72)) (hMp : (fb3aCapLayout P).findMPrimBlock pc = none) :
    ∃ ins, P.prog[pc]? = some ins ∧
      InstrAllowed (fun rg => !isAnyProtectedReg rg) (fb3aCapLayout P).SafeJumpTarget ins := by
  have hPC := P.pcEqs; have hProgLen := P.prog_length_eq
  obtain ⟨_, hAbP, hR1HubP, hKiHubP, hR2IP, hR2HP, hR2FP,
    hR1IP, hR1HP, hR1FP, hAdvQP, hAdvQRetP, hAdvHaltP, hR1HaltP,
    hR1QP, hR1GameQP, hR1GameRetP, hFinHaltP, hAdvP⟩ := P.prog_segments
  have hSAb := fb3aSafe_le_36 P (t := P.abortPC) (by omega) (by omega) (by omega)
  have hSKi := fb3aSafe_le_36 P (t := P.kiCapHubPC) (by omega) (by omega) (by omega)
  have hSGe : ∀ t, P.r1InitPC ≤ t → (fb3aCapLayout P).SafeJumpTarget t := fun _ ht => fb3aSafe_of_ge_r1InitPC P ht
  have hEmb1 : ∀ i : Fin P.R₁.r,
      (!isAnyProtectedReg (fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ i))) = true := fun i =>
    not_prot_fR _ (Or.inr (by simp [embStage, fb3aJ0]; omega))
  have hL0 : relocR2BodyLen P.R₂.initP ≤ P.u2Init := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.initP
  have hL1 : relocR2BodyLen P.R₂.handleP ≤ P.u2Handle := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.handleP
  have hL2 : relocR2BodyLen P.R₂.finishP ≤ P.u2Fin := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.finishP
  have hBL : (fb3aCapLayout P).bootLen = 19 := rfl; have hKH : (fb3aCapLayout P).kiHubPC = 36 := rfl
  have hFind : ∀ b ∈ (fb3aCapLayout P).allMPrimBlocks, ∀ pc, b.startPC ≤ pc → pc ≤ b.startPC + 6 →
      (fb3aCapLayout P).findMPrimBlock pc = some b := fun b hb pc h1 h2 =>
    (fb3aCapLayout P).findMPrimBlock_eq_some_of_gap (fun _ h1 _ h2 => allMPrimBlocks_gap_eq P h1 h2) hb h1 h2
  have hSafeR2Pt : ∀ (t : ℕ), (t = P.r2InitDisp ∨ t = P.r2HandleDisp ∨ t = P.r2FinDisp ∨
      t = P.r2HandlePC ∨ t = P.r2FinPC) → (fb3aCapLayout P).SafeJumpTarget t := fun t ht => by
    refine ⟨by rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        ((try dsimp only [FB3AParams.r2InitDisp, FB3AParams.r2HandleDisp, FB3AParams.r2FinDisp, relocR2DispPC]); omega),
      by rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        ((try dsimp only [FB3AParams.r2InitDisp, FB3AParams.r2HandleDisp, FB3AParams.r2FinDisp, relocR2DispPC]); omega),
      fun b hb hIn => by
        rcases P.allMPrimBlocks_mem_cases hb with h | h | h | h <;>
          rcases ht with rfl | rfl | rfl | rfl | rfl <;>
          ((try dsimp only [FB3AParams.r2InitDisp, FB3AParams.r2HandleDisp, FB3AParams.r2FinDisp, relocR2DispPC] at hIn); omega)⟩
  have r1UnitOk : ∀ {basePC qCallPC exitPC segLen : ℕ} {p₁ : RAMProgram P.R₁.r},
      P.r1InitPC ≤ basePC → P.r1InitPC ≤ qCallPC → P.r1InitPC ≤ exitPC →
      ProgAt P.prog basePC (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
          (bankSz P.w) (bankSz P.w) basePC qCallPC exitPC P.abortPC p₁) →
      (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
        (bankSz P.w) (bankSz P.w) basePC qCallPC exitPC P.abortPC p₁).length = segLen →
      basePC ≤ pc → pc < basePC + segLen → ∃ ins, P.prog[pc]? = some ins ∧
        InstrAllowed (fun rg => !isAnyProtectedReg rg) (fb3aCapLayout P).SafeJumpTarget ins :=
    fun hB hQ hE hP hLen hlo hhi =>
      progAllowed_getElem hP (relocCallUnit2_progAllowed_gen _ _ _ _ _ _ _ _ _ hEmb1
          (not_prot_sys 10 (by decide) (by decide)) (not_prot_sys 11 (by decide) (by decide))
          (not_prot_sys 12 (by decide) (by decide)) (not_prot_sys 13 (by decide) (by decide))
          (not_prot_sys 16 (by decide) (by decide)) (hSGe _ hQ) (hSGe _ hE) hSAb
          fun t ht => hSGe t (by omega))
        hlo (by rw [hLen]; exact hhi)
  exact if c1 : pc < 22 then
    progAllowed_getElem hAbP
      (by simp [FB3AParams.abortSeg, ProgAllowed, InstrAllowed, isAnyProtectedReg_false_of_val regAPtr (by simp [regAPtr, sysReg])])
      (by omega) (by rw [P.abortSeg_length]; omega)
  else if c2 : pc < 36 then by
    have hNot28 : ¬ pc ≤ 28 := fun hle => by
      have hMem : (⟨P.r1MPrimHubPC, regAPtr, regALen, regAOut, regOutLen, fbCapR1Mp, P.abortPC⟩ :
          MPrimBlock P.r_A) ∈ (fb3aCapLayout P).allMPrimBlocks := List.mem_cons_self
      have hEq := hFind _ hMem pc (by dsimp; omega) (by dsimp; omega)
      rw [hMp] at hEq; simp at hEq
    obtain ⟨_, hIdx⟩ := ProgAt.split_append hR1HubP
    refine progAllowed_getElem hIdx (idxTableCode_progAllowed _ _ (not_prot_sys 16 (by decide) (by decide)) hSAb _ _ fun t ht => ?_)
      (by simp; omega) (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      exact hSGe _ (by dsimp only [FB3AParams.r1InitDisp, FB3AParams.r1HandleDisp, FB3AParams.r1FinDisp]; unfold relocCallDispPC2; omega)
  else if c3 : pc < 80 then
    kiCapHubSeg_idx_inert (fb3aCapLayout P) hKiHubP hSAb
      (hSafeR2Pt _ (Or.inl rfl)) (hSafeR2Pt _ (Or.inr (Or.inl rfl))) (hSafeR2Pt _ (Or.inr (Or.inr (Or.inl rfl))))
      (by omega) (by omega)
  else if c6 : pc < P.r1InitPC then
    r2ThreePhases_classify_inert (fb3aCapLayout P) P.hr₂ (b0 := P.r2InitPC) (u0 := P.u2Init)
      (u1 := P.u2Handle) (u2 := P.u2Fin) (e0 := P.r1InitPC) (e1 := P.r1GameRetPC) (e2 := P.finalHaltPC)
      (by omega) (by omega) hL0 hL1 hL2 hSKi hSAb (hSGe _ le_rfl) (hSGe _ (by omega)) (hSGe _ (by omega))
      hFind (fun b hb => List.mem_cons_of_mem _ hb)
      (fun b hb => (List.mem_cons.1 hb).imp (fun h => by rw [h]; dsimp only; omega) id)
      hR2IP hR2HP hR2FP P.r2InitSeg_length P.r2HandleSeg_length P.r2FinSeg_length (by omega) (by omega) hMp
  else if c7 : pc < P.r1HandlePC then r1UnitOk le_rfl (by omega) (by omega) hR1IP P.r1InitSeg_length (by omega) (by omega)
  else if c8 : pc < P.r1FinPC then r1UnitOk (by omega) (by omega) (by omega) hR1HP P.r1HandleSeg_length (by omega) (by omega)
  else if c9 : pc < P.advQPC then r1UnitOk (by omega) (by omega) (by omega) hR1FP P.r1FinSeg_length (by omega) (by omega)
  else if c10 : pc < P.advQRetPC then progAllowed_getElem hAdvQP (advQSeg_progAllowed P) (by omega) (by rw [P.advQSeg_length]; omega)
  else if c11 : pc < P.advHaltPC then progAllowed_getElem hAdvQRetP (advQRetSeg_progAllowed P) (by omega) (by rw [P.advQRetSeg_length]; omega)
  else if c12 : pc < P.r1HaltPC then
    progAllowed_getElem hAdvHaltP (haltBridge_progAllowed _ _ _ _ (by fb3a_not_prot) (hSGe _ (by omega)) (hSGe _ (by omega)))
      (by omega) (by rw [P.advHaltSeg_length]; omega)
  else if c13 : pc < P.r1QPC then
    progAllowed_getElem hR1HaltP (haltBridge_progAllowed _ _ _ _ (by fb3a_not_prot) (hSGe _ (by omega))
      (hSafeR2Pt _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (by omega) (by rw [P.r1HaltSeg_length]; omega)
  else if c14 : pc < P.r1GameQPC then progAllowed_getElem hR1QP (r1QSeg_progAllowed P) (by omega) (by rw [P.r1QSeg_length]; omega)
  else if c15 : pc < P.r1GameRetPC then
    progAllowed_getElem hR1GameQP (r1GameQSeg_progAllowed P (hSafeR2Pt _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (by omega) (by rw [P.r1GameQSeg_length]; omega)
  else if c16 : pc < P.finalHaltPC then progAllowed_getElem hR1GameRetP (r1GameRetSeg_progAllowed P) (by omega) (by rw [P.r1GameRetSeg_length]; omega)
  else if c17 : pc < P.advBasePC then
    progAllowed_getElem hFinHaltP (by simp [FB3AParams.finalHaltSeg, ProgAllowed, InstrAllowed, hSAb])
      (by omega) (by rw [P.finalHaltSeg_length]; omega)
  else
    progAllowed_getElem hAdvP (advSeg_progAllowed (hSGe _ (by omega)) (hSGe _ (by omega)) hSAb fun t ht => hSGe t (by omega))
      (by omega) (by omega)

theorem fb3aCapLayoutValid (P : FB3AParams) : Bank3CapLayoutValid (fb3aCapLayout P) := by
  have hPC := P.pcEqs
  obtain ⟨hBootP, _, hR1H, hKiSeg, hR2I, hR2H, hR2F, _⟩ := P.prog_segments
  obtain ⟨hR1M, _⟩ := ProgAt.split_append hR1H
  obtain ⟨hKiCore, _⟩ := ProgAt.split_append hKiSeg
  have hNd : (P.bootConsts.map Prod.fst).Nodup := bootConsts_nodup_of_vals P.bootConsts (by
    simp only [FB3AParams.bootConsts, List.map_cons, List.map_nil, regZero, regOne, regW, regBank,
      regBankSz, sBank, sFuel1, fb3aJ0, fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend,
      fbCapRecv, fbCapOn, fbCapTot, fbBhTot, fbKindCnt0, fbKindCnt1, sysReg, fR]; decide)
  have hMemB : ∀ {k v}, (k, v) ∈ P.bootConsts →
      P.bootConsts.foldl (fun acc kv => Function.update acc kv.1 kv.2) (fun _ => 0) k = v :=
    fun hm => foldl_update_eq_of_mem_nodup P.bootConsts _ _ _ hm hNd
  have hMemLe : ∀ {k v}, (k, min v (2 ^ P.w - 1)) ∈ P.bootConsts →
      P.bootConsts.foldl (fun acc kv => Function.update acc kv.1 kv.2) (fun _ => 0) k ≤ v :=
    fun hm => (hMemB hm).le.trans (Nat.min_le_left _ _)
  have hBL : (fb3aCapLayout P).bootLen = 19 := rfl; have hKH : (fb3aCapLayout P).kiHubPC = 36 := rfl
  have hBJ : (fb3aCapLayout P).bootJumpPC = P.r2InitPC := rfl
  have hSAb := fb3aSafe_le_36 P (t := P.abortPC) (by omega) (by omega) (by omega)
  have hL0 := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.initP
  have hL1 := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.handleP
  refine {
      bootLen_le_kiHub := by omega
      boot_progAt := hBootP
      bootJump_safe := ⟨by omega, by omega, fun b hb hIn => by rcases P.allMPrimBlocks_mem_cases hb with h | h | h | h <;> omega⟩
      bootConsts_final := by
        dsimp only [fb3aCapLayout]
        exact ⟨hMemB (by simp [FB3AParams.bootConsts]), hMemB (by simp [FB3AParams.bootConsts]),
          hMemB (by simp [FB3AParams.bootConsts]), hMemB (by simp [FB3AParams.bootConsts]),
          hMemLe (by simp [FB3AParams.bootConsts]), hMemLe (by simp [FB3AParams.bootConsts]),
          hMemLe (by simp [FB3AParams.bootConsts]), hMemLe (by simp [FB3AParams.bootConsts]),
          hMemLe (by simp [FB3AParams.bootConsts]), hMemLe (by simp [FB3AParams.bootConsts]),
          hMemLe (by simp [FB3AParams.bootConsts])⟩
      abort_safe := hSAb
      kiHubExit_safe := ⟨by omega, by omega, fun b hb hIn => by rcases P.allMPrimBlocks_mem_cases hb with h | h | h | h <;> omega⟩
      kiHubCore_progAt := hKiCore
      kiHub_disjoint_mprim := fun b hb => by
        rcases P.allMPrimBlocks_mem_cases hb with h | h | h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
      mprim_ge_boot := fun b hb => by rcases P.allMPrimBlocks_mem_cases hb with h | h | h | h <;> omega
      mprim_gap := fun b₁ h1 b₂ h2 => allMPrimBlocks_gap_eq P h1 h2
      mprim_progAt := fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hR2
        · exact ⟨hR1M, Or.inl rfl, sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne_fR 10 (by decide) _, sysReg_ne_fR 10 (by decide) _,
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne_fR 11 (by decide) _, sysReg_ne_fR 11 (by decide) _,
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne (ha := by decide) (hb := by decide) (by decide),
            sysReg_ne_fR 15 (by decide) _,
            isAnyProtectedReg_sys_of_ge3 15 (by decide) (by decide), hSAb⟩
        · exact r2ThreeBlocks_mprim_valid (fb3aCapLayout P) P.hr₂ (by omega) (by omega)
            (by dsimp [FB3AParams.u2Init] at *; omega) (by dsimp [FB3AParams.u2Handle] at *; omega)
            hR2I hR2H hR2F (fun _ h1 _ h2 => allMPrimBlocks_gap_eq P h1 h2) hb hR2
      classify_inert := fun h19 hlt hKi hMp => fb3a_classify_inert P h19 hlt hKi hMp }

@[expose] def capInit (P : FB3AParams) : FB3ACapCls → ℕ := (fb3aCapLayout P).capInit
@[expose] def cfgCapB (P : FB3AParams) (cls : FB3ACapCls) (c : RAMCfg P.regs) : ℕ :=
  (fb3aCapLayout P).cfgCapB cls c
@[expose] def CapInv (P : FB3AParams) (c : RAMCfg P.regs) : Prop := (fb3aCapLayout P).CapInv c

theorem capInv_of_ramLoad (P : FB3AParams) {bs : List Bool} {c₀ : RAMCfg P.regs}
    (hL : ramLoad P.w (RAMSnapshot.empty P.regs) bs = some c₀) :
    CapInv P c₀ ∧ ∀ cls, cfgCapB P cls c₀ = capInit P cls :=
  Bank3CapLayoutValid.capInv_of_ramLoad (L := fb3aCapLayout P) hL

theorem cfgQueryBudget_prog {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : FB3AParams) (hw11 : 11 ≤ P.w) (maxTime : ℕ) (cls : FB3ACapCls) :
    CfgQueryBudget (WKI ℓ Pt S) P.w P.prog maxTime
      (fb3aCapPred S ℓ Pt cls) (CapInv P) (cfgCapB P cls) :=
  (fb3aCapLayoutValid P).cfgQueryBudget_prog hw11 maxTime cls

theorem queryBounded_and_fit_prog_direct {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (b_ki : QueryBudget) (hw11 : 11 ≤ P.w)
    (hCaps : P.q_ro_cap ≤ b_ki.q_ro ∧ P.q_send_cap ≤ S.N_send_tot ∧
      P.q_recv_cap ≤ S.N_recv_tot ∧ P.q_tot_cap ≤ b_ki.q_total ∧ P.q_on_cap ≤ b_ki.q_on)
    (maxTime : ℕ) :
    let g : Unit → OComp (WKI ℓ Pt S) Bool :=
      fun x => evalOracleRAM P.w RAMMacros.none P.prog false maxTime x
    let oa := simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())
    QueryBounded (⟨oa⟩ : KeyIndAdversary S) b_ki ∧ AllGameQueriesFit P.n_ki oa ∧
    KeyIndMPrimProgQueryBounded ℓ Pt S b_ki (P.c_R1_cap + P.c_R2_cap) (g ()) ∧
    AllMPrimKeyIndQueriesFit ℓ Pt S P.n_ki (g ()) :=
  (fb3aCapLayoutValid P).queryBounded_and_fit_prog_direct MP b_ki hw11 hCaps maxTime

theorem queryBounded_and_fit_prog {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (b_ki : QueryBudget) (hw11 : 11 ≤ P.w)
    (hCaps : P.q_ro_cap ≤ b_ki.q_ro ∧ P.q_send_cap ≤ S.N_send_tot ∧
      P.q_recv_cap ≤ S.N_recv_tot ∧ P.q_tot_cap ≤ b_ki.q_total ∧ P.q_on_cap ≤ b_ki.q_on)
    (maxTime : ℕ) :
    let g : Unit → OComp (WKI ℓ Pt S) Bool :=
      fun x => evalOracleRAM P.w RAMMacros.none P.prog false maxTime x
    let oa := simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())
    QueryBounded (⟨oa⟩ : KeyIndAdversary S) b_ki ∧ AllGameQueriesFit P.n_ki oa ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) b_ki.q_total ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) (P.c_R1_cap + P.c_R2_cap) :=
  (fb3aCapLayoutValid P).queryBounded_and_fit_prog MP b_ki hw11 hCaps maxTime

end FB3AInstance

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps
