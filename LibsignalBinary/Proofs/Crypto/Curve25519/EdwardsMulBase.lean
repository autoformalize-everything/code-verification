/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 -- proof-setup: allow-public-import
import GeneratedLean.VDec.EdwardsMulBaseDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import ProofLib.VDec.Lift.FnSound

/-!
# Verification of `EdwardsBasepointTable::mul_base` (`EdwardsMulBase`)

Proves `0-sorry` `AbiCallOk` contract `edwards_basepoint_table_mul_base_atom_ok` (`LibsignalBinary`)
for `EdwardsBasepointTable::mul_base` via ProofLib V2 verified decompilation
(`GeneratedLean.VDec.EdwardsMulBaseDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add sepConj_assoc sepConj_mono_left
  pers_dup sepExists sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq)
open VerifiedLibraries.Common (
  EdPoint edBasepoint edAdd edSmul edOnCurve leBytesToNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51Zero fe51One fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Completed51Point completed51Bytes Completed51Valid
  fe51EdZero fe51EdZero_valid AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddAffineNielsSpec affineLookupSelectSpec
  edwardsMulByPow2Spec edwardsBasepointTableMulBaseSpec iterEdDouble
  edSignedSmul affineNielsTableBytes basepointRadix16TableBytes
  AffineNielsTable8 BasepointRadix16Table32
  projDoubleSym edAddAffineNielsSym edwardsMulByPow2Sym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  scalarAsRadix16 scalarAsRadix16_props radix16Eval
  byte31_lt_128_of_leBytesToNat_lt_two_pow_255
  scalarAsRadix16Spec scalar_as_radix_16_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul edZSmul_eq_edSmul edZSmul_add edZSmul_mul edSignedSmul_eq_edZSmul
  iterEdDouble_edZSmul oddRadix16Sum evenRadix16Sum radix16Eval_odd_even_split
  completed51_as_ed51_valid ptsTo_ed51_fields ptsTo_completed51_fields
  ed51Bytes_ptsTo16_eq ptsTo_ed51_fe51EdZero_16 ptsTo_flatMap_split_at ptsTo_bytes_split_at
  roDataAtomLoaded_ptsTo_bounds lanon_0Atom_bytes_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 (
  mulByPow2CallOffsets edwards_mul_by_pow_2_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  ab_slot_bnd bupd_ptsTo_uninit sret2_readArgs c2_readArgs c3_readArgs wpOps_call_fe51Mul
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edBasepoint edOnCurve_edSmul
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)
open GeneratedLean.VDec.EdwardsMulBaseDecomp (
  edwardsMulBaseMachCFG edwardsMulBaseHints edwardsMulBaseIR
  edwardsMulBase_decompiled edwardsMulBase_all64
  edwardsMulBase_ir_0 edwardsMulBase_ir_2 edwardsMulBase_ir_3 edwardsMulBase_ir_4
  edwardsMulBase_ir_5 edwardsMulBase_ir_6 edwardsMulBase_ir_8 edwardsMulBase_ir_9
  edwardsMulBase_ir_10 edwardsMulBase_ir_11 edwardsMulBase_ir_12
)

/-- Call-site byte offsets in `EdwardsBasepointTable::mul_base`. -/
@[expose] def mulBaseCallOffsets : List Nat :=
  [0x38, 0xb4, 0xc4, 0xd4, 0xe4, 0xf4, 0x104, 0x14c, 0x1bc, 0x1cc, 0x1dc, 0x1ec, 0x1fc, 0x20c]

private abbrev mulBaseAtom :=
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom

private abbrev bpTableAtom :=
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom

private abbrev affSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom

private abbrev radix16Atom :=
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom

private abbrev mulBaseCfg (pl : LinkPlacement) : VDec.V2.CallCfg :=
  { VDec.V2.CallCfg.ofFn pl edwardsMulBaseMachCFG edwardsMulBaseHints 928 .sysv with
    maxTailStack := 928 }

/-! ## 1. Live-Veneer V2 Soundness Bridge & Callee Call Wrappers -/

private theorem mulBase_liveOffs_sub :
    ∀ off ∈ edwardsMulBaseMachCFG.liveCallOffsets, off ∈ mulBaseCallOffsets := by
  have hall : edwardsMulBaseMachCFG.liveCallOffsets.all (fun o => mulBaseCallOffsets.contains o) = true := by
    decide +kernel
  exact fun off hoff => List.contains_iff_mem.mp (List.all_eq_true.mp hall off hoff)

private theorem mulBase_allStrong : VDec.V2.allSigsStrong edwardsMulBaseMachCFG.symSigs = true := by
  decide +kernel

private theorem valsMatchCallArgs_eq_read {rb : AtomSep.MachineRegs} :
    ∀ {n : Nat} {vs : List VDec.IR.Val}, n ≤ 8 → VDec.Lift.valsMatchCallArgs rb 0 n vs →
      VDec.V2.abiValsOfVals vs = (AtomSep.ABI.V2.RegLoc.gprs n).map (AtomSep.ABI.V2.RegLoc.read rb) := by
  have aux : ∀ (i m : Nat) (ws : List VDec.IR.Val), i + m ≤ 8 →
      VDec.Lift.valsMatchCallArgs rb i m ws →
      VDec.V2.abiValsOfVals ws =
        (((List.finRange 8).drop i).take m).map (fun j => AtomSep.ABI.V2.RegLoc.read rb (.x j)) := by
    intro i m; induction m generalizing i with
    | zero => intro ws _ h; cases ws with | nil => simp | cons _ _ => exact False.elim h
    | succ m ih =>
      intro ws him h
      cases ws with
      | nil => exact False.elim h
      | cons w ws' =>
        cases w with
        | i32 _ | v128 _ | flags _ => exact False.elim h
        | i64 x =>
          rcases h with ⟨hx, hrest⟩
          have hi8 : i < 8 := by omega
          have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
            have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
            simpa [List.getElem_finRange] using h0
          rw [hdrop, List.take_succ_cons, List.map_cons, VDec.V2.abiValsOfVals_cons, VDec.V2.abiValOfVal]
          have hreg : rb.readReg64 (.gpr (BitVec.ofNat 5 i)) = AtomSep.ABI.V2.readGpr8 rb ⟨i, hi8⟩ := by
            match i, hi8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          rw [← hx, hreg]
          exact congrArg (AtomSep.ABI.V2.AbiVal.gpr (AtomSep.ABI.V2.readGpr8 rb ⟨i, hi8⟩) :: ·)
            (ih (i + 1) ws' (by omega) hrest)
  intro n vs hle h
  simpa [AtomSep.ABI.V2.RegLoc.gprs, Function.comp_def] using aux 0 n vs (by simpa using hle) h

private theorem valsMatchCallArgsBy_eq_read {isSret : Bool} {rb : AtomSep.MachineRegs}
    {n : Nat} {vs : List VDec.IR.Val} (hle : n ≤ 8) (h : VDec.Lift.valsMatchCallArgsBy isSret rb n vs) :
    VDec.V2.abiValsOfVals vs =
      (if isSret then .sret :: AtomSep.ABI.V2.RegLoc.gprs n else AtomSep.ABI.V2.RegLoc.gprs n).map
        (AtomSep.ABI.V2.RegLoc.read rb) := by
  cases isSret with
  | false => exact valsMatchCallArgs_eq_read hle h
  | true =>
    rcases h with ⟨rest, rfl, hrest⟩
    simpa [VDec.V2.abiValOfVal] using valsMatchCallArgs_eq_read hle hrest

private theorem v2CalleeEnv_calleeAbiEnvOn_mulBase {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : ∀ off ∈ mulBaseCallOffsets, pl.veneerAt mulBaseAtom.id off = none) :
    VDec.Lift.CalleeAbiEnvOn onExit mulBaseAtom pl ctx 928
      edwardsMulBaseMachCFG.symSigs
      (VDec.V2.v2CalleeEnv onExit (mulBaseCfg pl))
      (· ∈ edwardsMulBaseMachCFG.liveCallOffsets)
      edwardsMulBaseMachCFG.sretSyms .sysv edwardsMulBaseMachCFG.symSimdSigs := by
  have hweak := VDec.V2.allSigsStrong_ok (pl := pl) mulBase_allStrong
  refine { call26_ok := ?_, symAddr_ok := ?_, selfCall_ok := ?_, tail_subset := fun _ _ h => h }
  · intro off symId sigTarget target addend argCount retCount irSpec hoff hhas hsig heff hva hr _ _
    rcases hr with ⟨_, _, _, _, _⟩
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : (mulBaseCfg pl).symSig? symId = some (argCount, retCount) := by
      simp [VDec.V2.CallCfg.ofFn, VDec.V2.symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    have hsimd0 : ((mulBaseCfg pl).symSimdSig symId) = (0, 0) := rfl
    have hsimdL0 : VDec.Lift.symSimdSigOf edwardsMulBaseMachCFG.symSimdSigs symId = (0, 0) := rfl
    rw [hsimd0] at hfits hirEq
    unfold AtomSep.ABI.V2.CallSig.fitsCall at hfits
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfits
    rcases hfits with ⟨⟨⟨⟨⟨⟨⟨hleA, _⟩, hleR⟩, _⟩, hargLocs⟩, hretLocs⟩, hstack⟩, hflav⟩
    have hflav' : spec.sig.flavor = .sysv := by
      cases hf : spec.sig.flavor <;> simp [hf, VDec.V2.CallCfg.ofFn] at hflav ⊢
      cases hflav
    have htgtAddr : (mulBaseCfg pl).symAddr symId = pl.callTargetAddend mulBaseAtom.id off target addend := by
      rw [LinkPlacement.callTargetAddend_noVeneer _ _ _ _ _ (hven off (mulBase_liveOffs_sub off hoff))]
      simp only [VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, hsig]
      rw [← heff, ← VDec.Lift.resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    have hrArgs : ∀ rb, spec.sig.readArgs rb =
        (if edwardsMulBaseMachCFG.sretSyms.contains symId
          then .sret :: AtomSep.ABI.V2.RegLoc.gprs argCount
          else AtomSep.ABI.V2.RegLoc.gprs argCount).map (AtomSep.ABI.V2.RegLoc.read rb) := fun rb => by
      simp [AtomSep.ABI.V2.CallSig.readArgs, hargLocs, VDec.V2.CallCfg.ofFn, AtomSep.ABI.V2.RegLoc.simds]
    refine ⟨?_, ?_⟩
    · cases target with
      | atom _ _ => rfl
      | sym _ _ =>
        simp only [VDec.Lift.effectiveCallTarget] at heff; rw [heff]
        exact hweak _ (List.mem_of_getElem? hsig)
    · refine ⟨{
        stackNeed := spec.sig.stackNeed
        pre := fun rb => FnSpecAt onExit ((mulBaseCfg pl).symAddr symId) spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
        ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩, hstack, ?_, ?_, ?_⟩
      · rw [← htgtAddr]
        have hok := AtomSep.ABI.V2.abiCallOk_self_fnSpecAt onExit ((mulBaseCfg pl).symAddr symId) ctx spec
        rwa [hflav'] at hok
      · intro rb argVals hvm
        rw [hirEq, VDec.V2.v2IrSpec]; dsimp only; rw [hsimdL0] at hvm
        rw [valsMatchCallArgsBy_eq_read hleA hvm, ← hrArgs rb]; exact Entails.rfl
      · intro rb rb' argVals hvm _
        rw [hirEq, VDec.V2.v2IrSpec]; dsimp only; rw [hsimdL0] at hvm ⊢
        have heqRets : VDec.V2.abiValsOfVals (VDec.Lift.readCallRetVals rb' retCount) =
            (AtomSep.ABI.V2.RegLoc.gprs retCount).map (AtomSep.ABI.V2.RegLoc.read rb') := by
          match retCount, hleR with | 0, _ | 1, _ | 2, _ => rfl
        have hrRets : spec.sig.readRets rb' =
            (AtomSep.ABI.V2.RegLoc.gprs retCount).map (AtomSep.ABI.V2.RegLoc.read rb') := by
          simp [AtomSep.ABI.V2.CallSig.readRets, hretLocs, AtomSep.ABI.V2.RegLoc.simds]
        dsimp only [VDec.Lift.readCallRetValsAll]
        rw [valsMatchCallArgsBy_eq_read hleA hvm, ← hrArgs rb, heqRets, ← hrRets]; exact Entails.rfl
  · intro symId _ _ _ hsig
    simp [VDec.V2.v2CalleeEnv, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, hsig]
  · intro _ symId _ _ _ _ hsig _ _ _
    match symId with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
      simp [edwardsMulBaseMachCFG] at hsig; try exact absurd hsig.1 (by decide)

local syntax "mulBase_chk" : tactic
local macro_rules | `(tactic| mulBase_chk) => `(tactic| (
  dsimp only [mulBaseCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall,
    VDec.V2.symSigOfSigs, edwardsMulBaseMachCFG, edwardsMulBaseHints]; rfl))

private def regsC2 (a : List AtomSep.ABI.V2.AbiVal) : AtomSep.MachineRegs :=
  { x0 := CallSpec.a64 a 0, x1 := CallSpec.a64 a 1 }

private def regsC3 (a : List AtomSep.ABI.V2.AbiVal) : AtomSep.MachineRegs :=
  { x0 := CallSpec.a64 a 0, x1 := CallSpec.a64 a 1, x2 := CallSpec.a64 a 2 }

private def regsSret2 (a : List AtomSep.ABI.V2.AbiVal) : AtomSep.MachineRegs :=
  { x8 := CallSpec.a64 a 0, x0 := CallSpec.a64 a 1, x1 := CallSpec.a64 a 2 }

private theorem wpOps_call_abi_void {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : VDec.IR.AllocaId → BitVec 64} {sym : Nat} {argIdxs : List Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx] {fnAddr : BitVec 64}
    (sig : AtomSep.ABI.V2.CallSig) (toRegs : List AtomSep.ABI.V2.AbiVal → AtomSep.MachineRegs)
    (aspec : AbiSpec) (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) argIdxs.length 0 sig false (cfg.symSimdSig sym).1 0 = true)
    (hpre : ∀ rb, aspec.pre (toRegs (sig.readArgs rb)) ⊢ aspec.pre rb)
    (hpost : ∀ rb rb', aspec.post rb rb' ⊢ aspec.post {} {})
    (hok : AbiCallOk onExit fnAddr ctx aspec sig.flavor)
    (hst : aspec.stackNeed ≤ sig.stackNeed) :
    (ctx ∗ aspec.pre (toRegs (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs))) ∗
     (aspec.post {} {} -∗ VDec.V2.wpOps onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOps onExit cfg ab (.call sym argIdxs 0 0 :: rest) env K := by
  let cs : CallSpec := { sig := sig, pre := fun a => aspec.pre (toRegs a), post := fun _ _ => aspec.post {} {} }
  refine Entails.trans ?_ (VDec.V2.wpOps_call_0 cs hchk)
  rw [haddr]
  have hfnOk : ctx ⊢ FnSpecAt onExit fnAddr cs :=
    fnSpecAt_of_abiCallOk_conseq hst hpre (fun rb rb' _ => hpost rb rb') hok
  iStart as [#hctx [hP hK]]
  iDestruct (hfnOk) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  iSplitL [hP]; · iExact hP
  iIntros hQ; iApply hK; iExact hQ

private theorem wpOps_condBr_bool {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {c : VDec.IR.Cond} {tT : VDec.IR.BlockId} {tA : List Nat} {fT : VDec.IR.BlockId} {fA : List Nat}
    {env : List VDec.IR.Val} {Δp Δs} (b : Bool)
    (hc : VDec.IR.evalCond env c = b)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpBlock onExit cfg fn allocaBase post
        (cond b tT fT) (VDec.IR.envGetList env (cond b tA fA)) tailPost)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase [] env (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg
          (fun nb na => VDec.V2.wpBlock onExit cfg fn allocaBase post nb na tailPost)
          post (.condBr c tT tA fT fA) env' fn.allocas allocaBase tailPost)) := by
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch)) ?_
  cases b with
  | true => exact VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun _ => h) (fun hf => by rw [hc] at hf; cases hf)
  | false => exact VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun ht => by rw [hc] at ht; cases ht) (fun _ => h)

local macro "mb_br" b:term "," prf:tactic : tactic => `(tactic| (
  refine wpOps_condBr_bool $b (by
    dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.asFlags,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD];
    $prf) ?_
  dsimp only [cond, VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]))

/-! ## 2. Pure Arithmetic & Concrete Memory Layout Helpers -/

private theorem bp_slot_bnd {bp : BitVec 64} (hbp : bp.toNat + 30720 ≤ 2 ^ 48)
    {j : Nat} (hj : j < 32) : (bp + BitVec.ofNat 64 (j * 960)).toNat + 960 ≤ 2 ^ 64 := by
  have hj960 : j * 960 < 2 ^ 64 := by omega
  have h1 : (bp + BitVec.ofNat 64 (j * 960)).toNat = bp.toNat + j * 960 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj960, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pow256_lt_256 (i : Nat) (hi : i < 32) : 256 ^ i < 2 ^ 256 := by
  have hle : 256 ^ i ≤ 256 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (256 : Nat) ^ 31 < 2 ^ 256 := by decide
  omega

private theorem digit_step_eq (d : BitVec 8) (i : Nat) (acc : Int)
    (hd : -8 ≤ d.toInt ∧ d.toInt ≤ 8) (hi : i < 32) :
    edAdd (edZSmul acc edBasepoint) (edSignedSmul d.toInt (edSmul (256 ^ i) edBasepoint)) =
      edZSmul (acc + d.toInt * (256 ^ i : Int)) edBasepoint := by
  have hp256 := pow256_lt_256 i hi
  rw [edSignedSmul_eq_edZSmul (by omega) (edOnCurve_edSmul hp256 edOnCurve_edBasepoint),
      ← edZSmul_eq_edSmul hp256 edOnCurve_edBasepoint,
      ← edZSmul_mul d.toInt (256 ^ i : Nat) edOnCurve_edBasepoint,
      ← edZSmul_add acc _ edOnCurve_edBasepoint]
  rfl

private theorem length_affineNielsTableBytes_of_table8 {ns : List AffineNiels51} {Q : EdPoint}
    (h : AffineNielsTable8 ns Q) : (affineNielsTableBytes ns).length = 960 := by
  unfold affineNielsTableBytes
  rw [EdwardsMulMath.length_flatMap_const _ _ 120 (fun _ _ => EdwardsDefs.length_affineNiels51Bytes _), h.1]

local macro "uninit_split" lhs:term "," rhs:term "," n:num : tactic => `(tactic| (
  rw [show ($lhs : Nat) = $rhs from rfl]
  iterate $n (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]))

private theorem uninit160_split_32x5 (p : BitVec 64) :
    ptsToUninit p 160 ⊢
      ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
      ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 32 :=
  Entails.of_eq (by uninit_split 160, (32 + (32 + (32 + (32 + 32)))), 4)

private theorem uninit672_join_b12 (p : BitVec 64) :
    ptsToUninit p 64 ∗ ptsToUninit (p + 64#64) 160 ∗ ptsToUninit (p + 224#64) 448 ⊢
      ptsToUninit p 672 :=
  Entails.of_eq (by uninit_split 672, (64 + (160 + 448)), 2)

private theorem uninit448_split_step (p : BitVec 64) :
    ptsToUninit (p + 224#64) 448 ⊢
      ptsToUninit (p + 224#64) 8 ∗ ptsToUninit (p + 232#64) 40 ∗ ptsToUninit (p + 272#64) 40 ∗
      ptsToUninit (p + 312#64) 40 ∗ ptsToUninit (p + 352#64) 40 ∗ ptsToUninit (p + 392#64) 160 ∗
      ptsToUninit (p + 552#64) 120 :=
  Entails.of_eq (by uninit_split 448, (8 + (40 + (40 + (40 + (40 + (160 + 120)))))), 6)

private theorem uninit448_join_step (p : BitVec 64) :
    ptsToUninit (p + 224#64) 8 ∗ ptsToUninit (p + 232#64) 160 ∗
    ptsToUninit (p + 392#64) 160 ∗ ptsToUninit (p + 552#64) 120 ⊢
      ptsToUninit (p + 224#64) 448 :=
  Entails.of_eq (by uninit_split 448, (8 + (160 + (160 + 120))), 3)

private theorem uninit448_eq_b6 (p : BitVec 64) :
    ptsToUninit (p + 224#64) 448 =
      (ptsToUninit (p + 224#64) 168 ∗ ptsToUninit (p + 392#64) 160 ∗ ptsToUninit (p + 552#64) 120) := by
  uninit_split 448, (168 + (160 + 120)), 2

private theorem uninit672_split_b0 (p : BitVec 64) :
    ptsToUninit p 672 ⊢
      ptsToUninit p 64 ∗
      (ptsToUninit (p + 64#64) 32 ∗ ptsToUninit (p + 96#64) 8 ∗
       ptsToUninit (p + 104#64) 16 ∗ ptsToUninit (p + 120#64) 16 ∗ ptsToUninit (p + 136#64) 8) ∗
      (ptsToUninit (p + 144#64) 32 ∗ ptsToUninit (p + 176#64) 8 ∗
       ptsToUninit (p + 184#64) 16 ∗ ptsToUninit (p + 200#64) 16 ∗ ptsToUninit (p + 216#64) 8) ∗
      ptsToUninit (p + 224#64) 448 :=
  Entails.of_eq (by
    uninit_split 672, (64 + (32 + (8 + (16 + (16 + (8 + (32 + (8 + (16 + (16 + (8 + 448))))))))))), 11)

private theorem ofNat64_lsr1 (n : Nat) (hn : n < 64) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) := by
  have hall : ∀ k : Fin 64, BitVec.ofNat 64 k.1 >>> (1 : Nat) = BitVec.ofNat 64 (k.1 / 2) := by decide
  exact hall ⟨n, hn⟩

private theorem ofNat64_add1 (n : Nat) (_hlt : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem subFlags64_cs_lt (n : Nat) (hlt : n < 64) :
    Arm64.ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 n) 64#64) = false :=
  (by decide : ∀ k : Fin 64, Arm64.ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 k.1) 64#64) = false) ⟨n, hlt⟩

private theorem subFlags64_eq64_iff (n : Nat) (hle : n ≤ 64) :
    Arm64.ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 n) 64#64) = decide (n = 64) :=
  (by decide : ∀ k : Fin 65, Arm64.ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 k.1) 64#64) = decide (k.1 = 64)) ⟨n, by omega⟩

private theorem subFlags64_ne64_iff (n : Nat) (hle : n ≤ 64) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 n) 64#64) = decide (n ≠ 64) :=
  (by decide : ∀ k : Fin 65, Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 k.1) 64#64) = decide (k.1 ≠ 64)) ⟨n, by omega⟩

private theorem bp_table_split {bpPtr : BitVec 64} {tabs : List (List AffineNiels51)}
    (hbp_bnd : bpPtr.toNat + 30720 ≤ 2 ^ 48) (htabs : BasepointRadix16Table32 tabs) {j : Nat} (hj : j < 32) :
    ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) =
      (ptsTo bpPtr .discarded ((tabs.take j).flatMap affineNielsTableBytes) ∗
       ptsTo (bpPtr + BitVec.ofNat 64 (j * 960)) .discarded (affineNielsTableBytes (tabs.getD j [])) ∗
       ptsTo (bpPtr + BitVec.ofNat 64 ((j + 1) * 960)) .discarded
         ((tabs.drop (j + 1)).flatMap affineNielsTableBytes)) := by
  unfold basepointRadix16TableBytes
  exact ptsTo_flatMap_split_at bpPtr .discarded tabs affineNielsTableBytes [] 960 j
    (fun t ht => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ht
      have hgetD : tabs.getD k [] = t := by simp [List.getD, List.getElem?_eq_getElem hk, hget]
      rw [← hgetD]; exact length_affineNielsTableBytes_of_table8 (htabs.2 k (by have := htabs.1; omega)))
    (by have := htabs.1; omega) (by have := htabs.1; omega)

/-! ## 3. V2 Block & Loop Proofs -/

private abbrev mbState (ab : VDec.IR.AllocaId → BitVec 64) (sret bpPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
    (acc : Ed51Point) : SepProp :=
  ptsTo (ab 0) .full ds ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗
  ptsToUninit (ab 0 + 224#64) 448 ∗ ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗
  ptsToUninit sret 160 ∗ ptsTo scalarPtr dqScalar sBytes

private abbrev mbPost (ab : VDec.IR.AllocaId → BitVec 64) (sret scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes : List (BitVec 8)) (Q : EdPoint) : SepProp :=
  ((sepExists fun out : Ed51Point => ⌜Ed51Valid out Q⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
    ptsTo scalarPtr dqScalar sBytes) ∗ ptsToUninit (ab 0) 672 ∗ emp

local macro "mb_mul" pl:term "," hab:term "," hmul:term "," hctx:ident ","
    a:term "," b:term "," ha:term "," hb:term "," oDst:term "," oA:term "," oB:term ","
    dst:ident "," hA:ident "," hB:ident : tactic =>
  `(tactic| (
    v2_steps_flat
    iApply (wpOps_call_fe51Mul .full .full (a := $a) (b := $b)
      (haddr := show (mulBaseCfg $pl).symAddr 1 = ($pl).symAddr fe51MulSym from rfl)
      (by mulBase_chk) $hmul $ha $hb)
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd $hab (off := $oDst) (sz := 40),
      ab_slot_bnd $hab (off := $oA) (sz := 40), ab_slot_bnd $hab (off := $oB) (sz := 40)⟩
    iSplitL []; · iExact $hctx
    iFrame [$dst $hA $hB]))

section MulBaseBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable (sret bpPtr scalarPtr : BitVec 64)
variable (dqScalar : Dfrac) (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
variable (hbp_bnd : bpPtr.toNat + 30720 ≤ 2 ^ 48)
variable (htabs : BasepointRadix16Table32 tabs) (hds_len : ds.length = 64)
variable (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
variable (hpow2 : ∀ dst src dIn p Q k,
  AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx (edwardsMulByPow2Spec dst src dIn p Q k))
variable (haff_sel : ∀ dst tPtr dTab ns P d,
  AbiCallOk onExit
    (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
    ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
variable (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
  AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
variable (hmul : ∀ dst pA pB dA dB a b,
  AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))

include hds_len in
private theorem mulBase_b12_ok (ab : VDec.IR.AllocaId → BitVec 64)
    (Qpost Qtail : List VDec.IR.Val → SepProp) (acc : Ed51Point) (Q : EdPoint)
    (hacc : Ed51Valid acc Q) (hQ : Qpost [] = mbPost ab sret scalarPtr dqScalar sBytes Q) :
    mbState ab sret bpPtr scalarPtr dqScalar sBytes ds tabs acc ⊢
    VDec.V2.wpBlock onExit (mulBaseCfg pl) edwardsMulBaseIR ab Qpost 12
      [VDec.IR.Val.i64 sret] Qtail := by
  have hq64 := ed51Bytes_ptsTo16_eq (ab 0 + 64#64) .full acc
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq64
  dsimp only [mbState]
  iStart as [hds [hacc64 [hscr [_hbp [hsret hsc]]]]]
  v2_enter_blk edwardsMulBase_ir_12
  iDestruct (uninit160_split_32x5 sret) with [hsret] as [hs0 [hs1 [hs2 [hs3 hs4]]]]
  iDestruct (Entails.of_eq hq64) with [hacc64]
    as [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 [ha7 [ha8 ha9]]]]]]]]]
  v2_steps_flat
  iDestruct (Entails.of_eq hq64.symm)
    with [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9] as hacc64
  iDestruct (Entails.of_eq (ed51Bytes_ptsTo16_eq sret .full acc).symm)
    with [hs0_0 hs0_1 hs1_0 hs1_1 hs2_0 hs2_1 hs3_0 hs3_1 hs4_0 hs4_1] as hsret
  iMod (bupd_ptsTo_uninit (ab 0) ds 64 hds_len) with [hds] as hds_u
  iMod (bupd_ptsTo_uninit (ab 0 + 64#64) (ed51Bytes acc) 160 (EdwardsDefs.length_ed51Bytes acc))
    with [hacc64] as hacc_u
  iDestruct (uninit672_join_b12 (ab 0)) with [hds_u hacc_u hscr] as hu672
  wp_ret; rw [hQ]; dsimp only [mbPost]
  iSplitL [hsret hsc]
  · iSplitL [hsret]
    · iExists acc; iSplitL []; · iPureIntro; exact hacc
      iExact hsret
    · iExact hsc
  · iSplitL [hu672]; · iExact hu672
    unfold AtomSep.IPM.EnvsEntails; exact AtomSep.affine_elim _

include hbp_bnd htabs hds_len haff_sel hadd_aff hmul in
/-- Shared digit-step body for both odd (`edwardsMulBase_ir_5`) and even (`edwardsMulBase_ir_11`) loops. -/
private theorem mulBase_digit_step_ok (ab : VDec.IR.AllocaId → BitVec 64)
    (hab : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT) (j idx : Nat) (acc : Ed51Point) (accInt : Int)
    (hj : j < 32) (hidx : idx < 64)
    (hd_bnd : -8 ≤ (ds.getD idx 0#8).toInt ∧ (ds.getD idx 0#8).toInt ≤ 8)
    (hacc : Ed51Valid acc (edZSmul accInt edBasepoint))
    (R : SepProp) (K : List VDec.IR.Val → SepProp)
    (hK : ∀ (nextAcc : Ed51Point) (env' : List VDec.IR.Val),
      Ed51Valid nextAcc (edZSmul (accInt + (ds.getD idx 0#8).toInt * (256 ^ j : Int)) edBasepoint) →
      VDec.IR.envGet env' 0 = .flags (AtomSep.subPState (BitVec.ofNat 64 idx + 1#64) 64#64) →
      VDec.IR.envGet env' 36 = .i64 (BitVec.ofNat 64 idx + 1#64) →
      VDec.IR.envGet env' 64 = .i64 sret → VDec.IR.envGet env' 66 = .i64 bpPtr →
      VDec.IR.envGet env' 67 = .i64 960#64 →
      (ctx ∗ R ∗ ptsTo (ab 0) .full ds ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes nextAcc) ∗
       ptsToUninit (ab 0 + 224#64) 448 ∗
       ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs)) ⊢ K env') :
    (ctx ∗ R ∗ ptsTo (ab 0) .full ds ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗
     ptsToUninit (ab 0 + 224#64) 448 ∗
     ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs)) ⊢
    VDec.V2.wpOps onExit (mulBaseCfg pl) ab edwardsMulBase_ir_5.ops
      [VDec.IR.Val.i64 sret, VDec.IR.Val.i64 (BitVec.ofNat 64 idx),
       VDec.IR.Val.i64 bpPtr, VDec.IR.Val.i64 960#64, VDec.IR.Val.i64 (BitVec.ofNat 64 j)] K := by
  have hds_bnd : (ab 0).toNat + ds.length ≤ 2 ^ 64 := by
    rw [hds_len]; simpa using ab_slot_bnd hab (off := 0) (sz := 64)
  have hds_split := ptsTo_bytes_split_at (ab 0) .full ds idx (by omega) hds_bnd
  have htab_split := bp_table_split hbp_bnd htabs hj
  have hmadd : BitVec.ofNat 64 j * 960#64 = BitVec.ofNat 64 (j * 960) :=
    (by decide : ∀ k : Fin 32, BitVec.ofNat 64 k.1 * 960#64 = BitVec.ofNat 64 (k.1 * 960)) ⟨j, hj⟩
  iStart as [#hctx [hR [hds [hacc64 [hscr hbp]]]]]
  dsimp only [edwardsMulBase_ir_5]
  iDestruct (uninit448_split_step (ab 0)) with [hscr]
    as [hu224 [hu232 [hu272 [hu312 [hu352 [hu392 hu552]]]]]]
  iDestruct (Entails.of_eq hds_split) with [hds] as [hds_l [hds_i hds_r]]
  iDestruct (Entails.of_eq htab_split) with [hbp] as [hbp_l [hbp_j hbp_r]]
  v2_steps_flat
  have hd0_eq : d0 = bpPtr + BitVec.ofNat 64 (j * 960) := by rw [hd0, hmadd]
  rw [hd0_eq]
  iApply (wpOps_call_abi_void (.c 3 0 224 .sysv) regsC3
    (affineLookupSelectSpec (ab 0 + 552#64) (bpPtr + BitVec.ofNat 64 (j * 960)) .discarded
      (tabs.getD j []) (edSmul (256 ^ j) edBasepoint) (ds.getD idx 0#8))
    (show (mulBaseCfg pl).symAddr 3 = pl.atomAddr affSelAtom.id from BitVec.add_zero _)
    (by mulBase_chk) (fun rb => by dsimp only [affineLookupSelectSpec, regsC3]; rw [c3_readArgs]; exact Entails.rfl)
    (fun _ _ => Entails.rfl) (haff_sel _ _ _ _ _ _) (Nat.le_refl _))
  iSplitL []; · iExact hctx
  iSplitL [hu552 hbp_j]
  · dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, regsC3, CallSpec.a64,
      CallSpec.listGetD, affineLookupSelectSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, by bv_omega, hd_bnd.1, hd_bnd.2,
      edOnCurve_edSmul (pow256_lt_256 j hj) edOnCurve_edBasepoint, htabs.2 j hj,
      ab_slot_bnd hab (off := 552) (sz := 120), bp_slot_bnd hbp_bnd hj⟩
    iFrame
  dsimp only [affineLookupSelectSpec]
  iIntros [⟨sel, [%hsel hselPts]⟩ hbp_j]
  v2_steps_flat
  iApply (wpOps_call_abi_void (.sret 2 528 .sysv) regsSret2
    (edAddAffineNielsSpec (ab 0 + 392#64) (ab 0 + 64#64) (ab 0 + 552#64) .full .full acc sel
      (edZSmul accInt edBasepoint) (edSignedSmul (ds.getD idx 0#8).toInt (edSmul (256 ^ j) edBasepoint)))
    (show (mulBaseCfg pl).symAddr 2 = pl.symAddr edAddAffineNielsSym from rfl)
    (by mulBase_chk) (fun rb => by dsimp only [edAddAffineNielsSpec, regsSret2]; rw [sret2_readArgs]; exact Entails.rfl)
    (fun _ _ => Entails.rfl) (hadd_aff _ _ _ _ _ _ _ _ _) (Nat.le_refl _))
  iSplitL []; · iExact hctx
  iSplitL [hu392 hacc64 hselPts]
  · dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, regsSret2, CallSpec.a64,
      CallSpec.listGetD, edAddAffineNielsSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, hacc, hsel, ab_slot_bnd hab (off := 392) (sz := 160),
      ab_slot_bnd hab (off := 64) (sz := 160), ab_slot_bnd hab (off := 552) (sz := 120)⟩
    iFrame
  dsimp only [edAddAffineNielsSpec]
  iIntros [⟨comp, [%hcomp_raw hcompPts]⟩ [hacc64 hselPts]]
  have hcomp : Completed51Valid comp (edZSmul (accInt + (ds.getD idx 0#8).toInt * (256 ^ j : Int)) edBasepoint) := by
    rwa [digit_step_eq (ds.getD idx 0#8) j accInt hd_bnd hj] at hcomp_raw
  have hc392 := ptsTo_completed51_fields (ab 0 + 392#64) .full comp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc392
  iDestruct (Entails.of_eq hc392) with [hcompPts] as [hcX [hcY [hcZ hcT]]]
  mb_mul pl, hab, hmul, hctx, comp.X, comp.T, hcomp.1.1, hcomp.1.2.2.2, 232, 392, 512, hu232, hcX, hcT
  iIntros nx %hnx hnxPts hcX hcT
  mb_mul pl, hab, hmul, hctx, comp.Y, comp.Z, hcomp.1.2.1, hcomp.1.2.2.1, 272, 432, 472, hu272, hcY, hcZ
  iIntros ny %hny hnyPts hcY hcZ
  mb_mul pl, hab, hmul, hctx, comp.Z, comp.T, hcomp.1.2.2.1, hcomp.1.2.2.2, 312, 472, 512, hu312, hcZ, hcT
  iIntros nz %hnz hnzPts hcZ hcT
  mb_mul pl, hab, hmul, hctx, comp.X, comp.Y, hcomp.1.1, hcomp.1.2.1, 352, 392, 432, hu352, hcX, hcY
  iIntros nt %hnt hntPts hcX hcY
  let nextAcc : Ed51Point := ⟨nx, ny, nz, nt⟩
  have hnextAcc : Ed51Valid nextAcc (edZSmul (accInt + (ds.getD idx 0#8).toInt * (256 ^ j : Int)) edBasepoint) :=
    completed51_as_ed51_valid hcomp hnx.1 hnx.2 hny.1 hny.2 hnz.1 hnz.2 hnt.1 hnt.2
  have hf232 := ptsTo_ed51_fields (ab 0 + 232#64) .full nextAcc
  have hq232 := ed51Bytes_ptsTo16_eq (ab 0 + 232#64) .full nextAcc
  have hq64_acc := ed51Bytes_ptsTo16_eq (ab 0 + 64#64) .full acc
  have hq64_nxt := ed51Bytes_ptsTo16_eq (ab 0 + 64#64) .full nextAcc
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf232 hq232 hq64_acc hq64_nxt
  iDestruct (Entails.of_eq hf232.symm) with [hnxPts hnyPts hnzPts hntPts] as h232Ed
  iDestruct (Entails.of_eq hc392.symm) with [hcX hcY hcZ hcT] as hcompPts
  iDestruct (Entails.of_eq hq232) with [h232Ed]
    as [hn0 [hn1 [hn2 [hn3 [hn4 [hn5 [hn6 [hn7 [hn8 hn9]]]]]]]]]
  iDestruct (Entails.of_eq hq64_acc) with [hacc64]
    as [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 [ha7 [ha8 ha9]]]]]]]]]
  v2_steps_flat
  iDestruct (Entails.of_eq hq64_nxt.symm) with [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9] as hacc64
  iDestruct (Entails.of_eq hq232.symm) with [hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9] as h232Ed
  iDestruct (Entails.of_eq hds_split.symm) with [hds_l hds_i hds_r] as hds
  iDestruct (Entails.of_eq htab_split.symm) with [hbp_l hbp_j hbp_r] as hbp
  iMod (bupd_ptsTo_uninit (ab 0 + 232#64) (ed51Bytes nextAcc) 160 (EdwardsDefs.length_ed51Bytes nextAcc))
    with [h232Ed] as hu232_160
  iMod (bupd_ptsTo_uninit (ab 0 + 392#64) (completed51Bytes comp) 160 (by simp [completed51Bytes]))
    with [hcompPts] as hu392_160
  iMod (bupd_ptsTo_uninit (ab 0 + 552#64) (affineNiels51Bytes sel) 120 (EdwardsDefs.length_affineNiels51Bytes sel))
    with [hselPts] as hu552_120
  iDestruct (uninit448_join_step (ab 0)) with [hu224 hu232_160 hu392_160 hu552_120] as hscr
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch)) ?_
  iApply (hK nextAcc _ hnextAcc rfl rfl rfl rfl rfl)
  iSplitL []; · iExact hctx
  iFrame

include hbp_bnd htabs hds_len hds_bnds haff_sel hadd_aff hmul in
private theorem mulBase_even_loop_ok (ab : VDec.IR.AllocaId → BitVec 64)
    (hab : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT) (Qpost Qtail : List VDec.IR.Val → SepProp) :
    ∀ (rem j : Nat) (acc : Ed51Point), j + rem = 32 → 0 < rem →
      Ed51Valid acc (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j) edBasepoint) →
      (Qpost [] = mbPost ab sret scalarPtr dqScalar sBytes (edZSmul (radix16Eval ds) edBasepoint)) →
      (ctx ∗ mbState ab sret bpPtr scalarPtr dqScalar sBytes ds tabs acc) ⊢
      VDec.V2.wpBlock onExit (mulBaseCfg pl) edwardsMulBaseIR ab Qpost 9
        [VDec.IR.Val.i64 (BitVec.ofNat 64 (2 * j)), VDec.IR.Val.i64 sret,
         VDec.IR.Val.i64 960#64, VDec.IR.Val.i64 bpPtr] Qtail := by
  intro rem; induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro j acc hjrem hpos hacc hQ
    have hj : j < 32 := by omega
    dsimp only [mbState]
    iStart as [#hctx [hds [hacc64 [hscr [hbp [hsret hsc]]]]]]
    v2_enter_blk edwardsMulBase_ir_9
    mb_br false, (rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero])
    v2_enter_blk edwardsMulBase_ir_10
    v2_steps_flat
    mb_br false, exact subFlags64_cs_lt (2 * j) (by omega)
    subst d0; rw [ofNat64_lsr1 (2 * j) (by omega), show 2 * j / 2 = j by omega]
    v2_enter_blk edwardsMulBase_ir_11
    iApply (mulBase_digit_step_ok sret bpPtr ds tabs hbp_bnd htabs hds_len haff_sel hadd_aff hmul
      ab hab j (2 * j) acc (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j)
      hj (by omega) (hds_bnds (2 * j) (by omega)) hacc
      (ptsToUninit sret 160 ∗ ptsTo scalarPtr dqScalar sBytes) _ ?_)
    · iSplitL []; · iExact hctx
      iFrame
    intro nextAcc env' hnextAcc he0 he36 he64 he66 he67
    have hnextAcc' : Ed51Valid nextAcc (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (j + 1)) edBasepoint) := by
      have heq : 16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j + (ds.getD (2 * j) 0#8).toInt * (256 ^ j : Int) =
          16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (j + 1) := by simp only [evenRadix16Sum]; omega
      rwa [heq] at hnextAcc
    refine VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun _ => ?_) (fun hf => by
      dsimp only [VDec.IR.evalCond] at hf; rw [he0] at hf
      rw [ofNat64_add1 (2 * j) (by omega), subFlags64_ne64_iff (2 * j + 1) (by omega),
          decide_eq_true (by omega : 2 * j + 1 ≠ 64)] at hf; cases hf)
    dsimp only [VDec.IR.envGetList, List.map]
    rw [he36, he64, he67, he66, ofNat64_add1 (2 * j) (by omega)]
    iStart as [#hctx [[hsret hsc] [hds [hacc64 [hscr hbp]]]]]
    v2_enter_blk edwardsMulBase_ir_9
    mb_br true, (rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero])
    v2_enter_blk edwardsMulBase_ir_8
    v2_steps_flat
    cases rem' with
    | zero =>
      have hj31 : j = 31 := by omega
      subst hj31
      mb_br true, (rw [ofNat64_add1 (2 * 31 + 1) (by decide), subFlags64_eq64_iff 64 (by decide)]; rfl)
      have hfin : Ed51Valid nextAcc (edZSmul (radix16Eval ds) edBasepoint) := by
        rwa [radix16Eval_odd_even_split ds hds_len] at hnextAcc'
      iApply (mulBase_b12_ok sret bpPtr scalarPtr dqScalar sBytes ds tabs hds_len ab Qpost Qtail nextAcc
        (edZSmul (radix16Eval ds) edBasepoint) hfin hQ)
      dsimp only [mbState]; iFrame
    | succ rem'' =>
      mb_br false, (rw [ofNat64_add1 (2 * j + 1) (by omega), subFlags64_eq64_iff (2 * j + 2) (by omega),
        decide_eq_false (by omega : ¬(2 * j + 2 = 64))])
      rw [ofNat64_add1 (2 * j + 1) (by omega), show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      iApply (ih (j + 1) nextAcc (by omega) (by omega) hnextAcc' hQ)
      iSplitL []; · iExact hctx
      dsimp only [mbState]; iFrame

include hbp_bnd htabs hds_len hds_bnds hpow2 haff_sel hadd_aff hmul in
private theorem mulBase_b6_ok (ab : VDec.IR.AllocaId → BitVec 64)
    (hab : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT) (Qpost Qtail : List VDec.IR.Val → SepProp) (acc : Ed51Point)
    (hacc : Ed51Valid acc (edZSmul (oddRadix16Sum ds 32) edBasepoint))
    (hQ : Qpost [] = mbPost ab sret scalarPtr dqScalar sBytes (edZSmul (radix16Eval ds) edBasepoint)) :
    (ctx ∗ mbState ab sret bpPtr scalarPtr dqScalar sBytes ds tabs acc) ⊢
    VDec.V2.wpBlock onExit (mulBaseCfg pl) edwardsMulBaseIR ab Qpost 6
      [VDec.IR.Val.i64 sret, VDec.IR.Val.i64 bpPtr] Qtail := by
  dsimp only [mbState]
  iStart as [#hctx [hds [hacc64 [hscr [hbp [hsret hsc]]]]]]
  v2_enter_blk edwardsMulBase_ir_6
  iDestruct (Entails.of_eq (uninit448_eq_b6 (ab 0))) with [hscr] as [hu224 [hu392 hu552]]
  v2_steps_flat
  iApply (wpOps_call_abi_void (.sret 2 928 .sysv) regsSret2
    (edwardsMulByPow2Spec (ab 0 + 392#64) (ab 0 + 64#64) .full acc (edZSmul (oddRadix16Sum ds 32) edBasepoint) 4)
    (show (mulBaseCfg pl).symAddr 0 = pl.symAddr edwardsMulByPow2Sym from rfl)
    (by mulBase_chk) (fun rb => by dsimp only [edwardsMulByPow2Spec, regsSret2]; rw [sret2_readArgs]; exact Entails.rfl)
    (fun _ _ => Entails.rfl) (hpow2 _ _ _ _ _ _) (Nat.le_refl _))
  iSplitL []; · iExact hctx
  iSplitL [hu392 hacc64]
  · dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, regsSret2, CallSpec.a64,
      CallSpec.listGetD, edwardsMulByPow2Spec]
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, by decide, by decide, hacc,
      ab_slot_bnd hab (off := 392) (sz := 160), ab_slot_bnd hab (off := 64) (sz := 160)⟩
    iFrame
  dsimp only [edwardsMulByPow2Spec]
  iIntros [⟨powPt, [%hpow_raw hpowPts]⟩ hacc64]
  have hpow : Ed51Valid powPt (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 0) edBasepoint) := by
    have heq : iterEdDouble 4 (edZSmul (oddRadix16Sum ds 32) edBasepoint) =
        edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 0) edBasepoint := by
      rw [iterEdDouble_edZSmul 4 _ edOnCurve_edBasepoint]; simp [evenRadix16Sum]
    rwa [heq] at hpow_raw
  have hq392 := ed51Bytes_ptsTo16_eq (ab 0 + 392#64) .full powPt
  have hq64_acc := ed51Bytes_ptsTo16_eq (ab 0 + 64#64) .full acc
  have hq64_pow := ed51Bytes_ptsTo16_eq (ab 0 + 64#64) .full powPt
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq392 hq64_acc hq64_pow
  iDestruct (Entails.of_eq hq392) with [hpowPts]
    as [hp0 [hp1 [hp2 [hp3 [hp4 [hp5 [hp6 [hp7 [hp8 hp9]]]]]]]]]
  iDestruct (Entails.of_eq hq64_acc) with [hacc64]
    as [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 [ha7 [ha8 ha9]]]]]]]]]
  v2_steps_flat
  mb_br true, decide
  iDestruct (Entails.of_eq hq64_pow.symm) with [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9] as hacc64
  iDestruct (Entails.of_eq hq392.symm) with [hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9] as hpowPts
  iMod (bupd_ptsTo_uninit (ab 0 + 392#64) (ed51Bytes powPt) 160 (EdwardsDefs.length_ed51Bytes powPt))
    with [hpowPts] as hu392
  iDestruct (Entails.of_eq (uninit448_eq_b6 (ab 0)).symm) with [hu224 hu392 hu552] as hscr
  iApply (mulBase_even_loop_ok sret bpPtr scalarPtr dqScalar sBytes ds tabs
    hbp_bnd htabs hds_len hds_bnds haff_sel hadd_aff hmul ab hab Qpost Qtail
    32 0 powPt rfl (by decide) hpow hQ)
  iSplitL []; · iExact hctx
  dsimp only [mbState]; iFrame

include hbp_bnd htabs hds_len hds_bnds hpow2 haff_sel hadd_aff hmul in
private theorem mulBase_odd_loop_ok (ab : VDec.IR.AllocaId → BitVec 64)
    (hab : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT) (Qpost Qtail : List VDec.IR.Val → SepProp) :
    ∀ (rem j : Nat) (acc : Ed51Point), j + rem = 32 → 0 < rem →
      Ed51Valid acc (edZSmul (oddRadix16Sum ds j) edBasepoint) →
      (Qpost [] = mbPost ab sret scalarPtr dqScalar sBytes (edZSmul (radix16Eval ds) edBasepoint)) →
      (ctx ∗ mbState ab sret bpPtr scalarPtr dqScalar sBytes ds tabs acc) ⊢
      VDec.V2.wpBlock onExit (mulBaseCfg pl) edwardsMulBaseIR ab Qpost 3
        [VDec.IR.Val.i64 (BitVec.ofNat 64 (2 * j)), VDec.IR.Val.i64 960#64,
         VDec.IR.Val.i64 bpPtr, VDec.IR.Val.i64 sret] Qtail := by
  intro rem; induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro j acc hjrem hpos hacc hQ
    have hj : j < 32 := by omega
    dsimp only [mbState]
    iStart as [#hctx [hds [hacc64 [hscr [hbp [hsret hsc]]]]]]
    v2_enter_blk edwardsMulBase_ir_3
    mb_br true, (rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero])
    v2_enter_blk edwardsMulBase_ir_2
    v2_steps_flat
    mb_br false, (rw [ofNat64_add1 (2 * j) (by omega), subFlags64_eq64_iff (2 * j + 1) (by omega),
      decide_eq_false (by omega : ¬(2 * j + 1 = 64))])
    rw [ofNat64_add1 (2 * j) (by omega)]
    v2_enter_blk edwardsMulBase_ir_3
    mb_br false, (rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero])
    v2_enter_blk edwardsMulBase_ir_4
    v2_steps_flat
    mb_br false, exact subFlags64_cs_lt (2 * j + 1) (by omega)
    subst d0; rw [ofNat64_lsr1 (2 * j + 1) (by omega), show (2 * j + 1) / 2 = j by omega]
    v2_enter_blk edwardsMulBase_ir_5
    iApply (mulBase_digit_step_ok sret bpPtr ds tabs hbp_bnd htabs hds_len haff_sel hadd_aff hmul
      ab hab j (2 * j + 1) acc (oddRadix16Sum ds j)
      hj (by omega) (hds_bnds (2 * j + 1) (by omega)) hacc
      (ptsToUninit sret 160 ∗ ptsTo scalarPtr dqScalar sBytes) _ ?_)
    · iSplitL []; · iExact hctx
      iFrame
    intro nextAcc env' hnextAcc he0 he36 he64 he66 he67
    have hnextAcc' : Ed51Valid nextAcc (edZSmul (oddRadix16Sum ds (j + 1)) edBasepoint) := by
      simpa [oddRadix16Sum] using hnextAcc
    cases rem' with
    | zero =>
      have hj31 : j = 31 := by omega
      subst hj31
      refine VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun ht => by
        dsimp only [VDec.IR.evalCond] at ht; rw [he0] at ht
        rw [ofNat64_add1 (2 * 31 + 1) (by decide), subFlags64_ne64_iff 64 (by decide)] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [VDec.IR.envGetList, List.map]; rw [he64, he66]
      iStart as [#hctx [[hsret hsc] [hds [hacc64 [hscr hbp]]]]]
      iApply (mulBase_b6_ok sret bpPtr scalarPtr dqScalar sBytes ds tabs
        hbp_bnd htabs hds_len hds_bnds hpow2 haff_sel hadd_aff hmul ab hab Qpost Qtail nextAcc hnextAcc' hQ)
      iSplitL []; · iExact hctx
      dsimp only [mbState]; iFrame
    | succ rem'' =>
      refine VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun _ => ?_) (fun hf => by
        dsimp only [VDec.IR.evalCond] at hf; rw [he0] at hf
        rw [ofNat64_add1 (2 * j + 1) (by omega), subFlags64_ne64_iff (2 * j + 2) (by omega),
            decide_eq_true (by omega : 2 * j + 2 ≠ 64)] at hf; cases hf)
      dsimp only [VDec.IR.envGetList, List.map]
      rw [he36, he67, he66, he64, ofNat64_add1 (2 * j + 1) (by omega),
          show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      iStart as [#hctx [[hsret hsc] [hds [hacc64 [hscr hbp]]]]]
      iApply (ih (j + 1) nextAcc (by omega) (by omega) hnextAcc' hQ)
      iSplitL []; · iExact hctx
      dsimp only [mbState]; iFrame

end MulBaseBlocks

/-! ## 4. Main Exported Contract -/

/-- `AbiCallOk` contract for `EdwardsBasepointTable::mul_base`. -/
theorem edwards_basepoint_table_mul_base_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hcode_pow2 : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hro_bp : ctx ⊢ RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hBpTab : ∃ tabs,
      basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs)
    (hven : ∀ off ∈ mulBaseCallOffsets,
      pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide)
    (hven_pow2 : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hsym_pow2 :
      pl.symAddr edwardsMulByPow2Sym =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id)
      ctx
      (edwardsBasepointTableMulBaseSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes) := by
  obtain ⟨tabs, htabs_bytes, htabs⟩ := hBpTab
  have hpow2_ok : ∀ dst src dIn p Q k,
      AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx (edwardsMulByPow2Spec dst src dIn p Q k) :=
    fun dst src dIn p Q k => by rw [hsym_pow2]; exact edwards_mul_by_pow_2_atom_ok dst src dIn p Q k hcode_pow2 hven_pow2 hdouble hmul
  have hradix_ok : ∀ dst src dq x,
      AbiCallOk onExit (pl.atomAddr radix16Atom.id) ctx (scalarAsRadix16Spec dst src dq x) :=
    fun dst src dq x => AbiCallOk.mono_ctx hcode_radix16 (scalar_as_radix_16_atom_ok onExit pl dst src dq x)
  let cfg := mulBaseCfg pl
  let callees := VDec.V2.v2CalleeEnv onExit cfg
  let hints' : VDec.Lift.FnHints :=
    { edwardsMulBaseHints with layout := { edwardsMulBaseHints.layout with maxCalleeStack := 928 } }
  let spec0 := edwardsBasepointTableMulBaseSpec (pl.atomAddr bpTableAtom.id) outPtr scalarPtr dqScalar sBytes
  let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
    { pre := fun args => match args with
        | [.i64 sret, .i64 a0, .i64 a1] =>
          ctx ∗
          ⌜sret = outPtr ∧ a0 = pl.atomAddr bpTableAtom.id ∧ a1 = scalarPtr ∧
            sBytes.length = 32 ∧ leBytesToNat sBytes < 2 ^ 255 ∧
            outPtr.toNat + 160 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 160 ∗ ptsTo scalarPtr dqScalar sBytes
        | _ => ⌜False⌝
      post := fun _ rv =>
        if cfg.validRets rv then
          (sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
            ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo scalarPtr dqScalar sBytes
        else sepExists fun R : SepProp => R }
  let bridgeAbi : AbiSpec := { stackNeed := 1696, pre := fun rb => ctx ∗ spec0.pre rb, post := spec0.post }
  have hdec' : VDec.Lift.checkFnDecompiledGotAt mulBaseAtom edwardsMulBaseMachCFG hints' edwardsMulBaseIR .sysv = true :=
    VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled
      (VDec.Lift.checkFnDecompiled_withMaxCalleeStack 928 edwardsMulBase_decompiled) rfl
  have hcalleesOn := v2CalleeEnv_calleeAbiEnvOn_mulBase (onExit := onExit) (pl := pl) (ctx := ctx) hven
  let entryBin : VDec.Lift.FnBlockInHint :=
    { spOff := 0
      symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
        (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
        (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
        (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
        (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
        (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]
      ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)]
      hasFlags := false }
  have hbridge : VDec.Lift.FnAbiBridgeSp hints' entryBin irSpec bridgeAbi .sysv :=
    { stackEq := rfl
      pre_ok := fun rb0 =>
        Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl, rfl, trivial⟩ Entails.rfl)
          (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗
            (irSpec rb0.sp).pre a) [.i64 rb0.x8, .i64 rb0.x0, .i64 rb0.x1])
      post_ok := fun _ _ _ rv _ _ hr => by cases rv with | nil => exact Entails.rfl | cons _ _ => exact False.elim hr }
  have hbp_len : bpTableAtom.bytes.length = bpTableAtom.size := by
    rw [← htabs_bytes]; unfold basepointRadix16TableBytes
    rw [EdwardsMulMath.length_flatMap_const _ _ 960 (fun t ht => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ht
      have hgetD : tabs.getD k [] = t := by simp [List.getD, List.getElem?_eq_getElem hk, hget]
      rw [← hgetD]; exact length_affineNielsTableBytes_of_table8 (htabs.2 k (by have := htabs.1; omega))), htabs.1]
    rfl
  have hirOk : ∀ sp0 : BitVec 64,
      VDec.IR.IRFnOkWith (VDec.IR.AllocaBaseBoundsOk edwardsMulBaseIR.allocas)
        edwardsMulBaseIR callees (irSpec sp0) := fun sp0 ab args hab => by
    have hwp : ((irSpec sp0).pre args ∗ VDec.IR.allocasUninit ab edwardsMulBaseIR.allocas 0) ⊢
        VDec.V2.wpBlock onExit cfg edwardsMulBaseIR ab
          (fun rv => (irSpec sp0).post args rv ∗ VDec.IR.allocasUninit ab edwardsMulBaseIR.allocas 0)
          edwardsMulBaseIR.entry args (fun rv => (irSpec sp0).post args rv) := by
      dsimp only [irSpec]; split
      · rename_i sret a0 a1
        dsimp only [VDec.IR.allocasUninit, edwardsMulBaseIR]
        have hab672 : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT := (hab 0 672 rfl).2
        iStart as [[#hctx [%hp [hsret hsc]]] [hu672 _hemp]]
        rcases hp with ⟨rfl, rfl, rfl, hs_len, hs_lt, _hout_bnd, hscalar_bnd⟩
        iDestruct (Entails.trans hro_bp (roDataAtomLoaded_ptsTo_bounds (atom := bpTableAtom) (pl := pl) rfl hbp_len))
          with [#hctx] as [%hbp_p hbp]
        iDestruct (Entails.trans hro_one (roDataAtomLoaded_ptsTo_bounds
          (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom) (pl := pl) rfl (by decide)))
          with [#hctx] as [%_hro_p hro]
        have hro_addr : pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id =
            VDec.V2.arm64V2Arch.symAddr cfg 5 + BitVec.ofInt 64 0 := by
          change pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id =
            (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id + 0#64) + BitVec.ofInt 64 0
          rw [BitVec.add_zero, show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
        iDestruct (Entails.of_eq (show ptsTo (pl.atomAddr bpTableAtom.id) .discarded bpTableAtom.bytes =
            ptsTo (pl.atomAddr bpTableAtom.id) .discarded (basepointRadix16TableBytes tabs) by rw [← htabs_bytes]))
          with [hbp] as hbp
        iDestruct (Entails.of_eq (show ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded
              lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes =
            ptsTo (VDec.V2.arm64V2Arch.symAddr cfg 5 + BitVec.ofInt 64 0) .discarded (fe51Bytes fe51One) by
              rw [lanon_0Atom_bytes_eq, hro_addr])) with [hro] as hro
        iDestruct (CurveV2Defs.fe51Bytes_split_q _ .discarded fe51One) with [hro] as [hro0 [hro1 _hro2]]
        iDestruct (uninit672_split_b0 (ab 0)) with [hu672]
          as [hu0 [[hu64 [hu96 [hu104 [hu120 hu136]]]] [[hu144 [hu176 [hu184 [hu200 hu216]]]] hscr]]]
        v2_enter_blk edwardsMulBase_ir_0
        v2_steps_flat
        iApply (wpOps_call_abi_void (.c 2 0 0 .sysv) regsC2
          (scalarAsRadix16Spec (ab 0) a1 dqScalar sBytes)
          (show cfg.symAddr 4 = pl.atomAddr radix16Atom.id from BitVec.add_zero _)
          (by mulBase_chk) (fun rb => by dsimp only [scalarAsRadix16Spec, regsC2]; rw [c2_readArgs]; exact Entails.rfl)
          (fun _ _ => Entails.rfl) (hradix_ok _ _ _ _) (Nat.le_refl _))
        iSplitL []; · iExact hctx
        iSplitL [hu0 hsc]
        · dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, regsC2, CallSpec.a64,
            CallSpec.listGetD, scalarAsRadix16Spec]
          iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hs_len, by simpa using ab_slot_bnd hab672 (off := 0) (sz := 64), hscalar_bnd⟩
          iFrame
        dsimp only [scalarAsRadix16Spec]
        iIntros [hds hsc]
        v2_steps_flat
        mb_br true, decide
        have hzero := ptsTo_ed51_fe51EdZero_16 (ab 0 + 64#64) .full
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hzero
        iDestruct (Entails.of_eq hzero)
          with [hu64_0 hu64_1 hu96 hu104 hu120 hu136 hu144_0 hu144_1 hu176 hu184 hu200 hu216] as hacc64
        obtain ⟨hds_len, hds_bnds, hds_eval⟩ :=
          scalarAsRadix16_props hs_len (byte31_lt_128_of_leBytesToNat_lt_two_pow_255 hs_len hs_lt)
        let ds := scalarAsRadix16 sBytes
        have hsmul_eq : edZSmul (radix16Eval ds) edBasepoint = edSmul (leBytesToNat sBytes) edBasepoint := by
          rw [hds_eval, edZSmul_eq_edSmul (by omega) edOnCurve_edBasepoint]
        have hQ :
            ((if cfg.validRets [] = true then
                (sepExists fun out : Ed51Point =>
                    ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
                    ptsTo sret .full (ed51Bytes out)) ∗ ptsTo a1 dqScalar sBytes
              else sepExists fun R : SepProp => R) ∗
              VDec.IR.allocasUninit ab edwardsMulBaseIR.allocas 0) =
            ((sepExists fun out : Ed51Point =>
                ⌜Ed51Valid out (edZSmul (radix16Eval ds) edBasepoint)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
              ptsTo a1 dqScalar sBytes) ∗ ptsToUninit (ab 0) 672 ∗ emp := by
          dsimp only [VDec.IR.allocasUninit, edwardsMulBaseIR]
          rw [show cfg.validRets [] = true from rfl]; simp only [↓reduceIte, hsmul_eq]
        iApply (mulBase_odd_loop_ok sret (pl.atomAddr bpTableAtom.id) a1 dqScalar sBytes ds tabs
          (by have hsz : bpTableAtom.size = 30720 := rfl; have := hbp_p.2; omega) htabs hds_len hds_bnds
          hpow2_ok haff_sel hadd_aff hmul ab hab672 _ _ 32 0 fe51EdZero
          rfl (by decide) (by simpa [oddRadix16Sum, edZSmul] using fe51EdZero_valid) hQ)
        iSplitL []; · iExact hctx
        dsimp only [mbState]; iFrame
      · exact AtomSep.pure_sepConj_elim_left False.elim
    refine VDec.IR.IRReaches.mono_posts (fun _ => Entails.rfl)
      (fun rv => by dsimp only [edwardsMulBaseIR, irSpec]; cases cfg.validRets rv <;> exact Entails.rfl)
      (VDec.V2.wpBlock_sound hwp)
  have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => VDec.IR.AllocaBaseBoundsOk edwardsMulBaseIR.allocas)
    mulBaseAtom edwardsMulBaseMachCFG hints' edwardsMulBaseIR (fun _ => callees)
    irSpec bridgeAbi entryBin hcode (fun _ ht => by cases ht) hdec' edwardsMulBase_all64 rfl
    (fun sp0 => (hcalleesOn.toTail (by decide)).toSp _ sp0) hbridge
    (fun sp0 hvalid hcap _ hva i sz hi =>
      ⟨(VDec.Lift.allocaBaseOf_nonNull hvalid (by decide) hcap hi).2, hva i sz hi⟩)
    hirOk (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [show (BitVec.ofNat 64 edwardsMulBaseMachCFG.entryOff) = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine AtomSep.Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  dsimp only [bridgeAbi, spec0]; simp only [sepConj_assoc]
  rw [AtomSep.sepConj_left_comm ctx (AtomSep.regsOwn rb),
      AtomSep.sepConj_left_comm ctx (AtomSep.StackBelow rb.sp cap)]
  exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase
