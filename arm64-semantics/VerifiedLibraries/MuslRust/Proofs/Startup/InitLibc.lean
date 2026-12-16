/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Auxv
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcTail
import VerifiedLibraries.MuslRust.Proofs.V4.InitLibcV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

set_option autoImplicit false

/-!
# MuslRust `__init_libc` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.InitLibc`)

Verifies GCC-compiled `init_libcAtom` (`__init_libc(envp, pn)`, `stackNeed := 496`) against
`initLibcRustSpec` via ProofLib V4 (`V4.init_libc_setup_reaches_v4` over `+0x00 .. +0x108`
composed with `InitLibcInternal.init_libc_tail_at_0x108_v4` over `+0x108 .. +0x1d4`).
-/

public section

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process InitLibcInternal
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4

private abbrev initLibcCalleeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗ GotSlotFrozen pl (.sym "_DYNAMIC" true) ∗
  GotSlotFrozen pl (.sym "__environ" false) ∗ GotSlotFrozen pl (.sym "__progname_full" false) ∗
  GotSlotFrozen pl (.sym "__progname" false) ∗
  CodeAtomLoaded memsetAtom pl ∗ CodeAtomLoaded memcpyAtom pl

/-! ## 1. Small Isolated Arithmetic, Pure, & V4 Stepping Helpers -/

private theorem ofNat64_shiftLeft3 (j : Nat) :
    (BitVec.ofNat 64 j) <<< 3 = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem bv_shiftLeft3_eq_ofNat_mul8 {tag : BitVec 64} (htag : tag.toNat < Pure.auxCnt) :
    tag <<< 3 = BitVec.ofNat 64 (8 * tag.toNat) := by
  have _ : tag.toNat < 38 := htag
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hsh : tag.toNat <<< 3 = 8 * tag.toNat := by omega
  rw [hsh, Nat.mod_eq_of_lt (by omega)]

private theorem bv_page_lo12_add (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have h := AtomSep.Pure.pageOf_add_lo12Of x
  simpa [Arm64.Obj.pageOf, Arm64.Obj.lo12Of] using h

private theorem bv_add_one_add_neg_one (p : BitVec 64) :
    (p + 1#64) + 0xffffffffffffffff#64 = p := by
  bv_omega

private theorem bv_ab0_eq_sp_add_0x60 (sp : BitVec 64) :
    sp + ProofLib.V4.L1.intToBv64 (-304) = (sp - 0x190#64) + 0x60#64 := by
  dsimp only [ProofLib.V4.L1.intToBv64]; bv_omega

private theorem initLibcSavedSlots_eq_sub (rb0 : MachineRegs) :
    let sp' := rb0.sp - 0x190#64
    (ptsTo sp' .full (leBytes64 rb0.x29) ∗
     ptsTo (sp' + 8#64) .full (leBytes64 rb0.x30) ∗
     ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19) ∗
     ptsTo (sp' + 0x18#64) .full (leBytes64 rb0.x20) ∗
     ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21)) = V4.initLibcSavedSlots rb0 := by
  intro sp'
  dsimp only [V4.initLibcSavedSlots]
  have hs0 : sp' = rb0.sp + ProofLib.V4.L1.intToBv64 (-400) := by
    dsimp only [sp', ProofLib.V4.L1.intToBv64]; bv_omega
  have hs1 : sp' + 8#64 = rb0.sp + ProofLib.V4.L1.intToBv64 (-392) := by
    dsimp only [sp', ProofLib.V4.L1.intToBv64]; bv_omega
  have hs2 : sp' + 0x10#64 = rb0.sp + ProofLib.V4.L1.intToBv64 (-384) := by
    dsimp only [sp', ProofLib.V4.L1.intToBv64]; bv_omega
  have hs3 : sp' + 0x18#64 = rb0.sp + ProofLib.V4.L1.intToBv64 (-376) := by
    dsimp only [sp', ProofLib.V4.L1.intToBv64]; bv_omega
  have hs4 : sp' + 0x20#64 = rb0.sp + ProofLib.V4.L1.intToBv64 (-368) := by
    dsimp only [sp', ProofLib.V4.L1.intToBv64]; bv_omega
  rw [hs4, hs3, hs2, hs1, hs0]

private theorem zext8_32_beq_zero_ne_true {b : BitVec 8} (hb : b ≠ 0#8) :
    (b.zeroExtend 32 == 0#32) = false := by
  cases h : (b.zeroExtend 32 == 0#32) with
  | false => rfl
  | true =>
      exfalso; apply hb
      have h32 : b.zeroExtend 32 = 0#32 := beq_iff_eq.mp h
      apply BitVec.eq_of_toNat_eq
      have hnat := congrArg BitVec.toNat h32
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat ⊢
      have hlt : b.toNat < 256 := b.isLt; omega

private theorem not_lt_auxCnt_of_ult_0x25 {tag : BitVec 64}
    (h : (0x25#64).ult tag = true) : ¬ tag.toNat < Pure.auxCnt := by
  simp only [BitVec.ult] at h
  have hlt : (0x25#64 : BitVec 64).toNat < tag.toNat := of_decide_eq_true h
  have h37 : (0x25#64 : BitVec 64).toNat = 37 := rfl
  have h38 : Pure.auxCnt = 38 := rfl
  omega

private theorem lt_auxCnt_of_not_ult_0x25 {tag : BitVec 64}
    (h : (0x25#64).ult tag = false) : tag.toNat < Pure.auxCnt := by
  simp only [BitVec.ult] at h
  have hle : tag.toNat ≤ (0x25#64 : BitVec 64).toNat := Nat.not_lt.mp (of_decide_eq_false h)
  have h37 : (0x25#64 : BitVec 64).toNat = 37 := rfl
  have h38 : Pure.auxCnt = 38 := rfl
  omega

private theorem auxv_next_addr (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (16 * k)) + 0x10#64 = base + BitVec.ofNat 64 (16 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 16 = BitVec.ofNat 64 (16 * (k + 1))
  rw [← BitVec.ofNat_add, Nat.mul_succ]

private theorem auxv_val_addr (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (16 * k)) + 8#64 = base + BitVec.ofNat 64 (16 * k + 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem wpOps_load_u64_cell {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsToU64 addr dq v ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsToU64 addr dq v ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr (AtomSep.Pure.leBytes64_length v) ?_
  rw [val_decodeLE_w64]
  exact hCont

private theorem wpOps_load_u8_cell {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsTo addr dq [b] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 b :: env) k) :
    (ptsTo addr dq [b] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr rfl ?_
  rw [val_decodeLE_w8]
  exact hCont

private theorem aux_table_slots_of_valid {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (hv : inputs.Valid) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    let tbl := Pure.scanAuxvPairs pairs Pure.initAuxTable
    tbl.length = Pure.auxCnt ∧ tbl[3]'(by simp [tbl]; decide) = phdrAddr ∧
    tbl[4]'(by simp [tbl]; decide) = 56#64 ∧ tbl[5]'(by simp [tbl]; decide) = BitVec.ofNat 64 phnum ∧
    tbl[6]'(by simp [tbl]; decide) = 4096#64 ∧
    tbl[11]'(by simp [tbl]; decide) = tbl[12]'(by simp [tbl]; decide) ∧
    tbl[13]'(by simp [tbl]; decide) = tbl[14]'(by simp [tbl]; decide) ∧
    tbl[23]'(by simp [tbl]; decide) = 0#64 := by
  intro pairs tbl
  have hscan := AtomSep.Process.scanAuxvPairs_execveAuxvEntries phdrAddr 56 phnum entryAddr hv.2.1.1
  dsimp only at hscan
  rcases hscan with ⟨_, h3, h4, h5, h6, _, _, _, h11, h12, h13, h14, _, _, _, h23, _, _, _, _,
    huid_eq, hgid_eq, _⟩
  have heq : ∀ (tag : BitVec 64) (htag : tag.toNat < Pure.auxCnt),
      tbl[tag.toNat]'(by simp [tbl, htag]) = AtomSep.Process.scanAuxvPairs pairs tag :=
    fun tag htag => pure_scanAuxvPairs_init_eq_process pairs tag htag
  refine ⟨by simp [tbl], (heq 3#64 (by decide)).trans h3, (heq 4#64 (by decide)).trans h4,
    (heq 5#64 (by decide)).trans h5, (heq 6#64 (by decide)).trans h6,
    ((heq 11#64 (by decide)).trans (h11.trans huid_eq)).trans ((heq 12#64 (by decide)).trans h12).symm,
    ((heq 13#64 (by decide)).trans (h13.trans hgid_eq)).trans ((heq 14#64 (by decide)).trans h14).symm,
    (heq 23#64 (by decide)).trans h23⟩

private theorem unpack_initLibcRustGlobalsInit (pl : LinkPlacement)
    (hpl : MuslRustInitLibcPlacement pl) :
    initLibcRustGlobalsInit pl ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl := by
  unfold initLibcRustGlobalsInit RWDataAtomInit
  rw [← hpl.default_stacksize_sym, sepExists_sepConj_left]
  refine sepExists_mono fun stackSzBs => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hreal => ?_
  rw [hpl.environ_sym, hpl.hwcap_sym, hpl.sysinfo_sym,
    hpl.progname_full_sym, hpl.progname_sym, hpl.libc_sym]
  dsimp only [BssDataAtomInit]
  exact pure_sepConj_intro_left (dataAtomRealizesSlice_bounds hreal).1 (by sep_cancel)

private def memsetV4Spec : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
        ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 dst, .int .w64 c, .int .w64 n] =>
        ⌜rets = [.int .w64 dst]⌝ ∗ ptsTo dst .full (List.replicate n.toNat (c.truncate 8))
    | _ => ⌜False⌝

private theorem memsetV4Spec_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp}
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr "memset") ctx
      (V4CallSpec.toAbiSpec V4.cc3_1 0 memsetV4Spec) .sysv := by
  refine AbiCallOk.conseq (spec := memsetUninitSpec) (Nat.le_refl 0)
    (fun rb => by
      change (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat) ⊢
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)
      exact Entails.refl _)
    (fun rb rb' => by
      change (ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
        (⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 rb.x0]⌝ ∗
          ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)))
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hEq => ?_)
      rw [hEq]; exact pure_sepConj_intro_left rfl (Entails.refl _))
    hmemset

/-! ## 2. V4 Basename Loop (`Blocks 12–17`, `+0xec .. +0x108`) -/

private theorem init_libc_basename_loop_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (R : SepProp) (post : List Val → SepProp)
    (rest : List (BitVec 8)) (curPtr : BitVec 64) (progBs : List (BitVec 8))
    (hnn : 0#8 ∉ rest) (hp_len : progBs.length = prognameAtom.size)
    (hCont : ∀ (progBsOut : List (BitVec 8)), progBsOut.length = prognameAtom.size →
      (ptsTo (pl.symAddr "__progname") .full progBsOut ∗ R) ⊢ post [.int .w64 (ab 0)]) :
    (ptsTo curPtr .discarded (rest ++ [0#8]) ∗
      ptsTo (pl.symAddr "__progname") .full progBs ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg V4.init_libc_setup_l2 ab
      post (fun _ => ⌜False⌝) (fun out _ => onExit out) 13
      [.int .w64 (curPtr + 1#64), .int .w64 (pl.symAddr "__progname"), .int .w64 (ab 0)] := by
  induction rest generalizing curPtr progBs with
  | nil =>
      simp only [List.nil_append]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_load_u8_cell (addr := curPtr) (dq := .discarded) (b := 0#8)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact bv_add_one_add_neg_one curPtr) ?_
      wp_erased_pure
      wp_erased_split hZero
      rotate_left
      · exfalso; exact absurd hZero (by decide)
      -- Block 16 → Block 17 (`.ret [0]`)
      wp_erased_enter
      wp_erased_pure
      dsimp only [wpOps]
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      wp_erased_enter
      dsimp only [wpOps]
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
        List.getElem?_cons_zero, Option.getD_some, BitVec.zero_or]
      exact Entails.trans (sepConj_elim_right _ _) (hCont progBs hp_len)
  | cons b rest' ih =>
      have hb_ne : b ≠ 0#8 := fun h => hnn (h ▸ List.mem_cons_self ..)
      have hnn' : 0#8 ∉ rest' := fun h => hnn (List.mem_cons_of_mem b h)
      have hp8 : progBs.length = 8 := hp_len
      simp only [List.cons_append]
      refine Entails.trans (sepConj_mono_left _ (ptsTo_discarded_cons_split curPtr b (rest' ++ [0#8]))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo curPtr .discarded [b] ∗
        (ptsTo (curPtr + 1#64) .discarded (rest' ++ [0#8]) ∗
          ptsTo (pl.symAddr "__progname") .full progBs ∗ R)) ?_
      -- Block 13: load `b`, test `b == 0` (false → Block 14)
      wp_erased_enter
      wp_erased_pure
      refine wpOps_load_u8_cell (addr := curPtr) (dq := .discarded) (b := b)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact bv_add_one_add_neg_one curPtr) ?_
      wp_erased_pure
      wp_erased_split hZero
      · exfalso; exact absurd hZero (by rw [zext8_32_beq_zero_ne_true hb_ne]; decide)
      -- Drop the read byte `ptsTo curPtr .discarded [b]`
      refine Entails.trans (sepConj_elim_right _ _) ?_
      -- Block 14: test `b != '/'` (true → Block 12; false → Block 15 → Block 12)
      wp_erased_enter
      wp_erased_pure
      wp_erased_split hNeSlash
      · -- `b != '/'`: Block 12 (`cur += 1`) → Block 13 (`ih`)
        wp_erased_enter
        wp_erased_pure
        dsimp only [wpOps]
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        exact ih (curPtr + 1#64) progBs hnn' hp_len
      · -- `b == '/'`: Block 15 (`*__progname := curPtr + 1`) → Block 12 → Block 13 (`ih`)
        wp_erased_enter
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (pl.symAddr "__progname") .full progBs ∗
          (ptsTo (curPtr + 1#64) .discarded (rest' ++ [0#8]) ∗ R)) ?_
        refine wpOps_store_full_erased (A := arm64V4Arch) rfl hp8 ?_
        simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, val_encodeLE_w64]
        dsimp only [wpOps]
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        wp_erased_enter
        wp_erased_pure
        dsimp only [wpOps]
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (curPtr + 1#64) .discarded (rest' ++ [0#8]) ∗
          ptsTo (pl.symAddr "__progname") .full (leBytes64 (curPtr + 1#64)) ∗ R) ?_
        exact ih (curPtr + 1#64) (leBytes64 (curPtr + 1#64)) hnn' (AtomSep.Pure.leBytes64_length _)

/-! ## 3. V4 Post-Auxv Setup (`Blocks 7–10`, `+0x84 .. +0xe8`) -/

private theorem init_libc_post_auxv_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (tblFinal : List (BitVec 64))
    (hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (R : SepProp) (post : List Val → SepProp)
    (hSym10 : envCtx.symAddr 10 = pl.symAddr "__libc")
    (hSym11 : envCtx.symAddr 11 = pl.symAddr "__hwcap")
    (hSym12 : envCtx.symAddr 12 = pl.symAddr "__sysinfo")
    (hGot22 : envCtx.symAddr 22 = pl.symAddr "__progname_full")
    (hGot24 : envCtx.symAddr 24 = pl.symAddr "__progname")
    (htbl_len : tblFinal.length = Pure.auxCnt)
    (htbl6 : tblFinal[6]'(by rw [htbl_len]; decide) = 4096#64)
    (hhw_len : hwcapBs.length = hwcapAtom.size)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hCont : ∀ (hwOut sysOut progOut : List (BitVec 8)),
      hwOut.length = hwcapAtom.size →
      sysOut.length = sysinfoAtom.size →
      progOut.length = prognameAtom.size →
      (ptsTo (ab 0) .full (tblFinal.flatMap leBytes64) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗
        ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
        ptsTo (pl.symAddr "__progname") .full progOut ∗
        ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)) ∗ R) ⊢
      post [.int .w64 (ab 0)]) :
    (ptsTo (ab 0) .full (tblFinal.flatMap leBytes64) ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (pl.symAddr "__progname") .full progBs ∗
      ptsTo (pl.symAddr "__libc") .full libcBs ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg V4.init_libc_setup_l2 ab
      post (fun _ => ⌜False⌝) (fun out _ => onExit out) 7
      [.int .w64 (ab 0), .int .w64 (execveArgvStrBase inputs),
       .int .w64 (pl.symAddr "__libc" &&& 0xfffffffffffff000#64)] := by
  let auxBs := tblFinal.flatMap leBytes64
  have haux_len : auxBs.length = 304 := by
    dsimp only [auxBs]; rw [flatMap_leBytes64_length, htbl_len]; rfl
  have hhw8 : hwcapBs.length = 8 := hhw_len
  have hsys8 : sysinfoBs.length = 8 := hsys_len
  have hpf8 : progFullBs.length = 8 := hpf_len
  have hp8 : progBs.length = 8 := hp_len
  have hlibc104 : libcBs.length = 104 := hlibc_len
  have hA10 : arm64V4Arch.symAddr envCtx 10 = pl.symAddr "__libc" := hSym10
  have hA11 : arm64V4Arch.symAddr envCtx 11 = pl.symAddr "__hwcap" := hSym11
  have hA12 : arm64V4Arch.symAddr envCtx 12 = pl.symAddr "__sysinfo" := hSym12
  have hA22 : arm64V4Arch.symAddr envCtx 22 = pl.symAddr "__progname_full" := hGot22
  have hA24 : arm64V4Arch.symAddr envCtx 24 = pl.symAddr "__progname" := hGot24
  -- Extract `NoWrap` for `aux[38]` and `__libc` up front for `Shallow` loads/stores.
  refine Entails.trans
    (Q := (⌜(ab 0).toNat + auxBs.length ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full auxBs) ∗
      (⌜(pl.symAddr "__libc").toNat + libcBs.length ≤ 2 ^ 64⌝ ∗ ptsTo (pl.symAddr "__libc") .full libcBs) ∗
      (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ R))
    (Entails.trans (by sep_perm)
      (sepConj_mono (shallow_ptsTo_noWrap (ab 0) .full auxBs)
        (sepConj_mono (shallow_ptsTo_noWrap (pl.symAddr "__libc") .full libcBs) (Entails.refl _)))) ?_
  refine Entails.trans
    (Q := ⌜(ab 0).toNat + auxBs.length ≤ 2 ^ 64⌝ ∗ ⌜(pl.symAddr "__libc").toNat + libcBs.length ≤ 2 ^ 64⌝ ∗
      ((ptsTo (ab 0) .full auxBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗ emp) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ R))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hAuxNw => pure_sepConj_elim_left fun hLibcNw => ?_
  let oAux : Origin := ⟨.mut, ⟨ab 0, auxBs.length⟩⟩
  let oLibc : Origin := ⟨.mut, ⟨pl.symAddr "__libc", libcBs.length⟩⟩
  let st0 : MemState := memState2 oAux auxBs oLibc libcBs
  have hWs0 : st0.WellSized := by
    intro i o h
    match i with
    | 0 => simp [st0, memState2, memStateOfEntries] at h; subst h; rfl
    | 1 => simp [st0, memState2, memStateOfEntries] at h; subst h; rfl
    | _ + 2 => simp [st0, memState2, memStateOfEntries] at h
  have hLoadSlot : ∀ (k : Nat) (hk : k < tblFinal.length),
      st0.loadVal .w64 ⟨0, 8 * k, 8⟩ = .int .w64 (tblFinal[k]'hk) := fun k hk => by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) (8 * k) 8) = _
    rw [readSlice_flatMap_leBytes64 tblFinal k hk, val_decodeLE_w64]
  -- Continuation from Block 9 (shared by both branches of Block 7 / Block 8)
  have hBlk9 : ∀ (hwOut sysOut : List (BitVec 8)),
      hwOut.length = hwcapAtom.size → sysOut.length = sysinfoAtom.size →
      (Shallow.interp (L := arm64V4Arch.logic) st0 ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg V4.init_libc_setup_l2 ab
        post (fun _ => ⌜False⌝) (fun out _ => onExit out) 9
        [.int .w64 (ab 0), .int .w64 (execveArgvStrBase inputs),
         .int .w64 (pl.symAddr "__libc" &&& 0xfffffffffffff000#64)] := by
    intro hwOut sysOut hhwOut hsysOut
    -- Consume `ExecveStackLayout` to obtain `argv0` string + `execveArgvStrBase inputs ≠ 0`
    refine Entails.trans (by sep_perm : _ ⊢
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      (Shallow.interp (L := arm64V4Arch.logic) st0 ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗
        ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ ExecveStackLayout.argv0_cstr_ptsTo) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun s0 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hnn, hbase_nz⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      Shallow.interp (L := arm64V4Arch.logic) st0 ∗
      (ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗
        ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗ R)) ?_
    -- Block 9: load `aux[6] = 4096`, store at `__libc + 0x30`, test `pn == 0` (false → Block 10)
    wp_erased_enter
    wp_erased_pure
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oAux) (off := 48)
      rfl hAuxNw hWs0
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oAux])
      (by dsimp only [oAux, MemW.bytes]; omega) ?_
    rw [show (48 : Nat) = 8 * 6 from rfl, hLoadSlot 6 (by rw [htbl_len]; decide), htbl6]
    wp_erased_pure
    refine wpOps_cons_store_shallow_off_erased (oid := 1) (o := oLibc) (off := 48)
      rfl rfl hLibcNw hWs0
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oLibc,
        hA10, bv_page_lo12_add])
      (by dsimp only [oLibc, MemW.bytes]; omega) ?_
    wp_erased_pure
    wp_erased_split hPnZ
    · exfalso; exact absurd (beq_iff_eq.mp hPnZ) hbase_nz
    -- Unpack `st0.storeVal .w64 ⟨1, 48, 8⟩ (.int .w64 4096#64)` back to `ptsTo`
    have hSt1Interp :
        Shallow.interp (L := arm64V4Arch.logic)
          (st0.storeVal .w64 ⟨1, 48, 8⟩ (.int .w64 4096#64)) =
          (ptsTo (ab 0) .full auxBs ∗
           ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)) ∗ emp) := rfl
    change (Shallow.interp (L := arm64V4Arch.logic)
      (st0.storeVal .w64 ⟨1, 48, 8⟩ (.int .w64 4096#64)) ∗ _) ⊢ _
    rw [hSt1Interp]
    -- Block 10: GOT checks (`sym 23`, `sym 25`), store `pn` into `__progname_full` and `__progname` → Block 13
    wp_erased_enter
    wp_erased_pure
    refine wpOps_assert_erased (A := arm64V4Arch) (by simp [envGet]) ?_
    wp_erased_pure
    refine wpOps_assert_erased (A := arm64V4Arch) (by simp [envGet]) ?_
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      (ptsTo (pl.symAddr "__progname") .full progBs ∗
        ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
        ptsTo (ab 0) .full auxBs ∗
        ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗
        ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)) ∗ R)) ?_
    refine wpOps_store_full_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, hA22])
      hpf8 ?_
    simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, val_encodeLE_w64]
    change (ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗ _) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (pl.symAddr "__progname") .full progBs ∗
      (ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
        ptsTo (ab 0) .full auxBs ∗
        ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗
        ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
        ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)) ∗ R)) ?_
    refine wpOps_store_full_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, Val.as64, hA24])
      hp8 ?_
    simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, val_encodeLE_w64]
    dsimp only [wpOps]
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hA24]
    change (ptsTo (pl.symAddr "__progname") .full (leBytes64 (execveArgvStrBase inputs)) ∗ _) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
      ptsTo (pl.symAddr "__progname") .full (leBytes64 (execveArgvStrBase inputs)) ∗
      (ptsTo (ab 0) .full auxBs ∗
        ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗
        ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
        ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)) ∗ R)) ?_
    exact init_libc_basename_loop_v4 pl envCtx cfg ab
      (ptsTo (ab 0) .full auxBs ∗
        ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗
        ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
        ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)) ∗ R)
      post s0 (execveArgvStrBase inputs) (leBytes64 (execveArgvStrBase inputs))
      hnn (AtomSep.Pure.leBytes64_length _)
      (fun progOut hpOut => Entails.trans (by sep_perm) (hCont hwOut sysOut progOut hhwOut hsysOut hpOut))
  change (Shallow.interp (L := arm64V4Arch.logic) st0 ∗ _) ⊢ _
  -- Block 7: load `aux[32]` and `aux[16]`, store `aux[16]` to `__hwcap`, branch on `aux[32] == 0`
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oAux) (off := 256)
    rfl hAuxNw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oAux])
    (by dsimp only [oAux, MemW.bytes]; omega) ?_
  rw [show (256 : Nat) = 8 * 32 from rfl, hLoadSlot 32 (by rw [htbl_len]; decide)]
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oAux) (off := 128)
    rfl hAuxNw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oAux])
    (by dsimp only [oAux, MemW.bytes]; omega) ?_
  rw [show (128 : Nat) = 8 * 16 from rfl, hLoadSlot 16 (by rw [htbl_len]; decide)]
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
    (Shallow.interp (L := arm64V4Arch.logic) st0 ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (pl.symAddr "__progname") .full progBs ∗ R)) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      hA11, bv_page_lo12_add])
    hhw8 ?_
  simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, val_encodeLE_w64]
  change (ptsTo (pl.symAddr "__hwcap") .full (leBytes64 (tblFinal[16]'(by rw [htbl_len]; decide))) ∗ _) ⊢ _
  wp_erased_pure
  wp_erased_split hSysZ
  · -- `aux[32] == 0` → Block 9 directly
    refine Entails.trans (by sep_perm : _ ⊢
      Shallow.interp (L := arm64V4Arch.logic) st0 ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo (pl.symAddr "__hwcap") .full (leBytes64 (tblFinal[16]'(by rw [htbl_len]; decide))) ∗
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (pl.symAddr "__progname") .full progBs ∗ R) ?_
    exact hBlk9 (leBytes64 (tblFinal[16]'(by rw [htbl_len]; decide))) sysinfoBs
      (AtomSep.Pure.leBytes64_length _) hsys_len
  · -- `aux[32] ≠ 0` → Block 8 (`*__sysinfo := aux[32]`) → Block 9
    wp_erased_enter
    wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
      (Shallow.interp (L := arm64V4Arch.logic) st0 ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo (pl.symAddr "__hwcap") .full (leBytes64 (tblFinal[16]'(by rw [htbl_len]; decide))) ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ R)) ?_
    refine wpOps_store_full_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        hA12, bv_page_lo12_add])
      hsys8 ?_
    simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, val_encodeLE_w64]
    dsimp only [wpOps]
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    change (ptsTo (pl.symAddr "__sysinfo") .full (leBytes64 (tblFinal[32]'(by rw [htbl_len]; decide))) ∗ _) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      Shallow.interp (L := arm64V4Arch.logic) st0 ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo (pl.symAddr "__hwcap") .full (leBytes64 (tblFinal[16]'(by rw [htbl_len]; decide))) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (leBytes64 (tblFinal[32]'(by rw [htbl_len]; decide))) ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (pl.symAddr "__progname") .full progBs ∗ R) ?_
    exact hBlk9 (leBytes64 (tblFinal[16]'(by rw [htbl_len]; decide)))
      (leBytes64 (tblFinal[32]'(by rw [htbl_len]; decide)))
      (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)

/-! ## 4. V4 Auxv Scan Loop (`Blocks 3–6`, `+0x68 .. +0x80`) -/

private theorem init_libc_auxv_loop_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (R : SepProp) (post : List Val → SepProp)
    (hv : inputs.Valid)
    (hab_bnd : (ab 0).toNat + 304 ≤ 2 ^ 64)
    (rem k : Nat) (tbl : List (BitVec 64))
    (hk_rem : k + rem = (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length)
    (htbl_len : tbl.length = Pure.auxCnt)
    (hCont :
      let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
      (ptsTo (ab 0) .full ((Pure.scanAuxvPairs (pairs.drop k) tbl).flatMap leBytes64) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg V4.init_libc_setup_l2 ab
        post (fun _ => ⌜False⌝) (fun out _ => onExit out) 7
        [.int .w64 (ab 0), .int .w64 (execveArgvStrBase inputs),
         .int .w64 (pl.symAddr "__libc" &&& 0xfffffffffffff000#64)]) :
    (ptsTo (ab 0) .full (tbl.flatMap leBytes64) ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg V4.init_libc_setup_l2 ab
      post (fun _ => ⌜False⌝) (fun out _ => onExit out) 4
      [.int .w64 (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)),
       .int .w64 (ab 0), .int .w64 (execveArgvStrBase inputs),
       .int .w64 (pl.symAddr "__libc" &&& 0xfffffffffffff000#64)] := by
  induction rem generalizing k tbl with
  | zero =>
      have hk : k = (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
      have hdrop :
          Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl = tbl := by
        rw [List.drop_eq_nil_of_le (by omega), Pure.scanAuxvPairs_nil]
      have hDup : ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ⊢
          ptsToU64 (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)) .discarded 0#64 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr := by
        rw [hk]
        refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
        exact sepConj_mono_left _ (Entails.trans ExecveStackLayout.auxv_null_ptsTo (sepConj_elim_left _ _))
      refine Entails.trans (by sep_perm : _ ⊢
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        (ptsTo (ab 0) .full (tbl.flatMap leBytes64) ∗ R)) ?_
      refine Entails.trans (sepConj_mono_left _ hDup) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)) .discarded 0#64 ∗
        (ptsTo (ab 0) .full (tbl.flatMap leBytes64) ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R)) ?_
      wp_erased_enter
      refine wpOps_load_u64_cell rfl ?_
      wp_erased_pure
      wp_erased_split hZero
      rotate_left
      · exfalso; exact absurd hZero (by decide)
      dsimp only at hCont; rw [hdrop] at hCont
      exact Entails.trans (sepConj_elim_right _ _) hCont
  | succ rem' ih =>
      have hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
      let e := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk
      have htag_nz : e.1 ≠ 0#64 :=
        execveAuxvEntries_tag_ne_zero phdrAddr 56 phnum entryAddr hv.2.1.1 e (List.getElem_mem hk)
      have hDupEntry : ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ⊢
          (ptsToU64 (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)) .discarded e.1 ∗
           ptsToU64 (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded e.2) ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr := by
        refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
        exact sepConj_mono_left _ (ExecveStackLayout.auxv_entry_ptsTo hk)
      refine Entails.trans (by sep_perm : _ ⊢
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        (ptsTo (ab 0) .full (tbl.flatMap leBytes64) ∗ R)) ?_
      refine Entails.trans (sepConj_mono_left _ hDupEntry) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)) .discarded e.1 ∗
        (ptsToU64 (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded e.2 ∗
          ptsTo (ab 0) .full (tbl.flatMap leBytes64) ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R)) ?_
      -- Block 4: load `tag = e.1`, test `tag == 0` (false → Block 5)
      wp_erased_enter
      refine wpOps_load_u64_cell rfl ?_
      wp_erased_pure
      wp_erased_split hZero
      · exfalso; exact absurd (beq_iff_eq.mp hZero) htag_nz
      refine Entails.trans (sepConj_elim_right _ _) ?_
      -- Block 5: test `tag > 37` (true → Block 3; false → Block 6 → Block 3)
      wp_erased_enter
      wp_erased_pure
      wp_erased_split hHi
      · -- `tag > 37`: drop `val` cell, advance `cur += 16` in Block 3, recurse via `ih`
        have hnot_lt : ¬ e.1.toNat < Pure.auxCnt := not_lt_auxCnt_of_ult_0x25 hHi
        have hupd : Pure.updateAuxSlot tbl e.1 e.2 = tbl := by simp [Pure.updateAuxSlot, hnot_lt]
        have hdrop :
            Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl =
              Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop (k + 1)) tbl := by
          rw [List.drop_eq_getElem_cons hk, Pure.scanAuxvPairs_cons, hupd]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        wp_erased_enter
        wp_erased_pure
        dsimp only [wpOps]
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, auxv_next_addr]
        refine ih (k + 1) tbl (by omega) htbl_len ?_
        dsimp only at hCont ⊢; rwa [hdrop] at hCont
      · -- `tag ≤ 37`: Block 6 loads `val = e.2`, stores at `ab 0 + (tag <<< 3)` via `Shallow` → Block 3 → `ih`
        have hlt : e.1.toNat < Pure.auxCnt := lt_auxCnt_of_not_ult_0x25 hHi
        let tbl' := Pure.updateAuxSlot tbl e.1 e.2
        have htbl'_len : tbl'.length = Pure.auxCnt := by simp [tbl', htbl_len]
        have hupd : tbl' = tbl.set e.1.toNat e.2 := by simp [tbl', Pure.updateAuxSlot, hlt]
        have hdrop :
            Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl =
              Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop (k + 1)) tbl' := by
          rw [List.drop_eq_getElem_cons hk, Pure.scanAuxvPairs_cons]
        have haux_len : (tbl.flatMap leBytes64).length = 304 := by
          rw [flatMap_leBytes64_length, htbl_len]; rfl
        have hbnd_off : 8 * e.1.toNat + 8 ≤ (tbl.flatMap leBytes64).length := by
          rw [haux_len]; have : Pure.auxCnt = 38 := rfl; omega
        wp_erased_enter
        wp_erased_pure
        refine wpOps_load_u64_cell
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact auxv_val_addr _ k) ?_
        refine Entails.trans (sepConj_elim_right _ _) ?_
        wp_erased_pure
        let oAux : Origin := ⟨.mut, ⟨ab 0, (tbl.flatMap leBytes64).length⟩⟩
        let stAux : MemState := memStateSingleMut (ab 0) (tbl.flatMap leBytes64)
        have hWsAux : stAux.WellSized := memStateSingleMut_wellSized (ab 0) (tbl.flatMap leBytes64)
        have hAuxNw : oAux.ext.NoWrap := by dsimp only [oAux, Extent.NoWrap]; rw [haux_len]; exact hab_bnd
        rw [← memStateSingleMut_interp_eq (ab 0) (tbl.flatMap leBytes64)]
        refine wpOps_cons_store_shallow_off_erased (oid := 0) (o := oAux) (off := 8 * e.1.toNat)
          rfl rfl hAuxNw hWsAux
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oAux,
            bv_shiftLeft3_eq_ofNat_mul8 hlt])
          (by dsimp only [oAux, MemW.bytes]; omega) ?_
        have hStAuxInterp :
            Shallow.interp (L := arm64V4Arch.logic)
              (stAux.storeVal .w64 ⟨0, 8 * e.1.toNat, 8⟩ (.int .w64 e.2)) =
            (ptsTo (ab 0) .full (AtomSep.Pure.writeSlice (tbl.flatMap leBytes64) (8 * e.1.toNat) (leBytes64 e.2)) ∗ emp) := rfl
        change (Shallow.interp (L := arm64V4Arch.logic)
          (stAux.storeVal .w64 ⟨0, 8 * e.1.toNat, 8⟩ (.int .w64 e.2)) ∗ _) ⊢ _
        rw [hStAuxInterp, sepConj_emp, writeSlice_flatMap_leBytes64 tbl e.1.toNat e.2 (htbl_len ▸ hlt), ← hupd]
        dsimp only [wpOps]
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        wp_erased_enter
        wp_erased_pure
        dsimp only [wpOps]
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, auxv_next_addr]
        refine ih (k + 1) tbl' (by omega) htbl'_len ?_
        dsimp only at hCont ⊢; rwa [hdrop] at hCont

/-! ## 5. V4 Envp Scan Loop (`Block 1`, `+0x40 .. +0x48`) -/

private theorem init_libc_envp_loop_v4 {onExit : ProcessOutcome → Prop}
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (R : SepProp) (post : List Val → SepProp)
    (hv : inputs.Valid)
    (rem j : Nat) (hj_rem : j + rem = inputs.envp.length)
    (hCont :
      (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg V4.init_libc_setup_l2 ab
        post (fun _ => ⌜False⌝) (fun out _ => onExit out) 2
        [.int .w64 (BitVec.ofNat 64 (inputs.envp.length + 1)),
         .int .w64 (ab 0), .int .w64 (execveEnvpPtr sp0 inputs),
         .int .w64 (execveArgvStrBase inputs)]) :
    (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg V4.init_libc_setup_l2 ab
      post (fun _ => ⌜False⌝) (fun out _ => onExit out) 1
      [.int .w64 (BitVec.ofNat 64 j), .int .w64 (ab 0),
       .int .w64 (execveEnvpPtr sp0 inputs), .int .w64 (execveArgvStrBase inputs)] := by
  induction rem generalizing j with
  | zero =>
      have hj : j = inputs.envp.length := by omega
      have hDup : ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ⊢
          ptsToU64 (execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * j)) .discarded 0#64 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr := by
        rw [hj]
        refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
        exact sepConj_mono_left _ ExecveStackLayout.envp_null_ptsTo
      refine Entails.trans (sepConj_mono_left _ hDup) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * j)) .discarded 0#64 ∗
        (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R)) ?_
      wp_erased_enter
      wp_erased_pure
      refine wpOps_load_u64_cell
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
          ofNat64_shiftLeft3]) ?_
      wp_erased_pure
      wp_erased_split hNz
      · exfalso; exact absurd hNz (by decide)
      rw [hj, show BitVec.ofNat 64 inputs.envp.length + 1#64 = BitVec.ofNat 64 (inputs.envp.length + 1) from
        (BitVec.ofNat_add inputs.envp.length 1).symm]
      exact Entails.trans (sepConj_elim_right _ _) hCont
  | succ rem' ih =>
      have hj : j < inputs.envp.length := by omega
      have hDup : ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ⊢
          ptsToU64 (execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * j)) .discarded
            ((execveEnvpAddrs inputs)[j]'(by simp [hj])) ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr := by
        refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
        exact sepConj_mono_left _ (ExecveStackLayout.envp_ptr_ptsTo hj)
      refine Entails.trans (sepConj_mono_left _ hDup) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * j)) .discarded
          ((execveEnvpAddrs inputs)[j]'(by simp [hj])) ∗
        (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R)) ?_
      wp_erased_enter
      wp_erased_pure
      refine wpOps_load_u64_cell
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
          ofNat64_shiftLeft3]) ?_
      wp_erased_pure
      wp_erased_split hNz
      rotate_left
      · exfalso; exact absurd (bne_eq_false_iff_eq.mp hNz) (execveEnvpAddr_ne_zero hv hj)
      rw [show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) from (BitVec.ofNat_add j 1).symm]
      exact Entails.trans (sepConj_elim_right _ _) (ih (j + 1) (by omega))

/-! ## 6. Full V4 Setup WP (`Blocks 0–17`, `+0x00 .. +0x108`) & `@[fn_spec "__init_libc"]` -/

private theorem init_libc_setup_wp_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (hv : inputs.Valid)
    (hab_bnd : (ab 0).toNat + 304 ≤ 2 ^ 64)
    (hCallMemset : envCtx.calls 1 7 memsetV4Spec)
    (hSym10 : envCtx.symAddr 10 = pl.symAddr "__libc")
    (hSym11 : envCtx.symAddr 11 = pl.symAddr "__hwcap")
    (hSym12 : envCtx.symAddr 12 = pl.symAddr "__sysinfo")
    (hGot20 : envCtx.symAddr 20 = pl.symAddr "__environ")
    (hGot22 : envCtx.symAddr 22 = pl.symAddr "__progname_full")
    (hGot24 : envCtx.symAddr 24 = pl.symAddr "__progname") :
    let tblFinal := Pure.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) Pure.initAuxTable
    let libcBs0 := AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
      (leBytes64 (execveAuxvPtr sp0 inputs))
    let libcBs1 := AtomSep.Pure.writeSlice libcBs0 48 (leBytes64 4096#64)
    let postSetup : BitVec 64 → SepProp := fun x0Val =>
      ⌜x0Val = ab 0⌝ ∗
      ptsTo (ab 0) .full (tblFinal.flatMap leBytes64) ∗
      ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
      (∃ₛ hwOut, ⌜hwOut.length = hwcapAtom.size⌝ ∗ ptsTo (pl.symAddr "__hwcap") .full hwOut) ∗
      (∃ₛ sysOut, ⌜sysOut.length = sysinfoAtom.size⌝ ∗ ptsTo (pl.symAddr "__sysinfo") .full sysOut) ∗
      ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
      (∃ₛ progOut, ⌜progOut.length = prognameAtom.size⌝ ∗ ptsTo (pl.symAddr "__progname") .full progOut) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs1
    ((ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8)) ∗
      ptsToUninit (ab 0) 304) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg V4.init_libc_setup_l2 ab
      (fun vs => ∃ₛ x0Val : BitVec 64, ⌜vs = [.int .w64 x0Val]⌝ ∗ postSetup x0Val)
      (fun _ => ⌜False⌝) (fun out _ => onExit out) 0
      [.int .w64 (execveEnvpPtr sp0 inputs), .int .w64 (execveArgvStrBase inputs)] := by
  intro tblFinal libcBs0 libcBs1 postSetup
  obtain ⟨htbl_len, _, _, _, htbl6, _, _, _⟩ := aux_table_slots_of_valid phdrAddr phnum entryAddr hv
  have hlibc0_len : libcBs0.length = libcAtom.size := by
    dsimp only [libcBs0]
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)]
    exact List.length_replicate
  have hA10 : arm64V4Arch.symAddr envCtx 10 = pl.symAddr "__libc" := hSym10
  have hA20 : arm64V4Arch.symAddr envCtx 20 = pl.symAddr "__environ" := hGot20
  -- Block 0: call `memset(ab 0, 0, 304)`, GOT check `sym 21`, store `envp` at `__environ` → Block 1
  wp_erased_enter
  wp_erased_pure
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := memsetV4Spec)
    (postBody := fun rv => ⌜rv = ab 0⌝ ∗ ptsTo (ab 0) .full (Pure.initAuxTable.flatMap leBytes64))
    (F := ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8))
    hCallMemset
    (by
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, memsetV4Spec]
      rw [show (0x130#64 : BitVec 64).toNat = 304 from rfl]
      change _ ⊢ ((⌜(ab 0).toNat + 304 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 304) ∗ _)
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd (Entails.refl _))))
    (fun rv => by
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, memsetV4Spec]
      rw [show (0x130#64 : BitVec 64).toNat = 304 from rfl,
        show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl, ← initAuxTable_flatMap_leBytes64]
      refine pure_sepConj_elim_left fun hEq => ?_
      have hRv : rv = ab 0 := by injection hEq with h1; injection h1
      exact pure_sepConj_intro_left hRv (Entails.refl _))
    (fun rets hNe => by
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, memsetV4Spec]
      refine pure_sepConj_elim_left fun hEq => False.elim (hNe (ab 0) hEq))
    (fun rv => ?_)
  change ((⌜rv = ab 0⌝ ∗ ptsTo (ab 0) .full (Pure.initAuxTable.flatMap leBytes64)) ∗ _) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = ab 0⌝ ∗ _) (pure_sepConj_elim_left fun hRv => ?_)
  subst hRv
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) (by simp [envGet]) ?_
  wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
    (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo (ab 0) .full (Pure.initAuxTable.flatMap leBytes64) ∗
      ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8))) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, hA20])
    (by rfl) ?_
  simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, val_encodeLE_w64]
  dsimp only [wpOps]
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or]
  change (ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗ _) ⊢ _
  -- Block 1: `envp` scan loop → Block 2
  refine Entails.trans (by sep_perm : _ ⊢
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    (ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
      ptsTo (ab 0) .full (Pure.initAuxTable.flatMap leBytes64) ∗
      ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
      ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8))) ?_
  refine init_libc_envp_loop_v4 envCtx cfg ab sp0 inputs phdrAddr phnum entryAddr _ _ hv
    inputs.envp.length 0 (Nat.zero_add _) ?_
  -- Block 2: compute `auxvPtr`, store at `__libc + 8` → Block 4 (`auxv` scan loop)
  wp_erased_enter
  wp_erased_pure
  have hauxv_ptr :
      execveEnvpPtr sp0 inputs + (BitVec.ofNat 64 (inputs.envp.length + 1)) <<< 3 =
        execveAuxvPtr sp0 inputs := by
    rw [ofNat64_shiftLeft3, execveAuxvPtr_eq_envpPtr_add]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
    (ptsTo (ab 0) .full (Pure.initAuxTable.flatMap leBytes64) ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
      ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8))) ?_
  refine wpOps_store_slice_erased (A := arm64V4Arch) (idx := 8)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      hA10, bv_page_lo12_add])
    (by rw [List.length_replicate]; decide) ?_
  simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    hauxv_ptr, val_encodeLE_w64]
  dsimp only [wpOps]
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hA10]
  have hAuxvZero : execveAuxvPtr sp0 inputs = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * 0) := by
    rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]
  have hLibcBs0Eq :
      (List.replicate libcAtom.size 0#8).take 8 ++ AsmCore.leBytes64 (execveAuxvPtr sp0 inputs) ++
        (List.replicate libcAtom.size 0#8).drop (8 + MemW.w64.bytes) = libcBs0 := by
    unfold libcBs0 AtomSep.Pure.writeSlice
    rw [AtomSep.Pure.leBytes64_length]
  change (ptsTo (pl.symAddr "__libc") .full
    ((List.replicate libcAtom.size 0#8).take 8 ++ AsmCore.leBytes64 (execveAuxvPtr sp0 inputs) ++
      (List.replicate libcAtom.size 0#8).drop (8 + MemW.w64.bytes)) ∗ _) ⊢ _
  rw [hLibcBs0Eq]
  -- Block 4: `auxv` scan loop → Block 7
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0) .full (Pure.initAuxTable.flatMap leBytes64) ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    (ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs0 ∗
      ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)))) ?_
  rw [hAuxvZero]
  refine init_libc_auxv_loop_v4 pl envCtx cfg ab sp0 inputs phdrAddr phnum entryAddr _ _ hv hab_bnd
    (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length 0 Pure.initAuxTable
    (Nat.zero_add _) (by decide) ?_
  dsimp only [List.drop_zero]
  -- Block 7..17: `post_auxv` → `basename_loop` → `.ret [ab 0]`
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0) .full (tblFinal.flatMap leBytes64) ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs0 ∗
    ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs))) ?_
  refine init_libc_post_auxv_v4 pl envCtx cfg ab sp0 inputs phdrAddr phnum entryAddr tblFinal
    (List.replicate hwcapAtom.size 0#8) (List.replicate sysinfoAtom.size 0#8)
    (List.replicate progname_fullAtom.size 0#8) (List.replicate prognameAtom.size 0#8) libcBs0
    (ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs))) _
    hSym10 hSym11 hSym12 hGot22 hGot24 htbl_len htbl6
    List.length_replicate List.length_replicate List.length_replicate List.length_replicate hlibc0_len
    (fun hwOut sysOut progOut hhwOut hsysOut hpOut => ?_)
  refine Entails.trans ?_ (sepExists_intro (fun x0Val : BitVec 64 =>
    ⌜([Val.int .w64 (ab 0)] : List Val) = [Val.int .w64 x0Val]⌝ ∗ postSetup x0Val) (ab 0))
  refine pure_sepConj_intro_left rfl ?_
  dsimp only [postSetup, libcBs1]
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0) .full (tblFinal.flatMap leBytes64) ∗
    ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
    ptsTo (pl.symAddr "__hwcap") .full hwOut ∗
    ptsTo (pl.symAddr "__sysinfo") .full sysOut ∗
    ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
    ptsTo (pl.symAddr "__progname") .full progOut ∗
    ptsTo (pl.symAddr "__libc") .full libcBs1) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine sepConj_mono (Entails.trans (pure_sepConj_intro_left hhwOut (Entails.refl _))
    (sepExists_intro (fun bs : List (BitVec 8) => ⌜bs.length = hwcapAtom.size⌝ ∗ ptsTo (pl.symAddr "__hwcap") .full bs) hwOut)) ?_
  refine sepConj_mono (Entails.trans (pure_sepConj_intro_left hsysOut (Entails.refl _))
    (sepExists_intro (fun bs : List (BitVec 8) => ⌜bs.length = sysinfoAtom.size⌝ ∗ ptsTo (pl.symAddr "__sysinfo") .full bs) sysOut)) ?_
  refine sepConj_mono_right _ ?_
  exact sepConj_mono_left _ (Entails.trans (pure_sepConj_intro_left hpOut (Entails.refl _))
    (sepExists_intro (fun bs : List (BitVec 8) => ⌜bs.length = prognameAtom.size⌝ ∗ ptsTo (pl.symAddr "__progname") .full bs) progOut))

/-- `init_libcAtom` (`__init_libc`) satisfies `initLibcRustSpec`, parameterized over `memset`
    (`memsetUninitSpec`) and `memcpy` (`memcpySpec`). -/
theorem init_libc_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcRustCtx pl)
      (initLibcRustSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [initLibcRustSpec]
  have hctx_eq : initLibcRustCtx pl = (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) := rfl
  rw [hctx_eq]
  rw [hctx_eq] at hmemset hmemcpy
  let ctx := CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl
  have htls : ∀ (stackSzBs auxBytes libcBs sysinfoBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__init_tls") ctx
        (staticInitTlsRustSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
          .full auxBytes .discarded phdrBytes .discarded tdataBytes stackSzBs libcBs .full sysinfoBs) :=
    fun stackSzBs auxBytes libcBs sysinfoBs =>
      init_tls_sym_ok oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
        .full auxBytes .discarded phdrBytes .discarded tdataBytes stackSzBs libcBs .full sysinfoBs
        hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
        hpl.ven_copy_tls hpl.ven_memcpy hpl.ven_init_tp hpl.ven_set_tp
        (by dsimp only [ctx]; unfold initLibcCalleeCtx; sep_cancel)
        (by dsimp only [ctx]; unfold initLibcCalleeCtx; sep_cancel)
        (by dsimp only [ctx]; unfold initLibcCalleeCtx; sep_cancel)
        (by dsimp only [ctx]; unfold initLibcCalleeCtx; sep_cancel)
        (by dsimp only [ctx]; unfold initLibcCalleeCtx; sep_cancel) hmemcpy
  have hssp : AbiCallOk onExit (pl.symAddr "__init_ssp") ctx dummyNoopSpec :=
    AbiCallOk.mono_ctx (by dsimp only [ctx]; unfold initLibcCalleeCtx; sep_cancel)
      (init_ssp_sym_ok hpl.init_ssp_sym)
  -- Extract `inputs.Valid` from `ExecveStackLayout`
  refine reaches_dup_pers_pure (by sep_cancel)
    (ExecveStackLayout.valid_and_sp (sp := sp0) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)) fun ⟨hv, _⟩ => ?_
  -- Extract `496 ≤ rb0.sp.toNat` from `StackBelow rb0.sp 496`
  let φ : Prop :=
    rb0.x0 = execveEnvpPtr sp0 inputs ∧ rb0.x1 = execveArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧ 0 < phdrAddr.toNat ∧ phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧ tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧ tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧ tdataBytes.length = 48
  have hsb_496 : StackBelow rb0.sp 496 ⊢ ⌜496 ≤ rb0.sp.toNat⌝ ∗ StackBelow rb0.sp 496 := by
    rw [stackBelow_split_bottom (sp := rb0.sp) (cap := 496) (need := 496) (Nat.le_refl 496)]
    rw [ptsToUninit_zero]; sep_perm
  refine Reaches.mono_pre
    (P' := ⌜496 ≤ rb0.sp.toNat⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        (⌜φ⌝ ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          initLibcRustGlobalsInit pl ∗ tpidrOwn .full oldTp)))
    (by
      dsimp only [ctx, φ]
      refine Entails.trans (by sep_perm : _ ⊢
        StackBelow rb0.sp 496 ∗
        (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl ∗ regsOwn rb0 ∗
          ⌜φ⌝ ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          initLibcRustGlobalsInit pl ∗ tpidrOwn .full oldTp)) ?_
      refine Entails.trans (sepConj_mono_left _ hsb_496) ?_
      sep_perm)
    (Reaches.pure_left fun hsp496 => ?_)
  have hsp_bound : 400 ≤ rb0.sp.toNat := by omega
  apply Reaches.assert_pure (φ := φ) (by sep_cancel)
  rintro ⟨hx0, hx1, hphnum_lt, hphdr_pos, hphdr_len, hphdr_bound, htls_lt, hphdr6, htls_iff,
    htls_vaddr, htls_filesz, htls_memsz, htls_align, htdata_align, htdata_bound, htdata_len⟩
  -- Unpack `initLibcRustGlobalsInit pl`
  have hunpack :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        (⌜φ⌝ ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          initLibcRustGlobalsInit pl ∗ tpidrOwn .full oldTp)) ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
          ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
          BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ (unpack_initLibcRustGlobalsInit pl hpl))))))))) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_mono fun stackSzBs => ?_; sep_cancel
  refine Reaches.mono_pre hunpack (Reaches.exists_left fun stackSzBs =>
    Reaches.pure_left fun hstack_len => ?_)
  -- Derived `tblFinal` and `libcBs1` invariants
  let tblFinal := Pure.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) Pure.initAuxTable
  obtain ⟨htbl_len, htbl3, htbl4, htbl5, _, htbl_uid, htbl_gid, htbl_sec⟩ :=
    aux_table_slots_of_valid phdrAddr phnum entryAddr hv
  let libcBs0 := AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
    (leBytes64 (execveAuxvPtr sp0 inputs))
  let libcBs1 := AtomSep.Pure.writeSlice libcBs0 48 (leBytes64 4096#64)
  have hlibc0_len : libcBs0.length = libcAtom.size := by
    dsimp only [libcBs0]
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)]
    exact List.length_replicate
  have hlibc0_2 : AtomSep.Pure.readSlice libcBs0 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs0]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide) (Or.inl (by decide))]; decide
  have hlibc0_8 : AtomSep.Pure.readSlice libcBs0 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcBs0]
    exact AtomSep.Pure.readSlice_writeSlice_same
      (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)
  have hcsz : libcAtom.size = 104 := rfl
  have hlibc1_len : libcBs1.length = libcAtom.size := by
    dsimp only [libcBs1]
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, hlibc0_len, hcsz]; decide), hlibc0_len]
  have hlibc1_2 : AtomSep.Pure.readSlice libcBs1 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs1]
    rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc0_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc1_8 : AtomSep.Pure.readSlice libcBs1 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcBs1]
    rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc0_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc1_30 : AtomSep.Pure.readSlice libcBs1 0x30 8 = leBytes64 4096#64 := by
    dsimp only [libcBs1]
    exact AtomSep.Pure.readSlice_writeSlice_same
      (by rw [AtomSep.Pure.leBytes64_length, hlibc0_len, hcsz]; decide)
  -- Build V4 setup `envCtx` and `preSetup` / `postSetup` (framing `tpidrOwn .full oldTp` outside!)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        match sym with
        | 10 => pl.symAddr "__libc"
        | 11 => pl.symAddr "__hwcap"
        | 12 => pl.symAddr "__sysinfo"
        | 20 => pl.symAddr "__environ"
        | 21 => Arm64.Obj.pageOf (pl.gotSlot (.sym "__environ" false))
        | 22 => pl.symAddr "__progname_full"
        | 23 => Arm64.Obj.pageOf (pl.gotSlot (.sym "__progname_full" false))
        | 24 => pl.symAddr "__progname"
        | 25 => Arm64.Obj.pageOf (pl.gotSlot (.sym "__progname" false))
        | _ => 0#64
      calls := fun sym ccId spec => sym = 1 ∧ ccId = 7 ∧ spec = memsetV4Spec
      callsInd := fun _ _ _ => False }
  let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + ProofLib.V4.L1.intToBv64 (-304)
  have hAb0Eq : ab0 0 = (rb0.sp - 0x190#64) + 0x60#64 := bv_ab0_eq_sp_add_0x60 rb0.sp
  have hAb0Bnd : (ab0 0).toNat + 304 ≤ 2 ^ 64 := by
    rw [hAb0Eq]; exact sp_frame_aux_bound hsp_bound
  let preSetup : SepProp :=
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8)
  let postSetup : BitVec 64 → SepProp := fun x0Val =>
    ⌜x0Val = ab0 0⌝ ∗
    ptsTo (ab0 0) .full (tblFinal.flatMap leBytes64) ∗
    ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
    (∃ₛ hwOut, ⌜hwOut.length = hwcapAtom.size⌝ ∗ ptsTo (pl.symAddr "__hwcap") .full hwOut) ∗
    (∃ₛ sysOut, ⌜sysOut.length = sysinfoAtom.size⌝ ∗ ptsTo (pl.symAddr "__sysinfo") .full sysOut) ∗
    ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
    (∃ₛ progOut, ⌜progOut.length = prognameAtom.size⌝ ∗ ptsTo (pl.symAddr "__progname") .full progOut) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs1
  let Rframe : SepProp :=
    ctx ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp
  have hSetup :
      Reaches onExit (pl.atomAddr init_libcAtom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗ preSetup)
        (fun pc' =>
          ⌜pc' = pl.atomAddr init_libcAtom.id + 0x108#64 ∧ 400 ≤ rb0.sp.toNat⌝ ∗
          ∃ₛ rb1 : MachineRegs, ∃ₛ x0Val : BitVec 64,
            ⌜rb1.x0 = x0Val ∧
             CalleeSavedPreserved
               { rb0 with sp := rb0.sp - 0x190#64, x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29 }
               rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - 0x190#64) (496 - 400) ∗
            V4.initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗
            postSetup x0Val) := by
    refine V4.init_libc_setup_reaches_v4 pl ctx envCtx rb0 496 preSetup postSetup
      (sepConj_elim_left _ _) hpl.ven_memset hsp0 (Nat.le_refl 496)
      (fun spec ⟨_, _, hEq⟩ => by subst hEq; exact memsetV4Spec_abiCallOk hmemset)
      rfl rfl rfl rfl rfl (by dsimp only [ctx, initLibcCalleeCtx]; sep_cancel)
      rfl rfl (by dsimp only [ctx, initLibcCalleeCtx]; sep_cancel)
      rfl rfl (by dsimp only [ctx, initLibcCalleeCtx]; sep_cancel)
      (fun tp => by
        rw [hx0, hx1]
        exact init_libc_setup_wp_v4 pl envCtx { tlsBase := tp } ab0 sp0 inputs phdrAddr phnum entryAddr
          hv hAb0Bnd ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl)
  -- Duplicate persistent `ctx` and `ExecveStackLayout`, frame `Rframe` across setup, then bind into `init_libc_tail_at_0x108_v4`
  have hPreDup :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp) ⊢
      ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗ preSetup) ∗ Rframe) := by
    have hDupCtx : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup _)
    have hDupEs : ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ⊢
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr := Entails.of_eq (pers_dup _)
    refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      (regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)) ?_
    refine Entails.trans (sepConj_mono hDupCtx (sepConj_mono_left _ hDupEs)) ?_
    dsimp only [preSetup, Rframe]; sep_perm
  refine Reaches.mono_pre hPreDup (Reaches.bind (Reaches.frame Rframe hSetup) fun pc' => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜pc' = pl.atomAddr init_libcAtom.id + 0x108#64 ∧ 400 ≤ rb0.sp.toNat⌝ ∗ _)
    (Reaches.pure_left fun ⟨hpc', _⟩ => ?_)
  subst hpc'
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun rb1 => Reaches.exists_left fun x0Val => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb1.x0 = x0Val ∧
      CalleeSavedPreserved
        { rb0 with sp := rb0.sp - 0x190#64, x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29 }
        rb1⌝ ∗ _)
    (Reaches.pure_left fun ⟨hrb1_x0, hcs1⟩ => ?_)
  dsimp only [postSetup, Rframe]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜x0Val = ab0 0⌝ ∗ _) (Reaches.pure_left fun hx0Val => ?_)
  have hrb1_x0' : rb1.x0 = (rb0.sp - 0x190#64) + 0x60#64 := by rw [hrb1_x0, hx0Val, hAb0Eq]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun progOut => Reaches.exists_left fun sysOut => Reaches.exists_left fun hwOut => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜hwOut.length = hwcapAtom.size⌝ ∗ ⌜sysOut.length = sysinfoAtom.size⌝ ∗
    ⌜progOut.length = prognameAtom.size⌝ ∗ _)
    (Reaches.pure_left fun hhwOut => Reaches.pure_left fun hsysOut => Reaches.pure_left fun hpOut => ?_)
  refine Reaches.mono_pre ?_
    (init_libc_tail_at_0x108_v4 onExit pl (initLibcCalleeCtx pl) rb0 rb1 sp0 inputs
      phdrAddr phnum entryAddr tdataVaddr tlsIdx phdrBytes tdataBytes oldTp tblFinal
      stackSzBs hwOut sysOut (leBytes64 (execveArgvStrBase inputs)) progOut libcBs1
      hpl (htls stackSzBs _ libcBs1 sysOut) hssp hsp0 hsp_bound hcs1 hrb1_x0'
      hphnum_lt hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
      htls_vaddr htls_filesz htls_memsz htls_align htdata_align htdata_bound htdata_len
      htbl_len htbl3 htbl4 htbl5 htbl_uid htbl_gid htbl_sec
      hstack_len hhwOut hsysOut (AtomSep.Pure.leBytes64_length _) hpOut hlibc1_len
      hlibc1_2 hlibc1_8 hlibc1_30)
  dsimp only [ctx]
  rw [hAb0Eq, ← initLibcSavedSlots_eq_sub rb0]
  rw [show (496 - 400 : Nat) = 96 from rfl]
  sep_cancel

@[fn_spec "__init_libc"]
theorem init_libc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcRustSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp) := by
  rw [hpl.init_libc_sym]
  exact init_libc_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
    phdrBytes tdataBytes oldTp hpl hmemset hmemcpy

/-- Generic `__init_libc` proof parameterized over any `__init_tls` contract, extra precondition
    resources `tlsPreRes`, and post-TLS resource payload `tlsPostRes`. Executes the full V4 setup
    (`0x00 .. 0x108`: `memset`, auxv scan, `__environ`, `__hwcap`, `__sysinfo`, `__libc.{auxv,page_size}`,
    `__progname_full`, `__progname`) while framing `tlsPreRes` untouched, then delegates `+0x108`
    to `InitLibcInternal.init_libc_tail_at_0x108_generic_v4`. -/
theorem init_libc_atom_ok_of_tlsSpec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (tlsPreRes tlsPostRes : SepProp)
    (tlsSpecOf : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → AbiSpec)
    (libcOutOf : List (BitVec 8) → List (BitVec 8))
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (htls_need : ∀ stackSzBs auxBytes libcBs sysinfoBs,
      (tlsSpecOf stackSzBs auxBytes libcBs sysinfoBs).stackNeed = 96)
    (htls : ∀ stackSzBs auxBytes libcBs sysinfoBs,
      AbiCallOk onExit (pl.symAddr "__init_tls") (initLibcRustCtx pl)
        (tlsSpecOf stackSzBs auxBytes libcBs sysinfoBs))
    (hlibc_out : ∀ libcBs : List (BitVec 8),
      libcBs.length = libcAtom.size →
      (libcOutOf libcBs).length = libcAtom.size ∧
      AtomSep.Pure.readSlice (libcOutOf libcBs) 2 2 = AtomSep.Pure.readSlice libcBs 2 2 ∧
      AtomSep.Pure.readSlice (libcOutOf libcBs) 8 8 = AtomSep.Pure.readSlice libcBs 8 8 ∧
      AtomSep.Pure.readSlice (libcOutOf libcBs) 0x30 8 = AtomSep.Pure.readSlice libcBs 0x30 8)
    (hPreEnt : ∀ (rb0 rb1 : MachineRegs) (stackSzBs sysinfoBs libcBs : List (BitVec 8)),
      let sp' := rb0.sp - 0x190#64
      let tblFinal := Pure.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) Pure.initAuxTable
      let auxBytes := tblFinal.flatMap leBytes64
      400 ≤ rb0.sp.toNat →
      rb1.x0 = sp' + 0x60#64 →
      auxBytes.length = 304 →
      (sp' + 0x60#64).toNat + auxBytes.length ≤ 2 ^ 64 →
      word64OfBytesLE auxBytes 0x18 = phdrAddr →
      word64OfBytesLE auxBytes 0x20 = 56#64 →
      word64OfBytesLE auxBytes 0x28 = BitVec.ofNat 64 phnum →
      stackSzBs.length = default_stacksizeAtom.size →
      sysinfoBs.length = sysinfoAtom.size →
      libcBs.length = libcAtom.size →
      (ptsTo (sp' + 0x60#64) .full auxBytes ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp ∗
        tlsPreRes) ⊢
        (tlsSpecOf stackSzBs auxBytes libcBs sysinfoBs).pre
          { rb1 with x30 := pl.atomAddr init_libcAtom.id + 0x10c#64 })
    (hPostEnt : ∀ (rb0 rb1 rv : MachineRegs) (stackSzBs sysinfoBs libcBs : List (BitVec 8)),
      let sp' := rb0.sp - 0x190#64
      let tblFinal := Pure.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) Pure.initAuxTable
      let auxBytes := tblFinal.flatMap leBytes64
      rb1.x0 = sp' + 0x60#64 →
      (tlsSpecOf stackSzBs auxBytes libcBs sysinfoBs).post
          { rb1 with x30 := pl.atomAddr init_libcAtom.id + 0x10c#64 } rv ⊢
        ∃ₛ tp : BitVec 64,
          tpidrOwn .discarded tp ∗
          ptsTo (sp' + 0x60#64) .full auxBytes ∗
          ptsTo (pl.symAddr "__libc") .full (libcOutOf libcBs) ∗
          (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
          ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
          tlsPostRes) :
    AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcRustCtx pl)
      { stackNeed := 496
        pre := fun rb =>
          ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧ rb.x1 = execveArgvStrBase inputs⌝ ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗
          ptsTo tdataVaddr .discarded tdataBytes ∗
          initLibcRustGlobalsInit pl ∗
          tpidrOwn .full oldTp ∗
          tlsPreRes
        post := fun _ _ =>
          tlsPostRes ∗
          LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          initLibcRustGlobalsPost pl sp0 inputs } := by
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only
  let ctx := CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl
  have hctx_eq : initLibcRustCtx pl = ctx := rfl
  rw [hctx_eq]
  have hssp : AbiCallOk onExit (pl.symAddr "__init_ssp") ctx dummyNoopSpec :=
    AbiCallOk.mono_ctx (by dsimp only [ctx]; unfold initLibcCalleeCtx; sep_cancel)
      (init_ssp_sym_ok hpl.init_ssp_sym)
  refine reaches_dup_pers_pure (by sep_cancel)
    (ExecveStackLayout.valid_and_sp (sp := sp0) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)) fun ⟨hv, _⟩ => ?_
  have hsb_496 : StackBelow rb0.sp 496 ⊢ ⌜496 ≤ rb0.sp.toNat⌝ ∗ StackBelow rb0.sp 496 := by
    rw [stackBelow_split_bottom (sp := rb0.sp) (cap := 496) (need := 496) (Nat.le_refl 496)]
    rw [ptsToUninit_zero]; sep_perm
  refine Reaches.mono_pre
    (P' := ⌜496 ≤ rb0.sp.toNat⌝ ∗
      ⌜rb0.x0 = execveEnvpPtr sp0 inputs ∧ rb0.x1 = execveArgvStrBase inputs⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsInit pl ∗ tpidrOwn .full oldTp ∗ tlsPreRes))
    (by
      refine Entails.trans (by sep_perm : _ ⊢
        StackBelow rb0.sp 496 ∗
        (⌜rb0.x0 = execveEnvpPtr sp0 inputs ∧ rb0.x1 = execveArgvStrBase inputs⌝ ∗
          ctx ∗ regsOwn rb0 ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          initLibcRustGlobalsInit pl ∗ tpidrOwn .full oldTp ∗ tlsPreRes)) ?_
      refine Entails.trans (sepConj_mono_left _ hsb_496) ?_
      sep_perm)
    (Reaches.pure_left fun hsp496 => Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hsp_bound : 400 ≤ rb0.sp.toNat := by omega
  have hunpack :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsInit pl ∗ tpidrOwn .full oldTp ∗ tlsPreRes) ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
          ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
          BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
          tpidrOwn .full oldTp ∗ tlsPreRes) := by
    refine Entails.trans (by sep_perm : _ ⊢ initLibcRustGlobalsInit pl ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (unpack_initLibcRustGlobalsInit pl hpl)) ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_mono fun stackSzBs => ?_; sep_cancel
  refine Reaches.mono_pre hunpack (Reaches.exists_left fun stackSzBs =>
    Reaches.pure_left fun hstack_len => ?_)
  let tblFinal := Pure.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) Pure.initAuxTable
  obtain ⟨htbl_len, htbl3, htbl4, htbl5, _, htbl_uid, htbl_gid, htbl_sec⟩ :=
    aux_table_slots_of_valid phdrAddr phnum entryAddr hv
  let libcBs0 := AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
    (leBytes64 (execveAuxvPtr sp0 inputs))
  let libcBs1 := AtomSep.Pure.writeSlice libcBs0 48 (leBytes64 4096#64)
  have hlibc0_len : libcBs0.length = libcAtom.size := by
    dsimp only [libcBs0]
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)]
    exact List.length_replicate
  have hlibc0_2 : AtomSep.Pure.readSlice libcBs0 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs0]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide) (Or.inl (by decide))]; decide
  have hlibc0_8 : AtomSep.Pure.readSlice libcBs0 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcBs0]
    exact AtomSep.Pure.readSlice_writeSlice_same
      (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)
  have hcsz : libcAtom.size = 104 := rfl
  have hlibc1_len : libcBs1.length = libcAtom.size := by
    dsimp only [libcBs1]
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, hlibc0_len, hcsz]; decide), hlibc0_len]
  have hlibc1_2 : AtomSep.Pure.readSlice libcBs1 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs1]
    rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc0_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc1_8 : AtomSep.Pure.readSlice libcBs1 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcBs1]
    rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc0_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc1_30 : AtomSep.Pure.readSlice libcBs1 0x30 8 = leBytes64 4096#64 := by
    dsimp only [libcBs1]
    exact AtomSep.Pure.readSlice_writeSlice_same
      (by rw [AtomSep.Pure.leBytes64_length, hlibc0_len, hcsz]; decide)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        match sym with
        | 10 => pl.symAddr "__libc"
        | 11 => pl.symAddr "__hwcap"
        | 12 => pl.symAddr "__sysinfo"
        | 20 => pl.symAddr "__environ"
        | 21 => Arm64.Obj.pageOf (pl.gotSlot (.sym "__environ" false))
        | 22 => pl.symAddr "__progname_full"
        | 23 => Arm64.Obj.pageOf (pl.gotSlot (.sym "__progname_full" false))
        | 24 => pl.symAddr "__progname"
        | 25 => Arm64.Obj.pageOf (pl.gotSlot (.sym "__progname" false))
        | _ => 0#64
      calls := fun sym ccId spec => sym = 1 ∧ ccId = 7 ∧ spec = memsetV4Spec
      callsInd := fun _ _ _ => False }
  let ab0 : AllocaId → BitVec 64 := fun _ => rb0.sp + ProofLib.V4.L1.intToBv64 (-304)
  have hAb0Eq : ab0 0 = (rb0.sp - 0x190#64) + 0x60#64 := bv_ab0_eq_sp_add_0x60 rb0.sp
  have hAb0Bnd : (ab0 0).toNat + 304 ≤ 2 ^ 64 := by
    rw [hAb0Eq]; exact sp_frame_aux_bound hsp_bound
  let preSetup : SepProp :=
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8)
  let postSetup : BitVec 64 → SepProp := fun x0Val =>
    ⌜x0Val = ab0 0⌝ ∗
    ptsTo (ab0 0) .full (tblFinal.flatMap leBytes64) ∗
    ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
    (∃ₛ hwOut, ⌜hwOut.length = hwcapAtom.size⌝ ∗ ptsTo (pl.symAddr "__hwcap") .full hwOut) ∗
    (∃ₛ sysOut, ⌜sysOut.length = sysinfoAtom.size⌝ ∗ ptsTo (pl.symAddr "__sysinfo") .full sysOut) ∗
    ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
    (∃ₛ progOut, ⌜progOut.length = prognameAtom.size⌝ ∗ ptsTo (pl.symAddr "__progname") .full progOut) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs1
  let Rframe : SepProp :=
    ctx ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
    tpidrOwn .full oldTp ∗ tlsPreRes
  have hSetup :
      Reaches onExit (pl.atomAddr init_libcAtom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗ preSetup)
        (fun pc' =>
          ⌜pc' = pl.atomAddr init_libcAtom.id + 0x108#64 ∧ 400 ≤ rb0.sp.toNat⌝ ∗
          ∃ₛ rb1 : MachineRegs, ∃ₛ x0Val : BitVec 64,
            ⌜rb1.x0 = x0Val ∧
             CalleeSavedPreserved
               { rb0 with sp := rb0.sp - 0x190#64, x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29 }
               rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - 0x190#64) (496 - 400) ∗
            V4.initLibcSavedSlots rb0 ∗ ptsToUninit (rb0.sp - 0x190#64 + 0x28#64) 56 ∗
            postSetup x0Val) := by
    refine V4.init_libc_setup_reaches_v4 pl ctx envCtx rb0 496 preSetup postSetup
      (sepConj_elim_left _ _) hpl.ven_memset hsp0 (Nat.le_refl 496)
      (fun spec ⟨_, _, hEq⟩ => by subst hEq; exact memsetV4Spec_abiCallOk hmemset)
      rfl rfl rfl rfl rfl (by dsimp only [ctx, initLibcCalleeCtx]; sep_cancel)
      rfl rfl (by dsimp only [ctx, initLibcCalleeCtx]; sep_cancel)
      rfl rfl (by dsimp only [ctx, initLibcCalleeCtx]; sep_cancel)
      (fun tp => by
        rw [hx0, hx1]
        exact init_libc_setup_wp_v4 pl envCtx { tlsBase := tp } ab0 sp0 inputs phdrAddr phnum entryAddr
          hv hAb0Bnd ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl)
  have hPreDup :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp ∗ tlsPreRes) ⊢
      ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗ preSetup) ∗ Rframe) := by
    have hDupCtx : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup _)
    have hDupEs : ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ⊢
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr := Entails.of_eq (pers_dup _)
    refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      (regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp ∗ tlsPreRes)) ?_
    refine Entails.trans (sepConj_mono hDupCtx (sepConj_mono_left _ hDupEs)) ?_
    dsimp only [preSetup, Rframe]; sep_perm
  refine Reaches.mono_pre hPreDup (Reaches.bind (Reaches.frame Rframe hSetup) fun pc' => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜pc' = pl.atomAddr init_libcAtom.id + 0x108#64 ∧ 400 ≤ rb0.sp.toNat⌝ ∗ _)
    (Reaches.pure_left fun ⟨hpc', _⟩ => ?_)
  subst hpc'
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun rb1 => Reaches.exists_left fun x0Val => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb1.x0 = x0Val ∧
      CalleeSavedPreserved
        { rb0 with sp := rb0.sp - 0x190#64, x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29 }
        rb1⌝ ∗ _)
    (Reaches.pure_left fun ⟨hrb1_x0, hcs1⟩ => ?_)
  dsimp only [postSetup, Rframe]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜x0Val = ab0 0⌝ ∗ _) (Reaches.pure_left fun hx0Val => ?_)
  have hrb1_x0' : rb1.x0 = (rb0.sp - 0x190#64) + 0x60#64 := by rw [hrb1_x0, hx0Val, hAb0Eq]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.refl _) ?_
  refine Reaches.exists_left fun progOut => Reaches.exists_left fun sysOut => Reaches.exists_left fun hwOut => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜hwOut.length = hwcapAtom.size⌝ ∗ ⌜sysOut.length = sysinfoAtom.size⌝ ∗
    ⌜progOut.length = prognameAtom.size⌝ ∗ _)
    (Reaches.pure_left fun hhwOut => Reaches.pure_left fun hsysOut => Reaches.pure_left fun hpOut => ?_)
  have haux_len : (tblFinal.flatMap leBytes64).length = 304 := by
    rw [flatMap_leBytes64_length, htbl_len]; rfl
  have haux_bnd : ((rb0.sp - 0x190#64) + 0x60#64).toNat + (tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [haux_len]; exact sp_frame_aux_bound hsp_bound
  have hw24 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x18 = phdrAddr := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 3) = phdrAddr
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 3 (by rw [htbl_len]; decide), htbl3]
  have hw32 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x20 = 56#64 := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 4) = 56#64
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 4 (by rw [htbl_len]; decide), htbl4]
  have hw40 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 phnum := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 5) = BitVec.ofNat 64 phnum
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 5 (by rw [htbl_len]; decide), htbl5]
  obtain ⟨hlo_len, hlo2, hlo8, hlo30⟩ := hlibc_out libcBs1 hlibc1_len
  rw [hlibc1_2] at hlo2; rw [hlibc1_8] at hlo8; rw [hlibc1_30] at hlo30
  refine Reaches.mono_pre ?_
    (init_libc_tail_at_0x108_generic_v4 onExit pl (initLibcCalleeCtx pl) rb0 rb1 sp0 inputs
      phdrAddr phnum entryAddr tdataVaddr phdrBytes tdataBytes oldTp tblFinal
      stackSzBs hwOut sysOut (leBytes64 (execveArgvStrBase inputs)) progOut libcBs1 (libcOutOf libcBs1)
      (tlsSpecOf stackSzBs (tblFinal.flatMap leBytes64) libcBs1 sysOut) tlsPreRes tlsPostRes
      hpl (htls_need stackSzBs _ libcBs1 sysOut) (htls stackSzBs _ libcBs1 sysOut) hssp
      hsp0 hsp_bound hcs1 htbl_len htbl_uid htbl_gid htbl_sec
      hhwOut hsysOut (AtomSep.Pure.leBytes64_length _) hpOut
      hlo_len hlo2 hlo8 hlo30
      (hPreEnt rb0 rb1 stackSzBs sysOut libcBs1 hsp_bound hrb1_x0' haux_len haux_bnd
        hw24 hw32 hw40 hstack_len hsysOut hlibc1_len)
      (fun rv => hPostEnt rb0 rb1 rv stackSzBs sysOut libcBs1 hrb1_x0'))
  dsimp only [ctx]
  rw [hAb0Eq, ← initLibcSavedSlots_eq_sub rb0]
  rw [show (496 - 400 : Nat) = 96 from rfl]
  sep_cancel

end VerifiedLibraries.MuslRust

end
