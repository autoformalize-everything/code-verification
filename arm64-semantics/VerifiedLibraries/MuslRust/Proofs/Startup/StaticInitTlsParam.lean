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
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitTp
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsTail
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsParamTail
import VerifiedLibraries.MuslRust.Proofs.V4.StaticInitTlsV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

/-!
# Parameterized MuslRust `static_init_tls` Proofs (`VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsParam`)

Completes the V4 phdr-scan loop (`Blocks 0..12`) and composes with `StaticInitTlsV4` and
`StaticInitTlsParamTail` to prove all three parameterized `__init_tls` contracts:
1. Small `PT_TLS` fast path (`totSize ≤ 336`, `builtin_tls`):
   `static_init_tls_small_param_ok_of_ctx` / `static_init_tls_small_param_sym_ok`.
2. Large `PT_TLS` `SYS_mmap` slow path (`totSize > 336`), bounded VA/RAM:
   `static_init_tls_mmap_bounded_ok_of_ctx` / `static_init_tls_mmap_bounded_sym_ok`.
3. Large `PT_TLS` `SYS_mmap` slow path (`totSize > 336`), `.oomAllowed`:
   `static_init_tls_mmap_oom_ok_of_ctx` / `static_init_tls_mmap_oom_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open StaticInitTlsInternal

private theorem bv_page_lo12_add (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have h := AtomSep.Pure.pageOf_add_lo12Of x
  simpa [Arm64.Obj.pageOf, Arm64.Obj.lo12Of] using h

private theorem readSlice4_eq_leBytes32_word32 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 4 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 4 = leBytes32 (word32OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes32_word32OfBytesLE hbnd).symm

private theorem phdr_cur_next_addr (phdrAddr : BitVec 64) (idx : Nat) :
    (phdrAddr + BitVec.ofNat 64 (56 * idx)) + 56#64 = phdrAddr + BitVec.ofNat 64 (56 * (idx + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (56 * idx) + BitVec.ofNat 64 56 = BitVec.ofNat 64 (56 * (idx + 1))
  rw [ofNat64_add, Nat.mul_succ]

private theorem tls_cond_step_ne {tlsIdx idx : Nat} {a b : BitVec 64} (hne : idx ≠ tlsIdx) :
    (if tlsIdx < idx then a else b) = (if tlsIdx < idx + 1 then a else b) := by
  by_cases hlt : tlsIdx < idx
  · have hlt' : tlsIdx < idx + 1 := by omega
    simp only [hlt, hlt', ↓reduceIte]
  · have hlt' : ¬ (tlsIdx < idx + 1) := by omega
    simp only [hlt, hlt', ↓reduceIte]

/-- Parameterized V4 phdr-scan loop at Block `5` of `init_tls_setup_split_l2`. -/
private theorem phdr_scan_loop_split_v4
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (auxAddr phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (libcBs : List (BitVec 8))
    (post : List Val → SepProp)
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (haux_len : 48 ≤ auxBytes.length)
    (haux_nw : auxAddr.toNat + auxBytes.length ≤ 2 ^ 64)
    (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (hstack_nw : (pl.symAddr "__default_stacksize").toNat + default_stacksizeAtom.size ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (hphdr6 : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx))
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align)
    (halign : Pure.IsTlsAlign align)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hPost :
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSizeBV := Pure.tlsTotalSize tdataVaddr memsz align
      let totSize := totSizeBV.toNat
      let retVals : List Val := if totSize ≤ Pure.builtinTlsBytes then [] else [.int .w64 totSizeBV]
      (ptsTo auxAddr auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        (∃ₛ stackSzOut,
          ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
        ptsTo (pl.atomAddr main_tlsAtomId) .full
          (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
        ptsTo (pl.symAddr "__libc") .full
          (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)) ⊢
        post retVals) :
    let oAux : Origin := ⟨.immut auxDq, ⟨auxAddr, auxBytes.length⟩⟩
    let oPhdr : Origin := ⟨.immut phdrDq, ⟨phdrAddr, phdrBytes.length⟩⟩
    let oStack : Origin := ⟨.mut, ⟨pl.symAddr "__default_stacksize", default_stacksizeAtom.size⟩⟩
    let Rfix : SepProp :=
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs
    ∀ (rem idx : Nat) (stackSzCur : List (BitVec 8)),
      idx + rem = phnum.toNat →
      stackSzCur.length = default_stacksizeAtom.size →
      (Shallow.interp (L := arm64V4Arch.logic) (memState3 oAux auxBytes oPhdr phdrBytes oStack stackSzCur) ∗ Rfix) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab post (fun _ => ⌜False⌝) onExit 5
          [.int .w64 auxAddr,
           .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * idx)),
           .int .w64 0#64,
           .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 0#64,
           .int .w64 (if tlsIdx < idx then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64),
           .int .w64 (pl.symAddr "__default_stacksize"),
           .int .w64 phdrAddr,
           .int .w64 0x6474e551#64,
           .int .w64 0x800000#64] := by
  intro oAux oPhdr oStack Rfix rem
  have hPhdrNw : oPhdr.ext.NoWrap := by dsimp only [oPhdr, Extent.NoWrap]; omega
  have hMkWs : ∀ (stackSzCur : List (BitVec 8)), stackSzCur.length = default_stacksizeAtom.size →
      (memState3 oAux auxBytes oPhdr phdrBytes oStack stackSzCur).WellSized := fun stackSzCur hLen => by
    intro i o h
    match i with
    | 0 => simp [memState3, memStateOfEntries] at h; subst h; rfl
    | 1 => simp [memState3, memStateOfEntries] at h; subst h; rfl
    | 2 => simp [memState3, memStateOfEntries] at h; subst h; exact hLen
    | _ + 3 => simp [memState3, memStateOfEntries] at h
  induction rem with
  | zero =>
      intro idx stackSzCur hsum hstack_len
      have hidx_eq : idx = phnum.toNat := by omega
      have htls_seen : tlsIdx < idx := by omega
      wp_erased_enter
      wp_erased_pure
      wp_erased_split hZero
      rotate_left
      · exfalso; exact absurd hZero (by decide)
      simp only [htls_seen, ↓reduceIte]
      have hTail := static_init_tls_setup_param_at_blk13 pl envCtx cfg ab onExit
        phdrAddr phnum tdataVaddr tlsIdx filesz memsz align phdrDq phdrBytes libcBs
        (ptsTo auxAddr auxDq auxBytes ∗
          (∃ₛ stackSzOut,
            ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut))
        post
        hMainTls hLibc hphdr_pos hphdr_len hphdr_bound htls_lt
        htls_vaddr htls_filesz htls_memsz htls_align halign hlibc_len
        (Entails.trans (by sep_perm) hPost)
      refine Entails.trans ?_ hTail
      have hInterp :
          Shallow.interp (L := arm64V4Arch.logic) (memState3 oAux auxBytes oPhdr phdrBytes oStack stackSzCur) =
            (ptsTo auxAddr auxDq auxBytes ∗
             ptsTo phdrAddr phdrDq phdrBytes ∗
             ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ emp) := rfl
      rw [hInterp]
      refine Entails.trans
        (Q := ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
          (ptsTo phdrAddr phdrDq phdrBytes ∗ Rfix ∗ ptsTo auxAddr auxDq auxBytes))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (pack_stacksize_out pl stackSzCur hstack_len)) ?_
      dsimp only [Rfix]; sep_perm
  | succ rem' ih =>
      intro idx stackSzCur hsum hstack_len
      have hidx_lt : idx < phnum.toNat := by omega
      have hrem_ne : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 :=
        ofNat64_succ_ne_zero (by have := phnum.isLt; omega)
      have hLatch : ∀ (stackSzNext : List (BitVec 8)),
          stackSzNext.length = default_stacksizeAtom.size →
          (Shallow.interp (L := arm64V4Arch.logic) (memState3 oAux auxBytes oPhdr phdrBytes oStack stackSzNext) ∗ Rfix) ⊢
            wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab post (fun _ => ⌜False⌝) onExit 4
              [.int .w64 auxAddr,
               .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * idx)),
               .int .w64 0#64,
               .int .w64 (BitVec.ofNat 64 (rem' + 1)),
               .int .w64 0#64,
               .int .w64 (if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64),
               .int .w64 (pl.symAddr "__default_stacksize"),
               .int .w64 phdrAddr,
               .int .w64 0x6474e551#64,
               .int .w64 0x800000#64] := by
        intro stackSzNext hstackNext_len
        let stNext := memState3 oAux auxBytes oPhdr phdrBytes oStack stackSzNext
        have hWsNext : stNext.WellSized := hMkWs stackSzNext hstackNext_len
        wp_erased_enter
        wp_erased_pure
        refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oAux) (off := 0x20)
          rfl haux_nw hWsNext
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oAux])
          (by dsimp only [oAux, MemW.bytes]; omega) ?_
        have hLd32 : stNext.loadVal .w64 ⟨0, 0x20, 8⟩ = .int .w64 56#64 := by
          change Val.decodeLE .w64 (AtomSep.Pure.readSlice auxBytes 0x20 8) = _
          rw [readSlice8_eq_leBytes64_word64 (by omega), haux32, val_decodeLE_w64]
        rw [hLd32]
        wp_erased_pure
        dsimp only [wpOps]
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ofNat64_succ_sub_one, phdr_cur_next_addr]
        exact ih (idx + 1) stackSzNext (by omega) hstackNext_len
      let stCur := memState3 oAux auxBytes oPhdr phdrBytes oStack stackSzCur
      have hWsCur : stCur.WellSized := hMkWs stackSzCur hstack_len
      wp_erased_enter
      wp_erased_pure
      wp_erased_split hZero
      · exact False.elim (hrem_ne (beq_iff_eq.mp hZero))
      wp_erased_enter
      let ptype : BitVec 32 := word32OfBytesLE phdrBytes (56 * idx)
      refine wpOps_cons_load_shallow_off_erased (oid := 1) (o := oPhdr) (off := 56 * idx)
        rfl hPhdrNw hWsCur rfl (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
      have hLdPtype : stCur.loadVal .w32 ⟨1, 56 * idx, 4⟩ = .int .w32 ptype := by
        change Val.decodeLE .w32 (AtomSep.Pure.readSlice phdrBytes (56 * idx) 4) = _
        rw [readSlice4_eq_leBytes32_word32 (by omega), val_decodeLE_w32]
      rw [hLdPtype]
      wp_erased_pure
      wp_erased_split hEq6
      · have hEq6' : ptype = 6#32 := beq_iff_eq.mp hEq6
        have hne_tls : idx ≠ tlsIdx := by
          intro heq
          have h7 : ptype = 7#32 := (htls_iff idx hidx_lt).mpr heq
          rw [hEq6'] at h7; exact absurd h7 (by decide)
        have hpvaddr : word64OfBytesLE phdrBytes (56 * idx + 0x10) = phdrAddr :=
          hphdr6 idx hidx_lt hEq6'
        wp_erased_enter
        wp_erased_pure
        refine wpOps_cons_load_shallow_off_erased (oid := 1) (o := oPhdr) (off := 56 * idx + 0x10)
          rfl hPhdrNw hWsCur
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
            BitVec.add_assoc, ofNat64_add])
          (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
        have hLdPvaddr : stCur.loadVal .w64 ⟨1, 56 * idx + 0x10, 8⟩ = .int .w64 phdrAddr := by
          change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * idx + 0x10) 8) = _
          rw [readSlice8_eq_leBytes64_word64 (by omega), hpvaddr, val_decodeLE_w64]
        rw [hLdPvaddr]
        wp_erased_pure
        dsimp only [wpOps]
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          BitVec.sub_self, tls_cond_step_ne hne_tls]
        exact hLatch stackSzCur hstack_len
      · wp_erased_enter
        wp_erased_pure
        wp_erased_split hNe2
        · wp_erased_enter
          wp_erased_pure
          wp_erased_split hNe7
          · have hne7' : ptype ≠ 7#32 := by
              rw [StaticInitTlsInternal.truncate32_zeroExtend64] at hNe7
              exact bne_iff_ne.mp hNe7
            have hne_tls : idx ≠ tlsIdx := by
              intro heq; exact hne7' ((htls_iff idx hidx_lt).mpr heq)
            wp_erased_enter
            wp_erased_pure
            wp_erased_split hNeStack
            · simp only [tls_cond_step_ne hne_tls]
              exact hLatch stackSzCur hstack_len
            · wp_erased_enter
              wp_erased_pure
              let pmemsz : BitVec 64 := word64OfBytesLE phdrBytes (56 * idx + 0x28)
              let curSz : BitVec 32 := word32OfBytesLE stackSzCur 0
              have hszBnd : 4 ≤ stackSzCur.length := by rw [hstack_len]; decide
              refine wpOps_cons_load_shallow_off_erased (oid := 1) (o := oPhdr) (off := 56 * idx + 0x28)
                rfl hPhdrNw hWsCur
                (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oPhdr,
                  BitVec.add_assoc, ofNat64_add])
                (by dsimp only [oPhdr, MemW.bytes]; omega) ?_
              have hLdPmemsz : stCur.loadVal .w64 ⟨1, 56 * idx + 0x28, 8⟩ = .int .w64 pmemsz := by
                change Val.decodeLE .w64 (AtomSep.Pure.readSlice phdrBytes (56 * idx + 0x28) 8) = _
                rw [readSlice8_eq_leBytes64_word64 (by omega), val_decodeLE_w64]
              rw [hLdPmemsz]
              refine wpOps_cons_load_shallow_off_erased (oid := 2) (o := oStack) (off := 0)
                rfl hstack_nw hWsCur
                (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.getD_some, Val.as64, oStack, BitVec.add_zero])
                (by dsimp only [oStack, MemW.bytes, default_stacksizeAtom]; decide) ?_
              have hLdCurSz : stCur.loadVal .w32 ⟨2, 0, 4⟩ = .int .w32 curSz := by
                change Val.decodeLE .w32 (AtomSep.Pure.readSlice stackSzCur 0 4) = _
                rw [readSlice4_eq_leBytes32_word32 (by omega), val_decodeLE_w32]
              rw [hLdCurSz]
              wp_erased_pure
              wp_erased_split hLeCur
              · simp only [tls_cond_step_ne hne_tls]
                exact hLatch stackSzCur hstack_len
              · wp_erased_enter
                wp_erased_pure
                let newVal : BitVec 32 :=
                  (if pmemsz.ule 0x800000#64 then pmemsz else 0x800000#64).truncate 32
                refine wpOps_cons_store_shallow_off_erased (oid := 2) (o := oStack) (off := 0)
                  rfl rfl hstack_nw hWsCur
                  (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.getD_some, Val.as64, oStack, BitVec.add_zero])
                  (by dsimp only [oStack, MemW.bytes, default_stacksizeAtom]; decide) ?_
                let stackSzNext := AtomSep.Pure.writeSlice stackSzCur 0 (leBytes32 newVal)
                have hNextLen : stackSzNext.length = default_stacksizeAtom.size := by
                  dsimp only [stackSzNext]
                  rw [AtomSep.Pure.writeSlice_length
                    (by rw [AtomSep.Pure.leBytes32_length]; omega)]
                  exact hstack_len
                dsimp only [wpOps]
                refine wpTerm_br_erased (A := arm64V4Arch) ?_
                simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                  tls_cond_step_ne hne_tls]
                have hStNextEq :
                    Shallow.interp (L := arm64V4Arch.logic)
                      (stCur.storeVal .w32 ⟨2, 0, 4⟩ (.int .w32 newVal)) =
                    Shallow.interp (L := arm64V4Arch.logic)
                      (memState3 oAux auxBytes oPhdr phdrBytes oStack stackSzNext) := rfl
                change (Shallow.interp (L := arm64V4Arch.logic)
                  (stCur.storeVal .w32 ⟨2, 0, 4⟩ (.int .w32 newVal)) ∗ Rfix) ⊢ _
                rw [hStNextEq]
                exact hLatch stackSzNext hNextLen
          · have heq_tls : idx = tlsIdx := by
              rw [StaticInitTlsInternal.truncate32_zeroExtend64] at hNe7
              exact (htls_iff idx hidx_lt).mp (bne_eq_false_iff_eq.mp hNe7)
            wp_erased_enter
            wp_erased_pure
            dsimp only [wpOps]
            refine wpTerm_br_erased (A := arm64V4Arch) ?_
            have hLtSelf : tlsIdx < tlsIdx + 1 := Nat.lt_succ_self tlsIdx
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              BitVec.zero_or, heq_tls]
            rw [← heq_tls]
            have hLatch' := hLatch stackSzCur hstack_len
            simp only [heq_tls, hLtSelf, ↓reduceIte] at hLatch'
            rw [← heq_tls] at hLatch'
            exact hLatch'
        · have hne_tls : idx ≠ tlsIdx := by
            rw [StaticInitTlsInternal.truncate32_zeroExtend64] at hNe2
            intro heq
            have h7 : ptype = 7#32 := (htls_iff idx hidx_lt).mpr heq
            rw [bne_eq_false_iff_eq.mp hNe2] at h7; exact absurd h7 (by decide)
          wp_erased_enter
          wp_erased_pure
          wp_erased_split hDynZ
          · simp only [tls_cond_step_ne hne_tls]
            exact hLatch stackSzCur hstack_len
          · exfalso; exact absurd hDynZ (by decide)

/-- Full V4 WP proof for `init_tls_setup_split_l2` (Block `0` → `phdr_scan_loop_split_v4` →
    Block `19` or Block `16`). -/
private theorem init_tls_setup_split_wp_v4
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (auxAddr phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (post : List Val → SepProp)
    (hStackSz : envCtx.symAddr 2 = pl.symAddr "__default_stacksize")
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hDyn : envCtx.symAddr 6 = pl.symAddr "_DYNAMIC")
    (hDynZero : pl.symAddr "_DYNAMIC" = 0#64)
    (haux_len : 48 ≤ auxBytes.length)
    (haux24 : word64OfBytesLE auxBytes 0x18 = phdrAddr)
    (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (haux40 : word64OfBytesLE auxBytes 0x28 = phnum)
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (hphdr6 : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx))
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align)
    (halign : Pure.IsTlsAlign align)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hPost :
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSizeBV := Pure.tlsTotalSize tdataVaddr memsz align
      let totSize := totSizeBV.toNat
      let retVals : List Val := if totSize ≤ Pure.builtinTlsBytes then [] else [.int .w64 totSizeBV]
      (ptsTo auxAddr auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        (∃ₛ stackSzOut,
          ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
        ptsTo (pl.atomAddr main_tlsAtomId) .full
          (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
        ptsTo (pl.symAddr "__libc") .full
          (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)) ⊢
        post retVals) :
    (ptsTo auxAddr auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab post (fun _ => ⌜False⌝) onExit 0
        [.int .w64 auxAddr] := by
  let Rfix : SepProp :=
    ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs
  refine Entails.trans
    (Q := (⌜auxAddr.toNat + auxBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo auxAddr auxDq auxBytes) ∗
      (⌜(pl.symAddr "__default_stacksize").toNat + stackSzBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs) ∗
      (ptsTo phdrAddr phdrDq phdrBytes ∗ Rfix))
    (Entails.trans (by dsimp only [Rfix]; sep_perm)
      (sepConj_mono (shallow_ptsTo_noWrap _ _ _)
        (sepConj_mono (shallow_ptsTo_noWrap _ _ _) (Entails.refl _)))) ?_
  refine Entails.trans
    (Q := ⌜auxAddr.toNat + auxBytes.length ≤ 2 ^ 64⌝ ∗
      ⌜(pl.symAddr "__default_stacksize").toNat + stackSzBs.length ≤ 2 ^ 64⌝ ∗
      ((ptsTo auxAddr auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗ emp) ∗ Rfix))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun haux_nw => pure_sepConj_elim_left fun hstack_nw0 => ?_
  have hstack_nw : (pl.symAddr "__default_stacksize").toNat + default_stacksizeAtom.size ≤ 2 ^ 64 := by
    rw [← hstack_len]; exact hstack_nw0
  let oAux : Origin := ⟨.immut auxDq, ⟨auxAddr, auxBytes.length⟩⟩
  let oPhdr : Origin := ⟨.immut phdrDq, ⟨phdrAddr, phdrBytes.length⟩⟩
  let oStack : Origin := ⟨.mut, ⟨pl.symAddr "__default_stacksize", default_stacksizeAtom.size⟩⟩
  let st0 : MemState := memState3 oAux auxBytes oPhdr phdrBytes oStack stackSzBs
  have hWs0 : st0.WellSized := by
    intro i o h
    match i with
    | 0 => simp [st0, memState3, memStateOfEntries] at h; subst h; rfl
    | 1 => simp [st0, memState3, memStateOfEntries] at h; subst h; rfl
    | 2 => simp [st0, memState3, memStateOfEntries] at h; subst h; exact hstack_len
    | _ + 3 => simp [st0, memState3, memStateOfEntries] at h
  change (Shallow.interp (L := arm64V4Arch.logic) st0 ∗ Rfix) ⊢ _
  wp_erased_enter
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oAux) (off := 0x18)
    rfl haux_nw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oAux])
    (by dsimp only [oAux, MemW.bytes]; omega) ?_
  have hLd24 : st0.loadVal .w64 ⟨0, 0x18, 8⟩ = .int .w64 phdrAddr := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice auxBytes 0x18 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), haux24, val_decodeLE_w64]
  rw [hLd24]
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (o := oAux) (off := 0x28)
    rfl haux_nw hWs0
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, oAux])
    (by dsimp only [oAux, MemW.bytes]; omega) ?_
  have hLd40 : st0.loadVal .w64 ⟨0, 0x28, 8⟩ = .int .w64 phnum := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice auxBytes 0x28 8) = _
    rw [readSlice8_eq_leBytes64_word64 (by omega), haux40, val_decodeLE_w64]
  rw [hLd40]
  dsimp only [wpOps]
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  have hA2 : arm64V4Arch.symAddr envCtx 2 = pl.symAddr "__default_stacksize" := hStackSz
  have hA6 : arm64V4Arch.symAddr envCtx 6 = 0#64 := by
    change envCtx.symAddr 6 = 0#64; rw [hDyn, hDynZero]
  have hGnuStack : (bvInsertBits 16 16 0x0000e551#32 0x00006474#32).zeroExtend 64 = 0x6474e551#64 := by
    decide
  have hPhnumEq : BitVec.ofNat 64 phnum.toNat = phnum := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hTlsNotLt0 : ¬ (tlsIdx < 0) := Nat.not_lt_zero tlsIdx
  have hPhdr0 : phdrAddr + BitVec.ofNat 64 (56 * 0) = phdrAddr := by simp
  have hLoop := phdr_scan_loop_split_v4 pl envCtx cfg ab onExit
    auxAddr phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes libcBs post
    hMainTls hLibc haux_len haux_nw haux32
    hphdr_pos hphdr_len hphdr_bound hstack_nw htls_lt hphdr6 htls_iff
    htls_vaddr htls_filesz htls_memsz htls_align halign hlibc_len hPost
    phnum.toNat 0 stackSzBs (Nat.zero_add _) hstack_len
  simp only [hPhdr0, hPhnumEq, hTlsNotLt0, ↓reduceIte] at hLoop
  simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    hA2, hA6, hGnuStack, bv_page_lo12_add]
  exact hLoop

private theorem stackBelow_96_check (sp : BitVec 64) :
    StackBelow sp 96 ⊢ ⌜16 ≤ sp.toNat⌝ ∗ StackBelow sp 96 := by
  refine Entails.trans (stackBelow_alloc (sp := sp) (cap := 96) (frame := 16) (by decide)) ?_
  refine pure_sepConj_elim_left fun h16 => pure_sepConj_intro_left h16 ?_
  exact Entails.of_eq (by simpa using stackBelow_free_uninit (sp := sp) (rem := 80) h16)

public section

/-! ## Parameterized Small `PT_TLS` (`totSize ≤ 336`, `builtin_tls` Fast Path) -/

/-- Parameterized small-`PT_TLS` `static_init_tls` proof over persistent `ctx` and callee specs. -/
theorem static_init_tls_small_param_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx
        (copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          filesz modSize align modOff totSize Pure.builtinTlsBytes
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx
        (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsSmallParamSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [staticInitTlsSmallParamSpec]
  refine Reaches.mono_pre
    (P' := ⌜48 ≤ auxBytes.length ∧
        rb0.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
        word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
        word64OfBytesLE auxBytes 0x20 = 56#64 ∧
        word64OfBytesLE auxBytes 0x28 = phnum ∧
        0 < phdrAddr.toNat ∧
        phdrBytes.length = 56 * phnum.toNat ∧
        phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
        tlsIdx < phnum.toNat ∧
        (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
          word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
        (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
        Pure.IsTlsAlign align ∧
        filesz ≤ memsz ∧
        memsz + 3 * align + 0x100 < 2 ^ 64 ∧
        (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ Pure.builtinTlsBytes ∧
        tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
        tdataBytes.length = filesz ∧
        pl.symAddr "_DYNAMIC" = 0#64 ∧
        pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
        (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
        stackSzBs.length = default_stacksizeAtom.size ∧
        libcBs.length = libcAtom.size ∧
        sysinfoBs.length = sysinfoAtom.size⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        tpidrOwn .full oldTp))
    (by sep_perm)
    (Reaches.pure_left fun ⟨haux_len, _haux_nw, haux24, haux32, haux40,
        hphdr_pos, hphdr_len, hphdr_bound, htls_lt, hphdr6, htls_iff,
        htls_vaddr, htls_filesz, htls_memsz, htls_align,
        halign, hfilesz_le, hnoWrap, htot_le, htdata_bound, htdata_len,
        hdyn_zero, hmain_ne, hbuiltin_bound, hstack_len, hlibc_len, hsys_len⟩ => ?_)
  let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
  let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
  let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
  have ⟨hmodSize_ge, _⟩ := Pure.tlsModuleSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign (by omega)
  have ⟨htot_ge, _⟩ := Pure.tlsTotalSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign hnoWrap
  have hMainBss : BssDataAtomInit main_tlsAtom pl ⊢
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) :=
    Entails.of_eq rfl
  have hBuiltinBss : BssDataAtomInit builtin_tlsAtom pl ⊢
      ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) :=
    Entails.of_eq rfl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s == 2 then pl.symAddr "__default_stacksize"
        else if s == 3 then pl.atomAddr main_tlsAtomId
        else if s == 4 then pl.symAddr "__libc"
        else if s == 5 then pl.atomAddr builtin_tlsAtomId
        else if s == 6 then pl.symAddr "_DYNAMIC"
        else if s == 7 then Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true))
        else 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let setupPre : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs
  let setupPost : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)
  let Rframe : SepProp :=
    ctx ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
    tpidrOwn .full oldTp
  have hSetup :=
    Reaches.frame (R := Rframe)
      (init_tls_setup_split_reaches_v4 (onExit := onExit) pl ctx envCtx rb0 96
        setupPre setupPost (fun _ => ⌜False⌝)
        hcode hgot rfl rfl rfl rfl rfl hsp0 (by decide)
        (fun tp ab => by
          dsimp only [setupPre, setupPost, wpFnTerm]
          exact init_tls_setup_split_wp_v4 pl envCtx { tlsBase := tp } ab (fun out _ => onExit out)
            rb0.x0 phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
            auxDq auxBytes phdrDq phdrBytes stackSzBs libcBs
            (fun rets => match rets with | [] => |==> setupPost | [.int .w64 _] => |==> ⌜False⌝ | _ => ⌜False⌝)
            rfl rfl rfl rfl hdyn_zero haux_len haux24 haux32 haux40
            hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
            htls_vaddr htls_filesz htls_memsz htls_align halign hstack_len hlibc_len
            (by
              simp only [show (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ Pure.builtinTlsBytes from htot_le,
                ↓reduceIte]
              exact bupd_intro _)))
  refine Reaches.mono_pre
    (P' := ⌜16 ≤ rb0.sp.toNat⌝ ∗ ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗ setupPre) ∗ Rframe))
    (by
      have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      refine Entails.trans
        (Q := (ctx ∗ ctx) ∗ StackBelow rb0.sp 96 ∗
          BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
          (regsOwn rb0 ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp))
        (Entails.trans (by sep_perm) (sepConj_mono_left _ hDup)) ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono (stackBelow_96_check rb0.sp)
          (sepConj_mono hMainBss (sepConj_mono_left _ hBuiltinBss)))) ?_
      dsimp only [setupPre, Rframe]
      sep_perm)
    (Reaches.pure_left fun hSp16 => ?_)
  refine Reaches.bind hSetup fun pc1 => ?_
  have hDropRight :
      ((∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ((⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ setupPost) ∨ₛ
           (⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗ ⌜False⌝))) ∗ Rframe) ⊢
      (∃ₛ rb1 : MachineRegs,
        ⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗
        ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          setupPost ∗
          ptsTo tdataVaddr tdataDq tdataBytes ∗
          ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
          ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
          tpidrOwn .full oldTp)) := by
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb1 => Entails.trans ?_ (sepExists_intro _ rb1)
    have hOr : ((⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ setupPost) ∨ₛ
        (⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗ ⌜False⌝)) ⊢
        (⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ setupPost) :=
      sepOr_elim (Entails.refl _) (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
    refine Entails.trans (sepConj_mono_left Rframe
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hOr))))) ?_
    dsimp only [Rframe]; sep_perm
  refine Reaches.mono_pre hDropRight (Reaches.exists_left fun rb1 =>
    Reaches.pure_left fun hPc1 => Reaches.pure_left fun hCs1 => ?_)
  subst hPc1
  let libcSetup := staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs
  let copySpec := copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
    filesz modSize align modOff totSize Pure.builtinTlsBytes
    .full tdataDq .full tdataBytes libcSetup
  let mem := pl.atomAddr builtin_tlsAtom.id
  let initTpSpec' := initTpSpec pl oldTp (copyTlsTdBsParam totSize mem)
    libcSetup sysinfoDq sysinfoBs
  let td := Pure.copyTlsTd align mem
  let tp := Pure.copyTlsTp align mem
  let Rcopy : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  let Rinit : MachineRegs → SepProp := fun rb2 =>
    ⌜rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)
  let Rpost : SepProp :=
    ⌜tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧ tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs
  have hLibcSlices := staticInitTlsLibcSetupParam_slices (pl.atomAddr main_tlsAtom.id) totSize align hlibc_len
  have hLibcSetupLen := staticInitTlsLibcSetupParam_length (pl.atomAddr main_tlsAtom.id) totSize align hlibc_len
  have hTail := init_tls_tail_reaches_v4 (onExit := onExit) pl ctx rb0 rb1 96
    copySpec initTpSpec' Rcopy Rinit Rpost
    hcode hsp0 hSp16 (by decide) (by dsimp [copySpec, copyTlsParamSpec]; decide)
    (by dsimp [initTpSpec', initTpSpec]; decide) hCs1
    (hcopy libcSetup)
    (hinit_tp (copyTlsTdBsParam totSize mem) libcSetup)
    (fun rb2 => by
      dsimp only [copySpec, copyTlsParamSpec, initTpSpec', initTpSpec, Rcopy, Rinit]
      refine Entails.trans
        (Q := ⌜rb2.x0 = td ∧ td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
            tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
            tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          (ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
           ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
           ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
           ptsTo tdataVaddr tdataDq tdataBytes ∗
           ptsTo (pl.symAddr "__libc") .full libcSetup ∗
           ptsTo rb0.x0 auxDq auxBytes ∗
           ptsTo phdrAddr phdrDq phdrBytes ∗
           (∃ₛ stackSzOut,
             ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
             ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
           ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
           tpidrOwn .full oldTp))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hrb2, htd_bnd, htp_eq, htp_al, htp_8, htp_nw⟩ => ?_
      refine Entails.trans
        (Q := ((ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
            ptsTo (pl.symAddr "__libc") .full libcSetup ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp) ∗
          (ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut))) ∗
          ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine sepConj_mono ?_ ?_
      · refine pure_sepConj_intro_left
          ⟨by rw [hrb2]; exact htd_bnd, copyTlsTdBsParam_length totSize mem, hLibcSetupLen, hsys_len⟩ ?_
        rw [hrb2]; exact Entails.refl _
      · exact pure_sepConj_intro_left ⟨hrb2, htp_eq, htp_al, htp_8, htp_nw⟩ (Entails.refl _))
    (fun rb2 rb3 => by
      dsimp only [initTpSpec', initTpSpec, Rinit, Rpost]
      refine Entails.trans
        (Q := ⌜rb3.x0 = 0#64⌝ ∗
          ⌜rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
            tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          (tpidrOwn .discarded (rb2.x0 + 0xc8#64) ∗
            ErrnoOwn ∗
            ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcSetup 0 [1#8]) ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hx0 =>
        pure_sepConj_elim_left fun ⟨hrb2, htp_eq, htp_al, htp_8, htp_nw⟩ => ?_
      rw [hrb2, ← htp_eq]
      refine pure_sepConj_intro_left hx0 (pure_sepConj_intro_left ⟨htp_al, htp_8, htp_nw⟩ ?_)
      rw [staticInitTlsLibcOutParam_def]
      sep_perm)
  refine Reaches.mono_pre ?_ hTail
  dsimp only [setupPost, copySpec, copyTlsParamSpec, Rcopy]
  refine Entails.trans
    (Q := (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
          ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
          ptsTo tdataVaddr tdataDq tdataBytes ∗
          ptsTo (pl.symAddr "__libc") .full libcSetup) ∗
        (ptsTo rb0.x0 auxDq auxBytes ∗
          ptsTo phdrAddr phdrDq phdrBytes ∗
          (∃ₛ stackSzOut,
            ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
          ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
          tpidrOwn .full oldTp)))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ ?_))))
  exact pure_sepConj_intro_left
    ⟨hbuiltin_bound, halign, Nat.le_trans hfilesz_le hmodSize_ge, htot_ge, htot_le,
      (Pure.tlsTotalSize tdataVaddr memsz align).isLt, hmain_ne, htdata_bound, htdata_len,
      hLibcSetupLen, hLibcSlices.1, hLibcSlices.2.1, hLibcSlices.2.2⟩
    (Entails.refl _)

/-- Symbol-level parameterized small-`PT_TLS` `__init_tls` contract (`totSize ≤ 336`). -/
theorem static_init_tls_small_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsSmallParamSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_small_param_ok_of_ctx onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode_init hgot
  · intro libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_param_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr
      filesz (Pure.tlsModuleSize tdataVaddr memsz align).toNat align
      (Pure.tlsModuleOffset tdataVaddr align).toNat
      (Pure.tlsTotalSize tdataVaddr memsz align).toNat Pure.builtinTlsBytes
      .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

/-! ## Large `PT_TLS` (`totSize > 336`, Inline `SYS_mmap` Slow Path) — Bounded & `.oomAllowed` -/

/-- Large-`PT_TLS` `static_init_tls` proof in bounded VA/RAM mode (`vg : VaGranularity`):
    takes the `+0x140 .. +0x15c` inline `SYS_mmap` path, consuming `physMem (pageAlignUp totSize)`
    and `vaSlotsAt vg 2` and producing existential `mem` with `tpidrOwn .discarded tp`, `ErrnoOwn`,
    initialized TLS block, and `anonRange mem (pageAlignUp totSize)`. -/
theorem static_init_tls_mmap_bounded_ok_of_ctx (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      let pgLen := Arm64.pageAlignUp totSize
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx
        (copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          filesz modSize align modOff totSize pgLen
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx
        (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsMmapBoundedSpec vg pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [staticInitTlsMmapBoundedSpec]
  refine Reaches.mono_pre
    (P' := ⌜48 ≤ auxBytes.length ∧
        rb0.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
        word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
        word64OfBytesLE auxBytes 0x20 = 56#64 ∧
        word64OfBytesLE auxBytes 0x28 = phnum ∧
        0 < phdrAddr.toNat ∧
        phdrBytes.length = 56 * phnum.toNat ∧
        phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
        tlsIdx < phnum.toNat ∧
        (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
          word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
        (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
        Pure.IsTlsAlign align ∧
        filesz ≤ memsz ∧
        memsz + 3 * align + 0x100 < 2 ^ 64 ∧
        Pure.builtinTlsBytes < (Pure.tlsTotalSize tdataVaddr memsz align).toNat ∧
        Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ vg.slotBytes ∧
        tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
        tdataBytes.length = filesz ∧
        pl.symAddr "_DYNAMIC" = 0#64 ∧
        pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
        stackSzBs.length = default_stacksizeAtom.size ∧
        libcBs.length = libcAtom.size ∧
        sysinfoBs.length = sysinfoAtom.size⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        BssDataAtomInit main_tlsAtom pl ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        tpidrOwn .full oldTp ∗
        physMem (Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat) ∗
        vaSlotsAt vg 2))
    (by sep_perm)
    (Reaches.pure_left fun ⟨haux_len, _haux_nw, haux24, haux32, haux40,
        hphdr_pos, hphdr_len, hphdr_bound, htls_lt, hphdr6, htls_iff,
        htls_vaddr, htls_filesz, htls_memsz, htls_align,
        halign, hfilesz_le, hnoWrap, htot_gt, hpg_slot, htdata_bound, htdata_len,
        hdyn_zero, hmain_ne, hstack_len, hlibc_len, hsys_len⟩ => ?_)
  let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
  let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
  let totSizeBV := Pure.tlsTotalSize tdataVaddr memsz align
  let totSize := totSizeBV.toNat
  let pgLen := Arm64.pageAlignUp totSize
  have ⟨hmodSize_ge, _⟩ := Pure.tlsModuleSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign (by omega)
  have ⟨htot_ge, _⟩ := Pure.tlsTotalSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign hnoWrap
  have htot_le_pg : totSize ≤ pgLen := by
    dsimp only [pgLen]
    unfold Arm64.pageAlignUp
    have hp : Arm64.PAGE_SIZE = 4096 := rfl
    rw [hp]
    omega
  have hMainBss : BssDataAtomInit main_tlsAtom pl ⊢
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) :=
    Entails.of_eq rfl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s == 2 then pl.symAddr "__default_stacksize"
        else if s == 3 then pl.atomAddr main_tlsAtomId
        else if s == 4 then pl.symAddr "__libc"
        else if s == 5 then pl.atomAddr builtin_tlsAtomId
        else if s == 6 then pl.symAddr "_DYNAMIC"
        else if s == 7 then Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true))
        else 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let setupPre : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs
  let setupPost : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)
  let Rframe : SepProp :=
    ctx ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp ∗
    physMem pgLen ∗
    vaSlotsAt vg 2
  have hSetup : Reaches onExit (pl.atomAddr init_tlsAtom.id)
      ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗ setupPre) ∗ Rframe)
      (fun pc' =>
        (⌜pc' = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗
          ∃ₛ rb1 : MachineRegs,
            ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            (⌜rb1.x1 = totSizeBV⌝ ∗ setupPost)) ∗ Rframe) :=
    Reaches.frame (R := Rframe)
      (init_tls_setup_mmap_reaches_v4 (onExit := onExit) pl ctx envCtx rb0 96
        setupPre (fun x1Val => ⌜x1Val = totSizeBV⌝ ∗ setupPost)
        hcode hgot rfl rfl rfl rfl rfl hsp0 (by decide)
        (fun tp ab => by
          dsimp only [setupPre, setupPost, wpFnTerm]
          exact init_tls_setup_split_wp_v4 pl envCtx { tlsBase := tp } ab (fun out _ => onExit out)
            rb0.x0 phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
            auxDq auxBytes phdrDq phdrBytes stackSzBs libcBs
            (fun rets => match rets with
              | [.int .w64 x1Val] => |==> (⌜x1Val = totSizeBV⌝ ∗ setupPost)
              | _ => ⌜False⌝)
            rfl rfl rfl rfl hdyn_zero haux_len haux24 haux32 haux40
            hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
            htls_vaddr htls_filesz htls_memsz htls_align halign hstack_len hlibc_len
            (by
              have hNotLe : ¬ ((Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ Pure.builtinTlsBytes) := by
                omega
              simp only [hNotLe, ↓reduceIte]
              exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _))))
  refine Reaches.mono_pre
    (P' := ⌜16 ≤ rb0.sp.toNat⌝ ∗ ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗ setupPre) ∗ Rframe))
    (by
      have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      refine Entails.trans
        (Q := (ctx ∗ ctx) ∗ StackBelow rb0.sp 96 ∗
          BssDataAtomInit main_tlsAtom pl ∗
          (regsOwn rb0 ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp ∗ physMem pgLen ∗ vaSlotsAt vg 2))
        (Entails.trans (by sep_perm) (sepConj_mono_left _ hDup)) ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono (stackBelow_96_check rb0.sp) (sepConj_mono_left _ hMainBss))) ?_
      dsimp only [setupPre, Rframe]
      sep_perm)
    (Reaches.pure_left fun hSp16 => ?_)
  refine Reaches.bind hSetup fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗
      ∃ₛ rb1 : MachineRegs,
        ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
        ⌜rb1.x1 = totSizeBV⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          (physMem pgLen ∗ vaSlotsAt vg 2) ∗
          (setupPost ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp)))
    (by
      refine Entails.trans
        (Q := ⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗
          ((∃ₛ rb1 : MachineRegs,
            ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            (⌜rb1.x1 = totSizeBV⌝ ∗ setupPost)) ∗ Rframe))
        (by sep_perm) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb1 => Entails.trans ?_ (sepExists_intro _ rb1)
      dsimp only [Rframe]; sep_perm)
    (Reaches.pure_left fun hPc1 => ?_)
  subst hPc1
  refine Reaches.exists_left fun rb1 => Reaches.pure_left fun hCs1 => Reaches.pure_left fun hRb1X1 => ?_
  let libcSetup := staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs
  let mmapPre : SepProp := physMem pgLen ∗ vaSlotsAt vg 2
  let Rshared : SepProp :=
    setupPost ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  let mmapPost : BitVec 64 → SepProp := fun mem =>
    ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsTo mem .full (List.replicate pgLen 0#8) ∗
    anonRange mem pgLen
  let copySpec : BitVec 64 → AbiSpec := fun _ =>
    copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
      filesz modSize align modOff totSize pgLen
      .full tdataDq .full tdataBytes libcSetup
  let initTpSpec' : BitVec 64 → AbiSpec := fun mem =>
    initTpSpec pl oldTp (copyTlsTdBsParam totSize mem) libcSetup sysinfoDq sysinfoBs
  let Rcopy : BitVec 64 → SepProp := fun mem =>
    ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    anonRange mem pgLen ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  let Rinit : BitVec 64 → MachineRegs → SepProp := fun mem rb2 =>
    let td := Pure.copyTlsTd align mem
    let tp := Pure.copyTlsTp align mem
    ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
      rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    anonRange mem pgLen ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)
  let Rpost : SepProp :=
    ∃ₛ mem : BitVec 64,
      let tp := Pure.copyTlsTp align mem
      ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧
        mem.toNat % PAGE_SIZE = 0 ∧
        mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
        tp.toNat % align = 0 ∧
        tp.toNat % 8 = 0 ∧
        tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
      tpidrOwn .discarded tp ∗
      ErrnoOwn ∗
      ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
      anonRange mem pgLen ∗
      ptsTo rb0.x0 auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo tdataVaddr tdataDq tdataBytes ∗
      (∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
      ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs
  have hLibcSlices := staticInitTlsLibcSetupParam_slices (pl.atomAddr main_tlsAtom.id) totSize align hlibc_len
  have hLibcSetupLen := staticInitTlsLibcSetupParam_length (pl.atomAddr main_tlsAtom.id) totSize align hlibc_len
  exact init_tls_mmap_tail_reaches_v4 (onExit := onExit) pl ctx rb0 rb1 96
    mmapPre Rshared mmapPost copySpec initTpSpec' Rcopy Rinit Rpost
    hcode hsp0 hSp16 (by decide)
    (fun _ => by dsimp [copySpec, copyTlsParamSpec]; decide)
    (fun _ => by dsimp [initTpSpec', initTpSpec]; decide)
    hCs1
    (fun hSvcAl => by
      dsimp only [mmapPre, mmapPost]
      let rbSvc : MachineRegs :=
        { rb1 with x8 := SYS_MMAP, x0 := 0#64, x2 := MMAP_PROT_RW,
                   x3 := MMAP_FLAGS_PRIVATE_ANON, x4 := 0xffffffffffffffff#64, x5 := 0#64 }
      have hx1 : rbSvc.x1.toNat = totSize := by
        dsimp only [rbSvc]; rw [hRb1X1]
      have hStep := Reaches.step_sys_mmap_anon_rw_zero_at vg (onExit := onExit)
        (pc := pl.atomAddr init_tlsAtom.id + 0x158#64) (rb := rbSvc)
        hSvcAl rfl (by rw [hx1]; dsimp only [totSize, totSizeBV]; have : Pure.builtinTlsBytes = 336 := rfl; omega)
        (by rw [hx1]; exact hpg_slot) rfl (Or.inl rfl) rfl
      rw [hx1] at hStep
      refine Reaches.conseq (by sep_perm) (fun pc' => ?_) hStep
      refine sepConj_mono_right _ (sepExists_mono fun mem => ?_)
      sep_perm)
    (fun _ => hcopy libcSetup)
    (fun mem => hinit_tp (copyTlsTdBsParam totSize mem) libcSetup)
    (fun mem => by
      dsimp only [mmapPost, Rshared, setupPost, copySpec, copyTlsParamSpec, Rcopy]
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun ⟨hmin, hmod, hlim⟩ => ?_)
      have hmem_nw : mem.toNat + pgLen ≤ 2 ^ 64 := by
        have hU : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
        omega
      refine Entails.trans
        (Q := (ptsTo mem .full (List.replicate pgLen 0#8) ∗
            ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__libc") .full libcSetup) ∗
          (anonRange mem pgLen ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp))
        (by sep_perm) ?_
      refine sepConj_mono ?_ ?_
      · exact pure_sepConj_intro_left
          ⟨hmem_nw, halign, Nat.le_trans hfilesz_le hmodSize_ge, htot_ge, htot_le_pg,
            totSizeBV.isLt, hmain_ne, htdata_bound, htdata_len, hLibcSetupLen,
            hLibcSlices.1, hLibcSlices.2.1, hLibcSlices.2.2⟩
          (Entails.refl _)
      · exact pure_sepConj_intro_left ⟨hmin, hmod, hlim⟩ (Entails.refl _))
    (fun mem rb2 => by
      dsimp only [copySpec, copyTlsParamSpec, initTpSpec', initTpSpec, Rcopy, Rinit]
      let td := Pure.copyTlsTd align mem
      let tp := Pure.copyTlsTp align mem
      refine Entails.trans
        (Q := ⌜rb2.x0 = td ∧ td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
            tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
            tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
           ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
           ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
           ptsTo tdataVaddr tdataDq tdataBytes ∗
           ptsTo (pl.symAddr "__libc") .full libcSetup ∗
           anonRange mem pgLen ∗
           ptsTo rb0.x0 auxDq auxBytes ∗
           ptsTo phdrAddr phdrDq phdrBytes ∗
           (∃ₛ stackSzOut,
             ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
             ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
           ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
           tpidrOwn .full oldTp))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hrb2, htd_bnd, htp_eq, htp_al, htp_8, htp_nw⟩ =>
        pure_sepConj_elim_left fun ⟨hmin, hmod, hlim⟩ => ?_
      refine Entails.trans
        (Q := ((ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
            ptsTo (pl.symAddr "__libc") .full libcSetup ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp) ∗
          (ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            anonRange mem pgLen ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut))) ∗
          ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine sepConj_mono ?_ ?_
      · refine pure_sepConj_intro_left
          ⟨by rw [hrb2]; exact htd_bnd, copyTlsTdBsParam_length totSize mem, hLibcSetupLen, hsys_len⟩ ?_
        rw [hrb2]; exact Entails.refl _
      · exact pure_sepConj_intro_left
          ⟨hmin, hmod, hlim, hrb2, htp_eq, htp_al, htp_8, htp_nw⟩ (Entails.refl _))
    (fun mem rb2 rb3 => by
      dsimp only [initTpSpec', initTpSpec, Rinit, Rpost]
      let td := Pure.copyTlsTd align mem
      let tp := Pure.copyTlsTp align mem
      refine Entails.trans
        (Q := ⌜rb3.x0 = 0#64⌝ ∗
          ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
            rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
            tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          (tpidrOwn .discarded (rb2.x0 + 0xc8#64) ∗
            ErrnoOwn ∗
            ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcSetup 0 [1#8]) ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            anonRange mem pgLen ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hx0 =>
        pure_sepConj_elim_left fun ⟨hmin, hmod, hlim, hrb2, htp_eq, htp_al, htp_8, htp_nw⟩ => ?_
      rw [hrb2, ← htp_eq]
      refine pure_sepConj_intro_left hx0 ?_
      refine Entails.trans ?_ (sepExists_intro _ mem)
      refine pure_sepConj_intro_left ⟨hmin, hmod, hlim, htp_al, htp_8, htp_nw⟩ ?_
      rw [staticInitTlsLibcOutParam_def]
      sep_perm)

/-- Symbol-level bounded large-`PT_TLS` `__init_tls` contract (`totSize > 336`). -/
theorem static_init_tls_mmap_bounded_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsMmapBoundedSpec vg pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_mmap_bounded_ok_of_ctx vg onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode_init hgot
  · intro libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_param_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr
      filesz (Pure.tlsModuleSize tdataVaddr memsz align).toNat align
      (Pure.tlsModuleOffset tdataVaddr align).toNat
      (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      (Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat)
      .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

/-- Large-`PT_TLS` `static_init_tls` proof in `.oomAllowed` mode: mints `physMem (pageAlignUp totSize)`
    and `vaSlots 2` from `oomAllowed ∗ vaSlots 1`, delegates to `static_init_tls_mmap_bounded_ok_of_ctx .gib64`,
    and returns `oomAllowed ∗ vaSlots 1` untouched. -/
theorem static_init_tls_mmap_oom_ok_of_ctx
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      let pgLen := Arm64.pageAlignUp totSize
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx
        (copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          filesz modSize align modOff totSize pgLen
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx
        (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsMmapOomSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  have hBnd := static_init_tls_mmap_bounded_ok_of_ctx .gib64 onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode hgot hcopy hinit_tp
  have hFrm := AbiCallOk.frame (oomAllowed ∗ vaSlots 1) hBnd
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  let pgLen := Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat
  have hMint : (oomAllowed ∗ vaSlots 1) ⊢
      |==> (oomAllowed ∗ vaSlots 1 ∗ physMem pgLen ∗ vaSlotsAt .gib64 2) := by
    refine Entails.trans (oomAllowed_mint_vaSlots (k := 1) (by decide) 2) ?_
    refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
    rw [vaSlots_add 1 2, ← vaSlotsAt_gib64 2]
    refine Entails.trans (sepConj_mono_left _ (oomAllowed_mint_physMem pgLen)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  have hCall := AbiCallOk.def_iff.mp hFrm rb cap hsp hle
  have hPre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (staticInitTlsMmapOomSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
          filesz memsz align auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
          stackSzBs libcBs sysinfoDq sysinfoBs).pre rb) ⊢
      |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ((staticInitTlsMmapBoundedSpec .gib64 pl oldTp phdrAddr phnum tdataVaddr tlsIdx
          filesz memsz align auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
          stackSzBs libcBs sysinfoDq sysinfoBs).pre rb ∗ (oomAllowed ∗ vaSlots 1))) := by
    dsimp only [staticInitTlsMmapOomSpec, staticInitTlsMmapBoundedSpec]
    have hSlotEq : VaGranularity.gib64.slotBytes = 2 ^ 36 := rfl
    rw [hSlotEq]
    refine Entails.trans (Q := (oomAllowed ∗ vaSlots 1) ∗ _) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hMint) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  refine Reaches.bupd_left hPre ?_
  refine Reaches.mono_post (fun pc' => ?_) hCall
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  dsimp only [AbiSpec.frame, staticInitTlsMmapOomSpec, staticInitTlsMmapBoundedSpec]
  sep_perm

/-- Symbol-level `.oomAllowed` large-`PT_TLS` `__init_tls` contract (`totSize > 336`). -/
theorem static_init_tls_mmap_oom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsMmapOomSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_mmap_oom_ok_of_ctx onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode_init hgot
  · intro libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_param_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr
      filesz (Pure.tlsModuleSize tdataVaddr memsz align).toNat align
      (Pure.tlsModuleOffset tdataVaddr align).toNat
      (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      (Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat)
      .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

end -- public section

end VerifiedLibraries.MuslRust
