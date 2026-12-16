/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockWriteAllV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockWriteAllWpV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutAdapterV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutAdapterWpV4

/-!
# `StdoutLock::write_all` & `Adapter<StdoutLock>` `fmt::Write` (`Io.StdoutLock`)

Verifies the 4 `VerifiedLibraries/RustStd` code atoms for buffered `StdoutLock` formatting:
1. `<StdoutLock as Write>::write_all` (`stdoutLockWriteAllSpec`,
   `@[fn_spec "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"]`):
   exact `Pure.lineWriterStep` semantics across both `memrchr('\n') = none` (buffered append) and
   `memrchr('\n') = some idx` (direct `unix::Stdout::write_all` when `bufBytes = []`, or
   `memcpy` + `BufWriter::flush_buf` when `0 < bufBytes.length`, followed by suffix buffering).
2. `<Adapter<StdoutLock> as fmt::Write>::write_str` (`adapterStdoutLockWriteStrSpec`, plus
   `.data.rel.ro` vtable slot extraction `adapterStdoutLockVtable_slots` on
   `lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom`).
3. `<Adapter<StdoutLock> as fmt::Write>::write_char` (`adapterStdoutLockWriteCharAsciiSpec`).
4. `<Adapter<StdoutLock> as fmt::Write>::write_fmt` (`adapterStdoutLockWriteFmtSpec`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. `<StdoutLock as Write>::write_all` -/

theorem stdout_lock_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mr : pl.veneerAt lockWriteAllAtom.id 0x34 = none)
    (hven_mc1 : pl.veneerAt lockWriteAllAtom.id 0x74 = none)
    (hven_fl : pl.veneerAt lockWriteAllAtom.id 0x84 = none)
    (hven_mc2 : pl.veneerAt lockWriteAllAtom.id 0xdc = none)
    (hven_uw : pl.veneerAt lockWriteAllAtom.id 0xf0 = none)
    (hven_mc3 : pl.veneerAt lockWriteAllAtom.id 0x13c = none)
    (hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dq bs))
    (hmemcpy : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s))
    (hflush : ∀ (b : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id) ctx
        (bufWriterFlushBufSpec (reentrantPtr + 0x18#64) cap bufPtr b outBytes))
    (huwrite : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id) ctx
        (unixStdoutWriteAllSpec strPtr dq s outBytes)) :
    AbiCallOk onExit (pl.atomAddr lockWriteAllAtom.id) ctx
      (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes) := by
  by_cases hcond :
      lockPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + bs.length < cap.toNat
  · rcases hcond with ⟨hlock_al, hr_al, hr_bnd, hbuf_bnd, hstr_bnd, hcap_err, hfit⟩
    have hrb := stdout_reentrant_align_bounds hr_al hr_bnd
    have hsys_lt : syscallErrThreshold.toNat < 2 ^ 64 := by decide
    have hva_lt : USER_VA_LIMIT < 2 ^ 64 := by decide
    let mrSpec : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 3 2
        pre := fun args =>
          ⌜args = [.int .w64 0x0a#64, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
            ptsTo strPtr dq bs
        post := fun args rets =>
          let needle := match args with | .int .w64 x0 :: _ => x0.truncate 8 | _ => 0#8
          (match Pure.findLastByte bs needle with
           | none => ∃ₛ r1 : BitVec 64, ⌜rets = [.int .w64 0#64, .int .w64 r1]⌝
           | some idx => ⌜rets = [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)]⌝) ∗
            ptsTo strPtr dq bs }
    let mcSpec (dst src : BitVec 64) (s : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 s.length)]⌝ ∗
            ptsToUninit dst s.length ∗ ptsTo src dq s
        post := fun args rets =>
          match args with
          | [.int .w64 d, .int .w64 sr, _] => ⌜rets = [.int .w64 d]⌝ ∗ ptsTo d .full s ∗ ptsTo sr dq s
          | _ => ⌜False⌝ }
    let flSpec (b : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 1 1
        pre := fun args =>
          ⌜args = [.int .w64 (reentrantPtr + 0x18#64)] ∧ b.length ≤ cap.toNat⌝ ∗
            bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr b.length ∗
            bufWriterStdoutBuf cap bufPtr b ∗ stdoutStream outBytes
        post := fun _ rets =>
          ⌜rets = [.int .w64 0#64]⌝ ∗
            bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr 0 ∗
            bufWriterStdoutBuf cap bufPtr [] ∗ stdoutStream (outBytes ++ b) }
    let uwSpec (s : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 2 1
        pre := fun args =>
          ⌜args = [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 s.length)] ∧
            s.length < syscallErrThreshold.toNat⌝ ∗
            ptsTo strPtr dq s ∗ stdoutStream outBytes
        post := fun _ rets =>
          ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo strPtr dq s ∗ stdoutStream (outBytes ++ s) }
    let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
      { symAddr := fun _ => 0#64
        calls := fun sym cc spec =>
          (sym = 0 ∧ cc = ccId_gpr 3 2 ∧ spec = mrSpec) ∨
          (sym = 1 ∧ cc = ccId_gpr 3 1 ∧ ∃ dst src s, spec = mcSpec dst src s) ∨
          (sym = 2 ∧ cc = ccId_gpr 1 1 ∧ ∃ b, spec = flSpec b) ∨
          (sym = 3 ∧ cc = ccId_gpr 2 1 ∧ ∃ s, spec = uwSpec s)
        callsInd := fun _ _ _ => False }
    have hLower := lockWriteAllBounded_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
      hcode hven_mr hven_mc1 hven_fl hven_mc2 hven_uw hven_mc3
      (by
        intro spec hcall
        rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · refine ⟨rfl, ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_2) (stackNeed := 16)
            (flavor := .sysv) (callConvToCallSig?_cc3_2 16 .sysv)
            (by dsimp only [memrchrSpec]; decide)
            (fun rb => by
              dsimp only [mrSpec, memrchrSpec]
              apply pure_sepConj_elim_left; intro hargs
              change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
                ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
              simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
              rcases hargs with ⟨_, hx1, hx2⟩
              exact pure_sepConj_intro_left ⟨hx1, hx2, hstr_bnd, by omega⟩ Entails.rfl)
            (fun rb rb' => by
              dsimp only [mrSpec, memrchrSpec]
              apply pure_sepConj_elim_left; intro hres
              change _ ⊢ (match Pure.findLastByte bs (rb.x0.truncate 8) with
                | none => ∃ₛ r1 : BitVec 64, ⌜[ProofLib.V4.Val.int .w64 rb'.x0, ProofLib.V4.Val.int .w64 rb'.x1] =
                    [.int .w64 0#64, .int .w64 r1]⌝
                | some idx => ⌜[ProofLib.V4.Val.int .w64 rb'.x0, ProofLib.V4.Val.int .w64 rb'.x1] =
                    [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)]⌝) ∗ ptsTo strPtr dq bs
              cases hfl : Pure.findLastByte bs (rb.x0.truncate 8) with
              | none =>
                rw [hfl] at hres
                rw [sepExists_sepConj_left]
                refine Entails.trans ?_ (sepExists_intro _ rb'.x1)
                exact pure_sepConj_intro_left (by simp [hres]) Entails.rfl
              | some idx =>
                rw [hfl] at hres
                exact pure_sepConj_intro_left (by simp [hres.1, hres.2]) Entails.rfl)
            hmemrchr⟩
        · cases h
        · cases h
        · cases h)
      (by
        intro spec hcall
        rcases hcall with ⟨h, _⟩ | ⟨_, _, dst, src, s, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · refine ⟨rfl, ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
            (flavor := .sysv) (callConvToCallSig?_cc3_1 0 .sysv)
            (by dsimp only [memcpyUninitSpec]; decide)
            (fun rb => by
              dsimp only [mcSpec, memcpyUninitSpec]
              apply pure_sepConj_elim_left; intro hargs
              change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
                ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
              simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
              rcases hargs with ⟨hx0, hx1, hx2⟩
              rw [hx0, hx1, hx2]
              cases s with
              | nil =>
                have hx0_lt := dst.isLt; have hx1_lt := src.isLt
                exact pure_sepConj_intro_left ⟨by decide, by simp; omega, by simp; omega⟩ Entails.rfl
              | cons b tl =>
                by_cases hdb : dst.toNat + (b :: tl).length ≤ USER_VA_LIMIT
                · by_cases hsb : src.toNat + (b :: tl).length ≤ USER_VA_LIMIT
                  · have hslen : (BitVec.ofNat 64 (b :: tl).length).toNat = (b :: tl).length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [hslen]
                    exact pure_sepConj_intro_left ⟨rfl, by omega, by omega⟩ Entails.rfl
                  · refine Entails.trans (sepConj_mono_right _ (ptsTo_va_bound (by simp))) ?_
                    rw [sepConj_comm]
                    exact pure_sepConj_elim_left (fun h => absurd h hsb)
                · refine Entails.trans (sepConj_mono_left _ (ptsToUninit_va_bound (by simp))) ?_
                  exact pure_sepConj_elim_left (fun h => absurd h hdb))
            (fun rb rb' => by
              dsimp only [mcSpec, memcpyUninitSpec]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full s ∗ ptsTo rb.x1 dq s)) ?_
              apply pure_sepConj_elim_left; intro hret
              change _ ⊢ ⌜[ProofLib.V4.Val.int .w64 rb'.x0] = [.int .w64 rb.x0]⌝ ∗ _
              exact pure_sepConj_intro_left (by simp [hret]) Entails.rfl)
            (hmemcpy s)⟩
        · cases h
        · cases h)
      (by
        intro spec hcall
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, b, rfl⟩ | ⟨h, _⟩
        · cases h
        · cases h
        · exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 144)
            (flavor := .sysv) (callConvToCallSig?_cc1_1 144 .sysv)
            (by dsimp only [bufWriterFlushBufSpec]; decide)
            (fun rb => by
              dsimp only [flSpec, bufWriterFlushBufSpec]
              apply pure_sepConj_elim_left; rintro ⟨hargs, hble⟩
              change [ProofLib.V4.Val.int .w64 rb.x0] = _ at hargs
              simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
              exact pure_sepConj_intro_left ⟨hargs, hrb.2.1, hrb.2.2.2.2, hble, hbuf_bnd, hcap_err⟩ Entails.rfl)
            (fun _ rb' => by
              dsimp only [flSpec, bufWriterFlushBufSpec, bufWriterStdoutBuf]
              apply pure_sepConj_elim_left; intro hret
              simp only [List.length_nil, ptsTo_nil, emp_sepConj, BitVec.add_zero, Nat.sub_zero]
              exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hret]) Entails.rfl)
            (hflush b)
        · cases h)
      (by
        intro spec hcall
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, s, rfl⟩
        · cases h
        · cases h
        · cases h
        · exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 144)
            (flavor := .sysv) (callConvToCallSig?_cc2_1 144 .sysv)
            (by dsimp only [unixStdoutWriteAllSpec]; decide)
            (fun rb => by
              dsimp only [uwSpec, unixStdoutWriteAllSpec]
              apply pure_sepConj_elim_left; rintro ⟨hargs, hslt⟩
              change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1] = _ at hargs
              simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
              rcases hargs with ⟨hx0, hx1⟩
              cases s with
              | nil =>
                have := strPtr.isLt
                exact pure_sepConj_intro_left ⟨hx0, hx1, by simp; omega, hslt⟩ Entails.rfl
              | cons b tl =>
                by_cases hsb : strPtr.toNat + (b :: tl).length ≤ USER_VA_LIMIT
                · exact pure_sepConj_intro_left ⟨hx0, hx1, by omega, hslt⟩ Entails.rfl
                · refine Entails.trans (sepConj_mono_left _ (ptsTo_va_bound (by simp))) ?_
                  exact pure_sepConj_elim_left (fun h => absurd h hsb))
            (fun _ rb' => by
              dsimp only [uwSpec, unixStdoutWriteAllSpec]
              apply pure_sepConj_elim_left; intro hret
              exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hret]) Entails.rfl)
            (huwrite s))
    let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args = [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes
        post := fun _ rets =>
          let res := Pure.lineWriterStep outBytes bufBytes bs
          ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1 }
    have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidr (spec := v4Spec) hLower (by
      intro args ab
      change (v4Spec.pre args ∗ emp) ⊢ _
      dsimp only [v4Spec]
      rw [sepConj_emp]
      apply pure_sepConj_elim_left; intro hargs; subst hargs
      have hwp := lockWriteAll_bounded_wp (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes hinv
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (pure_sepConj_intro_left rfl Entails.rfl)
        (fun _ => Entails.rfl)
        (fun dst src s => Or.inr (Or.inl ⟨rfl, rfl, dst, src, s, rfl⟩))
        (fun _ _ _ => pure_sepConj_intro_left rfl Entails.rfl)
        (fun _ _ _ _ => Entails.rfl)
        (fun b => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, b, rfl⟩)))
        (fun b hble => pure_sepConj_intro_left ⟨rfl, hble⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (fun s => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, s, rfl⟩)))
        (fun s hslt => pure_sepConj_intro_left ⟨rfl, hslt⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
      refine Entails.trans (pure_sepConj_intro_left ⟨hlock_al, hr_al, hr_bnd, hbuf_bnd, hstr_bnd, hcap_err, hfit⟩ Entails.rfl)
        (Entails.trans hwp ?_)
      exact ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        lockWriteAllBounded_l2 ab
        (fun rets => bupd_mono (by change _ ⊢ emp ∗ _; rw [emp_sepConj]; exact Entails.rfl))
        (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
        (fun _ _ h => h) _)
    exact AbiCallOk.conseq (Nat.le_refl 208)
      (fun rb => by
        dsimp only [stdoutLockWriteAllSpec, v4Spec]
        apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, _⟩
        exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
          ProofLib.V4.Val.int .w64 rb.x2] = _; simp [hx0, hx1, hx2]) Entails.rfl)
      (fun _ rb' => by
        dsimp only [stdoutLockWriteAllSpec, v4Spec]
        apply pure_sepConj_elim_left; intro hrets
        change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
        simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
        exact pure_sepConj_intro_left hrets Entails.rfl)
      hOk
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [stdoutLockWriteAllSpec]
    exact stdout_reaches_pure_4th fun ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7⟩ =>
      False.elim (hcond ⟨h1, h2, h3, h4, h5, h6, h7⟩)

@[fn_spec "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"]
theorem stdout_lock_write_all_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    (hsym : pl.symAddr stdoutLockWriteAllSym = pl.atomAddr lockWriteAllAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mr : pl.veneerAt lockWriteAllAtom.id 0x34 = none)
    (hven_mc1 : pl.veneerAt lockWriteAllAtom.id 0x74 = none)
    (hven_fl : pl.veneerAt lockWriteAllAtom.id 0x84 = none)
    (hven_mc2 : pl.veneerAt lockWriteAllAtom.id 0xdc = none)
    (hven_uw : pl.veneerAt lockWriteAllAtom.id 0xf0 = none)
    (hven_mc3 : pl.veneerAt lockWriteAllAtom.id 0x13c = none)
    (hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dq bs))
    (hmemcpy : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s))
    (hflush : ∀ (b : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id) ctx
        (bufWriterFlushBufSpec (reentrantPtr + 0x18#64) cap bufPtr b outBytes))
    (huwrite : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id) ctx
        (unixStdoutWriteAllSpec strPtr dq s outBytes)) :
    AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
      (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes) := by
  rw [hsym]
  exact stdout_lock_write_all_atom_ok lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes
    hinv hcode hven_mr hven_mc1 hven_fl hven_mc2 hven_uw hven_mc3 hmemrchr hmemcpy hflush huwrite

/-! ## 2. `<Adapter<StdoutLock> as fmt::Write>::write_str` & Vtable Slots -/

private theorem dataAtomRealizesBytes_abs64_slot {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {rTarget : RelocSite}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true)
    (hdisj : atom.relocs.all (fun r => decide (off ≤ r.offset ∨ r.offset + 8 ≤ off)) = true)
    (hrel_at : relocSiteAt atom.relocs off = some rTarget)
    (hkind : rTarget.kind = .abs64) :
    ∀ (fuel cur : Nat),
      atom.size ≤ cur + fuel → cur ≤ off → off < atom.size →
      dataAtomRealizesBytes atom pl (pl.atomAddr atom.id) fuel cur
        (atom.bytes.drop cur) (slice.drop cur) = true →
      (slice.drop off).take 8 = leBytes64 (pl.resolveTarget rTarget.target rTarget.addend)
  | 0, _, hfuel, hle, hlt, _ => by omega
  | fuel + 1, cur, hfuel, hle, hlt, hloop => by
    unfold dataAtomRealizesBytes at hloop
    have hnge : ¬(cur ≥ atom.size) := by omega
    simp only [hnge, ↓reduceIte] at hloop
    by_cases heq : cur = off
    · subst heq
      rw [hrel_at] at hloop; dsimp only at hloop
      rw [hkind] at hloop; dsimp only at hloop
      simp only [Bool.and_eq_true, beq_iff_eq] at hloop
      exact hloop.1.2
    · cases hrel : relocSiteAt atom.relocs cur with
      | none =>
        rw [hrel] at hloop; dsimp only at hloop
        rw [← List.drop_add_one_eq_tail_drop, ← List.drop_add_one_eq_tail_drop,
          Bool.and_eq_true] at hloop
        exact dataAtomRealizesBytes_abs64_slot hall hdisj hrel_at hkind fuel (cur + 1)
          (by omega) (by omega) hlt hloop.2
      | some r =>
        rw [hrel] at hloop; dsimp only at hloop
        have hmem : r ∈ atom.relocs ∧ r.offset = cur := by
          unfold relocSiteAt at hrel
          exact ⟨List.mem_of_find?_eq_some hrel,
            beq_iff_eq.mp (List.find?_some (p := fun (x : RelocSite) => x.offset == cur) hrel)⟩
        have hk : r.kind = .abs64 := beq_iff_eq.mp (List.all_eq_true.mp hall r hmem.1)
        have hd : off ≤ r.offset ∨ r.offset + 8 ≤ off :=
          of_decide_eq_true (List.all_eq_true.mp hdisj r hmem.1)
        rw [hk] at hloop; dsimp only at hloop
        rw [List.drop_drop, List.drop_drop, Bool.and_eq_true, Bool.and_eq_true] at hloop
        exact dataAtomRealizesBytes_abs64_slot hall hdisj hrel_at hkind fuel (cur + 8)
          (by omega) (by omega) hlt hloop.2

/-- Extract a relocated `.abs64` atom pointer slot `ptsToU64 (base + off) .discarded (pl.atomAddr targetId)`
    from `RODataAtomLoaded atom pl` when all relocations in `atom` are non-overlapping `.abs64` slots. -/
theorem roDataAtomLoaded_abs64_slot {atom : ObjDataAtom} {pl : LinkPlacement}
    {off : Nat} {targetId : AtomId}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true := by decide)
    (hdisj : atom.relocs.all (fun r => decide (off ≤ r.offset ∨ r.offset + 8 ≤ off)) = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := .atom targetId 0, addend := 0 } := by decide)
    (hoff8 : off + 8 ≤ atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
        (pl.atomAddr targetId) := by
  unfold RODataAtomLoaded ptsToU64
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have htake := dataAtomRealizesBytes_abs64_slot hall hdisj hrel rfl
    atom.size 0 (by omega) (by omega) (by omega)
    (by simpa only [List.drop_zero] using hreal.2.2.2)
  have hres : pl.resolveTarget (.atom targetId 0) 0 = pl.atomAddr targetId := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hres] at htake
  rw [← htake]
  exact ptsTo_discarded_subslice (by omega) (by omega)

/-- `.data.rel.ro` vtable slot `+0x18` (`write_str`) for `Adapter<StdoutLock>`. -/
theorem adapterStdoutLockVtable_write_str_slot (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId + 0x18#64) .discarded
        (pl.atomAddr
          rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6AtomId) :=
  roDataAtomLoaded_abs64_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom)
    (pl := pl) (off := 0x18)

/-- `.data.rel.ro` vtable slot `+0x20` (`write_char`) for `Adapter<StdoutLock>`. -/
theorem adapterStdoutLockVtable_write_char_slot (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId + 0x20#64) .discarded
        (pl.atomAddr
          rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9AtomId) :=
  roDataAtomLoaded_abs64_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom)
    (pl := pl) (off := 0x20)

/-- `.data.rel.ro` vtable slot `+0x28` (`write_fmt`) for `Adapter<StdoutLock>`. -/
theorem adapterStdoutLockVtable_write_fmt_slot (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId + 0x28#64) .discarded
        (pl.atomAddr
          rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9AtomId) :=
  roDataAtomLoaded_abs64_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom)
    (pl := pl) (off := 0x28)

/-- Contract for `<Adapter<StdoutLock> as fmt::Write>::write_str(adapterPtr, strPtr, bs.length)`. -/
def adapterStdoutLockWriteStrSpec (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = adapterPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      adapterPtr.toNat % 8 = 0 ∧
      lockPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + bs.length < cap.toNat⌝ ∗
    ptsToU64 adapterPtr adq lockPtr ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    let res := Pure.lineWriterStep outBytes bufBytes bs
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 adapterPtr adq lockPtr ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗
    stdoutStream res.1

theorem adapter_stdout_lock_write_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom pl)
    (hven : pl.veneerAt
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id
      0x18 = none)
    (hwrite_all : AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
      (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id)
      ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes) := by
  let waSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
          reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat ∧
          bufBytes.length + bs.length < cap.toNat⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes
      post := fun _ rets =>
        let res := Pure.lineWriterStep outBytes bufBytes bs
        ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo strPtr dq bs ∗
          stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1 }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = waSpec
      callsInd := fun _ _ _ => False }
  have hLower := adapterWriteStr_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode hven
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩
      refine ⟨rfl, ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 208)
        (flavor := .sysv) (callConvToCallSig?_cc3_1 208 .sysv)
        (by dsimp only [stdoutLockWriteAllSpec]; decide)
        (fun rb => by
          dsimp only [waSpec, stdoutLockWriteAllSpec]
          apply pure_sepConj_elim_left; rintro ⟨hargs, h1, h2, h3, h4, h5, h6, h7⟩
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
            ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rcases hargs with ⟨hx0, hx1, hx2⟩
          exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [waSpec, stdoutLockWriteAllSpec]
          apply pure_sepConj_elim_left; intro hret
          exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hret]) Entails.rfl)
        hwrite_all⟩)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 adapterPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
          reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat ∧
          bufBytes.length + bs.length < cap.toNat⌝ ∗
        ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
        ptsTo strPtr dq bs ∗ stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
        stdoutStream outBytes
      post := fun _ rets =>
        let res := Pure.lineWriterStep outBytes bufBytes bs
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
        ptsTo strPtr dq bs ∗ stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗
        stdoutStream res.1 }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWith (spec := v4Spec) hLower (by
    intro args ab _
    dsimp only [v4Spec]
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left; rintro ⟨rfl, hrest⟩
    have hwp := adapterWriteStr_wp (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
      adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes
      ⟨rfl, rfl, rfl⟩
      (by apply pure_sepConj_elim_left; intro h; exact pure_sepConj_intro_left ⟨rfl, h⟩ Entails.rfl)
      (fun _ => Entails.rfl)
    refine Entails.trans ?_ (Entails.trans hwp
      (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        adapterWriteStr_l2 ab (fun _ => Entails.rfl)
        (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
        (fun _ _ h => h) _))
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hrest Entails.rfl)))
  exact AbiCallOk.conseq (Nat.le_refl 256)
    (fun rb => by
      dsimp only [adapterStdoutLockWriteStrSpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, hrest⟩
      refine pure_sepConj_intro_left ?_ Entails.rfl
      refine ⟨?_, hrest⟩
      change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
        ProofLib.V4.Val.int .w64 rb.x2] = _
      simp [hx0, hx1, hx2])
    (fun _ rb' => by
      dsimp only [adapterStdoutLockWriteStrSpec, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left hrets Entails.rfl)
    hOk

/-! ## 3. `<Adapter<StdoutLock> as fmt::Write>::write_char` (ASCII `< 0x80`) -/

/-- Contract for `<Adapter<StdoutLock> as fmt::Write>::write_char(adapterPtr, c)` on ASCII `c < 0x80`. -/
def adapterStdoutLockWriteCharAsciiSpec (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64) (c : BitVec 32)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 272
  pre := fun rb =>
    ⌜rb.x0 = adapterPtr ∧
      rb.x1.truncate 32 = c ∧
      c.toNat < 0x80 ∧
      adapterPtr.toNat % 8 = 0 ∧
      lockPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + 1 < cap.toNat⌝ ∗
    ptsToU64 adapterPtr adq lockPtr ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    let res := Pure.lineWriterStep outBytes bufBytes (Pure.encodeUtf8Char c)
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 adapterPtr adq lockPtr ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗
    stdoutStream res.1

theorem adapter_stdout_lock_write_char_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64) (c : BitVec 32)
    (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom pl)
    (hven : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id
      0x30 = none)
    (hwrite_all : ∀ (scratchPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
        (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr scratchPtr .full
          [c.truncate 8] bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id)
      ctx
      (adapterStdoutLockWriteCharAsciiSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr c bufBytes outBytes) := by
  let waSpec (scratchPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 lockPtr, .int .w64 scratchPtr, .int .w64 1#64] ∧
          lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
          reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
          scratchPtr.toNat + 1 ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat ∧
          bufBytes.length + 1 < cap.toNat⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo scratchPtr .full [c.truncate 8] ∗
          stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes
      post := fun _ rets =>
        let res := Pure.lineWriterStep outBytes bufBytes [c.truncate 8]
        ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 lockPtr ldq reentrantPtr ∗ ptsTo scratchPtr .full [c.truncate 8] ∗
          stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1 }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        sym = 0 ∧ cc = ccId_gpr 3 1 ∧ ∃ scratchPtr, spec = waSpec scratchPtr
      callsInd := fun _ _ _ => False }
  have hLower := adapterWriteChar_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode hven
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, scratchPtr, rfl⟩
      refine ⟨rfl, ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 208)
        (flavor := .sysv) (callConvToCallSig?_cc3_1 208 .sysv)
        (by dsimp only [stdoutLockWriteAllSpec]; decide)
        (fun rb => by
          dsimp only [waSpec, stdoutLockWriteAllSpec]
          apply pure_sepConj_elim_left; rintro ⟨hargs, h1, h2, h3, h4, h5, h6, h7⟩
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
            ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rcases hargs with ⟨hx0, hx1, hx2⟩
          exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [waSpec, stdoutLockWriteAllSpec]
          apply pure_sepConj_elim_left; intro hret
          exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hret]) Entails.rfl)
        (hwrite_all scratchPtr)⟩)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜∃ cVal : BitVec 64,
          args = [.int .w64 adapterPtr, .int .w64 cVal] ∧
          cVal.truncate 32 = c ∧ c.toNat < 0x80 ∧
          adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧ reentrantPtr.toNat % 8 = 0 ∧
          reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
          cap.toNat < syscallErrThreshold.toNat ∧ bufBytes.length + 1 < cap.toNat⌝ ∗
        ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗ stdoutStream outBytes
      post := fun _ rets =>
        let res := Pure.lineWriterStep outBytes bufBytes (Pure.encodeUtf8Char c)
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 adapterPtr adq lockPtr ∗ ptsToU64 lockPtr ldq reentrantPtr ∗
        stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗ stdoutStream res.1 }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWith (spec := v4Spec) hLower (by
    intro args ab _
    dsimp only [v4Spec]
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left; rintro ⟨cVal, rfl, hx1, hc_lt, hrest⟩
    have hwp := adapterWriteChar_wp (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
      adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr cVal c bufBytes outBytes
      hx1 hc_lt
      (fun scratchPtr => ⟨rfl, rfl, scratchPtr, rfl⟩)
      (fun _ => by apply pure_sepConj_elim_left; intro h; exact pure_sepConj_intro_left ⟨rfl, h⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
    refine Entails.trans ?_ (Entails.trans hwp
      (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        adapterWriteChar_l2 ab (fun _ => Entails.rfl)
        (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
        (fun _ _ h => h) _))
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hrest Entails.rfl)))
  exact AbiCallOk.conseq (Nat.le_refl 272)
    (fun rb => by
      dsimp only [adapterStdoutLockWriteCharAsciiSpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hc_lt, hrest⟩
      refine pure_sepConj_intro_left ?_ Entails.rfl
      refine ⟨rb.x1, ?_, hx1, hc_lt, hrest⟩
      change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1] = _
      simp [hx0])
    (fun _ rb' => by
      dsimp only [adapterStdoutLockWriteCharAsciiSpec, v4Spec]
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left hrets Entails.rfl)
    hOk

/-! ## 4. `<Adapter<StdoutLock> as fmt::Write>::write_fmt` -/

/-- Contract for `<Adapter<StdoutLock> as fmt::Write>::write_fmt(adapterPtr, templatePtr, argsPtr)`,
    delegating via tail-call `B core::fmt::write` with the `Adapter<StdoutLock>` vtable in `x1`. -/
def adapterStdoutLockWriteFmtSpec (adapterPtr templatePtr argsPtr : BitVec 64)
    (innerNeed : Nat) (P Q : SepProp) (expectedRet : BitVec 32 := 0#32) : AbiSpec where
  stackNeed := innerNeed
  pre := fun rb =>
    ⌜rb.x0 = adapterPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr⌝ ∗ P
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = expectedRet⌝ ∗ Q

/-- Exact target contract expected of `core::fmt::write` by `Adapter<StdoutLock>::write_fmt`. -/
def coreFmtWriteTargetSpec (adapterPtr vtablePtr templatePtr argsPtr : BitVec 64)
    (innerNeed : Nat) (P Q : SepProp) (expectedRet : BitVec 32 := 0#32) : AbiSpec where
  stackNeed := innerNeed
  pre := fun rb =>
    ⌜rb.x0 = adapterPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr⌝ ∗ P
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = expectedRet⌝ ∗ Q

theorem adapter_stdout_lock_write_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr templatePtr argsPtr : BitVec 64)
    (innerNeed : Nat) (P Q : SepProp) (expectedRet : BitVec 32 := 0#32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom pl)
    (hven : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id
      0x10 = none)
    (hfmt : AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr
        (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId)
        templatePtr argsPtr innerNeed P Q expectedRet)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id)
      ctx
      (adapterStdoutLockWriteFmtSpec adapterPtr
        templatePtr argsPtr innerNeed P Q expectedRet) := by
  let fmtSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun args =>
        ⌜args = [.int .w64 adapterPtr,
          .int .w64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId),
          .int .w64 templatePtr, .int .w64 argsPtr]⌝ ∗ P
      post := fun _ rets =>
        ∃ₛ r : BitVec 64, ⌜rets = [.int .w64 r] ∧ r.truncate 32 = expectedRet⌝ ∗ Q }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym = 1 then pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId else 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 4 1 ∧ spec = fmtSpec
      callsInd := fun _ _ _ => False }
  have hLower := adapterWriteFmt_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    innerNeed hcode hven rfl
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩
      refine ⟨rfl, ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := innerNeed)
        (flavor := .sysv) (callConvToCallSig?_cc4_1 innerNeed .sysv)
        (by dsimp only [coreFmtWriteTargetSpec]; omega)
        (fun rb => by
          dsimp only [fmtSpec, coreFmtWriteTargetSpec]
          apply pure_sepConj_elim_left; intro hargs
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
            ProofLib.V4.Val.int .w64 rb.x2, ProofLib.V4.Val.int .w64 rb.x3] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rcases hargs with ⟨hx0, hx1, hx2, hx3⟩
          exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [fmtSpec, coreFmtWriteTargetSpec]
          apply pure_sepConj_elim_left; intro hret
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
          exact pure_sepConj_intro_left ⟨rfl, hret⟩ Entails.rfl)
        hfmt⟩)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 adapterPtr, .int .w64 templatePtr, .int .w64 argsPtr]⌝ ∗ P
      post := fun _ rets =>
        ∃ₛ r : BitVec 64, ⌜rets = [.int .w64 r] ∧ r.truncate 32 = expectedRet⌝ ∗ Q }
  have hOk := ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidr (spec := v4Spec) hLower (by
    intro args ab
    change (v4Spec.pre args ∗ emp) ⊢ _
    dsimp only [v4Spec]
    rw [sepConj_emp]
    apply pure_sepConj_elim_left; intro hargs; subst hargs
    have hwp := adapterWriteFmt_wp (onExit := onExit) (pl := pl) (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
      adapterPtr templatePtr argsPtr P Q expectedRet
      rfl ⟨rfl, rfl, rfl⟩
      (pure_sepConj_intro_left rfl Entails.rfl)
      (fun _ => Entails.rfl)
    exact Entails.trans hwp (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
      adapterWriteFmt_l2 ab
      (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
      (fun _ => bupd_mono (by change _ ⊢ emp ∗ _; rw [emp_sepConj]; exact Entails.rfl))
      (fun _ _ h => h) _))
  exact AbiCallOk.conseq (Nat.le_refl innerNeed)
    (fun rb => by
      dsimp only [adapterStdoutLockWriteFmtSpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2⟩
      exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
        ProofLib.V4.Val.int .w64 rb.x2] = _; simp [hx0, hx1, hx2]) Entails.rfl)
    (fun _ rb' => by
      dsimp only [adapterStdoutLockWriteFmtSpec, v4Spec]
      apply sepExists_elim; intro r
      apply pure_sepConj_elim_left; rintro ⟨hrets, htr⟩
      change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left (by rw [hrets]; exact htr) Entails.rfl)
    hOk

@[fn_spec "_RNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6_"]
theorem adapter_stdout_lock_write_str_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hsym : pl.symAddr "_RNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6_" =
      pl.atomAddr rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom pl)
    (hven : pl.veneerAt
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id
      0x18 = none)
    (hwrite_all : AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
      (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6_")
      ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes) := by
  rw [hsym]
  exact adapter_stdout_lock_write_str_atom_ok adapterPtr adq lockPtr ldq
    reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes hcode hven hwrite_all

@[fn_spec "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9_"]
theorem adapter_stdout_lock_write_char_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64) (c : BitVec 32)
    (bufBytes outBytes : List (BitVec 8))
    (hsym : pl.symAddr "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9_" =
      pl.atomAddr rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom pl)
    (hven : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id
      0x30 = none)
    (hwrite_all : ∀ (scratchPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
        (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr scratchPtr .full
          [c.truncate 8] bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9_")
      ctx
      (adapterStdoutLockWriteCharAsciiSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr c bufBytes outBytes) := by
  rw [hsym]
  exact adapter_stdout_lock_write_char_atom_ok adapterPtr adq lockPtr ldq
    reentrantPtr cap bufPtr c bufBytes outBytes hcode hven hwrite_all

@[fn_spec "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9_"]
theorem adapter_stdout_lock_write_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr templatePtr argsPtr : BitVec 64)
    (innerNeed : Nat) (P Q : SepProp) (expectedRet : BitVec 32 := 0#32)
    (hsym : pl.symAddr "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9_" =
      pl.atomAddr rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom pl)
    (hven : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id
      0x10 = none)
    (hfmt : AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr
        (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId)
        templatePtr argsPtr innerNeed P Q expectedRet)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9_")
      ctx
      (adapterStdoutLockWriteFmtSpec adapterPtr templatePtr argsPtr innerNeed P Q expectedRet) := by
  rw [hsym]
  exact adapter_stdout_lock_write_fmt_atom_ok adapterPtr templatePtr argsPtr innerNeed P Q expectedRet
    hcode hven hfmt

end VerifiedLibraries.RustStd

end
