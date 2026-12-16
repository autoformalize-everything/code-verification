/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AtomSepHoareBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a

/-!
# Shared Tactics & Combinators for `Synthetic/Bug16` Proofs (`Bug16.Kit`)

Provides segment-based `ptsToUninit` splitting/merging (`b16_split_uninit`, `b16_merge_uninit`),
batch `|==>` forget lemmas (`bupd_u64`, `bupd_u32`, `bupd_u8`, `bupd_u128`, `bupd_pts`),
unified sub-window/BLR combinators (`b16_reaches_frame_sub`, `b16_blr`, `b16_cond_dealloc`),
and shared byte/word simplification lemmas across `Bug16/DecryptPrekey{1,2,3}` and `Bug16/MainRecv`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug16.Kit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepImp_intro sepImp_mp pers_dup ptsTo_uninit_of_full ptsTo_append sepConj_assoc
)
open AtomSep.ObjLink (CodeAtom ObjDataAtom LinkPlacement roDataAtomLoaded_noRelocs)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoSessionData ProtoChainData SignalMessageOwn
  RustBoxSliceOwn PublicKeyAt IdentityKeyAt
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressRef CliAddressOwn DirOwn PreKeySignalMessageOwn
  OptPreKeyIdAt OptKyberPayloadOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom noopRetSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq ofNat64_toNat)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reaches_blr_call reaches_materialize_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpArgsBlock regs_eq_of_fields cs_of_fields simdV10To15Eq_upd
  reaches_pers_extract sepImp_mp_swap
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_bind_framed pair32_word64_bytes
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (OptBlockOwn cap64_zero_iff)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey PrivateKey KeyPair)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage KyberPayload)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
)
open BugInjection.Proofs.Computational.Bug16.DecryptPrekey0 (
  bug16MdpClosureAtom Bug16MdpDeps liftB16SymOk reaches_with_b16Sub
)

/-! ## 1. Segment-Based `ptsToUninit` Splitting/Merging & `|==>` Forgets -/

theorem ptsToUninit_split_segs (base : BitVec 64) (N : Nat) (ns : List Nat)
    (hN : listNatSum ns = N := by decide)
    (h64 : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit base N = UninitSegments base ns :=
  hN ▸ ptsToUninit_eq_segments ns base h64

/-- Split `ptsToUninit p N` into a chain of `ptsToUninit` segments in one `sep_rw`. -/
macro "b16_split_uninit " p:term "," n:term "," segs:term : tactic =>
  `(tactic| (
    have h_b16_u := ptsToUninit_split_segs $p $n $segs
    simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h_b16_u
    sep_rw [h_b16_u]
    clear h_b16_u))

/-- Merge contiguous `ptsToUninit` segments back into `ptsToUninit p N` in one `sep_rw`. -/
macro "b16_merge_uninit " p:term "," n:term "," segs:term : tactic =>
  `(tactic| (
    have h_b16_u := ptsToUninit_split_segs $p $n $segs
    simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h_b16_u
    sep_rw [← h_b16_u]
    clear h_b16_u))

theorem bupd_u64 (p : BitVec 64) {v : BitVec 64} :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ptsTo_uninit_of_full p (leBytes64 v)

theorem bupd_u32 (p : BitVec 64) {v : BitVec 32} :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  ptsTo_uninit_of_full p (leBytes32 v)

theorem bupd_u8 (p : BitVec 64) {v : BitVec 8} :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 :=
  ptsTo_uninit_of_full p [v]

theorem bupd_u128 (p : BitVec 64) {v : BitVec 128} :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  ptsTo_uninit_of_full p (leBytes128 v)

theorem bupd_pts (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  h ▸ ptsTo_uninit_of_full p bs

theorem bupd_raw (p : BitVec 64) {bs : List (BitVec 8)} :
    ptsTo p .full bs ⊢ |==> ptsToUninit p bs.length :=
  ptsTo_uninit_of_full p bs

/-- Apply `|==>` forget lemmas and simplify resulting `ptsToUninit` byte-list lengths. -/
macro "b16_forget " "[" ts:Lean.Parser.Tactic.rwRule,* "]" : tactic =>
  `(tactic| (
    sep_rw [$ts,*]
    try simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      AtomSep.length_leBytes64, AtomSep.length_leBytes32, AtomSep.length_leBytes128,
      Nat.reduceAdd]))

theorem regs_eq_of_cs {r r' : MachineRegs} (h : CalleeSavedPreserved r r') :
    regsOwn r' = regsOwn { r' with
      sp := r.sp, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
      x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
      x28 := r.x28, x29 := r.x29 } :=
  regs_eq_of_fields r'
    { r' with
      sp := r.sp, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
      x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
      x28 := r.x28, x29 := r.x29 }
    (hsp := h.sp_eq) (h19 := h.x19_eq) (h20 := h.x20_eq) (h21 := h.x21_eq)
    (h22 := h.x22_eq) (h23 := h.x23_eq) (h24 := h.x24_eq) (h25 := h.x25_eq)
    (h26 := h.x26_eq) (h27 := h.x27_eq) (h28 := h.x28_eq) (h29 := h.x29_eq)

theorem regs_eq_of_cs_x1 {r r' : MachineRegs} (h : CalleeSavedPreserved r r')
    {v1 : BitVec 64} (h1 : r'.x1 = v1) :
    regsOwn r' = regsOwn { r' with
      sp := r.sp, x1 := v1, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
      x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
      x28 := r.x28, x29 := r.x29 } :=
  regs_eq_of_fields r'
    { r' with
      sp := r.sp, x1 := v1, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
      x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
      x28 := r.x28, x29 := r.x29 }
    (hsp := h.sp_eq) (h1 := h1) (h19 := h.x19_eq) (h20 := h.x20_eq) (h21 := h.x21_eq)
    (h22 := h.x22_eq) (h23 := h.x23_eq) (h24 := h.x24_eq) (h25 := h.x25_eq)
    (h26 := h.x26_eq) (h27 := h.x27_eq) (h28 := h.x28_eq) (h29 := h.x29_eq)

/-- Rewrite post-call registers using `CalleeSavedPreserved` and unfold `rPre` projections. -/
macro "b16_rw_cs " rPre:ident hcs:ident : tactic =>
  `(tactic| (rw [regs_eq_of_cs $hcs]; dsimp only [$rPre:ident]))

/-- Rewrite post-call registers using `CalleeSavedPreserved` and `r'.x1 = v1`. -/
macro "b16_rw_cs_x1 " rPre:ident hcs:ident h1:ident : tactic =>
  `(tactic| (rw [regs_eq_of_cs_x1 $hcs $h1]; dsimp only [$rPre:ident]))

theorem b16_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (n : Nat)
    (hperm : P ⊢ ptsToUninit p n ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (ptsTo p .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_materialize_uninit p n hperm hk

theorem b16_mat_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    (hperm : P ⊢ ptsToUninit p 8 ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ w : BitVec 64, Reaches onExit pc (ptsToU64 p .full w ∗ R) post) :
    Reaches onExit pc P post :=
  b16_mat_uninit p 8 hperm fun bs hl => by
    have heq : ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
      dsimp only [ptsToU64]
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    rw [heq]; exact hk (word64OfBytesLE bs 0)

theorem b16_mat_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    (hperm : P ⊢ ptsToUninit p 4 ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ w : BitVec 32, Reaches onExit pc (ptsToU32 p .full w ∗ R) post) :
    Reaches onExit pc P post :=
  b16_mat_uninit p 4 hperm fun bs hl => by
    have heq : ptsTo p .full bs = ptsToU32 p .full (word32OfBytesLE bs 0) := by
      dsimp only [ptsToU32]
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    rw [heq]; exact hk (word32OfBytesLE bs 0)

theorem b16_sepExists_mul {α : Type _} {P : α → SepProp} {R Q : SepProp}
    (h : ∀ x, P x ∗ R ⊢ Q) : (∃ₛ x, P x) ∗ R ⊢ Q :=
  Entails.trans (sepConj_mono_left R (sepExists_elim fun x => sepImp_intro (h x))) (sepImp_mp R Q)

theorem b16_pure_mul {φ : Prop} {P R Q : SepProp} (h : φ → P ∗ R ⊢ Q) :
    (⌜φ⌝ ∗ P) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

theorem reaches_join_u64_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p a b : BitVec 64)
    (hperm : P ⊢ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ R :=
      by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm ?_) hk
  rw [← sepConj_assoc, ptsToU64_pair_eq p a b]; exact Entails.rfl

theorem regIds_u32_pair_eq_u64 (p : BitVec 64) (r l : BitVec 32) :
    (ptsToU32 p .full r ∗ ptsToU32 (p + 4#64) .full l) =
      ptsToU64 p .full (BitVec.zeroExtend 64 r ||| (BitVec.zeroExtend 64 l <<< 32)) := by
  dsimp only [ptsToU32, ptsToU64]
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 r) (bs2 := leBytes32 l) (by simp)
  rw [show (leBytes32 r).length = 4 from rfl, show p + BitVec.ofNat 64 4 = p + 4#64 from rfl] at h1
  rw [← h1, (pair32_word64_bytes r l).2.2]

/-! ## 2. Sub-Window, BLR, & Conditional Deallocation Combinators -/

theorem b16_reaches_with_maxLogSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (subAtom : CodeAtom) (startOff : Nat) {ctx P R : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hperm : P ⊢ ctx ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc
      (ctx ∗ ptsToU64
        ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).symAddr
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_pers_extract hlog Entails.rfl ?_)
  dsimp only [MaxLogOffCtx, LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym]
  exact hk

theorem b16_reaches_with_roSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (subAtom : CodeAtom) (roAtom : ObjDataAtom) (startOff : Nat)
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ AtomSep.RODataAtomLoaded roAtom pl)
    (hne : roAtom.id ≠ subAtom.id := by decide)
    (hnorel : roAtom.relocs = [] := by decide)
    (hlen : roAtom.bytes.length = roAtom.size := by decide)
    (hperm : P ⊢ ctx ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc
      (ctx ∗ ptsTo
        ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).atomAddr roAtom.id)
        .discarded roAtom.bytes ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_pers_extract (Q := ptsTo
      ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).atomAddr roAtom.id)
      .discarded roAtom.bytes) ?_ Entails.rfl hk)
  rw [shiftAtomPl_atomAddr_ne pl bug16MdpClosureAtom.id subAtom.id roAtom.id startOff hne]
  exact Entails.trans hro (roDataAtomLoaded_noRelocs hnorel hlen)

/-- Generic framed sub-window step combinator subsuming `step_sub`, `drop_fut_noop`,
`cond_dealloc_sub`, and `cond_dealloc_slot`. -/
theorem b16_reaches_frame_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (_d : Bug16MdpDeps pl ctx m F K pops sops abortPre)
    (subAtom : CodeAtom) (startOff : Nat) (endOff : BitVec 64)
    (r : MachineRegs) {pcStart : BitVec 64} {LocalIn LocalOut Pre Frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hframe : Pre ⊢ ((CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn r ∗ LocalIn) ∗ Frame)
    (hstep : ∀ [SepPersistent (CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)],
      Reaches onExit pcStart
        ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r ∗ LocalIn)
        (fun pc' => ⌜pc' = (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).atomAddr
          subAtom.id + endOff⌝ ∗ ∃ₛ r', ⌜CalleeSavedPreserved r r'⌝ ∗
          regsOwn r' ∗ LocalOut))
    (hcont : ∀ r', CalleeSavedPreserved r r' →
      Reaches onExit ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).atomAddr
        subAtom.id + endOff)
        ((CodeAtomLoaded subAtom
          (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
          regsOwn r' ∗ LocalOut ∗ Frame) post) :
    Reaches onExit pcStart Pre post := by
  let c := CodeAtomLoaded subAtom
    (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx
  have hframe' : Pre ⊢ (c ∗ regsOwn r ∗ LocalIn) ∗ (c ∗ Frame) :=
    Entails.trans hframe
      (by dsimp only [c]; (conv_lhs => rw [pers_dup (CodeAtomLoaded _ _ ∗ ctx)]); sep_perm)
  refine reaches_bind_framed hframe' (@hstep inferInstance) fun pc' => ?_
  sym_open_inv as ⟨r', hpc', hcs'⟩; rw [hpc']
  exact Reaches.mono_pre (by dsimp only [c]; sep_perm) (hcont r' hcs')

/-- Enter a Bug16 MDP sub-atom window and optionally instantiate `NoVeneerAt` offsets. -/
syntax "b16_enter " ident ident ident term:max (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| b16_enter $d $win $ok $off) =>
    `(tactic| (
      refine reaches_with_b16Sub $win $off 0 ($d).mdp_code ($d).no_veneers $ok rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
      have _ := hcode))
  | `(tactic| b16_enter $d $win $ok $off [$vs,*]) => do
    let mut stmts : Array (Lean.TSyntax `tactic) := #[
      ← `(tactic| refine reaches_with_b16Sub $win $off 0 ($d).mdp_code ($d).no_veneers $ok rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_),
      ← `(tactic| have _ := hcode)
    ]
    for v in vs.getElems do
      stmts := stmts.push (← `(tactic| have _ := hven ($win).id $v))
    `(tactic| ($stmts;*))

theorem b16_blr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {subAtom : CodeAtom} {startOff : Nat}
    {rb : MachineRegs} {cap : Nat} {spec : AbiSpec} {calleePc : BitVec 64}
    {Pre Frame : SepProp} {post : BitVec 64 → SepProp}
    (hcallee : AbiCallOk onExit calleePc ctx spec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : Pre ⊢ (CodeAtomLoaded subAtom
      (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
      regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame)
    (hcont : ∀ r', CalleeSavedPreserved rb r' →
      Reaches onExit rb.x30 ((CodeAtomLoaded subAtom
        (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx) ∗
        regsOwn r' ∗ StackBelow rb.sp cap ∗ spec.post rb r' ∗ Frame) post) :
    Reaches onExit calleePc Pre post :=
  reaches_blr_call (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hcallee) hsp rfl hcap hpre hcont

macro "b16_cond_dealloc " d:ident subAtom:ident startOff:term:max cap:ident hcap63:ident
    bufPtr:ident pa:ident sa:ident : tactic =>
  `(tactic| (
    dsimp only [OptBlockOwn]
    sym_branch hbr_z
    · have hcz : $cap = 0 := (cap64_zero_iff $hcap63).mp (by simpa using hbr_z)
      subst hcz; simp only [↓reduceIte]; sym_bind_regs rOut
      refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
      refine Entails.trans ?_ (sepExists_intro _ rOut)
      exact pure_sepConj_intro_left cs_of_fields
        (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
    · have hcnz : $cap ≠ 0 := fun h0 => by subst h0; simp at hbr_z
      simp only [hcnz, ↓reduceIte]; sym_steps
      sym_call (liftB16SymOk $subAtom $startOff (Bug16MdpDeps.dealloc_ok $d $bufPtr $cap $pa $sa))
      sym_bind_regs rOut
      have hcsDealloc := ‹CalleeSavedPreserved _ _›
      refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
      refine Entails.trans ?_ (sepExists_intro _ rOut)
      exact pure_sepConj_intro_left
        (cs_of_fields (hd8 := hcsDealloc.d8_eq) (hd9 := hcsDealloc.d9_eq)
          (hd10 := hcsDealloc.d10_eq) (hd11 := hcsDealloc.d11_eq)
          (hd12 := hcsDealloc.d12_eq) (hd13 := hcsDealloc.d13_eq)
          (hd14 := hcsDealloc.d14_eq) (hd15 := hcsDealloc.d15_eq))
        (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))))

macro "b16_cond_dealloc_slot " _ctx:ident d:ident m:ident subAtom:ident startOff:term:max
    nextOff:term:max rPre:ident spF:ident rem:term:max slotPtr:term:max bufPtr:ident cap:ident
    hcap63:ident pa:ident sa:ident rOut:ident hcsOut:ident : tactic =>
  `(tactic| (
    refine b16_reaches_frame_sub $d $subAtom $startOff $nextOff $rPre
      (LocalIn := StackBelow $spF $rem ∗ ptsToU64 $slotPtr .full $bufPtr ∗
        OptBlockOwn ($m).Block $bufPtr $cap ∗ ($m).Heap $pa $sa)
      (LocalOut := StackBelow $spF $rem ∗ ptsToU64 $slotPtr .full $bufPtr ∗ ($m).Heap $pa $sa)
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (fun [_] => by b16_cond_dealloc $d $subAtom $startOff $cap $hcap63 $bufPtr $pa $sa)
      fun $rOut $hcsOut => ?_))

macro "b16_drop_fut_noop_step " _ctx:ident d:ident subAtom:ident startOff:term:max
    nextOff:term:max rPre:ident spF:ident rem:term:max hspAl:ident rOut:ident hcsOut:ident : tactic =>
  `(tactic| (
    refine b16_reaches_frame_sub $d $subAtom $startOff $nextOff $rPre
      (LocalIn := StackBelow $spF $rem) (LocalOut := StackBelow $spF $rem)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_bind_regs rD0
          refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
          refine Entails.trans ?_ (sepExists_intro _ rD0)
          exact pure_sepConj_intro_left cs_of_fields
            (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))
        · sym_steps; sym_step; sym_bind_regs rCD
          exact b16_blr (subAtom := $subAtom) (startOff := $startOff) (rb := rCD) (cap := $rem)
            (Bug16MdpDeps.noop_drop_ok $d) $hspAl (by dsimp [noopRetSpec]; omega)
            (by dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl)
            fun rD1 hcsD1 => by
              refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
              refine Entails.trans ?_ (sepExists_intro _ rD1)
              exact pure_sepConj_intro_left (CalleeSavedPreserved.trans cs_of_fields hcsD1)
                (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)))
      fun $rOut $hcsOut => ?_))

theorem b16_args_to_pairs7 (pl : LinkPlacement) (p : BitVec 64) (a : MdpFrontArgs) :
    MdpArgsBlock pl p a =
      (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr) ∗
        ptsTo (p + 0x10#64) .full (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr) ∗
        ptsTo (p + 0x20#64) .full
          (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 a.identityStorePtr) ∗
        ptsTo (p + 0x30#64) .full
          (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr) ∗
        ptsTo (p + 0x40#64) .full
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 a.signedPreKeyStorePtr) ∗
        ptsTo (p + 0x50#64) .full
          (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr) ∗
        ptsTo (p + 0x60#64) .full
          (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) := by
  dsimp only [MdpArgsBlock]
  rw [← ptsToU64_pair_eq p, ← ptsToU64_pair_eq (p + 0x10#64), ← ptsToU64_pair_eq (p + 0x20#64),
    ← ptsToU64_pair_eq (p + 0x30#64), ← ptsToU64_pair_eq (p + 0x40#64),
    ← ptsToU64_pair_eq (p + 0x50#64), ← ptsToU64_pair_eq (p + 0x60#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem b16_ptsTo_u64x4 (q w0 w1 w2 w3 : BitVec 64) :
    ptsTo q .full (leBytes64 w0 ++ leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) =
      (ptsToU64 q .full w0 ∗ ptsToU64 (q + 8#64) .full w1 ∗
        ptsToU64 (q + 16#64) .full w2 ∗ ptsToU64 (q + 24#64) .full w3) := by
  rw [ptsTo_append (addr := q) (by simp),
    show (leBytes64 w0 ++ leBytes64 w1).length = 16 from rfl,
    ← ptsToU64_pair_eq q w0 w1, ← ptsToU64_pair_eq (q + 16#64) w2 w3]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem b16_ptsTo_u64x4_r (q w0 w1 w2 w3 : BitVec 64) :
    ptsTo q .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) =
      (ptsToU64 q .full w0 ∗ ptsToU64 (q + 8#64) .full w1 ∗
        ptsToU64 (q + 16#64) .full w2 ∗ ptsToU64 (q + 24#64) .full w3) := by
  rw [← List.append_assoc, b16_ptsTo_u64x4]

theorem b16_pack_mdpArgsBlock (pl : LinkPlacement) (p : BitVec 64) (a : MdpFrontArgs) :
    (ptsTo p .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
        (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
      ptsTo (p + 0x20#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++
        leBytes64 a.identityStorePtr ++ (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++
        leBytes64 a.preKeyStorePtr)) ∗
      ptsTo (p + 0x40#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes64 a.signedPreKeyStorePtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
        leBytes64 a.kyberPreKeyStorePtr)) ∗
      ptsTo (p + 0x60#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++
        leBytes64 a.csprngPtr)) = MdpArgsBlock pl p a := by
  rw [b16_ptsTo_u64x4, b16_ptsTo_u64x4, b16_ptsTo_u64x4, ← ptsToU64_pair_eq (p + 0x60#64)]
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem b16_ext_dirOwn_eq :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn = LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn := by
  have hs : LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirEntrySliceOwn =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn := by
    funext blk bp dq ch; induction ch generalizing bp with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirEntrySliceOwn,
        LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
      rw [ih]
  funext blk p pp pl dq ch
  unfold LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
  rw [hs]

theorem cliAddressOwn_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nm : List (BitVec 8)) (dev : BitVec 8) :
    CliAddressOwn block ptr dq nm dev ⊢
      ∃ₛ pad7 : List (BitVec 8), ⌜pad7.length = 7⌝ ∗
        CliAddressRef block ptr dq nm dev ∗
        ((CliAddressRef block ptr dq nm dev ∗ ptsTo (ptr + 25#64) dq pad7) -∗
          CliAddressOwn block ptr dq nm dev) ∗
        ptsTo (ptr + 25#64) dq pad7 := by
  unfold CliAddressOwn CliAddressRef
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hp32, hl7⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  simp only [pure_eq_emp hl7, pure_eq_emp hp32, emp_sepConj]
  have hwand : emp ⊢
      ((RustVecU8Own block ptr dq nm ∗ ptsToU8 (ptr + 24#64) dq dev) ∗
          ptsTo (ptr + 25#64) dq pad7) -∗
        (∃ₛ p7 : List (BitVec 8), ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ p7.length = 7⌝ ∗
          RustVecU8Own block ptr dq nm ∗ ptsToU8 (ptr + 24#64) dq dev ∗
          ptsTo (ptr + 25#64) dq p7) := by
    refine sepImp_intro ?_
    rw [emp_sepConj]
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    rw [pure_eq_emp ⟨hp32, hl7⟩, emp_sepConj]; sep_perm
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact Entails.trans (sepConj_mono_right _ hwand) (by sep_perm)

/-! ## 3. Shared Byte/Word Simplification Lemmas -/

theorem b16_setWidth64_append64 (b a : BitVec 64) : BitVec.setWidth 64 (b ++ a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]

theorem b16_truncate64_append64 (b a : BitVec 64) : (b ++ a).truncate 64 = a :=
  b16_setWidth64_append64 b a

theorem b16_leBytes128_word128_pair64 (x y : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x ++ leBytes64 y := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

theorem b16_leBytes128_append64 (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  have h : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a := by simp
  rw [← h, b16_leBytes128_word128_pair64]

theorem b16_readSlice16_pair64 (x y : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 x ++ leBytes64 y) 0 16 = leBytes64 x ++ leBytes64 y := rfl

theorem b16_word64_pair64_0 (x y : BitVec 64) :
    word64OfBytesLE (leBytes64 x ++ leBytes64 y) 0 = x := by
  have h : leBytes64 (word64OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun bs => word64OfBytesLE bs 0) h

theorem b16_word64_pair64_8 (x y : BitVec 64) :
    word64OfBytesLE (leBytes64 x ++ leBytes64 y) 8 = y := by
  have h : leBytes64 (word64OfBytesLE (leBytes64 x ++ leBytes64 y) 8) = leBytes64 y := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 y)).take 8 = leBytes64 y
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun bs => word64OfBytesLE bs 0) h

theorem b16_zext128_trunc64 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 128 by omega, decide_true, Bool.true_and]

theorem b16_word128_leBytes64_4_16 (w0 w1 w2 w3 : BitVec 64) :
    leBytes128 (word128OfBytesLE
      (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) 16) =
    leBytes64 w2 ++ leBytes64 w3 := by
  have hl0 : (leBytes64 w0).length = 8 := by simp
  have hl1 : (leBytes64 w1).length = 8 := by simp
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_append, hl0,
    List.drop_eq_nil_of_le (by omega), List.nil_append, show (16 : Nat) - 8 = 8 from rfl,
    List.drop_append, hl1, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show (8 : Nat) - 8 = 0 from rfl, List.drop_zero, List.take_of_length_le (by simp)]

theorem b16_readSlice8_pair32 (d0 d1 : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 d0 ++ leBytes32 d1) 0 8 = leBytes32 d0 ++ leBytes32 d1 := rfl

theorem b16_word32_pair32_0 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 0 = d0 := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 0) = leBytes32 d0 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
    congrArg (fun bs => word32OfBytesLE bs 0) h

theorem b16_word32_pair32_4 (d0 d1 : BitVec 32) :
    word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4 = d1 := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 d0 ++ leBytes32 d1) 4) = leBytes32 d1 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes32 d1)).take 4 = leBytes32 d1
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
    congrArg (fun bs => word32OfBytesLE bs 0) h

theorem b16_leBytes128_word128_exact {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

/-! ## 4. Shared Application, Wand, BitVec, Cleanup, & Witness Bundles -/

theorem b16_apply {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hsub : A ⊢ B) (hperm : P ⊢ A ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc (B ∗ R) post) : Reaches onExit pc P post :=
  reaches_apply_sub hsub hperm hk

theorem b16_cap_ne_niche {c : Nat} (hc : c < 2 ^ 63) : BitVec.ofNat 64 c + 1#64 ≠ 0#64 := by
  intro h; have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, ofNat64_toNat (by omega)] at ht; simp at ht; omega

theorem b16_ofNat64_ne_zero {n : Nat} (hne : n ≠ 0) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 :=
  fun h => hne ((ofNat64_eq_zero_iff hlt).mp (beq_iff_eq.mpr h))

theorem b16_repack_pm (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64) (dq : Dfrac)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (pad7 : List (BitVec 8)) (hct : ctPtr.toNat + 248 ≤ 2 ^ 64) (hpad : pad7.length = 7) :
    (SignalMessageOwn block ctPtr dq pm.message innerAddrs ∗
      OptPreKeyIdAt (ctPtr + 0x78#64) dq pm.preKeyId ∗
      RustBoxSliceOwn block (ctPtr + 0x80#64) dq pm.serialized ∗
      OptKyberPayloadOwn block (ctPtr + 0x90#64) dq pm.kyberPayload ∗
      PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗
      IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗
      ptsToU32 (ctPtr + 0xe8#64) dq pm.registrationId ∗
      ptsToU32 (ctPtr + 0xec#64) dq pm.signedPreKeyId ∗
      ptsToU8 (ctPtr + 0xf0#64) dq pm.messageVersion ∗
      ptsTo (ctPtr + 0xf1#64) dq pad7) ⊢
      PreKeySignalMessageOwn block ctPtr dq pm innerAddrs := by
  unfold PreKeySignalMessageOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨hct, hpad⟩, emp_sepConj]; exact Entails.rfl

theorem b16_forget_mdpArgs (pl : LinkPlacement) (p : BitVec 64) (a : MdpFrontArgs) :
    MdpArgsBlock pl p a ⊢ |==> ptsToUninit p 112 := by
  dsimp only [MdpArgsBlock]
  have hseg := ptsToUninit_split_segs p 112 [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  rw [hseg]
  have u0 := bupd_u64 p (v := a.ctPtr); have u1 := bupd_u64 (p + 8#64) (v := a.remoteAddrPtr)
  have u2 := bupd_u64 (p + 16#64) (v := a.localAddrPtr); have u3 := bupd_u64 (p + 24#64) (v := a.sessionStorePtr)
  have u4 := bupd_u64 (p + 32#64) (v := pl.atomAddr sessionStoreVtAtom.id)
  have u5 := bupd_u64 (p + 40#64) (v := a.identityStorePtr)
  have u6 := bupd_u64 (p + 48#64) (v := pl.atomAddr identityStoreVtAtom.id)
  have u7 := bupd_u64 (p + 56#64) (v := a.preKeyStorePtr)
  have u8 := bupd_u64 (p + 64#64) (v := pl.atomAddr preKeyStoreVtAtom.id)
  have u9 := bupd_u64 (p + 72#64) (v := a.signedPreKeyStorePtr)
  have u10 := bupd_u64 (p + 80#64) (v := pl.atomAddr signedPreKeyStoreVtAtom.id)
  have u11 := bupd_u64 (p + 88#64) (v := a.kyberPreKeyStorePtr)
  have u12 := bupd_u64 (p + 96#64) (v := pl.atomAddr kyberPreKeyStoreVtAtom.id)
  have u13 := bupd_u64 (p + 104#64) (v := a.csprngPtr)
  sep_frame

/-- Core callee-saved registers + SIMD `v10..v15` invariant across all `Bug16` MDP phases. -/
abbrev B16CoreRegs (rb0 r : MachineRegs) (a : MdpFrontArgs) : Prop :=
  r.sp = rb0.sp - 0xd10#64 ∧ r.x19 = a.futPtr ∧ r.x20 = a.pollSretPtr ∧
  r.x29 = rb0.sp - 0x60#64 ∧ SimdV10To15Eq rb0 r

/-- Witness data bundle shared across `Bug16.DecryptPrekey3`, `Bug16.MainRecv`, and `Synthetic.Bug16`. -/
structure B16Wit where
  entries : Arm64.FsPath → Option Arm64.FsEntry
  pm : PreKeySignalMessage
  rName : List (BitVec 8)
  rDev : BitVec 8
  lName : List (BitVec 8)
  lDev : BitVec 8
  chIdOwn : List (List (BitVec 8) × List (BitVec 8))
  chIdPeers : List (List (BitVec 8) × List (BitVec 8))
  chSpk : List (List (BitVec 8) × List (BitVec 8))
  chOt : List (List (BitVec 8) × List (BitVec 8))
  chLr : List (List (BitVec 8) × List (BitVec 8))
  spkRec : SignedPreKeyRecordStructure
  kpkRec : SignedPreKeyRecordStructure
  ourSpkKp : KeyPair
  kp : KyberPayload
  kpkPub : List (BitVec 8)
  kpkSec : List (BitVec 8)
  ourIk : IdentityKey
  ourIdSk : PrivateKey
  bobSd0 : ProtoSessionData
  bobSd1 : ProtoSessionData
  sc : ProtoChainData
  localRegId : BitVec 32
  serBytes : List (BitVec 8)

/-- Standard store/address/ciphertext ownership bundle threaded through `Bug16` MDP phases. -/
abbrev B16StoresOwn (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (a : MdpFrontArgs) (dqCt dqR dqL dqIdOwn dqIdPeers dqSpk dqOt dqLr : Dfrac)
    (innerAddrs : Option (List (BitVec 8))) (w : B16Wit)
    (sessCh : List (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  PreKeySignalMessageOwn block a.ctPtr dqCt w.pm innerAddrs ∗
  CliAddressOwn block a.remoteAddrPtr dqR w.rName w.rDev ∗
  CliAddressOwn block a.localAddrPtr dqL w.lName w.lDev ∗
  DirOwn block a.identityStorePtr 1#64 0 dqIdOwn w.chIdOwn ∗
  DirOwn block (a.identityStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dqIdPeers w.chIdPeers ∗
  DirOwn block a.signedPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk w.chSpk ∗
  DirOwn block a.kyberPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqOt w.chOt ∗
  DirOwn block (a.kyberPreKeyStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqLr w.chLr ∗
  DirOwn block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full sessCh

/-- Step a `sym_call`, bind post-call registers, and propagate `SimdV10To15Eq`. -/
macro "b16_call_simd " call:term "," rb0:ident "," hsimdIn:ident ","
    rOut:ident "," hcsOut:ident "," hsimdOut:ident : tactic =>
  `(tactic| (
    sym_call $call
    sym_bind_regs $rOut; have $hcsOut := ‹CalleeSavedPreserved _ _›
    have $hsimdOut : SimdV10To15Eq $rb0 $rOut :=
      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd $hsimdIn) $hcsOut)))

theorem b16_alloc_u8_pure {n pa sa : Nat} (hpos : 1 ≤ n)
    (hmax : n ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hpa : VerifiedLibraries.Mallocng.Pure.mallocPhysCost n ≤ pa)
    (hsa : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧
    (BitVec.ofNat 64 n).toNat ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
    VerifiedLibraries.Mallocng.Pure.mallocPhysCost (BitVec.ofNat 64 n).toNat ≤ pa ∧
    VerifiedLibraries.Mallocng.Pure.mallocSlotsCost (BitVec.ofNat 64 n).toNat ≤ sa :=
  LibsignalBinary.Proofs.Cli.RatchetClone0.alloc_u8_pure hpos hmax hpa hsa

theorem b16_memcpy_u8_pure {n : Nat} {dst src : BitVec 64}
    (hmax : n ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hdst : dst.toNat + n ≤ 2 ^ 64) (hsrc : src.toNat + n ≤ 2 ^ 64) :
    n = (BitVec.ofNat 64 n).toNat ∧
    dst.toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 ∧
    src.toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 :=
  LibsignalBinary.Proofs.Cli.RatchetClone0.memcpy_u8_pure hmax hdst hsrc

/-- Drop a boxed future via its noop drop fn and deallocate its heap slot. -/
macro "b16_drop_fut_and_free " ctx:ident d:ident win:ident startOff:term:max
    nextOff:term:max rPre:ident spF:ident rem:term:max hspAl:ident
    rb0:ident hsimdIn:ident ptr:term:max sz:term:max pa:term:max sa:term:max
    rOut:ident hcsOut:ident hsimdOut:ident : tactic =>
  `(tactic| (
    sym_bind_regs $rPre
    b16_drop_fut_noop_step $ctx $d $win $startOff $nextOff $rPre $spF $rem $hspAl rD_tmp hcsD_tmp
    have hsimdD_tmp : SimdV10To15Eq $rb0 rD_tmp :=
      simdV10To15Eq_step (simdV10To15Eq_upd $hsimdIn) hcsD_tmp
    b16_rw_cs $rPre hcsD_tmp
    sym_steps
    b16_call_simd (liftB16SymOk $win $startOff (($d).dealloc_ok $ptr $sz $pa $sa)),
      $rb0, hsimdD_tmp, $rOut, $hcsOut, $hsimdOut
    clear hsimdD_tmp))

/-- Execute one non-empty `Vec<u8>::clone` (zero check + shim + alloc + null check + memcpy). -/
macro "b16_clone_vec " d:ident "," win:ident "," base:term:max ","
    rb0:ident "," hsimdIn:ident "," bs:term "," hne:ident "," hmax:ident "," hbufBnd:ident ","
    pa:term "," sa:term ","
    offCheck:num "," offShim:num "," offAlloc:num ","
    offNull:num "," offMemcpy:num ","
    rS:ident "," hcsS:ident "," rA:ident "," hcsA:ident ","
    hoNe:ident "," hoBnd:ident ","
    rM:ident "," hcsM:ident "," hsimdM:ident : tactic =>
  `(tactic| (
    sym_steps to $offCheck; sym_branch hbr_lz
    · exact False.elim ((b16_ofNat64_ne_zero $hne (by omega)) (by simpa using hbr_lz))
    sym_steps to $offShim
    b16_call_simd (liftB16SymOk $win $base ($d).no_alloc_shim_ok), $rb0, $hsimdIn, $rS, $hcsS, hsimdS_tmp
    sym_steps to $offAlloc
    have ⟨_, _, _, _, _, _⟩ :=
      b16_alloc_u8_pure (n := ($bs).length) (pa := $pa) (sa := $sa) (by omega) $hmax (by omega) (by omega)
    sym_call (liftB16SymOk $win $base (($d).alloc_ok $pa $sa))
    sym_bind_regs $rA; have $hcsA := ‹CalleeSavedPreserved _ _›
    have hsimdA_tmp : SimdV10To15Eq $rb0 $rA := simdV10To15Eq_upd (simdV10To15Eq_step hsimdS_tmp $hcsA)
    sym_open_inv
    have $hoNe : ($rA).x0 ≠ 0#64 := by assumption
    have $hoBnd : ($rA).x0.toNat + (BitVec.ofNat 64 ($bs).length).toNat ≤ 2 ^ 64 := by assumption
    rw [ofNat64_toNat (by omega : ($bs).length < 2 ^ 64)] at $hoBnd ⊢
    have ⟨_, _, _⟩ := b16_memcpy_u8_pure (n := ($bs).length) $hmax $hoBnd $hbufBnd
    sym_steps to $offNull; sym_branch hbr_az
    · exact False.elim ($hoNe (by simpa using hbr_az))
    sym_steps to $offMemcpy
    b16_call_simd (liftB16SymOk $win $base (($d).memcpy_uninit_ok .full $bs)), $rb0, hsimdA_tmp, $rM, $hcsM, $hsimdM
    clear hsimdS_tmp hsimdA_tmp))

end BugInjection.Proofs.Computational.Bug16.Kit
