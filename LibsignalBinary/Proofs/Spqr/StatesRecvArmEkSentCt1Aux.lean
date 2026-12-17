/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 `States::recv` `SendEk::EkSentCt1Received` Word-Level Relocator

Word-level `Words63` relocator for `ChunkedEkSentCt1ReceivedOwn` used by
`Cli.LinkSpqrPanicsEkCt2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails ptsTo ptsToU64 ptsToUninit Reaches
  emp sepConj_assoc sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_spqrByteVecOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedEkSentCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  resultErrNicheWord cap_ne_niche_words
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  bs_split ptsTo_merge_zero ptsTo_merge_off reaches_open_exists reaches_reloc_focus
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words63 bs_words3 bs_words7 bs_words8
  Words8.toBytes_length Words63.toBytes_length
  reaches_pure_in reaches_merge_ptsTo_off
)

attribute [local simp] Words8.toBytes_length Words63.toBytes_length

/-! ## `Words63` Relocator for `ChunkedEkSentCt1ReceivedOwn` -/

private theorem byteVecOwn_reloc_niche (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full v ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ w1 : BitVec 64, ∃ₛ w2 : BitVec 64, ∃ₛ H : SepProp,
        ⌜w0 ≠ vecNoneNicheWord ∧ w0 ≠ resultErrNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) ∗ H) ⊢
              SpqrByteVecOwn block dst .full v)⌝ ∗
        ptsTo ptr .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) ∗ H := by
  unfold SpqrByteVecOwn
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨_, hlen, hcap, hnz, hbnd_buf⟩
  let w0 := BitVec.ofNat 64 cap
  let w2 := BitVec.ofNat 64 v.length
  let bs := leBytes64 w0 ++ (leBytes64 bufPtr ++ leBytes64 w2)
  let H : SepProp :=
    if cap = 0 then emp
    else ptsTo bufPtr .full v ∗
      (if (.full : Dfrac) = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
       else emp)
  obtain ⟨hn1, hn2⟩ := cap_ne_niche_words hcap
  have hm1 := ptsTo_merge_off ptr 8 16 (leBytes64 bufPtr) (leBytes64 w2) rfl (by simp)
  have hm0 := ptsTo_merge_zero ptr 8 (leBytes64 w0) (leBytes64 bufPtr ++ leBytes64 w2) rfl (by simp)
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ w2)
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨hn1, hn2, fun dst hdst => ?_⟩ ?_
  · have hd0 :=
      (ptsTo_merge_zero dst 8 (leBytes64 w0) (leBytes64 bufPtr ++ leBytes64 w2) rfl (by simp)).symm
    have hd1 := (ptsTo_merge_off dst 8 16 (leBytes64 bufPtr) (leBytes64 w2) rfl (by simp)).symm
    rw [hd0, hd1]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdst, hlen, hcap, hnz, hbnd_buf⟩ (by sep_perm)
  · change (ptsTo ptr .full (leBytes64 w0) ∗ ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (ptr + 16#64) .full (leBytes64 w2) ∗ H) ⊢ ptsTo ptr .full bs ∗ H
    rw [← sepConj_assoc (ptsTo (ptr + 8#64) .full (leBytes64 bufPtr)), hm1, ← sepConj_assoc, hm0]
    exact Entails.rfl

private theorem merge_ptsTo_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o2 : Nat)
    (b1 b2 : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hlen : b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc (ptsTo base .full (b1 ++ b2) ∗ rest) post)
    (hperm : Pall ⊢
      (ptsTo base .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  rw [ptsTo_merge_zero base o2 b1 b2 hlen h64]
  exact hk

theorem reaches_reloc_ekSentCt1_words {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    {post : BitVec 64 → SepProp}
    (hptr_bnd : ptr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hk : ∀ (c : Words63) (H : SepProp),
      c.b1.w4 = s.uc.epoch →
      c.b0.w0 ≠ vecNoneNicheWord →
      c.b0.w0 ≠ resultErrNicheWord →
      (∀ dst : BitVec 64, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
        (ptsTo dst .full c.toBytes ∗ H) ⊢ ChunkedEkSentCt1ReceivedOwn block dst .full s) →
      Reaches onExit pc (ptsTo ptr .full c.toBytes ∗ H ∗ rest) post)
    (hperm : Pall ⊢ ChunkedEkSentCt1ReceivedOwn block ptr .full s ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn AuthenticatorOwn
  refine reaches_pure_in (ptr.toNat + 0x1f8 ≤ 2 ^ 64) fun _ => ?_
  refine reaches_pure_in (ptr.toNat + 0x68 ≤ 2 ^ 64) fun _ => ?_
  refine reaches_pure_in (ptr.toNat + 48 ≤ 2 ^ 64) fun _ => ?_
  refine Reaches.mono_pre (by
    sep_rw [byteVecOwn_reloc_niche block ptr s.uc.auth.rootKey]; exact Entails.rfl) ?_
  refine reaches_open_exists (fun r0 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun r1 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun r2 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun Hr => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in
    (r0 ≠ vecNoneNicheWord ∧ r0 ≠ resultErrNicheWord ∧
      (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 r0 ++ (leBytes64 r1 ++ leBytes64 r2)) ∗ Hr) ⊢
          SpqrByteVecOwn block dst .full s.uc.auth.rootKey))
    fun ⟨hn1, hn2, hrec_rk⟩ => ?_
  refine reaches_reloc_focus (ptr := ptr + 24#64)
    (relocatable_spqrByteVecOwn block s.uc.auth.macKey)
    (add_ofNat_bound (ptr := ptr) (n1 := 24) (n2 := 24) (by omega))
    (fun mkBs Hmk hmk hrec_mk => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := ptr + 0x30#64) (relocatable_spqrByteVecOwn block s.uc.dk)
    (add_ofNat_bound (ptr := ptr) (n1 := 48) (n2 := 24) (by omega))
    (fun dkBs Hdk hdk hrec_dk => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := ptr + 0x48#64) (relocatable_spqrByteVecOwn block s.uc.ct1)
    (add_ofNat_bound (ptr := ptr) (n1 := 72) (n2 := 24) (by omega))
    (fun ct1Bs Hct1 hct1 hrec_ct1 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := ptr + 0x68#64)
    (relocatable_polyDecoderOwn block s.receiving_ct2)
    (add_ofNat_bound (ptr := ptr) (n1 := 104) (n2 := 400) (by omega))
    (fun decBs Hdec hdec hrec_dec => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words3 hmk with ⟨m0, m1, m2, rfl⟩
  rcases bs_words3 hdk with ⟨d0, d1, d2, rfl⟩
  rcases bs_words3 hct1 with ⟨k0, k1, k2, rfl⟩
  rcases bs_split (n1 := 24) (n2 := 376) hdec with ⟨dh, dt, hdh, hdt, rfl⟩
  rcases bs_words3 hdh with ⟨p0, p1, p2, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 312) hdt with ⟨x2, r2', hx2, hr2, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 248) hr2 with ⟨x3, r3', hx3, hr3, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 184) hr3 with ⟨x4, r4', hx4, hr4, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 120) hr4 with ⟨x5, r5', hx5, hr5, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 56) hr5 with ⟨x6, r6', hx6, hr6, rfl⟩
  rcases bs_words8 hx2 with ⟨b2, rfl⟩
  rcases bs_words8 hx3 with ⟨b3, rfl⟩
  rcases bs_words8 hx4 with ⟨b4, rfl⟩
  rcases bs_words8 hx5 with ⟨b5, rfl⟩
  rcases bs_words8 hx6 with ⟨b6, rfl⟩
  rcases bs_words7 hr6 with ⟨w0, w1, w2, w3, w4, w5, w6, rfl⟩
  let c : Words63 :=
    ⟨⟨r0, r1, r2, m0, m1, m2, d0, d1⟩,
     ⟨d2, k0, k1, k2, s.uc.epoch, p0, p1, p2⟩,
     b2, b3, b4, b5, b6, w0, w1, w2, w3, w4, w5, w6⟩
  let rkBs := leBytes64 r0 ++ (leBytes64 r1 ++ leBytes64 r2)
  let mkBs' := leBytes64 m0 ++ (leBytes64 m1 ++ leBytes64 m2)
  let dkBs' := leBytes64 d0 ++ (leBytes64 d1 ++ leBytes64 d2)
  let ct1Bs' := leBytes64 k0 ++ (leBytes64 k1 ++ leBytes64 k2)
  let decBs' := (leBytes64 p0 ++ (leBytes64 p1 ++ leBytes64 p2)) ++
    (b2.toBytes ++ (b3.toBytes ++ (b4.toBytes ++ (b5.toBytes ++ (b6.toBytes ++
      (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))))))))
  refine reaches_merge_ptsTo_off ptr 96 104 (leBytes64 s.uc.epoch) decBs'
    (by simp) (by simp [decBs']) ?_
  refine reaches_merge_ptsTo_off ptr 72 96 ct1Bs' (leBytes64 s.uc.epoch ++ decBs')
    (by simp [ct1Bs']) (by simp [ct1Bs', decBs']) ?_
  refine reaches_merge_ptsTo_off ptr 48 72 dkBs' (ct1Bs' ++ (leBytes64 s.uc.epoch ++ decBs'))
    (by simp [dkBs']) (by simp [dkBs', ct1Bs', decBs']) ?_
  refine reaches_merge_ptsTo_off ptr 24 48 mkBs'
    (dkBs' ++ (ct1Bs' ++ (leBytes64 s.uc.epoch ++ decBs')))
    (by simp [mkBs']) (by simp [mkBs', dkBs', ct1Bs', decBs']) ?_
  refine merge_ptsTo_zero ptr 24 rkBs
    (mkBs' ++ (dkBs' ++ (ct1Bs' ++ (leBytes64 s.uc.epoch ++ decBs'))))
    (by simp [rkBs]) (by simp [rkBs, mkBs', dkBs', ct1Bs', decBs']) ?_
  have hc_eq :
      rkBs ++ (mkBs' ++ (dkBs' ++ (ct1Bs' ++ (leBytes64 s.uc.epoch ++ decBs')))) = c.toBytes := by
    dsimp only [c, rkBs, mkBs', dkBs', ct1Bs', decBs', Words63.toBytes, Words8.toBytes]
    simp only [List.append_assoc]
  rw [hc_eq]
  refine Reaches.mono_pre (by sep_perm)
    (hk c (Hr ∗ Hmk ∗ Hdk ∗ Hct1 ∗ Hdec) rfl hn1 hn2 fun dst hdst => ?_)
  rw [← hc_eq,
      ← ptsTo_merge_zero dst 24 rkBs _ (by simp [rkBs])
        (by simp [rkBs, mkBs', dkBs', ct1Bs', decBs']),
      ← ptsTo_merge_off dst 24 48 mkBs' _ (by simp [mkBs'])
        (by simp [mkBs', dkBs', ct1Bs', decBs']),
      ← ptsTo_merge_off dst 48 72 dkBs' _ (by simp [dkBs'])
        (by simp [dkBs', ct1Bs', decBs']),
      ← ptsTo_merge_off dst 72 96 ct1Bs' _ (by simp [ct1Bs']) (by simp [ct1Bs', decBs']),
      ← ptsTo_merge_off dst 96 104 (leBytes64 s.uc.epoch) decBs' (by simp) (by simp [decBs'])]
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn AuthenticatorOwn
  have hrk_d := hrec_rk dst (by omega)
  have hmk_d := hrec_mk (dst + 24#64) (add_ofNat_bound (by omega))
  have hdk_d := hrec_dk (dst + 0x30#64) (add_ofNat_bound (by omega))
  have hct1_d := hrec_ct1 (dst + 0x48#64) (add_ofNat_bound (by omega))
  have hdec_d := hrec_dec (dst + 0x68#64) (add_ofNat_bound (by omega))
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans (by sep_perm : _ ⊢
      (((ptsTo dst .full rkBs ∗ Hr) ∗ (ptsTo (dst + 24#64) .full mkBs' ∗ Hmk)) ∗
       (ptsTo (dst + 0x30#64) .full dkBs' ∗ Hdk) ∗
       (ptsTo (dst + 0x48#64) .full ct1Bs' ∗ Hct1) ∗
       ptsToU64 (dst + 0x60#64) .full s.uc.epoch) ∗
      (ptsTo (dst + 0x68#64) .full decBs' ∗ Hdec)) ?_
  refine sepConj_mono ?_ hdec_d
  refine pure_sepConj_intro_left (by omega) ?_
  refine sepConj_mono (pure_sepConj_intro_left (by omega) (sepConj_mono hrk_d hmk_d)) ?_
  exact sepConj_mono hdk_d (sepConj_mono hct1_d Entails.rfl)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux
