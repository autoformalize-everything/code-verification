/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.KdfProvNon01 -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineShapeModKemInv -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Actions.ProtocolEvent
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.Literal
import DY.Trace.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.DhSafe
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Specifications.Model.EquationalTheory.Kem

/-!
# One-Step Spine Peel and KEM Twin Closure

Proves `gamma'`-shape twin closure for KEM shared secrets and implicit-rejection keys
(`KemKnownFromTwin`, `IkmHolesKemK`) together with single-step KDF peel lemmas (`peel_outer`,
`peel_rk`, `peel_ikm`) along known-peer-key Double Ratchet and PQXDH spines.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

open DY.Libsignal.PQXDH (errToOption)
open DY.Libsignal.PQXDH.PQXDHEvent (AliceDone)

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (kdfCk kdfRk hmac hkdfBlock1 hkdfBlock2 lit litByte zeroSalt)
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhLabel discontinuity)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvDecStep (shape_concat_tr)

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

/-! ## Shape disjointness -/

theorem shape_concat_inj {l₁ r₁ l₂ r₂ : DY.Bytes}
    (h : (gamma' i S g (Concat.concat l₁ r₁)).shape = (gamma' i S g (Concat.concat l₂ r₂)).shape) :
    (gamma' i S g l₁).shape = (gamma' i S g l₂).shape ∧
    (gamma' i S g r₁).shape = (gamma' i S g r₂).shape := by
  rw [shape_concat_tr, shape_concat_tr] at h; exact concat_injective h

theorem shape_literal_ne_concat (b : ByteArray) (l r : DY.Bytes) :
    (gamma' i S g (Literal.literalToBytes b)).shape ≠ (gamma' i S g (Concat.concat l r)).shape := by
  rw [shape_literalToBytes, shape_concat_tr]; exact literal_ne_concat b _ _

theorem literal_ne_dhPack (b : ByteArray) (p s : DY.Bytes) :
    Literal.literalToBytes b ≠ (({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none
    (F1 := DY.Literal.Literal.SubF) (F2 := DY.DiffieHellman.Dh.SubF) h

theorem shape_literal_ne_dh (b : ByteArray) (pk' r : DY.Bytes) :
    (gamma' i S g (Literal.literalToBytes b)).shape ≠ (gamma' i S g (dh pk' r)).shape := by
  obtain ⟨P, Q, hd, -⟩ := dh_eq_pack_and_or pk' r
  rw [hd, shape_dhPack_c, shape_literalToBytes]; exact literal_ne_dhPack b _ _

theorem shape_concat_ne_dh (l r pk' sk : DY.Bytes) :
    (gamma' i S g (Concat.concat l r)).shape ≠ (gamma' i S g (dh pk' sk)).shape := by
  obtain ⟨P, Q, hd, -⟩ := dh_eq_pack_and_or pk' sk
  rw [hd, shape_dhPack_c, shape_concat_tr]
  exact fun h => DY.BytesView.pack_ne_pack_of_proj_none
    (F1 := DY.Concat.Concat.SubF) (F2 := DY.DiffieHellman.Dh.SubF) h

theorem literalToBytes_inj {b₁ b₂ : ByteArray}
    (h : (Literal.literalToBytes b₁ : DY.Bytes) = Literal.literalToBytes b₂) : b₁ = b₂ := by
  have hv := congrArg (fun u : DY.Bytes => u.view? DY.Literal.Literal.SubF) h
  change DY.Bytes.view? (({ lit := b₁ } : DY.Literal.Literal.SubF DY.Bytes).pack) _ =
    DY.Bytes.view? (({ lit := b₂ } : DY.Literal.Literal.SubF DY.Bytes).pack) _ at hv
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack, Option.some.injEq] at hv
  exact congrArg DY.Literal.Literal.SubF.lit hv

theorem eq_of_shape_eq_literal {b₁ b₂ : ByteArray}
    (h : (gamma' i S g (Literal.literalToBytes b₁)).shape =
      (gamma' i S g (Literal.literalToBytes b₂)).shape) :
    (Literal.literalToBytes b₁ : DY.Bytes) = Literal.literalToBytes b₂ := by
  rwa [shape_literalToBytes, shape_literalToBytes] at h

theorem shape_lit_wr_ne_pq :
    (gamma' i S g (lit "WhisperRatchet")).shape ≠ (gamma' i S g pqxdhLabel).shape := fun h => by
  have h1 := congrArg ByteArray.size (literalToBytes_inj (eq_of_shape_eq_literal i S g h))
  rw [String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray,
    ← String.ofList_toList (s := "WhisperRatchet"), String.toByteArray_ofList,
    ← String.ofList_toList (s := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"),
    String.toByteArray_ofList] at h1
  exact absurd h1 (by decide)

theorem shape_lit_wr_ne_disc :
    (gamma' i S g (lit "WhisperRatchet")).shape ≠ (gamma' i S g discontinuity).shape := fun h => by
  have h1 := congrArg ByteArray.size (literalToBytes_inj (eq_of_shape_eq_literal i S g h))
  rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := "WhisperRatchet"),
    String.toByteArray_ofList] at h1
  exact absurd h1 (by decide)

/-! ## SPQR auth-key label exclusions -/

theorem no7_lit (b : ByteArray) (b1 : DY.Bytes) :
    (gamma' i S g (Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' i S g (Literal.literalToBytes b)).shape :=
  fun h => shape_literal_ne_concat i S g b _ _ h.symm

theorem no7_x1 (L : DY.Bytes) (b1 : DY.Bytes) :
    (gamma' i S g (Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' i S g (Concat.concat L (litByte 1))).shape :=
  fun h => shape_literal_ne_concat i S g _ _ _ (shape_concat_inj i S g h).2.symm

theorem no7_wr2 (X b1 : DY.Bytes) :
    (gamma' i S g (Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' i S g (Concat.concat X (Concat.concat (lit "WhisperRatchet") (litByte 2)))).shape :=
  fun h => shape_lit_wr_ne_pq i S g (shape_concat_inj i S g (shape_concat_inj i S g h).2).1.symm

theorem no7_pq2 (X b1 : DY.Bytes) :
    (gamma' i S g (Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' i S g (Concat.concat X (Concat.concat pqxdhLabel (litByte 2)))).shape := fun h => by
  have h1 := congrArg (fun b : ByteArray => b.data[0]!)
    (literalToBytes_inj (eq_of_shape_eq_literal i S g
      (shape_concat_inj i S g (shape_concat_inj i S g h).2).2))
  exact absurd h1 (by decide)

/-! ## Attacker-knowledge builders and KEM twin closure -/

theorem ak_lit {T : ExecTrace} (b : ByteArray) :
    (Literal.literalToBytes b : DY.Bytes).AttackerKnows T :=
  Literal.attacker_knows_literalToBytes b T

theorem ak_concat {T : ExecTrace} {l r : DY.Bytes} (hl : l.AttackerKnows T)
    (hr : r.AttackerKnows T) : (Concat.concat l r).AttackerKnows T :=
  Concat.attacker_knows_concat l r T hl hr

theorem ak_hmac {T : ExecTrace} {k m : DY.Bytes} (hk : k.AttackerKnows T)
    (hm : m.AttackerKnows T) : (hmac k m).AttackerKnows T :=
  KdfExtract.attacker_knows_kdfExtract k m T hk hm

theorem ak_hkdfBlock1 {T : ExecTrace} {prk info : DY.Bytes} (hp : prk.AttackerKnows T)
    (hi : info.AttackerKnows T) : (hkdfBlock1 prk info).AttackerKnows T :=
  ak_hmac hp (ak_concat hi (ak_lit _))

theorem ak_hkdfBlock2 {T : ExecTrace} {prk info : DY.Bytes} (hp : prk.AttackerKnows T)
    (hi : info.AttackerKnows T) : (hkdfBlock2 prk info).AttackerKnows T :=
  ak_hmac hp (ak_concat (ak_hkdfBlock1 hp hi) (ak_concat hi (ak_lit _)))

theorem ak_split {T : ExecTrace} {l r : DY.Bytes} (h : (Concat.concat l r).AttackerKnows T) :
    l.AttackerKnows T ∧ r.AttackerKnows T := by
  have h1 := Concat.attacker_knows_split _ l.length T h; rwa [Concat.split_concat] at h1

unseal DY.Bytes in
theorem dh_cases_c (pk' r : DY.Bytes) :
    (pk'.view? DY.DiffieHellman.DhPk.SubF = none ∧
      dh pk' r = (({ pk := pk', sk := r } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)) ∨
    ∃ sk2 : DY.Bytes, pk' = dhPk sk2 ∧
      dh pk' r = (if r ≤ sk2 then
          (({ pk := dhPk sk2, sk := r } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)
        else (({ pk := dhPk r, sk := sk2 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)) := by
  have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk'
  dsimp only [CanDH.dh]; revert hpv
  cases pk'.view? DY.DiffieHellman.DhPk.SubF with
  | none => intro _; exact .inl ⟨rfl, rfl⟩
  | some y => intro hpv; exact .inr ⟨y.sk, hpv.symm, rfl⟩

private theorem hole_known {T : ExecTrace} (hT : ReachableTrace T) {pk' w : DY.Bytes} {t : Nat}
    (hpk' : pk'.AttackerKnows T) (hw : w.AttackerKnows T)
    (hsh : (gamma' i S g w).shape = (gamma' i S g (dh pk' (randTerm t 32))).shape) :
    (dh pk' (randTerm t 32)).AttackerKnows T := by
  have hrt : ∀ {x : DY.Bytes} {n : Nat}, x = randTerm n 32 → ∀ {y : DY.Bytes},
      y.AttackerKnows T → (gamma' i S g y).shape = (gamma' i S g x).shape → x.AttackerKnows T := by
    rintro x n rfl y hy hs; rwa [eq_randTerm32_of_shape_eq i S g n hs.symm]
  rcases dh_cases_c pk' (randTerm t 32) with ⟨hview, hd⟩ | ⟨sk2, rfl, hd⟩
  · rw [hd] at hsh; obtain ⟨p₀, s₀, rfl, hp, hs⟩ := dhPack_shape_eq_inv i S g hsh
    rcases dhPack_attackerKnows_inv hT hw with ⟨_, hs₀⟩ | ⟨c, rfl, _, _⟩
    · exact DiffieHellman.attacker_knows_dh _ _ T hpk' (hrt rfl hs₀ hs)
    · rw [shape_dhPk_tr] at hp
      obtain ⟨sk, rfl, _⟩ := view?_dhPk_shape_eq_some_inv i S g pk' _
        (by rw [← hp]; exact DY.BytesView.view_pack (SubF := DY.DiffieHellman.DhPk.SubF) _)
      change DY.Bytes.view? (({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack) _ = none at hview
      rw [DY.BytesView.view_pack (SubF := DY.DiffieHellman.DhPk.SubF)] at hview; cases hview
  · have hdc := DiffieHellman.dh_commutes sk2 (randTerm t 32)
    by_cases hle : randTerm t 32 ≤ sk2
    · simp only [hle, ↓reduceIte] at hd; rw [hd] at hsh
      obtain ⟨p₀, s₀, rfl, hp, hs⟩ := dhPack_shape_eq_inv i S g hsh
      rcases dhPack_attackerKnows_inv hT hw with ⟨_, hs₀⟩ | ⟨c, rfl, hc, hdpk⟩
      · exact DiffieHellman.attacker_knows_dh _ _ T hpk' (hrt rfl hs₀ hs)
      · rw [shape_dhPk_tr, shape_dhPk_tr] at hp
        have hsk2 := (dhPk_attackerKnows_inv hT hpk').elim id fun ⟨n, hn⟩ =>
          hrt hn hc (dhPk_injective hp)
        rw [hdc]
        exact DiffieHellman.attacker_knows_dh _ _ T
          (eq_randTerm32_of_shape_eq i S g t hs.symm ▸ hdpk) hsk2
    · simp only [hle, ↓reduceIte] at hd; rw [hd] at hsh
      obtain ⟨p₀, s₀, rfl, hp, hs⟩ := dhPack_shape_eq_inv i S g hsh
      have hp₀ := eq_dhPk_randTerm32_of_shape_eq i S g t hp.symm; subst hp₀
      rcases dhPack_attackerKnows_inv hT hw with ⟨hp₀, hs₀⟩ | ⟨c, hc_eq, hc, _⟩
      · have hsk2 := (dhPk_attackerKnows_inv hT hpk').elim id fun ⟨n, hn⟩ => hrt hn hs₀ hs
        rw [hdc]; exact DiffieHellman.attacker_knows_dh _ _ T hp₀ hsk2
      · exact DiffieHellman.attacker_knows_dh _ _ T hpk' (dhPk_injective hc_eq ▸ hc)

/-- Any attacker-known twin `R'` with the same `gamma'` shape as `ss` forces `ss` to be
attacker-known. -/
@[expose] def KemKnownFromTwin (T : ExecTrace) (ss : DY.Bytes) : Prop :=
  ∀ R' : DY.Bytes, R'.AttackerKnows T →
    (gamma' i S g R').shape = (gamma' i S g ss).shape → ss.AttackerKnows T

theorem kemKnownFromTwin_of_aliceDone {T : ExecTrace} (hT : ReachableTrace T)
    (hKem32 : AliceKemLen32 i S g T) {t : Nat} {a b : Participant}
    {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes} {ek ct : DY.Bytes}
    {keys : DY.Libsignal.PQXDH.HandshakeKeys}
    (hev : T.EventLoggedAt (AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5)) :
    KemKnownFromTwin i S g T (DY.PQKem.kemEncap pqpk (randTerm (t + 1) 32)).2 := by
  intro R' hR' hsh
  have hlen := hKem32 t a b ikA ikB spk pqpk opk ek ct keys hev
  obtain ⟨pk', e', rfl, _, _, heSh⟩ := Stage1Kyber.eq_kemSS_of_shape_eq_kemSS_len32 i S g hlen hsh
  have heEq := (eq_randTerm32_of_shape_eq i S g (t + 1) heSh.symm).symm; subst heEq
  rcases kemEncap_snd_attackerKnows_inv hT hR' with hkCoin |
      ⟨t', a', b', ikA', ikB', spk', pqpk', opk', ek', ct', keys', hev', hpqEq, hrndEq⟩
  · exact absurd hkCoin (aliceDone_kemCoin_not_attackerKnows hT hev)
  · have ht : t = t' := by have := (Stage1Kyber.randTerm_inj hrndEq).1; omega
    subst ht
    rw [DY.Trace.EventLoggedAt_eq_1] at hev hev'
    have h2 := hev.symm.trans hev'; injection h2 with h2; injection h2 with h2
    cases h2; subst hpqEq; exact hR'

theorem kemKnownFromTwin_bobKemShare {T : ExecTrace} (hT : ReachableTrace T)
    (hKem32 : AliceKemLen32 i S g T) {sQ ct : DY.Bytes} {t : Nat} (hsQ : sQ = randTerm t 64)
    (hctAk : ct.AttackerKnows T) (hpqAk : (DY.PQKem.kemPk sQ).AttackerKnows T) :
    KemKnownFromTwin i S g T
      ((errToOption (DY.PQKem.kemDecap sQ ct)).getD (DY.PQKem.kemRejKey sQ ct)) := by
  rcases hdec : DY.PQKem.kemDecap sQ ct with _ | ss
  · simp only [errToOption, Option.getD_none]
    intro R' hR' hsh; subst hsQ
    have hshRej : (gamma' i S g (DY.PQKem.kemRejKey (randTerm t 64) ct)).shape =
        DY.PQKem.kemRejKey (randTerm t 64) (gamma' i S g ct).shape := by
      have h1 : (gamma' i S g (DY.PQKem.kemRejKey (randTerm t 64) ct)).shape =
          DY.PQKem.kemRejKey (gamma' i S g (randTerm t 64)).shape (gamma' i S g ct).shape := by
        unfold gamma'
        show ((({ sk := randTerm t 64, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).rec
          (concretizeAll i S g)).shape = _
        rw [DY.Bytes.rec_eq (concretizeKemRej S) (concretizeAll i S g)]; rfl
      rw [h1, shape_randTerm_of_ne_zero i S g t 64 (by decide)]
    rw [hshRej] at hsh
    have ⟨sk', _, hR'eq, hskSh, _⟩ : ∃ sk' ct', R' = DY.PQKem.kemRejKey sk' ct' ∧
        (gamma' i S g sk').shape = randTerm t 64 ∧
        (gamma' i S g ct').shape = (gamma' i S g ct).shape := by
      rcases Stage1Kyber.gamma'_shape_cases i S g R' with
        ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨⟨sk', ct'⟩, rfl, h⟩ | ⟨_, h⟩
      · rw [h] at hsh; unfold litOf at hsh
        exact (DY.BytesView.pack_ne_pack_of_proj_none hsh).elim
      all_goals try (rw [h] at hsh; exact (DY.BytesView.pack_ne_pack_of_proj_none hsh).elim)
      rw [h] at hsh
      obtain ⟨hs, hc⟩ := _root_.Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber.kemRejKey_inj hsh
      exact ⟨sk', ct', rfl, hs, hc⟩
    subst hR'eq
    have hskEq := (Stage1Kyber.shape_eq_randTerm_iff i S g sk' (by decide)).mp hskSh; subst hskEq
    exact (kemRejKey_attackerKnows_iff_of_reachable hT _ _).mpr
      ⟨((kemRejKey_attackerKnows_iff_of_reachable hT _ _).mp hR').1, hctAk⟩
  · simp only [errToOption, Option.getD_some]
    obtain ⟨e₀, rfl, rfl⟩ := Stage1Kyber.kemDecap_eq_some_iff.mp hdec
    intro R' hR' hsh
    rcases kemEncap_fst_attackerKnows_inv hT hctAk with he₀Ak |
        ⟨t', a, b, ikA, ikB, spk, pqpk, opk, ek, ct', keys, hev, hpqEq, hrndEq⟩
    · exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ T
        ⟨DY.PQKem.kemPk sQ, e₀, (DY.PQKem.kemEncap (DY.PQKem.kemPk sQ) e₀).1, (Prod.eta _).symm,
          hpqAk, he₀Ak⟩
    · rw [hpqEq, hrndEq] at hsh ⊢
      exact kemKnownFromTwin_of_aliceDone i S g hT hKem32 hev R' hR' hsh

/-- Known-peer-key PQXDH IKM holes together with `KemKnownFromTwin` on the KEM shared secret. -/
@[expose] def IkmHolesKemK (T : ExecTrace) (ikm : DY.Bytes) : Prop :=
  ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss : DY.Bytes), ikm = pqxdhIkm a b e d ss ∧
    DhHoleK (·.AttackerKnows T) a ∧ DhHoleK (·.AttackerKnows T) b ∧
    DhHoleK (·.AttackerKnows T) e ∧
    (∀ x, d = some x → DhHoleK (·.AttackerKnows T) x) ∧
    KemKnownFromTwin i S g T ss

/-! ## One peel step -/

/-- `Q` is closed under the chain-key and root-key predecessors of the Double Ratchet KDFs. -/
structure SpineDown (Q : DY.Bytes → Prop) : Prop where
  ck1 : ∀ {ck : DY.Bytes}, Q (kdfCk ck).1 → Q ck
  ck2 : ∀ {ck : DY.Bytes}, Q (kdfCk ck).2 → Q ck
  rk1 : ∀ {rk d : DY.Bytes}, Q (kdfRk rk d).1 → Q rk
  rk2 : ∀ {rk d : DY.Bytes}, Q (kdfRk rk d).2 → Q rk

/-- Reachable-trace KDF provenance of an attacker-known twin of `kdfExtract s₁ i₁`. -/
theorem peel_outer {T : ExecTrace} (hT : ReachableTrace T) {u s₁ i₁ : DY.Bytes}
    (hu : u.AttackerKnows T)
    (hsh : (gamma' i S g u).shape = (gamma' i S g (KdfExtract.kdfExtract s₁ i₁)).shape) :
    ∃ s' i', u = KdfExtract.kdfExtract s' i' ∧ (gamma' i S g s').shape = (gamma' i S g s₁).shape ∧
      (gamma' i S g i').shape = (gamma' i S g i₁).shape ∧
      ((HonestKdfOut T u ∨ SkippedSeedLogged T u) ∨
        (∃ b1, i' = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3))) ∨
        (s'.AttackerKnows T ∧ i'.AttackerKnows T)) := by
  obtain ⟨s', i', hs, hi, rfl⟩ := kdfExtract_shape_eq_inv_c i S g hsh
  refine ⟨s', i', rfl, hs, hi, ?_⟩
  rcases kdfInputValidProv_of_attackerKnows_reachable hT hu with
    h1 | ⟨_, j, ses, pk, n, rIdx, src, hev⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h7
  · exact .inr (.inr h1)
  · exact .inl (.inr ⟨j, ses, pk, n, rIdx, src, hev⟩)
  · exact .inl (.inl h)
  · exact .inl (.inl h)
  · exact .inl (.inl h)
  · exact .inl (.inl h)
  · exact .inr (.inl h7)

/-- Inner `kdfRk` peel: an attacker-known twin of `hmac rk d` (`d` a known-peer-key DH hole) has an
attacker-known root-key twin, and `d` is attacker-known. -/
theorem peel_rk {T : ExecTrace} (hT : ReachableTrace T) {rk d s' : DY.Bytes}
    (hd : DhHoleK (·.AttackerKnows T) d) (hs' : s'.AttackerKnows T)
    (hsh : (gamma' i S g s').shape = (gamma' i S g (KdfExtract.kdfExtract rk d)).shape) :
    ∃ rk' d', s' = KdfExtract.kdfExtract rk' d' ∧
      (gamma' i S g rk').shape = (gamma' i S g rk).shape ∧
      rk'.AttackerKnows T ∧ d.AttackerKnows T := by
  obtain ⟨pk', t, rfl, hpk'⟩ := hd
  obtain ⟨rk', d', hrk, hd', rfl⟩ := kdfExtract_shape_eq_inv_c i S g hsh
  rcases kdfInputValidProv_of_attackerKnows_reachable hT hs' with
    ⟨hrk', hdk'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl⟩
  · exact ⟨rk', d', rfl, hrk, hrk', hole_known i S g hT hpk' hdk' hd'⟩
  · exact absurd hd' (shape_literal_ne_dh i S g _ _ _)
  · exact absurd hd' (shape_literal_ne_dh i S g _ _ _)
  all_goals exact absurd hd' (shape_concat_ne_dh i S g _ _ _ _)

/-- Inner PQXDH peel: an attacker-known twin of `hmac zeroSalt ikm` (`ikm` satisfying `IkmHolesKemK`)
forces `ikm` to be attacker-known. -/
theorem peel_ikm {T : ExecTrace} (hT : ReachableTrace T) {ikm s' : DY.Bytes}
    (hIK : IkmHolesKemK i S g T ikm) (hs' : s'.AttackerKnows T)
    (hsh : (gamma' i S g s').shape = (gamma' i S g (hmac zeroSalt ikm)).shape) :
    ikm.AttackerKnows T := by
  obtain ⟨a, b, e, d, ss, rfl, ⟨pa, ta, rfl, hpa⟩, ⟨pb, tb, rfl, hpb⟩, ⟨pe, te, rfl, hpe⟩, hd, hKem⟩ := hIK
  obtain ⟨_, ikm', -, hikm, rfl⟩ := kdfExtract_shape_eq_inv_c i S g hsh
  rcases kdfInputValidProv_of_attackerKnows_reachable hT hs' with
    ⟨-, hk'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl⟩
  · unfold pqxdhIkm at hikm ⊢
    obtain ⟨_, r1, rfl, -, h1⟩ := concat_shape_eq_inv i S g hikm
    obtain ⟨_, r2, rfl, ha', h2⟩ := concat_shape_eq_inv i S g h1
    obtain ⟨_, r3, rfl, hb', h3⟩ := concat_shape_eq_inv i S g h2
    obtain ⟨_, R', rfl, he', hR⟩ := concat_shape_eq_inv i S g h3
    obtain ⟨-, hk1⟩ := ak_split hk'; obtain ⟨haK', hk2⟩ := ak_split hk1
    obtain ⟨hbK', hk3⟩ := ak_split hk2; obtain ⟨heK', hRK'⟩ := ak_split hk3
    have haK := hole_known i S g hT hpa haK' ha'
    have hbK := hole_known i S g hT hpb hbK' hb'
    have heK := hole_known i S g hT hpe heK' he'
    cases d with
    | none =>
      exact ak_concat (ak_lit _) (ak_concat haK (ak_concat hbK (ak_concat heK (hKem R' hRK' hR))))
    | some x =>
      obtain ⟨_, ss', rfl, hx', hss'⟩ := concat_shape_eq_inv i S g hR
      obtain ⟨hxK', hssK'⟩ := ak_split hRK'
      obtain ⟨px, tx, rfl, hpx⟩ := hd _ rfl
      exact ak_concat (ak_lit _) (ak_concat haK (ak_concat hbK (ak_concat heK
        (ak_concat (hole_known i S g hT hpx hxK' hx') (hKem ss' hssK' hss')))))
  · exact absurd hikm (shape_literal_ne_concat i S g _ _ _)
  · exact absurd hikm (shape_literal_ne_concat i S g _ _ _)
  · exact absurd (shape_concat_inj i S g hikm).1 (shape_lit_wr_ne_disc i S g)
  all_goals
    exact absurd (shape_concat_inj i S g (shape_concat_inj i S g hikm).2).1
      (shape_literal_ne_dh i S g _ _ _)

end Symbolic.Swarm.CREF.TR.G1.Spine
