/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.ModelMono -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.IkShapeId -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Position-Indexed Honest Spine Core and Parametric `MoveEntryWP` Hooks

Defines positional PQXDH role tags (`IkAt`, `SpkAt`, `OpkAt`, `EkAt`), `CtKeysIkmR`, `LoggedIkmRk`,
`SpStateRk`, `SpStateRkK`, `PQSkAt`, `TraceOkR`, generic `TracefulFloor` / `TracefulF`, Double
Ratchet key-schedule preservation lemmas, and the shared parametric `MoveEntryWP` hooks
`spHooksRkGen` instantiated by both `HonestSpineRk` and `SpineRkK`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.SpineIkm

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (kdfCk kdfRk chainKeyAt)
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhKdf)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.G1 (ShapeId)

/-- Role- and `kdfRk`-depth-parity-indexed seed grammar with DH hole predicate `W`. -/
inductive SpineR (W : DY.Bytes → Prop) (B : Bool → DY.Bytes → Prop) : Bool → DY.Bytes → Prop
  | hsRk {b : Bool} {ikm : DY.Bytes} : B b ikm → SpineR W B b (pqxdhKdf ikm).rk
  | hsCk {b : Bool} {ikm : DY.Bytes} : B b ikm → SpineR W B b (pqxdhKdf ikm).ck
  | rkStep1 {b : Bool} {rk dhOut : DY.Bytes} :
      SpineR W B b rk → W dhOut → SpineR W B (!b) (kdfRk rk dhOut).1
  | rkStep2 {b : Bool} {rk dhOut : DY.Bytes} :
      SpineR W B b rk → W dhOut → SpineR W B (!b) (kdfRk rk dhOut).2
  | ckStep1 {b : Bool} {ck : DY.Bytes} : SpineR W B b ck → SpineR W B b (kdfCk ck).1
  | ckStep2 {b : Bool} {ck : DY.Bytes} : SpineR W B b ck → SpineR W B b (kdfCk ck).2

/-- Corresponding subterm pairs reached from `(u₀, v₀)` by peeling the same constructor off both
sides: through `kdfRk` (root key and DH input), `kdfCk`, and `pqxdhKdf` (the IKM). -/
inductive Peel (u₀ v₀ : DY.Bytes) : DY.Bytes → DY.Bytes → Prop
  | refl : Peel u₀ v₀ u₀ v₀
  | rk1L {r₁ r₂ d₁ d₂ : DY.Bytes} : Peel u₀ v₀ (kdfRk r₁ d₁).1 (kdfRk r₂ d₂).1 → Peel u₀ v₀ r₁ r₂
  | rk1R {r₁ r₂ d₁ d₂ : DY.Bytes} : Peel u₀ v₀ (kdfRk r₁ d₁).1 (kdfRk r₂ d₂).1 → Peel u₀ v₀ d₁ d₂
  | rk2L {r₁ r₂ d₁ d₂ : DY.Bytes} : Peel u₀ v₀ (kdfRk r₁ d₁).2 (kdfRk r₂ d₂).2 → Peel u₀ v₀ r₁ r₂
  | rk2R {r₁ r₂ d₁ d₂ : DY.Bytes} : Peel u₀ v₀ (kdfRk r₁ d₁).2 (kdfRk r₂ d₂).2 → Peel u₀ v₀ d₁ d₂
  | ck1 {c₁ c₂ : DY.Bytes} : Peel u₀ v₀ (kdfCk c₁).1 (kdfCk c₂).1 → Peel u₀ v₀ c₁ c₂
  | ck2 {c₁ c₂ : DY.Bytes} : Peel u₀ v₀ (kdfCk c₁).2 (kdfCk c₂).2 → Peel u₀ v₀ c₁ c₂
  | hsRk {m₁ m₂ : DY.Bytes} : Peel u₀ v₀ (pqxdhKdf m₁).rk (pqxdhKdf m₂).rk → Peel u₀ v₀ m₁ m₂
  | hsCk {m₁ m₂ : DY.Bytes} : Peel u₀ v₀ (pqxdhKdf m₁).ck (pqxdhKdf m₂).ck → Peel u₀ v₀ m₁ m₂
  | ikmDh1 {a₁ b₁ c₁ a₂ b₂ c₂ s₁ s₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes} :
      Peel u₀ v₀ (pqxdhIkm a₁ b₁ c₁ d₁ s₁) (pqxdhIkm a₂ b₂ c₂ d₂ s₂) → Peel u₀ v₀ a₁ a₂
  | ikmDh2 {a₁ b₁ c₁ a₂ b₂ c₂ s₁ s₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes} :
      Peel u₀ v₀ (pqxdhIkm a₁ b₁ c₁ d₁ s₁) (pqxdhIkm a₂ b₂ c₂ d₂ s₂) → Peel u₀ v₀ b₁ b₂
  | ikmDh3 {a₁ b₁ c₁ a₂ b₂ c₂ s₁ s₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes} :
      Peel u₀ v₀ (pqxdhIkm a₁ b₁ c₁ d₁ s₁) (pqxdhIkm a₂ b₂ c₂ d₂ s₂) → Peel u₀ v₀ c₁ c₂
  | ikmDh4 {a₁ b₁ c₁ a₂ b₂ c₂ s₁ s₂ e₁ e₂ : DY.Bytes} :
      Peel u₀ v₀ (pqxdhIkm a₁ b₁ c₁ (some e₁) s₁) (pqxdhIkm a₂ b₂ c₂ (some e₂) s₂) →
      Peel u₀ v₀ e₁ e₂
  | ikmKem {a₁ b₁ c₁ a₂ b₂ c₂ s₁ s₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes} :
      Peel u₀ v₀ (pqxdhIkm a₁ b₁ c₁ d₁ s₁) (pqxdhIkm a₂ b₂ c₂ d₂ s₂) → Peel u₀ v₀ s₁ s₂

/-- Base IKM pair `(m₁, m₂)` reached by lockstep peeling through `pqxdhKdf` from `(u₀, v₀)`. -/
def PeelKdf (u₀ v₀ m₁ m₂ : DY.Bytes) : Prop :=
  Peel u₀ v₀ (pqxdhKdf m₁).rk (pqxdhKdf m₂).rk ∨ Peel u₀ v₀ (pqxdhKdf m₁).ck (pqxdhKdf m₂).ck

theorem PeelKdf.peel {u₀ v₀ m₁ m₂ : DY.Bytes} (h : PeelKdf u₀ v₀ m₁ m₂) : Peel u₀ v₀ m₁ m₂ :=
  h.elim .hsRk .hsCk

/-- DH hole of the honest spine: a DH output with a `ShapeId` secret. -/
@[expose] def DhHole (d : DY.Bytes) : Prop :=
  ∃ pk sk : DY.Bytes, d = dh pk sk ∧ ShapeId sk

open ShapeModKem in
local macro "spine_ne" i:ident S:ident g:ident h:term : tactic =>
  `(tactic| (first
    | exact (shape_pqxdhKdf_rk_ne_ck $i $S $g _ _ $h).elim
    | exact (shape_kdfRk_fst_ne_snd $i $S $g _ _ _ _ $h).elim
    | exact (shape_kdfCk_fst_ne_snd $i $S $g _ _ $h).elim
    | exact ((shape_pqxdhKdf_ne_kdfRk $i $S $g _ _ _).1 $h).elim
    | exact ((shape_pqxdhKdf_ne_kdfRk $i $S $g _ _ _).2.1 $h).elim
    | exact ((shape_pqxdhKdf_ne_kdfRk $i $S $g _ _ _).2.2.1 $h).elim
    | exact ((shape_pqxdhKdf_ne_kdfRk $i $S $g _ _ _).2.2.2 $h).elim
    | exact ((shape_pqxdhKdf_ne_kdfCk $i $S $g _ _).1 $h).elim
    | exact ((shape_pqxdhKdf_ne_kdfCk $i $S $g _ _).2.1 $h).elim
    | exact ((shape_pqxdhKdf_ne_kdfCk $i $S $g _ _).2.2.1 $h).elim
    | exact ((shape_pqxdhKdf_ne_kdfCk $i $S $g _ _).2.2.2 $h).elim
    | exact ((shape_kdfRk_ne_kdfCk $i $S $g _ _ _).1 $h).elim
    | exact ((shape_kdfRk_ne_kdfCk $i $S $g _ _ _).2.1 $h).elim
    | exact ((shape_kdfRk_ne_kdfCk $i $S $g _ _ _).2.2.1 $h).elim
    | exact ((shape_kdfRk_ne_kdfCk $i $S $g _ _ _).2.2.2 $h).elim))

open ShapeModKem in
/-- Two `SpineR` terms reached by `Peel` from `(u₀, v₀)` with equal shapes and index xor `p` are
equal, given injectivity on reached hole pairs and role-xor-`p` base pairs. -/
theorem eq_of_shape_eq_of_spineR_peel {W : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}
    {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {u₀ v₀ : DY.Bytes} {p : Bool}
    (hhole : ∀ d₁ d₂ : DY.Bytes, Peel u₀ v₀ d₁ d₂ → W d₁ → W d₂ →
      (gamma' i S g d₁).shape = (gamma' i S g d₂).shape → d₁ = d₂)
    (hbase : ∀ (c c' : Bool) (m₁ m₂ : DY.Bytes), PeelKdf u₀ v₀ m₁ m₂ → B c m₁ → B c' m₂ →
      (c ^^ c') = p → (gamma' i S g m₁).shape = (gamma' i S g m₂).shape → m₁ = m₂)
    {b : Bool} {u : DY.Bytes} (hu : SpineR W B b u) :
    ∀ {b' : Bool} {v : DY.Bytes}, SpineR W B b' v → Peel u₀ v₀ u v →
      (gamma' i S g u).shape = (gamma' i S g v).shape → (b ^^ b') = p → u = v := by
  have hnot : ∀ x y : Bool, ((!x) ^^ (!y)) = (x ^^ y) := by decide
  induction hu with
  | hsRk hm₁ =>
    intro _ _ hv hP h hp; cases hv
    case hsRk hm₂ => rw [hbase _ _ _ _ (.inl hP) hm₁ hm₂ hp (shape_pqxdhKdf_rk_inj i S g h)]
    all_goals spine_ne i S g h
  | hsCk hm₁ =>
    intro _ _ hv hP h hp; cases hv
    case hsCk hm₂ => rw [hbase _ _ _ _ (.inr hP) hm₁ hm₂ hp (shape_pqxdhKdf_ck_inj i S g h)]
    all_goals first | spine_ne i S g h | spine_ne i S g h.symm
  | rkStep1 _ hd₁ ih =>
    intro _ _ hv hP h hp; cases hv
    case rkStep1 hr₂ hd₂ =>
      obtain ⟨hrk, hdh⟩ := shape_kdfRk_fst_inj i S g h
      rw [ih hr₂ (.rk1L hP) hrk ((hnot _ _).symm.trans hp), hhole _ _ (.rk1R hP) hd₁ hd₂ hdh]
    all_goals first | spine_ne i S g h | spine_ne i S g h.symm
  | rkStep2 _ hd₁ ih =>
    intro _ _ hv hP h hp; cases hv
    case rkStep2 hr₂ hd₂ =>
      obtain ⟨hrk, hdh⟩ := shape_kdfRk_snd_inj i S g h
      rw [ih hr₂ (.rk2L hP) hrk ((hnot _ _).symm.trans hp), hhole _ _ (.rk2R hP) hd₁ hd₂ hdh]
    all_goals first | spine_ne i S g h | spine_ne i S g h.symm
  | ckStep1 _ ih =>
    intro _ _ hv hP h hp; cases hv
    case ckStep1 hc₂ => rw [ih hc₂ (.ck1 hP) (shape_kdfCk_fst_inj i S g h) hp]
    all_goals first | spine_ne i S g h | spine_ne i S g h.symm
  | ckStep2 _ ih =>
    intro _ _ hv hP h hp; cases hv
    case ckStep2 hc₂ => rw [ih hc₂ (.ck2 hP) (shape_kdfCk_snd_inj i S g h) hp]
    all_goals spine_ne i S g h.symm

end Symbolic.Swarm.CREF.TR.G1.SpineIkm

namespace Symbolic.Swarm.CREF.TR.G1.Spine

open DY.Libsignal.PQXDH (HandshakeKeys PQXDHEvent errToOption)
open Symbolic.Swarm.COMPOSED.CompTrace (RndE)

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain setRecvChain recvChainFor
  consumeMessageKey kdfCk kdfRk chainKeyAt createChain recvHalfStep)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhKdf agree)
open Symbolic.Swarm.CREF.TR.G1 (ShapeId shapeId_randTerm32)
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (KemLeaf)
open Symbolic.Swarm.CREF.TR.G1.SpineIkm (DhHole)
open Symbolic.Swarm.CREF.TR.G1.Ik (IkStEntry IkPQStEntry IkPQEvEntry proj_inj_ik)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)

/-! ## Seed spine grammars (`SpineRk`, `SpineRkK`) and DH-hole predicates -/

/-- The top DH hole of a root key `rk` has public key `pk'` and secret key `randTerm t 32`. -/
@[expose] def TopDhSecret (rk pk' : DY.Bytes) (t : Nat) : Prop :=
  (∃ r₀, rk = (kdfRk r₀ (dh pk' (randTerm t 32))).1) ∨
  (∃ dh2 dh3 dh4 ss, rk = (pqxdhKdf (pqxdhIkm (dh pk' (randTerm t 32)) dh2 dh3 dh4 ss)).rk)

/-- Role/parity-indexed root-key DH hole invariant for `kdfRk rk d`. -/
@[expose] def RkHole (b : Bool) (rk d : DY.Bytes) : Prop :=
  match b with
  | false => ∃ pk' t₀ t₁, d = dh pk' (randTerm t₁ 32) ∧ TopDhSecret rk pk' t₀ ∧ t₀ ≠ t₁
  | true => ∃ pk' pk₀' t₂, d = dh pk' (randTerm t₂ 32) ∧ TopDhSecret rk pk₀' t₂

/-- Role-indexed DH-hole provenance for a PQXDH `pqxdhIkm a b e d ss` tuple. -/
@[expose] def IkmRoleHoles (P_ik P_spk P_opk P_ek : Nat → Prop)
    (c : Bool) (a b e : DY.Bytes) (d : Option DY.Bytes) : Prop :=
  match c with
  | false =>
    (∃ pk' t, a = dh pk' (randTerm t 32) ∧ P_ik t) ∧
    (∃ pk' t, b = dh pk' (randTerm t 32) ∧ P_ek t) ∧
    (∃ pk' t, e = dh pk' (randTerm t 32) ∧ P_ek t) ∧
    (∀ v, d = some v → ∃ pk' t, v = dh pk' (randTerm t 32) ∧ P_ek t)
  | true =>
    (∃ pk' t, a = dh pk' (randTerm t 32) ∧ P_spk t) ∧
    (∃ pk' t, b = dh pk' (randTerm t 32) ∧ P_ik t) ∧
    (∃ pk' t, e = dh pk' (randTerm t 32) ∧ P_spk t) ∧
    (∀ v, d = some v → ∃ pk' t, v = dh pk' (randTerm t 32) ∧ P_opk t)

/-- The role/parity-indexed seed spine with `RkHole b rk dhOut` at `kdfRk` steps. -/
inductive SpineRk (B : Bool → DY.Bytes → Prop) : Bool → DY.Bytes → Prop
  | hsRk {b : Bool} {ikm : DY.Bytes} : B b ikm → SpineRk B b (pqxdhKdf ikm).rk
  | hsCk {b : Bool} {ikm : DY.Bytes} : B b ikm → SpineRk B b (pqxdhKdf ikm).ck
  | rkStep1 {b : Bool} {rk dhOut : DY.Bytes} :
      SpineRk B b rk → RkHole b rk dhOut → SpineRk B (!b) (kdfRk rk dhOut).1
  | rkStep2 {b : Bool} {rk dhOut : DY.Bytes} :
      SpineRk B b rk → RkHole b rk dhOut → SpineRk B (!b) (kdfRk rk dhOut).2
  | ckStep1 {b : Bool} {ck : DY.Bytes} : SpineRk B b ck → SpineRk B b (kdfCk ck).1
  | ckStep2 {b : Bool} {ck : DY.Bytes} : SpineRk B b ck → SpineRk B b (kdfCk ck).2

theorem SpineRk.mono {B B' : Bool → DY.Bytes → Prop}
    (hB : ∀ c m, B c m → B' c m) {b : Bool} {u : DY.Bytes} (hu : SpineRk B b u) :
    SpineRk B' b u := by
  induction hu with
  | hsRk hi => exact .hsRk (hB _ _ hi)
  | hsCk hi => exact .hsCk (hB _ _ hi)
  | rkStep1 _ hd ih => exact .rkStep1 ih hd
  | rkStep2 _ hd ih => exact .rkStep2 ih hd
  | ckStep1 _ ih => exact .ckStep1 ih
  | ckStep2 _ ih => exact .ckStep2 ih

theorem spineRk_chainKeyAt {B : Bool → DY.Bytes → Prop} {b : Bool}
    {ck : DY.Bytes} (h : SpineRk B b ck) : ∀ n : Nat, SpineRk B b (chainKeyAt ck n)
  | 0 => h
  | n + 1 => spineRk_chainKeyAt (.ckStep1 h) n

theorem SpineRk.toSpineR {B B' : Bool → DY.Bytes → Prop} (hB : ∀ c m, B c m → B' c m)
    {b : Bool} {u : DY.Bytes} (hu : SpineRk B b u) : SpineIkm.SpineR SpineIkm.DhHole B' b u := by
  have hd : ∀ {b rk d}, RkHole b rk d → SpineIkm.DhHole d := by
    intro b rk d h; cases b
    · obtain ⟨pk', _, t₁, rfl, _, _⟩ := h; exact ⟨pk', _, rfl, shapeId_randTerm32 t₁⟩
    · obtain ⟨pk', _, t₂, rfl, _⟩ := h; exact ⟨pk', _, rfl, shapeId_randTerm32 t₂⟩
  induction hu with
  | hsRk hi => exact .hsRk (hB _ _ hi)
  | hsCk hi => exact .hsCk (hB _ _ hi)
  | rkStep1 _ h ih => exact .rkStep1 ih (hd h)
  | rkStep2 _ h ih => exact .rkStep2 ih (hd h)
  | ckStep1 _ ih => exact .ckStep1 ih
  | ckStep2 _ ih => exact .ckStep2 ih

/-- A DH hole `d = dh pk' (randTerm t 32)` whose peer public key `pk'` satisfies `K`. -/
@[expose] def DhHoleK (K : DY.Bytes → Prop) (d : DY.Bytes) : Prop :=
  ∃ pk' t, d = dh pk' (randTerm t 32) ∧ K pk'

/-- A PQXDH input `ikm = pqxdhIkm a b e d ss` all of whose DH parts are `DhHoleK K`. -/
@[expose] def IkmHolesK (K : DY.Bytes → Prop) (ikm : DY.Bytes) : Prop :=
  ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss : DY.Bytes),
    ikm = pqxdhIkm a b e d ss ∧ DhHoleK K a ∧ DhHoleK K b ∧ DhHoleK K e ∧
    ∀ v, d = some v → DhHoleK K v

/-- `SpineRk B` with known peer keys (`K`) at every DH hole. -/
inductive SpineRkK (K : DY.Bytes → Prop) (B : Bool → DY.Bytes → Prop) : Bool → DY.Bytes → Prop
  | hsRk {b : Bool} {ikm : DY.Bytes} : B b ikm → IkmHolesK K ikm → SpineRkK K B b (pqxdhKdf ikm).rk
  | hsCk {b : Bool} {ikm : DY.Bytes} : B b ikm → IkmHolesK K ikm → SpineRkK K B b (pqxdhKdf ikm).ck
  | rkStep1 {b : Bool} {rk dhOut : DY.Bytes} :
      SpineRkK K B b rk → RkHole b rk dhOut → DhHoleK K dhOut →
      SpineRkK K B (!b) (kdfRk rk dhOut).1
  | rkStep2 {b : Bool} {rk dhOut : DY.Bytes} :
      SpineRkK K B b rk → RkHole b rk dhOut → DhHoleK K dhOut →
      SpineRkK K B (!b) (kdfRk rk dhOut).2
  | ckStep1 {b : Bool} {ck : DY.Bytes} : SpineRkK K B b ck → SpineRkK K B b (kdfCk ck).1
  | ckStep2 {b : Bool} {ck : DY.Bytes} : SpineRkK K B b ck → SpineRkK K B b (kdfCk ck).2

theorem SpineRkK.toSpineRk {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {b : Bool}
    {u : DY.Bytes} (hu : SpineRkK K B b u) : SpineRk B b u := by
  induction hu with
  | hsRk hi _ => exact .hsRk hi
  | hsCk hi _ => exact .hsCk hi
  | rkStep1 _ hd _ ih => exact .rkStep1 ih hd
  | rkStep2 _ hd _ ih => exact .rkStep2 ih hd
  | ckStep1 _ ih => exact .ckStep1 ih
  | ckStep2 _ ih => exact .ckStep2 ih

theorem SpineRk.toSpineRkK_true {B : Bool → DY.Bytes → Prop}
    (hB : ∀ c m, B c m → IkmHolesK (fun _ => True) m)
    {b : Bool} {u : DY.Bytes} (hu : SpineRk B b u) : SpineRkK (fun _ => True) B b u := by
  have hD : ∀ {b rk d}, RkHole b rk d → DhHoleK (fun _ => True) d := by
    intro b rk d h; cases b
    · obtain ⟨pk', _, t₁, rfl, _, _⟩ := h; exact ⟨pk', t₁, rfl, trivial⟩
    · obtain ⟨pk', _, t₂, rfl, _⟩ := h; exact ⟨pk', t₂, rfl, trivial⟩
  induction hu with
  | hsRk hi => exact .hsRk hi (hB _ _ hi)
  | hsCk hi => exact .hsCk hi (hB _ _ hi)
  | rkStep1 _ hd ih => exact .rkStep1 ih hd (hD hd)
  | rkStep2 _ hd ih => exact .rkStep2 ih hd (hD hd)
  | ckStep1 _ ih => exact .ckStep1 ih
  | ckStep2 _ ih => exact .ckStep2 ih

theorem spineRkK_chainKeyAt {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {b : Bool}
    {ck : DY.Bytes} (h : SpineRkK K B b ck) : ∀ n : Nat, SpineRkK K B b (chainKeyAt ck n)
  | 0 => h
  | n + 1 => spineRkK_chainKeyAt (.ckStep1 h) n

/-! ## Role-indexed logged handshake IKMs and trace-index helpers -/

/-- PQXDH ciphertext/keys/IKM relation with `DhHole` DH inputs and KEM leaf. -/
@[expose] def CtKeysIkm (ct : DY.Bytes) (keys : HandshakeKeys) (ikm : DY.Bytes) : Prop :=
  ∃ (ss d1 d2 d3 : DY.Bytes) (d4 : Option DY.Bytes),
    ((∃ pk e : DY.Bytes, ct = (DY.PQKem.kemEncap pk e).1 ∧ ss = (DY.PQKem.kemEncap pk e).2) ∨
      (∃ sk : DY.Bytes, ss = DY.PQKem.kemRejKey sk ct)) ∧
    ikm = pqxdhIkm d1 d2 d3 d4 ss ∧ keys = pqxdhKdf ikm ∧
    DhHole d1 ∧ DhHole d2 ∧ DhHole d3 ∧ (∀ d, d4 = some d → DhHole d)

/-- Role-indexed handshake-completion event IKM relation. -/
@[expose] def DoneIkmR (c : Bool) (ev : PQXDHEvent) (ikm : DY.Bytes) : Prop :=
  match c, ev with
  | false, .AliceDone _ _ _ _ _ _ _ _ ct keys => CtKeysIkm ct keys ikm
  | true, .BobDone _ _ _ _ _ _ _ _ ct keys => CtKeysIkm ct keys ikm
  | _, _ => False

/-- PQXDH event `ev` is logged at some index of `T`. -/
@[expose] def LoggedPQEv (T : ExecTrace) (ev : PQXDHEvent) : Prop :=
  ∃ (j : Nat) (e : IkPQEvEntry), (T.at? j : Option IkPQEvEntry) = some e ∧ e.ev = ev

/-- Role-indexed input key materials of handshake-completion events logged in `T`. -/
@[expose] def LoggedIkmR (T : ExecTrace) (c : Bool) (ikm : DY.Bytes) : Prop :=
  ∃ ev, LoggedPQEv T ev ∧ DoneIkmR c ev ikm

/-- Structural decomposition of a logged PQXDH IKM into `DhHole`s and a `KemLeaf`. -/
@[expose] def IkmH (ikm : DY.Bytes) : Prop :=
  ∃ (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes),
    ikm = pqxdhIkm dh1 dh2 dh3 dh4 ss ∧ DhHole dh1 ∧ DhHole dh2 ∧ DhHole dh3 ∧
    (∀ d, dh4 = some d → DhHole d) ∧ KemLeaf ss

theorem ikmH_of_loggedIkmR {T : ExecTrace} {c : Bool} {ikm : DY.Bytes} (h : LoggedIkmR T c ikm) :
    IkmH ikm := by
  obtain ⟨ev, _, hd⟩ := h
  have hct : ∀ {ct keys}, CtKeysIkm ct keys ikm → IkmH ikm :=
    fun ⟨ss, d1, d2, d3, d4, hkem, hikm, _, h1, h2, h3, h4⟩ =>
      ⟨d1, d2, d3, d4, ss, hikm, h1, h2, h3, h4,
        hkem.elim (fun ⟨pk, e, _, hs⟩ => .inl ⟨pk, e, hs⟩) fun ⟨sk, hs⟩ => .inr ⟨sk, _, hs⟩⟩
  cases c <;> cases ev <;> simp only [DoneIkmR] at hd <;> first | exact hd.elim | exact hct hd

theorem at?_of_le {E : Type} [ExecTraceTypes.Has E] {tr T : ExecTrace} (hle : tr ≤ T) {j : Nat}
    {e : E} (hat : (tr.at? j : Option E) = some e) : (T.at? j : Option E) = some e :=
  Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some hle hat

theorem at?_append_self {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    ((tr.append e).at? tr.length : Option E) = some e := by
  unfold DY.Trace.at?
  have hlt : tr.length < (tr.append e).length := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  simp only [hlt, ↓reduceDIte]
  simpa [DY.Trace.append_eq_1, DY.Trace.snoc, DY.Trace.at_eq_2,
    DY.Trace.nil_length_not_lt, DY.Trace.length_eq_1, DY.Trace.length_eq_2] using proj_inj_ik e

/-- Honest-skeleton seed uniqueness statement over available session states. -/
@[expose] def HonestSkelUniqRk (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) : Prop :=
  ∀ st_s ∈ availableStates r₀ (runTraceMoves r₀ ms), ∀ st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms),
    ∀ (msg₀ : TRSignalMsg) (mkSeed : DY.Bytes),
      (findRecvChain st₀.recv msg₀.ratchetKey = none → ShapeId msg₀.ratchetKey) →
      recvSeed st₀ msg₀ = some mkSeed →
      (gamma' interpretation S g (kdfCk st_s.cks).2).shape =
        (gamma' interpretation S g mkSeed).shape →
      (kdfCk st_s.cks).2 = mkSeed

/-! ## Positional role tags & hole helpers -/

@[expose] def PQEvAt (T : ExecTrace) (j : Nat) : Prop :=
  ∃ e : IkPQEvEntry, (T.at? j : Option IkPQEvEntry) = some e

@[expose] def IkAt (T : ExecTrace) (t : Nat) : Prop := PQEvAt T (t + 1)
@[expose] def SpkAt (T : ExecTrace) (t : Nat) : Prop := ¬ PQEvAt T (t + 1) ∧ PQEvAt T (t + 2)
@[expose] def OpkAt (T : ExecTrace) (t : Nat) : Prop := PQEvAt T (t + 1)
@[expose] def EkAt (T : ExecTrace) (t : Nat) : Prop := ¬ PQEvAt T (t + 1) ∧ ¬ PQEvAt T (t + 2)

theorem ikAt_spkAt_false (T : ExecTrace) : ∀ t, IkAt T t → SpkAt T t → False := fun _ hi hs => hs.1 hi
theorem ekAt_ikAt_false (T : ExecTrace) : ∀ t, EkAt T t → IkAt T t → False := fun _ he hi => he.1 hi
theorem ekAt_spkAt_false (T : ExecTrace) : ∀ t, EkAt T t → SpkAt T t → False := fun _ he hs => he.2 hs.2
theorem ekAt_opkAt_false (T : ExecTrace) : ∀ t, EkAt T t → OpkAt T t → False := fun _ he ho => he.1 ho

theorem rkHole_true_intro {rk pk' pk₀' : DY.Bytes} {t : Nat} (h : TopDhSecret rk pk₀' t) :
    RkHole true rk (dh pk' (randTerm t 32)) := ⟨pk', pk₀', t, rfl, h⟩

private theorem rkHole_false_intro {rk pk' : DY.Bytes} {t₀ t₁ : Nat} (h : TopDhSecret rk pk' t₀)
    (hne : t₀ ≠ t₁) : RkHole false rk (dh pk' (randTerm t₁ 32)) := ⟨pk', t₀, t₁, rfl, h, hne⟩

private theorem topDhSecret_kdfRk {r₀ pk' : DY.Bytes} {t : Nat} :
    TopDhSecret (kdfRk r₀ (dh pk' (randTerm t 32))).1 pk' t := .inl ⟨r₀, rfl⟩

theorem topDhSecret_pqxdh {pk' dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes} {t : Nat} :
    TopDhSecret (pqxdhKdf (pqxdhIkm (dh pk' (randTerm t 32)) dh2 dh3 dh4 ss)).rk pk' t :=
  .inr ⟨dh2, dh3, dh4, ss, rfl⟩

/-! ## Logged handshake IKMs -/

@[expose] def CtKeysIkmR (T : ExecTrace) (c : Bool) (ct : DY.Bytes)
    (keys : DY.Libsignal.PQXDH.HandshakeKeys) (ikm : DY.Bytes) : Prop :=
  match c with
  | false =>
    ∃ (pk e a b e' : DY.Bytes) (d : Option DY.Bytes),
      ct = (DY.PQKem.kemEncap pk e).1 ∧ ikm = pqxdhIkm a b e' d (DY.PQKem.kemEncap pk e).2 ∧
      keys = pqxdhKdf ikm ∧ IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) false a b e' d
  | true =>
    ∃ (ss a b e' : DY.Bytes) (d : Option DY.Bytes), KemLeaf ss ∧ ikm = pqxdhIkm a b e' d ss ∧
      keys = pqxdhKdf ikm ∧ IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) true a b e' d

@[expose] def DoneIkmRk (T : ExecTrace) (c : Bool) (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (ikm : DY.Bytes) : Prop :=
  match c, ev with
  | false, .AliceDone _ _ _ _ _ _ _ _ ct keys => CtKeysIkmR T false ct keys ikm
  | true, .BobDone _ _ _ _ _ _ _ _ ct keys => CtKeysIkmR T true ct keys ikm
  | _, _ => False

@[expose] def LoggedIkmRk (T : ExecTrace) (c : Bool) (ikm : DY.Bytes) : Prop :=
  ∃ ev, LoggedPQEv T ev ∧ DoneIkmRk T c ev ikm

theorem loggedIkmRk_roleHoles {T : ExecTrace} {c : Bool} {m : DY.Bytes} (h : LoggedIkmRk T c m) :
    ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss : DY.Bytes),
      m = pqxdhIkm a b e d ss ∧ IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) c a b e d ∧
      KemLeaf ss := by
  obtain ⟨ev, _, hd⟩ := h
  cases c <;> cases ev <;> simp only [DoneIkmRk] at hd
  · obtain ⟨pk, e, a, b, e', d, _, hm, _, hr⟩ := hd
    exact ⟨a, b, e', d, _, hm, hr, .inl ⟨pk, e, rfl⟩⟩
  · obtain ⟨ss, a, b, e', d, hss, hm, _, hr⟩ := hd
    exact ⟨a, b, e', d, ss, hm, hr, hss⟩

/-! ## Entry invariants -/

structure SpStateRk (B : Bool → DY.Bytes → Prop) (j : Nat) (st : TRState) : Prop where
  rk : SpineRk B true st.rk
  cks : SpineRk B true st.cks
  recv : ∀ c ∈ st.recv, SpineRk B false c.chainKey
  dhs : ∃ (t : Nat) (pk' : DY.Bytes), t < j ∧ st.dhs = randTerm t 32 ∧ TopDhSecret st.rk pk' t

theorem SpStateRk.mono_idx {B : Bool → DY.Bytes → Prop} {j j' : Nat} {st : TRState}
    (h : SpStateRk B j st) (hj : j ≤ j') : SpStateRk B j' st :=
  let ⟨t, pk', ht, h1, h2⟩ := h.dhs; ⟨h.rk, h.cks, h.recv, ⟨t, pk', by omega, h1, h2⟩⟩

/-- Known-peer-key honest-spine invariant of a session state stored at position `j`. -/
structure SpStateRkK (K : DY.Bytes → Prop) (B : Bool → DY.Bytes → Prop) (j : Nat)
    (st : TRState) : Prop where
  rk : SpineRkK K B true st.rk
  cks : SpineRkK K B true st.cks
  recv : ∀ c ∈ st.recv, SpineRkK K B false c.chainKey
  dhs : ∃ (t : Nat) (pk' : DY.Bytes), t < j ∧ st.dhs = randTerm t 32 ∧ TopDhSecret st.rk pk' t

theorem SpStateRkK.mono_idx {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {j j' : Nat}
    {st : TRState} (h : SpStateRkK K B j st) (hj : j ≤ j') : SpStateRkK K B j' st :=
  let ⟨t, pk', ht, h1, h2⟩ := h.dhs; ⟨h.rk, h.cks, h.recv, ⟨t, pk', by omega, h1, h2⟩⟩

theorem SpStateRkK.toSpStateRk {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {j : Nat}
    {st : TRState} (h : SpStateRkK K B j st) : SpStateRk B j st :=
  ⟨h.rk.toSpineRk, h.cks.toSpineRk, fun c hc => (h.recv c hc).toSpineRk, h.dhs⟩

@[expose] def PQSkAt (T : ExecTrace) (j : Nat) (st : DY.Libsignal.PQXDH.PQXDHState) : Prop :=
  match st.kind with
  | .identity => ∃ t, t < j ∧ st.sk = randTerm t 32 ∧ IkAt T t
  | .signedPrekey => ∃ t, t < j ∧ st.sk = randTerm t 32 ∧ SpkAt T t
  | .oneTimePrekey => ∃ t, t < j ∧ st.sk = randTerm t 32 ∧ OpkAt T t
  | .pqPrekey => True

@[expose] def TraceOkR (T tr : ExecTrace) : Prop :=
  ∀ j (hj : j < tr.length),
    (∀ e : IkStEntry, TraceEntryHas.proj (tr.at j hj) = some e → SpStateRk (LoggedIkmRk T) j e.st.state) ∧
    (∀ e : IkPQStEntry, TraceEntryHas.proj (tr.at j hj) = some e → PQSkAt T j e.st.state)

theorem traceOkR_nil (T : ExecTrace) : TraceOkR T (DY.Trace.nil : ExecTrace) :=
  fun _ hj => by simp [DY.Trace.length_eq_1] at hj

private theorem append_length_rk {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem not_pqEvAt_of_append {E : Type} [ExecTraceTypes.Has E] {tr T : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option IkPQEvEntry) = none)
    (hT : tr.append e ≤ T) : ¬ PQEvAt T tr.length := by
  rintro ⟨_, hev⟩
  have hlt : tr.length < (tr.append e).length := by rw [append_length_rk]; omega
  unfold DY.Trace.at? at hev; split at hev
  · rw [← DY.Trace.at_le (tr.append e) T tr.length hlt hT] at hev
    have hat : (tr.append e).at tr.length hlt = TraceEntryHas.inj e := by
      simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2]
    rw [hat, hnone] at hev; cases hev
  · cases hev

private theorem pqEvAt_of_append_le {tr T : ExecTrace} {ev : DY.Libsignal.PQXDH.PQXDHEvent}
    (hT : tr.append ({ ev := ev } : IkPQEvEntry) ≤ T) : PQEvAt T tr.length :=
  ⟨_, at?_of_le hT (at?_append_self tr ({ ev := ev } : IkPQEvEntry))⟩

private theorem ekAt_of_rnd3_le {tr T : ExecTrace}
    (hT : ((tr.append (RndE 32)).append (RndE 32)).append (RndE 32) ≤ T) : EkAt T tr.length := by
  have h1 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hT
  have hl1 : (tr.append (RndE 32)).length = tr.length + 1 := append_length_rk _ _
  have hl2 : ((tr.append (RndE 32)).append (RndE 32)).length = tr.length + 2 := by
    rw [append_length_rk, hl1]
  exact ⟨hl1 ▸ not_pqEvAt_of_append (e := RndE 32) rfl h1,
    hl2 ▸ not_pqEvAt_of_append (e := RndE 32) rfl hT⟩

/-! ## Generic floor combinator (`TracefulFloor`, `TracefulF`) -/

@[expose] def TracefulFloor (Ok : ExecTrace → ExecTrace → Prop) {α : Type} (T : ExecTrace)
    (k : Nat) (Q : α → Nat → Prop) (x : Traceful α) : Prop :=
  ∀ n, k ≤ n → ∀ tr : ExecTrace, tr.length = n → (x.run tr).2.val ≤ T → Ok T tr →
    Ok T (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a (x.run tr).2.val.length

theorem TracefulFloor.pure {Ok : ExecTrace → ExecTrace → Prop} {T : ExecTrace} {α : Type}
    {k : Nat} {Q : α → Nat → Prop} {a : α} (ha : ∀ n, k ≤ n → Q a n) :
    TracefulFloor Ok T k Q (Pure.pure a) :=
  fun _ hn tr hlen _ htr => by
    rw [DY.Traceful.run_pure]; refine ⟨htr, fun b hb => ?_⟩; cases hb; exact ha tr.length (hlen ▸ hn)

theorem TracefulFloor.bind {Ok : ExecTrace → ExecTrace → Prop} {T : ExecTrace} {α β : Type}
    {k : Nat} {Q₁ : α → Nat → Prop} {Q₂ : β → Nat → Prop} {x : Traceful α} {f : α → Traceful β}
    (hx : TracefulFloor Ok T k Q₁ x)
    (hf : ∀ (a : α) (m : Nat), k ≤ m → Q₁ a m → TracefulFloor Ok T k Q₂ (f a)) :
    TracefulFloor Ok T k Q₂ (x >>= f) := by
  intro n hn tr hlen hT htr
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd] at hT ⊢
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst]
  cases hres : (x.run tr).1 with
  | none => rw [hres] at hT; exact ⟨(hx n hn tr hlen hT htr).1, fun _ hb => by cases hb⟩
  | some a =>
    rw [hres] at hT
    have hT1 := DY.Trace.le_trans _ _ _ ((f a).run (x.run tr).2.val).2.property hT
    have h1 := hx n hn tr hlen hT1 htr
    have hle : k ≤ (x.run tr).2.val.length :=
      Nat.le_trans hn (hlen ▸ DY.Trace.length_le _ _ (x.run tr).2.property)
    exact hf a _ hle (h1.2 a hres) _ hle _ rfl hT h1.1

theorem TracefulFloor.run_snd {Ok : ExecTrace → ExecTrace → Prop} {T : ExecTrace} {α : Type}
    {Q : α → Nat → Prop} {x : Traceful α} (hx : TracefulFloor Ok T 0 Q x) {tr : ExecTrace}
    (hT : ((x >>= fun _ => Pure.pure ()).run tr).2.val ≤ T) (htr : Ok T tr) :
    Ok T ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  (hx.bind (fun _ _ _ _ => TracefulFloor.pure (Q := fun _ _ => True) fun _ _ => trivial)
    tr.length (Nat.zero_le _) tr rfl hT htr).1

abbrev TracefulF {α : Type} (T : ExecTrace) (k : Nat) (Q : α → Nat → Prop)
    (x : Traceful α) : Prop :=
  TracefulFloor TraceOkR T k Q x

/-! ## Double Ratchet key schedule -/

section DR

private theorem consumeMessageKey_eq_some {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hcm : consumeMessageKey c counter = some (seed, c')) :
    seed = (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).2 ∧
    c'.chainKey = (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).1 := by
  unfold consumeMessageKey at hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  cases hcm; exact ⟨rfl, rfl⟩

private theorem recvChainFor_eq_some {st : TRState} {pk : DY.Bytes} {c : RecvChain} {b : Bool}
    (hrc : recvChainFor st.toDRState pk = some (c, b)) :
    c.chainKey = (createChain st.rk pk st.dhs).2 ∨ c ∈ st.recv := by
  unfold recvChainFor at hrc
  rcases hfind : findRecvChain st.toDRState.recv pk with _ | c₀
  · rw [hfind] at hrc; dsimp only at hrc; split at hrc; · cases hrc
    injection hrc with hrc; rcases Prod.mk.inj hrc with ⟨rfl, _⟩; exact .inl rfl
  · rw [hfind] at hrc; injection hrc with hrc; rcases Prod.mk.inj hrc with ⟨rfl, _⟩
    exact .inr (List.mem_of_find?_eq_some hfind)

private theorem recvSeed_eq_some {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes}
    (hseed : recvSeed st msg = some seed) :
    ∃ c b c', recvChainFor st.toDRState msg.ratchetKey = some (c, b) ∧
      consumeMessageKey c msg.counter = some (seed, c') := by
  unfold recvSeed at hseed; split at hseed; swap; · cases hseed
  rcases hrc : recvChainFor st.toDRState msg.ratchetKey with _ | ⟨c, b⟩
  · rw [hrc] at hseed; cases hseed
  · rw [hrc] at hseed; dsimp only at hseed
    rcases hcm : consumeMessageKey c msg.counter with _ | ⟨s, c'⟩
    · rw [hcm] at hseed; cases hseed
    · rw [hcm] at hseed; injection hseed with hseed; exact ⟨c, b, c', rfl, hseed ▸ hcm⟩

theorem spineRk_consumeMessageKey {B : Bool → DY.Bytes → Prop} {b : Bool} {c c' : RecvChain}
    {counter : UInt32} {seed : DY.Bytes} (hc : SpineRk B b c.chainKey)
    (hcm : consumeMessageKey c counter = some (seed, c')) :
    SpineRk B b seed ∧ SpineRk B b c'.chainKey :=
  let ⟨h1, h2⟩ := consumeMessageKey_eq_some hcm
  let hck := spineRk_chainKeyAt hc (counter.toNat - c.index.toNat)
  ⟨h1 ▸ .ckStep2 hck, h2 ▸ .ckStep1 hck⟩

private theorem spineRkK_consumeMessageKey {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}
    {b : Bool} {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hc : SpineRkK K B b c.chainKey) (hcm : consumeMessageKey c counter = some (seed, c')) :
    SpineRkK K B b seed ∧ SpineRkK K B b c'.chainKey :=
  let ⟨h1, h2⟩ := consumeMessageKey_eq_some hcm
  let hck := spineRkK_chainKeyAt hc (counter.toNat - c.index.toNat)
  ⟨h1 ▸ .ckStep2 hck, h2 ▸ .ckStep1 hck⟩

private theorem spStateRkK_setRecv {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {j : Nat}
    {st : TRState} {c' : RecvChain} (hst : SpStateRkK K B j st)
    (hc' : SpineRkK K B false c'.chainKey) (spqr : DY.Bytes) :
    SpStateRkK K B j { st with recv := setRecvChain st.recv c', spqr := spqr } := by
  refine ⟨hst.rk, hst.cks, fun c hc => ?_, hst.dhs⟩
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  by_cases h : (c₀.ratchetKey == c'.ratchetKey) = true <;> simp [h]
  · exact hc'
  · exact hst.recv c₀ hc₀

theorem spineRkK_recvChainFor {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {j : Nat}
    {st : TRState} {pk : DY.Bytes} {c : RecvChain} {b : Bool} (hst : SpStateRkK K B j st)
    (hpk : K (DY.X25519.normalizeX25519Key pk)) (hrc : recvChainFor st.toDRState pk = some (c, b)) :
    SpineRkK K B false c.chainKey :=
  (recvChainFor_eq_some hrc).elim
    (fun hck => let ⟨t, _, _, hdhs, htop⟩ := hst.dhs
      hck ▸ .rkStep2 hst.rk (hdhs ▸ rkHole_true_intro htop) (hdhs ▸ ⟨_, t, rfl, hpk⟩))
    (hst.recv c)

theorem spineRk_of_recvSeed {B : Bool → DY.Bytes → Prop} {j : Nat} {st : TRState}
    {msg : TRSignalMsg} {seed : DY.Bytes} (hst : SpStateRk B j st)
    (hseed : recvSeed st msg = some seed) : SpineRk B false seed := by
  obtain ⟨c, _, _, hrc, hcm⟩ := recvSeed_eq_some hseed
  exact (spineRk_consumeMessageKey ((recvChainFor_eq_some hrc).elim
    (fun hck => let ⟨_, _, _, hdhs, htop⟩ := hst.dhs; hck ▸ .rkStep2 hst.rk (hdhs ▸ rkHole_true_intro htop))
    (hst.recv c)) hcm).1

theorem spineRkK_of_recvSeed {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {j : Nat}
    {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes} (hst : SpStateRkK K B j st)
    (hpk : K (DY.X25519.normalizeX25519Key msg.ratchetKey))
    (hseed : recvSeed st msg = some seed) : SpineRkK K B false seed := by
  obtain ⟨_, _, _, hrc, hcm⟩ := recvSeed_eq_some hseed
  exact (spineRkK_consumeMessageKey (spineRkK_recvChainFor hst hpk hrc) hcm).1

end DR

/-! ## Shared parametric `TraceOkGen` & `MoveEntryWP` hooks -/

/-- Parameterized entry invariant combining `SpStateRkK K B`, `PQSkAt T`, and `PEv`. -/
@[expose] def TraceOkGen (T : ExecTrace) (K : DY.Bytes → Prop) (B : Bool → DY.Bytes → Prop)
    (PEv : DY.Libsignal.PQXDH.PQXDHEvent → Prop) (tr : ExecTrace) : Prop :=
  ∀ j (hj : j < tr.length),
    (∀ e : IkStEntry, TraceEntryHas.proj (tr.at j hj) = some e → SpStateRkK K B j e.st.state) ∧
    (∀ e : IkPQStEntry, TraceEntryHas.proj (tr.at j hj) = some e → PQSkAt T j e.st.state) ∧
    (∀ e : IkPQEvEntry, TraceEntryHas.proj (tr.at j hj) = some e → PEv e.ev)

/-- Proof obligations to instantiate `TraceOkGen` across all composed protocol moves. -/
structure SpineRkGenHooks (T : ExecTrace) (K : DY.Bytes → Prop) (B : Bool → DY.Bytes → Prop)
    (PEv : DY.Libsignal.PQXDH.PQXDHEvent → Prop) : Prop where
  reg : ∀ p ik vk, ik.AttackerKnows T → PEv (.IdentityRegistered p ik vk true)
  nonReg : ∀ ev, (∀ p ik vk h, ev ≠ .IdentityRegistered p ik vk h) → PEv ev
  k_ak : ∀ {tr x}, tr ≤ T → x.AttackerKnows tr → K (DY.X25519.normalizeX25519Key x)
  k_reg : ∀ {p ik vk h}, PEv (.IdentityRegistered p ik vk h) →
    K (DY.X25519.normalizeX25519Key ik)
  aliceB : ∀ {a b ikA ikB spk pqpk opk ek ct keys ikm},
    LoggedPQEv T (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) →
    CtKeysIkmR T false ct keys ikm → CtKeysIkm ct keys ikm → B false ikm
  bobB : ∀ {b a ikB ikA spk pqpk opk ek ct keys ikm},
    LoggedPQEv T (.BobDone b a ikB ikA spk pqpk opk ek ct keys) →
    CtKeysIkmR T true ct keys ikm → CtKeysIkm ct keys ikm → B true ikm

section Gen
variable {T : ExecTrace} {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}
  {PEv : DY.Libsignal.PQXDH.PQXDHEvent → Prop}

private def spSpecRkGen (T : ExecTrace) (K : DY.Bytes → Prop) (B : Bool → DY.Bytes → Prop)
    (PEv : DY.Libsignal.PQXDH.PQXDHEvent → Prop) : EntrySpec where
  Bound tr := tr ≤ T
  PTR _ j _ st := SpStateRkK K B j st
  PPQ _ j _ st := PQSkAt T j st
  PEv _ _ ev := PEv ev
  bound_le hle hT := DY.Trace.le_trans _ _ _ hle hT
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

private theorem spStateRkK_dhRatchet {dr : DY.Libsignal.TripleRatchet.DRState}
    {rk0 pk0 pk rk1 spqr' seed : DY.Bytes} {t0 tNew jNew : Nat}
    {c c' : RecvChain} {ctr : UInt32} {st : TRState}
    (hrk_dr : dr.rk = rk0) (hdhs_dr : dr.dhs = randTerm t0 32)
    (hrk0 : SpineRkK K B true rk0) (htop0 : TopDhSecret rk0 pk0 t0)
    (hne : t0 ≠ tNew) (hlt : tNew < jNew) (hpk : K (DY.X25519.normalizeX25519Key pk))
    (hhalf : recvHalfStep dr pk = some (rk1, c))
    (hcm : consumeMessageKey c ctr = some (seed, c'))
    (hrk_eq : st.rk = (createChain rk1 pk (randTerm tNew 32)).1)
    (hcks_eq : st.cks = (createChain rk1 pk (randTerm tNew 32)).2)
    (hdhs_eq : st.dhs = randTerm tNew 32)
    (hrecv : ∀ x ∈ st.recv, x = c ∨ SpineRkK K B false x.chainKey) :
    SpStateRkK K B jNew { st with recv := setRecvChain st.recv c', spqr := spqr' } := by
  unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
  cases hhalf; rw [hrk_dr, hdhs_dr] at hcm hrk_eq hcks_eq hrecv
  have hh1 := rkHole_true_intro (pk' := DY.X25519.normalizeX25519Key pk) htop0
  have hdhk1 : DhHoleK K (dh (DY.X25519.normalizeX25519Key pk) (randTerm t0 32)) := ⟨_, t0, rfl, hpk⟩
  have hrk1 : SpineRkK K B false (createChain rk0 pk (randTerm t0 32)).1 := .rkStep1 hrk0 hh1 hdhk1
  have hckr : SpineRkK K B false (createChain rk0 pk (randTerm t0 32)).2 := .rkStep2 hrk0 hh1 hdhk1
  have hh2 := rkHole_false_intro (t₁ := tNew) (topDhSecret_kdfRk (r₀ := rk0)
    (pk' := DY.X25519.normalizeX25519Key pk) (t := t0)) hne
  have hdhk2 : DhHoleK K (dh (DY.X25519.normalizeX25519Key pk) (randTerm tNew 32)) := ⟨_, tNew, rfl, hpk⟩
  refine spStateRkK_setRecv ⟨hrk_eq ▸ .rkStep1 hrk1 hh2 hdhk2, hcks_eq ▸ .rkStep2 hrk1 hh2 hdhk2,
      fun x hx => (hrecv x hx).elim (· ▸ hckr) id,
      ⟨tNew, _, hlt, hdhs_eq, hrk_eq ▸ topDhSecret_kdfRk⟩⟩
    (spineRkK_consumeMessageKey hckr hcm).2 spqr'

private theorem le_app {E : Type} [ExecTraceTypes.Has E] {tr T : ExecTrace} {e : E}
    (h : tr.append e ≤ T) : tr ≤ T :=
  DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) h

private theorem tfAt_regGen
    (hreg : ∀ p ik vk, ik.AttackerKnows T → PEv (.IdentityRegistered p ik vk true))
    (tr : ExecTrace) (p : Participant) :
    TracefulAt (spSpecRkGen T K B PEv) tr (fun _ _ => True)
      (DY.Libsignal.PQXDH.registerIdentity p) :=
  TracefulAt.registerIdentity_of_final (S := spSpecRkGen T K B PEv) p
    (fun hB => hreg p _ _ (Symbolic.Swarm.CREF.TR.attackerKnows_of_at?_network
      (at?_of_le (le_app (le_app hB)) (at?_append_self _ _))))
    (fun hB => ⟨tr.length, by simp only [append_length_rk]; omega, rfl,
      by unfold IkAt; rw [← append_length_rk tr (RndE 32)]
         exact pqEvAt_of_append_le (le_app (le_app (le_app hB)))⟩)

private theorem tfAt_spkGen (hEv : ∀ p pk, PEv (.SignedPrekeyPublished p pk))
    (tr : ExecTrace) (b : Participant) (j : Nat) :
    TracefulAt (spSpecRkGen T K B PEv) tr (fun _ _ => True)
      (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  TracefulAt.genSignedPrekey_of (S := spSpecRkGen T K B PEv) b j (fun _ _ _ => hEv _ _)
    fun _ h3 hB => by
      subst h3
      have hl1 : (tr.append (RndE 32)).length = tr.length + 1 := append_length_rk _ _
      have hl2 : ((tr.append (RndE 32)).append (RndE 64)).length = tr.length + 2 := by
        rw [append_length_rk, hl1]
      exact ⟨tr.length, by simp only [append_length_rk]; omega, rfl,
        hl1 ▸ not_pqEvAt_of_append (e := RndE 64) rfl (le_app (le_app hB)),
        hl2 ▸ pqEvAt_of_append_le (le_app hB)⟩

private theorem tfAt_pqGen (hEv : ∀ p pk, PEv (.PQPrekeyPublished p pk))
    (tr : ExecTrace) (b : Participant) (j : Nat) :
    TracefulAt (spSpecRkGen T K B PEv) tr (fun _ _ => True)
      (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  TracefulAt.genPQPrekey_of (S := spSpecRkGen T K B PEv) b j
    (fun _ _ _ => hEv _ _) (fun _ _ _ => trivial)

private theorem tfAt_opkGen (hEv : ∀ p pk, PEv (.OneTimePrekeyPublished p pk))
    (tr : ExecTrace) (b : Participant) :
    TracefulAt (spSpecRkGen T K B PEv) tr (fun _ _ => True)
      (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  TracefulAt.genOneTimePrekey_of (S := spSpecRkGen T K B PEv) b (fun _ _ _ => hEv _ _)
    fun _ h2 hB => by
      subst h2
      exact ⟨tr.length, by simp only [append_length_rk]; omega, rfl,
        by unfold OpkAt; rw [← append_length_rk tr (RndE 32)]; exact pqEvAt_of_append_le (le_app hB)⟩

private theorem spHooksRkGen (H : SpineRkGenHooks T K B PEv) :
    MoveHooks (spSpecRkGen T K B PEv) :=
  { nonReg := fun _ _ hne _ => H.nonReg _ hne
    aliceStart := fun tr a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of_full (S := spSpecRkGen T K B PEv) (fun _ _ hne _ => H.nonReg _ hne)
        a b idStateIdx regIdxB bh
        fun ikA _ _ o tr₆ tr₈ hid hppq _ hpev hspk _ hopk _ _ hag hle36 hle68 hat6 hl8 hB => by
          obtain ⟨tᵢ, htᵢ, hikA, hik⟩ := hppq; dsimp only at hikA; subst hikA
          have hle6T : tr₆ ≤ T :=
            DY.Trace.le_trans _ _ _ hle68 (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)
          have hle0T : tr ≤ T := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
            (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
              (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ hle36 hle6T)))
          have hlog : LoggedPQEv T (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) :=
            ⟨_, _, at?_of_le hle6T hat6, rfl⟩
          have hek : EkAt T tr.length := ekAt_of_rnd3_le (DY.Trace.le_trans _ _ _ hle36 hle6T)
          unfold DY.Libsignal.PQXDH.aliceAgreement at hag
          rcases hke : DY.PQKem.kemEncap o.pqpk (randTerm (tr.length + 1) 32) with ⟨ct₀, ss₀⟩
          simp only [hke, Prod.mk.injEq] at hag; rcases hag with ⟨hct, hkeys⟩
          let ikm := pqxdhIkm (agree o.spk (randTerm tᵢ 32)) (agree o.ikB (randTerm tr.length 32))
            (agree o.spk (randTerm tr.length 32)) (o.opk.map (agree · (randTerm tr.length 32))) ss₀
          have hopk_ex : ∀ v, o.opk.map (agree · (randTerm tr.length 32)) = some v →
              ∃ o', o.opk = some o' ∧ v = agree o' (randTerm tr.length 32) := fun v hv =>
            let ⟨o', ho, hv'⟩ := Option.map_eq_some_iff.mp hv; ⟨o', ho, hv'.symm⟩
          have hikmR : CtKeysIkmR T false o.ct o.keys ikm :=
            ⟨o.pqpk, randTerm (tr.length + 1) 32, _, _, _, _, by rw [hke, hct], by rw [hke]; rfl,
              hkeys.symm, ⟨_, tᵢ, rfl, hik⟩, ⟨_, tr.length, rfl, hek⟩, ⟨_, tr.length, rfl, hek⟩,
              fun _ hv => let ⟨_, _, hv'⟩ := hopk_ex _ hv; ⟨_, tr.length, hv', hek⟩⟩
          have hikmC : CtKeysIkm o.ct o.keys ikm :=
            ⟨ss₀, _, _, _, _, .inl ⟨o.pqpk, randTerm (tr.length + 1) 32, by rw [hke, hct], by rw [hke]⟩,
              rfl, hkeys.symm, ⟨_, _, rfl, shapeId_randTerm32 tᵢ⟩, ⟨_, _, rfl, shapeId_randTerm32 tr.length⟩,
              ⟨_, _, rfl, shapeId_randTerm32 tr.length⟩,
              fun _ hv => let ⟨_, _, hv'⟩ := hopk_ex _ hv; ⟨_, _, hv', shapeId_randTerm32 tr.length⟩⟩
          have hI : IkmHolesK K ikm :=
            ⟨_, _, _, _, _, rfl, ⟨_, tᵢ, rfl, H.k_ak hle0T hspk⟩,
              ⟨_, tr.length, rfl, H.k_reg hpev⟩, ⟨_, tr.length, rfl, H.k_ak hle0T hspk⟩,
              fun _ hv => let ⟨o', ho, hv'⟩ := hopk_ex _ hv; ⟨_, tr.length, hv', H.k_ak hle0T (hopk o' ho)⟩⟩
          have hB' := H.aliceB hlog hikmR hikmC
          have hrk0 : SpineRkK K B false o.keys.rk := hkeys ▸ .hsRk hB' hI
          have hck0 : SpineRkK K B false o.keys.ck := hkeys ▸ .hsCk hB' hI
          have hh := rkHole_false_intro (t₁ := tr.length + 2)
            (hkeys ▸ topDhSecret_pqxdh (pk' := DY.X25519.normalizeX25519Key o.spk) (t := tᵢ)) (by omega)
          have hdhk : DhHoleK K (dh (DY.X25519.normalizeX25519Key o.spk) (randTerm (tr.length + 2) 32)) :=
            ⟨_, tr.length + 2, rfl, H.k_ak hle0T hspk⟩
          refine ⟨.rkStep1 hrk0 hh hdhk, .rkStep2 hrk0 hh hdhk, fun c hc => ?_,
            ⟨tr.length + 2, _, by omega, rfl, topDhSecret_kdfRk⟩⟩
          simp only [initAliceState, List.mem_singleton] at hc; subst hc; exact hck0
    bobStart := fun tr b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (S := spSpecRkGen T K B PEv) (fun _ _ hne _ => H.nonReg _ hne)
        b a kh regIdxA mh pqIdx spqrMsgIdx
        fun ikB pqsk opkSk _ _ o msg _ c _ _ spqr' _ tr_bd tr_st _ hppq_ik hspk_lt hppq_spk _ _ hopk_ppq
            _ hpev hek _ hpk _ _ _ _ hba hhalf hcm _ hle_r hle_bd ⟨j_bd, hat_bd⟩ hB => by
          obtain ⟨tᵢ, _, hikB, hik⟩ := hppq_ik; dsimp only at hikB; subst hikB
          obtain ⟨tₛ, htₛ, hspkSk, hspk⟩ := hppq_spk; dsimp only at hspkSk; rw [hspkSk] at hba hhalf ⊢
          have hle_bdT : tr_bd ≤ T :=
            DY.Trace.le_trans _ _ _ hle_bd (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)
          have hle0T : tr ≤ T :=
            DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ hle_r hle_bdT)
          have hlog : LoggedPQEv T (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) :=
            ⟨j_bd, _, at?_of_le hle_bdT hat_bd, rfl⟩
          dsimp only [DY.Libsignal.PQXDH.bobAgreement, Option.pure_def] at hba; injection hba with hkeys
          have hkemLink :
              (∃ pk e : DY.Bytes, o.ct = (DY.PQKem.kemEncap pk e).1 ∧
                (errToOption (DY.PQKem.kemDecap pqsk o.ct)).getD (DY.PQKem.kemRejKey pqsk o.ct) =
                  (DY.PQKem.kemEncap pk e).2) ∨
              ∃ sk : DY.Bytes,
                (errToOption (DY.PQKem.kemDecap pqsk o.ct)).getD (DY.PQKem.kemRejKey pqsk o.ct) =
                  DY.PQKem.kemRejKey sk o.ct := by
            rcases hdec : errToOption (DY.PQKem.kemDecap pqsk o.ct) with _ | s
            · exact .inr ⟨pqsk, rfl⟩
            · obtain ⟨e, hct, rfl⟩ := Symbolic.Swarm.CREF.TR.kemDecap_eq_some_iff pqsk o.ct s hdec
              exact .inl ⟨_, e, hct, rfl⟩
          have hkem : KemLeaf _ :=
            hkemLink.elim (fun ⟨p, e, _, hs⟩ => .inl ⟨p, e, hs⟩) fun ⟨s, hs⟩ => .inr ⟨s, o.ct, hs⟩
          let ikm := pqxdhIkm (agree o.ikA (randTerm tₛ 32)) (agree o.ek (randTerm tᵢ 32))
            (agree o.ek (randTerm tₛ 32)) (opkSk.map (agree o.ek ·))
            ((errToOption (DY.PQKem.kemDecap pqsk o.ct)).getD (DY.PQKem.kemRejKey pqsk o.ct))
          have hopk_ex : ∀ v, opkSk.map (agree o.ek ·) = some v →
              ∃ t_o, v = dh (DY.X25519.normalizeX25519Key o.ek) (randTerm t_o 32) ∧ OpkAt T t_o := by
            intro v hv; rcases opkSk with _ | op; · cases hv
            injection hv with hv; subst hv; obtain ⟨_, _, _, t_o, _, hop, ho⟩ := hopk_ppq op rfl
            dsimp only at hop; exact ⟨t_o, by rw [hop]; rfl, ho⟩
          have hckR : CtKeysIkmR T true o.ct o.keys ikm :=
            ⟨_, _, _, _, _, hkem, rfl, hkeys.symm, ⟨_, tₛ, rfl, hspk⟩, ⟨_, tᵢ, rfl, hik⟩,
              ⟨_, tₛ, rfl, hspk⟩, fun _ hv => let ⟨t_o, hv', ho⟩ := hopk_ex _ hv; ⟨_, t_o, hv', ho⟩⟩
          have hckC : CtKeysIkm o.ct o.keys ikm :=
            ⟨_, _, _, _, _, hkemLink, rfl, hkeys.symm, ⟨_, _, rfl, shapeId_randTerm32 tₛ⟩,
              ⟨_, _, rfl, shapeId_randTerm32 tᵢ⟩, ⟨_, _, rfl, shapeId_randTerm32 tₛ⟩,
              fun _ hv => let ⟨t_o, hv', _⟩ := hopk_ex _ hv; ⟨_, _, hv', shapeId_randTerm32 t_o⟩⟩
          have hI : IkmHolesK K ikm :=
            ⟨_, _, _, _, _, rfl, ⟨_, tₛ, rfl, H.k_reg hpev⟩,
              ⟨_, tᵢ, rfl, H.k_ak hle0T hek⟩, ⟨_, tₛ, rfl, H.k_ak hle0T hek⟩,
              fun _ hv => let ⟨t_o, hv', _⟩ := hopk_ex _ hv; ⟨_, t_o, hv', H.k_ak hle0T hek⟩⟩
          have hlen_lt : tr.length < tr_st.length := by
            have := DY.Trace.length_le _ _ (DY.Trace.le_trans _ _ _ hle_r hle_bd)
            rw [append_length_rk] at this; omega
          exact spStateRkK_dhRatchet rfl rfl (hkeys ▸ .hsRk (H.bobB hlog hckR hckC) hI)
            (hkeys ▸ topDhSecret_pqxdh) (by omega) hlen_lt (H.k_ak hle0T hpk) hhalf hcm rfl rfl rfl
            fun x hx => .inl (by have hx' := List.mem_of_mem_drop hx; simp at hx'; exact hx')
    encrypt := fun _ _ _ _ _ _ hj hst hle _ =>
      let hst' := hst.mono_idx (Nat.le_of_lt (Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle)))
      ⟨hst'.rk, .ckStep1 hst'.cks, hst'.recv, hst'.dhs⟩
    noRatchet := fun _ _ _ _ _ _ _ _ _ spqr' _ _ hj hst hle _ hfind hcm _ _ =>
      spStateRkK_setRecv
        (hst.mono_idx (Nat.le_of_lt (Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle))))
        (spineRkK_consumeMessageKey (hst.recv _ (List.mem_of_find?_eq_some hfind)) hcm).2 spqr'
    ratchet := fun tr₀ tr₁ _ _ st msg _ c _ _ spqr' _ _ hj hst hle hpk _ hhalf hcm _ hB => by
      obtain ⟨t, _, ht, hdhs, htop⟩ := hst.dhs
      have hle0T : tr₀ ≤ T := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ hle (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB))
      have hlen_lt : tr₀.length < tr₁.length := by
        have := DY.Trace.length_le _ _ hle; rw [append_length_rk] at this; omega
      exact spStateRkK_dhRatchet rfl hdhs hst.rk htop (by omega) hlen_lt (H.k_ak hle0T hpk) hhalf hcm
        rfl rfl rfl fun x hx => (List.mem_append.mp (List.mem_of_mem_drop hx)).elim
          (fun h1 => .inr (hst.recv x h1)) (fun h2 => .inl (by simp at h2; exact h2))
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ hj hst hle _ _ =>
      let hst' := hst.mono_idx (Nat.le_of_lt (Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle)))
      ⟨hst'.rk, hst'.cks, hst'.recv, hst'.dhs⟩ }

theorem traceOkGen_nil (T : ExecTrace) (K : DY.Bytes → Prop) (B : Bool → DY.Bytes → Prop)
    (PEv : DY.Libsignal.PQXDH.PQXDHEvent → Prop) : TraceOkGen T K B PEv DY.Trace.nil :=
  fun _ hj => by simp [DY.Trace.length_eq_1] at hj

theorem tracefulFloor_registerIdentity_gen {k : Nat}
    (hreg : ∀ p ik vk, ik.AttackerKnows T → PEv (.IdentityRegistered p ik vk true))
    (p : Participant) :
    TracefulFloor (fun T tr => TraceOkGen T K B PEv tr) T k (fun _ _ => True)
      (DY.Libsignal.PQXDH.registerIdentity p) :=
  fun _ _ tr _ hT htr => ⟨(tfAt_regGen hreg tr p htr hT).1, fun _ _ => trivial⟩

theorem tracefulFloor_genSignedPrekey_gen {k : Nat}
    (hEv : ∀ p pk, PEv (.SignedPrekeyPublished p pk)) (b : Participant) (j : Nat) :
    TracefulFloor (fun T tr => TraceOkGen T K B PEv tr) T k (fun _ _ => True)
      (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  fun _ _ tr _ hT htr => ⟨(tfAt_spkGen hEv tr b j htr hT).1, fun _ _ => trivial⟩

theorem tracefulFloor_genPQPrekey_gen {k : Nat}
    (hEv : ∀ p pk, PEv (.PQPrekeyPublished p pk)) (b : Participant) (j : Nat) :
    TracefulFloor (fun T tr => TraceOkGen T K B PEv tr) T k (fun _ _ => True)
      (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  fun _ _ tr _ hT htr => ⟨(tfAt_pqGen hEv tr b j htr hT).1, fun _ _ => trivial⟩

theorem tracefulFloor_genOneTimePrekey_gen {k : Nat}
    (hEv : ∀ p pk, PEv (.OneTimePrekeyPublished p pk)) (b : Participant) :
    TracefulFloor (fun T tr => TraceOkGen T K B PEv tr) T k (fun _ _ => True)
      (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  fun _ _ tr _ hT htr => ⟨(tfAt_opkGen hEv tr b htr hT).1, fun _ _ => trivial⟩

theorem traceOkGen_move_next {tr : ExecTrace} (H : SpineRkGenHooks T K B PEv) {m : Move}
    (hT : m.next tr ≤ T) (htr : TraceOkGen T K B PEv tr) : TraceOkGen T K B PEv (m.next tr) :=
  (spHooksRkGen H).move_next
    (fun _ a b withOpk => TracefulAt.setupAct_of (S := spSpecRkGen T K B PEv)
      (tfAt_regGen H.reg)
      (tfAt_spkGen fun _ _ => H.nonReg _ fun _ _ _ _ h => by cases h)
      (tfAt_pqGen fun _ _ => H.nonReg _ fun _ _ _ _ h => by cases h)
      (tfAt_opkGen fun _ _ => H.nonReg _ fun _ _ _ _ h => by cases h) a b withOpk)
    htr hT

theorem traceOkGen_runTrace {r₀ : ProtocolSetup} {ms : List Move}
    (H : SpineRkGenHooks (runTraceMoves r₀ ms) K B PEv) :
    TraceOkGen (runTraceMoves r₀ ms) K B PEv (runTraceMoves r₀ ms) :=
  (spSpecRkGen (runTraceMoves r₀ ms) K B PEv).runMoves_of
    (fun _ _ h hle => traceOkGen_move_next H hle h)
    (r₀.setupMove :: ms) DY.Trace.nil (traceOkGen_nil _ _ _ _) (DY.Trace.le_refl _)

theorem traceOkGen_of_mem_availableStates {r₀ : ProtocolSetup} {tr : ExecTrace}
    (htr : TraceOkGen T K B PEv tr) {st : TRState} (hst : st ∈ availableStates r₀ tr) :
    SpStateRkK K B tr.length st := by
  obtain ⟨j, _, hj, hP⟩ :=
    EntrySpec.TraceOk.of_mem_availableStates (S := spSpecRkGen T K B PEv) htr hst
  exact hP.mono_idx (Nat.le_of_lt hj)

end Gen

end Symbolic.Swarm.CREF.TR.G1.Spine
