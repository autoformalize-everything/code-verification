/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.WireBijIso  -- proof-setup: allow-public-import statements mention WireBij/PrimBij/WireIso/wireSpec

/-!
# Wire isomorphisms from wire surjections (SC2)

Untrusted, proofs only. `WireSurj W J` relaxes `WireBij W J` by dropping global `ofQ_toQ`
while keeping the section `toQ_ofQ` and answer round-trip needed for `WireIso.ofSurj` and
`WireSurj.lift`.
-/

public section

set_option autoImplicit false

open _root_.MainSecurity (BitCodec TargetWireBridge)
open _root_.ReductionDsl (Iface Sig Ty)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl PrimBij PrimTag RestQ SampQTbl TEmbed
  WireBij liftIface map_liftM_query_heq ptag)
open Computational.Proofs.WordRAM.Compile.Interface (wireBridge wireSpec)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

namespace Computational.Proofs.WordRAM.Session.WireSurjIso

open OracleComp OracleSpec

variable {S : Sig}

/-- The compile wire of `J` surjects onto `W` (with section `ofQ`), compatibly with
`J.enc`/`J.dec`; answers are in bijection. -/
structure WireSurj {ιW : Type} (W : OracleSpec ιW) (J : Iface S (unifSpec + W)) where
  toQ : (g : J.Tag) → (J.dom g).denote → ιW
  enc_eq : ∀ g x, J.enc g x = .inr (toQ g x)
  ofQ : ιW → Σ g : J.Tag, (J.dom g).denote
  toQ_ofQ : ∀ q, toQ (ofQ q).1 (ofQ q).2 = q
  ansBack : (g : J.Tag) → (x : (J.dom g).denote) → W (toQ g x) → (J.cod g).denote
  dec_heq : ∀ g x, HEq (J.dec g x) (ansBack g x)
  ansFwd : (g : J.Tag) → (x : (J.dom g).denote) → (J.cod g).denote → W (toQ g x)
  back_fwd : ∀ g x b, ansBack g x (ansFwd g x b) = b
  fwd_back : ∀ g x a, ansFwd g x (ansBack g x a) = a

variable {ιW : Type} {W : OracleSpec ιW}

/-- A wire bijection is a wire surjection. -/
@[expose] def _root_.Computational.Proofs.ReductionDsl.OpQuery.WireBij.toSurj
    {J : Iface S (unifSpec + W)} (B : WireBij W J) : WireSurj W J where
  toQ := B.toQ; enc_eq := B.enc_eq; ofQ := B.ofQ; toQ_ofQ := B.toQ_ofQ
  ansBack := B.ansBack; dec_heq := B.dec_heq; ansFwd := B.ansFwd
  back_fwd := B.back_fwd; fwd_back := B.fwd_back

/-- `J.dec` through the trusted query is `ansBack` through the renamed query. -/
theorem WireSurj.bridge {J : Iface S (unifSpec + W)} (B : WireSurj W J) (g : J.Tag)
    (x : (J.dom g).denote) :
    J.dec g x <$> (liftM ((unifSpec + W).query (J.enc g x)) : OracleComp (unifSpec + W) _) =
      B.ansBack g x <$>
        (liftM ((unifSpec + W).query (.inr (B.toQ g x))) : OracleComp (unifSpec + W) _) :=
  map_liftM_query_heq (B.enc_eq g x) _ _ (B.dec_heq g x)

/-! ## Lift through `liftIface` -/

section Lift

variable {ιP : Type} {P : OracleSpec ιP} {O : _root_.ReductionDsl.Ops S}
  {I : Iface S (unifSpec + W)}
  {tbl : OpQTbl O (unifSpec + (P + W))} {stbl : SampQTbl I (unifSpec + (P + W))}
  {Rt : RestQ S (unifSpec + (P + W))}
  (hP : PrimBij P I tbl stbl Rt) (hI : WireSurj W I)

@[expose] def sLiftToQ : (g : (liftIface P I tbl stbl Rt).Tag) →
    ((liftIface P I tbl stbl Rt).dom g).denote → ιP ⊕ ιW
  | .inl (.inl o), x => .inl (hP.toP (.inl o) x)
  | .inl (.inr (.inl s)), x => .inl (hP.toP (.inr (.inl s)) x)
  | .inl (.inr (.inr g)), x => .inr (hI.toQ g x)
  | .inr r, x => .inl (hP.toP (.inr (.inr r)) x)

private theorem sLiftToQ_ptag (g : PrimTag I tbl stbl Rt)
    (x : ((liftIface P I tbl stbl Rt).dom (ptag g)).denote) :
    sLiftToQ hP hI (ptag g) x = .inl (hP.toP g x) := by rcases g with _ | _ | _ <;> rfl

@[expose] def sLiftOfQ : ιP ⊕ ιW → Σ g : (liftIface P I tbl stbl Rt).Tag,
    ((liftIface P I tbl stbl Rt).dom g).denote
  | .inl p => ⟨ptag (hP.ofP p).1, (hP.ofP p).2⟩
  | .inr w => ⟨.inl (.inr (.inr (hI.ofQ w).1)), (hI.ofQ w).2⟩

/-- Every primitive/tabled/rest tag retracts unconditionally under `sLiftOfQ ∘ sLiftToQ`. -/
theorem sLiftOfQ_toQ_ptag (g : PrimTag I tbl stbl Rt)
    (x : ((liftIface P I tbl stbl Rt).dom (ptag g)).denote) :
    sLiftOfQ hP hI (sLiftToQ hP hI (ptag g) x) = ⟨ptag g, x⟩ := by
  rw [sLiftToQ_ptag]
  change (⟨ptag (hP.ofP (hP.toP g x)).1, (hP.ofP (hP.toP g x)).2⟩ :
    Σ g', ((liftIface P I tbl stbl Rt).dom g').denote) = _
  rw [hP.ofP_toP g x]

/-- Any per-query retract `hI.ofQ (hI.toQ g x) = ⟨g, x⟩` lifts to `.inl (.inr (.inr g))`. -/
theorem sLiftOfQ_toQ_inr (g : I.Tag) (x : (I.dom g).denote)
    (hx : hI.ofQ (hI.toQ g x) = ⟨g, x⟩) :
    sLiftOfQ hP hI (sLiftToQ hP hI (.inl (.inr (.inr g))) x) = ⟨.inl (.inr (.inr g)), x⟩ := by
  change (⟨.inl (.inr (.inr (hI.ofQ (hI.toQ g x)).1)), (hI.ofQ (hI.toQ g x)).2⟩ :
    Σ g', ((liftIface P I tbl stbl Rt).dom g').denote) = _
  rw [hx]

@[expose] def sLiftAnsBack : (g : (liftIface P I tbl stbl Rt).Tag) →
    (x : ((liftIface P I tbl stbl Rt).dom g).denote) → (P + W) (sLiftToQ hP hI g x) →
    ((liftIface P I tbl stbl Rt).cod g).denote
  | .inl (.inl o), x => hP.ansBack (.inl o) x
  | .inl (.inr (.inl s)), x => hP.ansBack (.inr (.inl s)) x
  | .inl (.inr (.inr g)), x => hI.ansBack g x
  | .inr r, x => hP.ansBack (.inr (.inr r)) x

@[expose] def sLiftAnsFwd : (g : (liftIface P I tbl stbl Rt).Tag) →
    (x : ((liftIface P I tbl stbl Rt).dom g).denote) →
    ((liftIface P I tbl stbl Rt).cod g).denote → (P + W) (sLiftToQ hP hI g x)
  | .inl (.inl o), x => hP.ansFwd (.inl o) x
  | .inl (.inr (.inl s)), x => hP.ansFwd (.inr (.inl s)) x
  | .inl (.inr (.inr g)), x => hI.ansFwd g x
  | .inr r, x => hP.ansFwd (.inr (.inr r)) x

/-- **Lift of wire surjections** (`WireBij.lift` without global `ofQ_toQ`). -/
@[expose] def WireSurj.lift : WireSurj (P + W) (liftIface P I tbl stbl Rt) where
  toQ := sLiftToQ hP hI
  enc_eq := by
    rintro ((o | s | g) | r) x
    · exact hP.enc_eq (.inl o) x
    · exact hP.enc_eq (.inr (.inl s)) x
    · change (TEmbed.mid P W).emb (I.enc g x) = _; rw [hI.enc_eq g x]; rfl
    · exact hP.enc_eq (.inr (.inr r)) x
  ofQ := sLiftOfQ hP hI
  toQ_ofQ := by
    rintro (p | w)
    · change sLiftToQ hP hI (ptag (hP.ofP p).1) (hP.ofP p).2 = _; rw [sLiftToQ_ptag, hP.toP_ofP]
    · change Sum.inr (hI.toQ (hI.ofQ w).1 (hI.ofQ w).2) = _; rw [hI.toQ_ofQ]
  ansBack := sLiftAnsBack hP hI
  dec_heq := by
    rintro ((o | s | g) | r) x
    · exact hP.dec_heq (.inl o) x
    · exact hP.dec_heq (.inr (.inl s)) x
    · exact TEmbed.mid_heq _ _ (hI.enc_eq g x) _ _ (hI.dec_heq g x)
    · exact hP.dec_heq (.inr (.inr r)) x
  ansFwd := sLiftAnsFwd hP hI
  back_fwd
    | .inl (.inl o), x => hP.back_fwd (.inl o) x
    | .inl (.inr (.inl s)), x => hP.back_fwd (.inr (.inl s)) x
    | .inl (.inr (.inr g)), x => hI.back_fwd g x
    | .inr r, x => hP.back_fwd (.inr (.inr r)) x
  fwd_back
    | .inl (.inl o), x => hP.fwd_back (.inl o) x
    | .inl (.inr (.inl s)), x => hP.fwd_back (.inr (.inl s)) x
    | .inl (.inr (.inr g)), x => hI.fwd_back g x
    | .inr r, x => hP.fwd_back (.inr (.inr r)) x

end Lift

/-! ## Pull-back codecs and the wire isomorphism -/

section Iso

variable [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {J : Iface S (unifSpec + W)}

/-- Pull-back query codec on the compile wire of `J`. -/
@[expose, reducible] def WireSurj.domCodec (B : WireSurj W J) :
    BitCodec (Σ g : J.Tag, (J.dom g).denote) where
  encode gx := BitCodec.encode (B.toQ gx.1 gx.2)
  decode bs := (BitCodec.decode (α := W.Domain) bs).map (fun p => (B.ofQ p.1, p.2))

/-- Answer transport along `toQ_ofQ`. -/
@[expose] def WireSurj.ansOfQ (B : WireSurj W J) (q : W.Domain) (a : W.Range q) :
    (J.cod (B.ofQ q).1).denote :=
  B.ansBack (B.ofQ q).1 (B.ofQ q).2 ((B.toQ_ofQ q).symm ▸ a)

/-- Pull-back query/answer pair codec on the compile wire of `J`. -/
@[expose, reducible] def WireSurj.pairCodec (B : WireSurj W J) :
    BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q) where
  encode qa := BitCodec.encode
    (⟨B.toQ qa.1.1 qa.1.2, B.ansFwd qa.1.1 qa.1.2 qa.2⟩ : Σ q : W.Domain, W.Range q)
  decode bs := (BitCodec.decode (α := Σ q : W.Domain, W.Range q) bs).map
    (fun p => (⟨B.ofQ p.1.1, B.ansOfQ p.1.1 p.1.2⟩, p.2))

/-- **Wire isomorphism of a wire surjection**, under the pull-back codecs. -/
@[expose] def WireIso.ofSurj (B : WireSurj W J) :
    @WireIso _ _ (wireSpec J) W B.domCodec B.pairCodec _ _ :=
  @WireIso.mk _ _ (wireSpec J) W B.domCodec B.pairCodec _ _
    (fun q => B.toQ q.1 q.2) (fun q a => B.ansBack q.1 q.2 a)
    (fun bs => by
      show _ = Option.map _ (Option.map _ _); rw [Option.map_map]
      rcases BitCodec.decode (α := W.Domain) bs with _ | ⟨q, rest⟩
      · rfl
      · simp [B.toQ_ofQ])
    (fun _ => rfl)
    (fun q a => by
      show _ = BitCodec.encode (⟨B.toQ q.1 q.2, B.ansFwd q.1 q.2 (B.ansBack q.1 q.2 a)⟩ :
        Σ q : W.Domain, W.Range q)
      rw [B.fwd_back])

/-- **Bridge compatibility of a wire surjection** (as `WireIso.ofBij_bridge`). -/
theorem WireIso.ofSurj_bridge (B : WireSurj W J) (b' : TargetWireBridge W (unifSpec + W))
    (hU : ∀ u, b'.fwdUnif u = J.fwdU u)
    (hW : ∀ q, b'.fwdChal q =
      (liftM ((unifSpec + W).query (.inr q)) : OracleComp (unifSpec + W) (W.Range q)))
    (q : (unifSpec + wireSpec J).Domain) :
    simulateQ b'.toQueryImpl (@WireIso.impl _ _ (wireSpec J) W B.domCodec B.pairCodec _ _
      (WireIso.ofSurj B) q) = wireBridge J q := by
  rcases q with u | ⟨g, x⟩
  · simp [WireIso.impl, TargetWireBridge.toQueryImpl, wireBridge, hU]
  · simp only [WireIso.impl, simulateQ_map, wireBridge]
    exact Eq.trans (by simp [TargetWireBridge.toQueryImpl, hW]; rfl) (B.bridge g x).symm

end Iso

end Computational.Proofs.WordRAM.Session.WireSurjIso
