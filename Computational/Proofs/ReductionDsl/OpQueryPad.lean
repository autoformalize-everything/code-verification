/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import statements mention sessPrimSpec/WireBij/fsTbl/fig8Tbl

/-!
# Rest-tag padding onto `sessPrimSpec` (untrusted, SC2)

Pads a partially-covered op table (`fsTbl`, `fig8Tbl`, …) with one rest tag per uncovered
`SessOp`, yielding `padPrimBij` (for `unifSpec + (sessPrimSpec + W)`) and `coinWireBij`
(for `unifSpec + sessPrimSpec`).
-/

public section

set_option autoImplicit false

open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl PrimBij PrimTag RestQ TEmbed WireBij
  liftIface ptag withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (fig8Tbl fsTbl grpIn grpIn_grpInv grpInv
  grpInv_grpIn grpOut grpOutInv grpOutInv_grpOut grpOut_grpOutInv noStbl spqrIn spqrIn_spqrInv
  spqrInv spqrInv_spqrIn spqrOut spqrOutInv spqrOutInv_spqrOut spqrOut_spqrOutInv symIn
  symIn_symInv symInv symInv_symIn symOut symOutInv symOutInv_symOut symOut_symOutInv)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open ReductionDsl (B Iface Ops PK PtT Ty atomicFig8Ops atomicFsOps atomicSig)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.ReductionDsl.OpQueryPad

open OracleSpec OracleComp

/-! ## `SessOp` domains and codomains as DSL types -/

section Ty

variable (ℓ : ℕ) (Pt : Type)

/-- `SessOp.Dom` as a DSL type. -/
@[expose, reducible] def sessDomTy : SessOp → Ty (atomicSig ℓ Pt)
  | .sym o => ReductionDsl.AtomicSymOp.dom ℓ Pt o
  | .grp o => ReductionDsl.AtomicGroupOp.dom ℓ Pt o
  | .spqr o => ReductionDsl.AtomicSpqrKemOp.dom ℓ Pt o
  | .ptEnc => PtT
  | .ptDec | .curve .decEncCheck => PK
  | .curve .checkRatchetKeyOnCurve => B 32
  | .samplePt => .unit

/-- `SessOp.Cod` as a DSL type. -/
@[expose, reducible] def sessCodTy : SessOp → Ty (atomicSig ℓ Pt)
  | .sym o => ReductionDsl.AtomicSymOp.cod ℓ Pt o
  | .grp o => ReductionDsl.AtomicGroupOp.cod ℓ Pt o
  | .spqr o => ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o
  | .ptEnc => PK
  | .ptDec => .opt PtT
  | .curve _ => .bool
  | .samplePt => PtT

@[expose] def sessDomIn : (s : SessOp) → (sessDomTy ℓ Pt s).denote → SessionPrim.SessOp.Dom ℓ Pt s
  | .sym o => symIn ℓ Pt o
  | .grp o => grpIn ℓ Pt o
  | .spqr o => spqrIn ℓ Pt o
  | .ptEnc | .ptDec | .curve .decEncCheck | .curve .checkRatchetKeyOnCurve | .samplePt => id

@[expose] def sessDomOut : (s : SessOp) → SessionPrim.SessOp.Dom ℓ Pt s → (sessDomTy ℓ Pt s).denote
  | .sym o => symInv ℓ Pt o
  | .grp o => grpInv ℓ Pt o
  | .spqr o => spqrInv ℓ Pt o
  | .ptEnc | .ptDec | .curve .decEncCheck | .curve .checkRatchetKeyOnCurve | .samplePt => id

@[expose] def sessCodOut : (s : SessOp) → SessionPrim.SessOp.Cod ℓ Pt s → (sessCodTy ℓ Pt s).denote
  | .sym o => symOut ℓ Pt o
  | .grp o => grpOut ℓ Pt o
  | .spqr o => spqrOut ℓ Pt o
  | .ptEnc | .ptDec | .curve _ | .samplePt => id

@[expose] def sessCodIn : (s : SessOp) → (sessCodTy ℓ Pt s).denote → SessionPrim.SessOp.Cod ℓ Pt s
  | .sym o => symOutInv ℓ Pt o
  | .grp o => grpOutInv ℓ Pt o
  | .spqr o => spqrOutInv ℓ Pt o
  | .ptEnc | .ptDec | .curve _ | .samplePt => id

theorem sessDomIn_out (s : SessOp) (x : SessionPrim.SessOp.Dom ℓ Pt s) :
    sessDomIn ℓ Pt s (sessDomOut ℓ Pt s x) = x := by
  rcases s with o | o | o | _ | _ | (_ | _) | _
  all_goals first
    | rfl
    | exact symIn_symInv ℓ Pt o x
    | exact grpIn_grpInv ℓ Pt o x
    | exact spqrIn_spqrInv ℓ Pt o x

theorem sessDomOut_in (s : SessOp) (x : (sessDomTy ℓ Pt s).denote) :
    sessDomOut ℓ Pt s (sessDomIn ℓ Pt s x) = x := by
  rcases s with o | o | o | _ | _ | (_ | _) | _
  all_goals first
    | rfl
    | exact symInv_symIn ℓ Pt o x
    | exact grpInv_grpIn ℓ Pt o x
    | exact spqrInv_spqrIn ℓ Pt o x

theorem sessCodOut_in (s : SessOp) (b : (sessCodTy ℓ Pt s).denote) :
    sessCodOut ℓ Pt s (sessCodIn ℓ Pt s b) = b := by
  rcases s with o | o | o | _ | _ | _ | _
  all_goals first
    | rfl
    | exact symOut_symOutInv ℓ Pt o b
    | exact grpOut_grpOutInv ℓ Pt o b
    | exact spqrOut_spqrOutInv ℓ Pt o b

theorem sessCodIn_out (s : SessOp) (a : SessionPrim.SessOp.Cod ℓ Pt s) :
    sessCodIn ℓ Pt s (sessCodOut ℓ Pt s a) = a := by
  rcases s with o | o | o | _ | _ | _ | _
  all_goals first
    | rfl
    | exact symOutInv_symOut ℓ Pt o a
    | exact grpOutInv_grpOut ℓ Pt o a
    | exact spqrOutInv_spqrOut ℓ Pt o a

end Ty

/-! ## Padding and covers -/

section Cover

variable (ℓ : ℕ) (Pt : Type) {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')

/-- **Rest-tag padding**: one rest tag per `SessOp` with `cov = false`, a single `pe`-query. -/
@[expose] def padRest (cov : SessOp → Bool) : RestQ (atomicSig ℓ Pt) T' where
  R := {s : SessOp // cov s = false}
  dom s := sessDomTy ℓ Pt s.1
  cod s := sessCodTy ℓ Pt s.1
  q s x := pe.emb ⟨s.1, sessDomIn ℓ Pt s.1 x⟩
  dec s x a := sessCodOut ℓ Pt s.1 (pe.cast ⟨s.1, sessDomIn ℓ Pt s.1 x⟩ a)
  cost _ := 1

/-- **Cover of a table**: its tabled ops are in bijection with the `SessOp` queries where
`cov = true`, each tabled op being the `pe`-query of its `SessPrimQuery`, with answers decoded up to
an isomorphism. -/
structure SessCover {O : Ops (atomicSig ℓ Pt)} (tbl : OpQTbl O T') where
  cov : SessOp → Bool
  toP : (o : O.Op) → (tbl o).isSome = true → (O.dom o).denote → SessPrimQuery ℓ Pt
  cov_toP : ∀ o h x, cov (toP o h x).1 = true
  q_eq : ∀ o h x, ((tbl o).get h).q x = pe.emb (toP o h x)
  ofP : (q : SessPrimQuery ℓ Pt) → cov q.1 = true →
    Σ o : {o : O.Op // (tbl o).isSome = true}, (O.dom o.1).denote
  ofP_toP : ∀ o h x (hc : cov (toP o h x).1 = true), ofP (toP o h x) hc = ⟨⟨o, h⟩, x⟩
  toP_ofP : ∀ q hc, toP (ofP q hc).1.1 (ofP q hc).1.2 (ofP q hc).2 = q
  ansBack : (o : O.Op) → (h : (tbl o).isSome = true) → (x : (O.dom o).denote) →
    sessPrimSpec ℓ Pt (toP o h x) → ((tbl o).get h).raw.denote
  dec_heq : ∀ o h x, HEq (((tbl o).get h).dec x)
    (fun a : T' (pe.emb (toP o h x)) => ansBack o h x (pe.cast (toP o h x) a))
  ansFwd : (o : O.Op) → (h : (tbl o).isSome = true) → (x : (O.dom o).denote) →
    ((tbl o).get h).raw.denote → sessPrimSpec ℓ Pt (toP o h x)
  back_fwd : ∀ o h x b, ansBack o h x (ansFwd o h x b) = b
  fwd_back : ∀ o h x a, ansFwd o h x (ansBack o h x a) = a

end Cover

/-! ## The padded primitive bijection (`unifSpec + (sessPrimSpec + W)`) -/

section PadPrim

variable (ℓ : ℕ) (Pt : Type) {ι' : Type} {ιW : Type} (W : OracleSpec ιW)
  {O : Ops (atomicSig ℓ Pt)} {tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W))}
  (c : SessCover ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) tbl)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W))

/-- `padRest` through the middle embedding. -/
abbrev padRestL (cov : SessOp → Bool) :
    RestQ (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  padRest ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) cov

/-- The padded lifted interface. -/
abbrev padIface : Iface (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  liftIface (sessPrimSpec ℓ Pt) I tbl (noStbl I) (padRestL ℓ Pt W c.cov)

/-- Primitive tags of the padded lifted interface. -/
abbrev PadPT : Type := PrimTag I tbl (noStbl I) (padRestL ℓ Pt W c.cov)

@[expose] def padToP : (g : PadPT ℓ Pt W c I) → ((padIface ℓ Pt W c I).dom (ptag g)).denote →
    SessPrimQuery ℓ Pt
  | .inl o, x => c.toP o.1 o.2 x
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr s), x => ⟨s.1, sessDomIn ℓ Pt s.1 x⟩

@[expose] def padOfP (q : SessPrimQuery ℓ Pt) :
    Σ g : PadPT ℓ Pt W c I, ((padIface ℓ Pt W c I).dom (ptag g)).denote :=
  if hc : c.cov q.1 = true then ⟨.inl (c.ofP q hc).1, (c.ofP q hc).2⟩
  else ⟨.inr (.inr ⟨q.1, Bool.eq_false_iff.mpr hc⟩), sessDomOut ℓ Pt q.1 q.2⟩

@[expose] def padAnsBack : (g : PadPT ℓ Pt W c I) →
    (x : ((padIface ℓ Pt W c I).dom (ptag g)).denote) →
    sessPrimSpec ℓ Pt (padToP ℓ Pt W c I g x) → ((padIface ℓ Pt W c I).cod (ptag g)).denote
  | .inl o, x => c.ansBack o.1 o.2 x
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr s), _ => fun a => sessCodOut ℓ Pt s.1 a

@[expose] def padAnsFwd : (g : PadPT ℓ Pt W c I) →
    (x : ((padIface ℓ Pt W c I).dom (ptag g)).denote) →
    ((padIface ℓ Pt W c I).cod (ptag g)).denote → sessPrimSpec ℓ Pt (padToP ℓ Pt W c I g x)
  | .inl o, x => c.ansFwd o.1 o.2 x
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr s), _ => fun a => sessCodIn ℓ Pt s.1 a

/-- **Padded primitive bijection**: a cover of `tbl` plus rest tags for the uncovered `SessOp`s
are in bijection with `sessPrimSpec ℓ Pt`. -/
@[expose] def padPrimBij :
    PrimBij (sessPrimSpec ℓ Pt) I tbl (noStbl I) (padRestL ℓ Pt W c.cov) where
  toP := padToP ℓ Pt W c I
  enc_eq := by
    rintro (o | ⟨_, h⟩ | s) x
    all_goals first | exact c.q_eq o.1 o.2 x | rfl | nomatch h
  ofP := padOfP ℓ Pt W c I
  ofP_toP := by
    rintro (o | ⟨_, h⟩ | ⟨s, hs⟩) x
    · have hc := c.cov_toP o.1 o.2 x
      change padOfP ℓ Pt W c I (c.toP o.1 o.2 x) = _
      unfold padOfP; rw [dite_eq_left hc, c.ofP_toP o.1 o.2 x hc]
    · nomatch h
    · have hc : ¬ c.cov s = true := by simp [hs]
      change padOfP ℓ Pt W c I ⟨s, sessDomIn ℓ Pt s x⟩ = _
      unfold padOfP; rw [dite_eq_right hc]
      exact Sigma.ext rfl (heq_of_eq (sessDomOut_in ℓ Pt s x))
  toP_ofP q := by
    unfold padOfP
    by_cases hc : c.cov q.1 = true
    · rw [dite_eq_left hc]; exact c.toP_ofP q hc
    · rw [dite_eq_right hc]
      show (⟨q.1, sessDomIn ℓ Pt q.1 (sessDomOut ℓ Pt q.1 q.2)⟩ : SessPrimQuery ℓ Pt) = q
      rw [sessDomIn_out]
  ansBack := padAnsBack ℓ Pt W c I
  dec_heq := by
    rintro (o | ⟨_, h⟩ | s) x
    all_goals first | exact c.dec_heq o.1 o.2 x | exact HEq.rfl | nomatch h
  ansFwd := padAnsFwd ℓ Pt W c I
  back_fwd := by
    rintro (o | ⟨_, h⟩ | s) x b
    all_goals first | exact c.back_fwd o.1 o.2 x b | exact sessCodOut_in ℓ Pt s.1 b | nomatch h
  fwd_back := by
    rintro (o | ⟨_, h⟩ | s) x a
    all_goals first | exact c.fwd_back o.1 o.2 x a | exact sessCodIn_out ℓ Pt s.1 a | nomatch h

end PadPrim

/-! ## The coin-target variant (`unifSpec + sessPrimSpec`) -/

section Coin

variable {ιP : Type}

/-- Coins as the left summand of `unifSpec + P`. -/
@[expose] def coinEmb (P : OracleSpec ιP) : TEmbed unifSpec (unifSpec + P) where
  emb := fun u => .inl u
  cast := fun _ a => a

/-- `P` as the right summand of `unifSpec + P`. -/
@[expose] def primEmbR (P : OracleSpec ιP) : TEmbed P (unifSpec + P) where
  emb := fun q => .inr q
  cast := fun _ a => a

variable (ℓ : ℕ) (Pt : Type)
  {O : Ops (atomicSig ℓ Pt)} {tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt)}
  (c : SessCover ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) tbl)
  (I : Iface (atomicSig ℓ Pt) unifSpec) [hE : IsEmpty I.Tag]

/-- `padRest` for the coin target. -/
abbrev padRestC (cov : SessOp → Bool) : RestQ (atomicSig ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt) :=
  padRest ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) cov

variable (tbl) in
/-- The coin-target lifted interface: coins forwarded, tabled ops and rest tags as primitive
queries. -/
abbrev coinIface (Rt : RestQ (atomicSig ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt)) :
    Iface (atomicSig ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt) :=
  Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest
    (withOpQ I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I)) Rt

/-- The padded coin-target interface. -/
abbrev padCoinIface : Iface (atomicSig ℓ Pt) (unifSpec + sessPrimSpec ℓ Pt) :=
  coinIface ℓ Pt tbl I (padRestC ℓ Pt c.cov)

@[expose] def coinToQ : (g : (padCoinIface ℓ Pt c I).Tag) →
    ((padCoinIface ℓ Pt c I).dom g).denote → SessPrimQuery ℓ Pt
  | .inl (.inl o), x => c.toP o.1 o.2 x
  | .inl (.inr (.inl ⟨_, h⟩)), _ => nomatch h
  | .inl (.inr (.inr g)), _ => (IsEmpty.false g).elim
  | .inr s, x => ⟨s.1, sessDomIn ℓ Pt s.1 x⟩

@[expose] def coinOfQ (q : SessPrimQuery ℓ Pt) :
    Σ g : (padCoinIface ℓ Pt c I).Tag, ((padCoinIface ℓ Pt c I).dom g).denote :=
  if hc : c.cov q.1 = true then ⟨.inl (.inl (c.ofP q hc).1), (c.ofP q hc).2⟩
  else ⟨.inr ⟨q.1, Bool.eq_false_iff.mpr hc⟩, sessDomOut ℓ Pt q.1 q.2⟩

@[expose] def coinAnsBack : (g : (padCoinIface ℓ Pt c I).Tag) →
    (x : ((padCoinIface ℓ Pt c I).dom g).denote) →
    sessPrimSpec ℓ Pt (coinToQ ℓ Pt c I g x) → ((padCoinIface ℓ Pt c I).cod g).denote
  | .inl (.inl o), x => c.ansBack o.1 o.2 x
  | .inl (.inr (.inl ⟨_, h⟩)), _ => nomatch h
  | .inl (.inr (.inr g)), _ => (IsEmpty.false g).elim
  | .inr s, _ => fun a => sessCodOut ℓ Pt s.1 a

@[expose] def coinAnsFwd : (g : (padCoinIface ℓ Pt c I).Tag) →
    (x : ((padCoinIface ℓ Pt c I).dom g).denote) →
    ((padCoinIface ℓ Pt c I).cod g).denote → sessPrimSpec ℓ Pt (coinToQ ℓ Pt c I g x)
  | .inl (.inl o), x => c.ansFwd o.1 o.2 x
  | .inl (.inr (.inl ⟨_, h⟩)), _ => nomatch h
  | .inl (.inr (.inr g)), _ => (IsEmpty.false g).elim
  | .inr s, _ => fun a => sessCodIn ℓ Pt s.1 a

/-- **Coin-target wire bijection**: for a tag-free base interface, the padded coin-target lifted
interface's compile wire is in bijection with `sessPrimSpec ℓ Pt`. -/
@[expose] def coinWireBij : WireBij (sessPrimSpec ℓ Pt) (padCoinIface ℓ Pt c I) where
  toQ := coinToQ ℓ Pt c I
  enc_eq := by
    rintro ((o | ⟨_, h⟩ | g) | s) x
    all_goals first | exact c.q_eq o.1 o.2 x | exact (IsEmpty.false g).elim | rfl | nomatch h
  ofQ := coinOfQ ℓ Pt c I
  ofQ_toQ := by
    rintro ((o | ⟨_, h⟩ | g) | ⟨s, hs⟩) x
    · have hc := c.cov_toP o.1 o.2 x
      change coinOfQ ℓ Pt c I (c.toP o.1 o.2 x) = _
      unfold coinOfQ; rw [dite_eq_left hc, c.ofP_toP o.1 o.2 x hc]
    · nomatch h
    · exact (IsEmpty.false g).elim
    · have hc : ¬ c.cov s = true := by simp [hs]
      change coinOfQ ℓ Pt c I ⟨s, sessDomIn ℓ Pt s x⟩ = _
      unfold coinOfQ; rw [dite_eq_right hc]
      exact Sigma.ext rfl (heq_of_eq (sessDomOut_in ℓ Pt s x))
  toQ_ofQ q := by
    unfold coinOfQ
    by_cases hc : c.cov q.1 = true
    · rw [dite_eq_left hc]; exact c.toP_ofP q hc
    · rw [dite_eq_right hc]
      show (⟨q.1, sessDomIn ℓ Pt q.1 (sessDomOut ℓ Pt q.1 q.2)⟩ : SessPrimQuery ℓ Pt) = q
      rw [sessDomIn_out]
  ansBack := coinAnsBack ℓ Pt c I
  dec_heq := by
    rintro ((o | ⟨_, h⟩ | g) | s) x
    all_goals first
      | exact c.dec_heq o.1 o.2 x
      | exact (IsEmpty.false g).elim
      | exact HEq.rfl
      | nomatch h
  ansFwd := coinAnsFwd ℓ Pt c I
  back_fwd := by
    rintro ((o | ⟨_, h⟩ | g) | s) x b
    all_goals first
      | exact c.back_fwd o.1 o.2 x b
      | exact (IsEmpty.false g).elim
      | exact sessCodOut_in ℓ Pt s.1 b
      | nomatch h
  fwd_back := by
    rintro ((o | ⟨_, h⟩ | g) | s) x a
    all_goals first
      | exact c.fwd_back o.1 o.2 x a
      | exact (IsEmpty.false g).elim
      | exact sessCodIn_out ℓ Pt s.1 a
      | nomatch h

end Coin

/-! ## Covers of the FS and Fig8 tables -/

section Covers

variable (ℓ : ℕ) (Pt : Type) {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')

/-- `SessOp`s covered by `fsTbl`: point encoding and the symmetric ops. -/
@[expose] def fsCov : SessOp → Bool
  | .ptEnc | .sym _ => true
  | _ => false

section Fs

variable (C : Crypto) (encT : Pt → PublicKey)

@[expose] def fsToP : (o : (atomicFsOps ℓ Pt C encT).Op) →
    ((fsTbl ℓ Pt pe C encT) o).isSome = true →
    ((atomicFsOps ℓ Pt C encT).dom o).denote → SessPrimQuery ℓ Pt
  | .inl _, h, _ => nomatch h
  | .inr (.inl .ptEncPk), _, x => ⟨.ptEnc, x⟩
  | .inr (.inr o), _, x => ⟨.sym o, symIn ℓ Pt o x⟩

@[expose] def fsOfP : (q : SessPrimQuery ℓ Pt) → fsCov q.1 = true →
    Σ o : {o : (atomicFsOps ℓ Pt C encT).Op // ((fsTbl ℓ Pt pe C encT) o).isSome = true},
      ((atomicFsOps ℓ Pt C encT).dom o.1).denote
  | ⟨.sym o, x⟩, _ => ⟨⟨.inr (.inr o), rfl⟩, symInv ℓ Pt o x⟩
  | ⟨.ptEnc, x⟩, _ => ⟨⟨.inr (.inl .ptEncPk), rfl⟩, x⟩
  | ⟨.grp _, _⟩, h | ⟨.spqr _, _⟩, h | ⟨.ptDec, _⟩, h | ⟨.curve _, _⟩, h | ⟨.samplePt, _⟩, h =>
    absurd h Bool.false_ne_true

@[expose] def fsAnsBack : (o : (atomicFsOps ℓ Pt C encT).Op) →
    (h : ((fsTbl ℓ Pt pe C encT) o).isSome = true) →
    (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) →
    sessPrimSpec ℓ Pt (fsToP ℓ Pt pe C encT o h x) →
    (((fsTbl ℓ Pt pe C encT) o).get h).raw.denote
  | .inl _, h, _ => nomatch h
  | .inr (.inl .ptEncPk), _, _ => fun a => a
  | .inr (.inr o), _, _ => fun a => symOut ℓ Pt o a

@[expose] def fsAnsFwd : (o : (atomicFsOps ℓ Pt C encT).Op) →
    (h : ((fsTbl ℓ Pt pe C encT) o).isSome = true) →
    (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) →
    (((fsTbl ℓ Pt pe C encT) o).get h).raw.denote →
    sessPrimSpec ℓ Pt (fsToP ℓ Pt pe C encT o h x)
  | .inl _, h, _ => nomatch h
  | .inr (.inl .ptEncPk), _, _ => fun a => a
  | .inr (.inr o), _, _ => fun a => symOutInv ℓ Pt o a

/-- **Cover of `fsTbl`** (any primitive embedding `pe`). -/
@[expose] def fsCover : SessCover ℓ Pt pe (fsTbl ℓ Pt pe C encT) where
  cov := fsCov
  toP := fsToP ℓ Pt pe C encT
  cov_toP := by rintro (_ | (⟨⟩ | o)) h x; all_goals first | rfl | nomatch h
  q_eq := by rintro (_ | (⟨⟩ | o)) h x; all_goals first | rfl | nomatch h
  ofP := fsOfP ℓ Pt pe C encT
  ofP_toP := by
    rintro (_ | (⟨⟩ | o)) h x hc
    all_goals first | rfl | exact congrArg (Sigma.mk _) (symInv_symIn ℓ Pt o x) | nomatch h
  toP_ofP := by
    rintro ⟨(o | o | o | _ | _ | o | _), x⟩ hc
    all_goals first
      | exact congrArg (Sigma.mk _) (symIn_symInv ℓ Pt o x)
      | rfl
      | exact absurd hc Bool.false_ne_true
  ansBack := fsAnsBack ℓ Pt pe C encT
  dec_heq := by rintro (_ | (⟨⟩ | o)) h x; all_goals first | exact HEq.rfl | nomatch h
  ansFwd := fsAnsFwd ℓ Pt pe C encT
  back_fwd := by
    rintro (_ | (⟨⟩ | o)) h x b
    all_goals first | rfl | exact symOut_symOutInv ℓ Pt o b | nomatch h
  fwd_back := by
    rintro (_ | (⟨⟩ | o)) h x a
    all_goals first | rfl | exact symOutInv_symOut ℓ Pt o a | nomatch h

end Fs

/-- `SessOp`s covered by `fig8Tbl`: point encoding, the symmetric and the group ops. -/
@[expose] def fig8Cov : SessOp → Bool
  | .ptEnc | .sym _ | .grp _ => true
  | _ => false

section Fig8

variable [DecidableEq Pt] [Zero Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (lam : Pt)

@[expose] def fig8ToP : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    ((fig8Tbl ℓ Pt pe C Dh encPt encT lam) o).isSome = true →
    ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → SessPrimQuery ℓ Pt
  | .inl (.inl _), h, _ => nomatch h
  | .inl (.inr (.inl .ptEncPk)), _, x => ⟨.ptEnc, x⟩
  | .inl (.inr (.inr o)), _, x => ⟨.sym o, symIn ℓ Pt o x⟩
  | .inr o, _, x => ⟨.grp o, grpIn ℓ Pt o x⟩

@[expose] def fig8OfP : (q : SessPrimQuery ℓ Pt) → fig8Cov q.1 = true →
    Σ o : {o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op //
        ((fig8Tbl ℓ Pt pe C Dh encPt encT lam) o).isSome = true},
      ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o.1).denote
  | ⟨.sym o, x⟩, _ => ⟨⟨.inl (.inr (.inr o)), rfl⟩, symInv ℓ Pt o x⟩
  | ⟨.grp o, x⟩, _ => ⟨⟨.inr o, rfl⟩, grpInv ℓ Pt o x⟩
  | ⟨.ptEnc, x⟩, _ => ⟨⟨.inl (.inr (.inl .ptEncPk)), rfl⟩, x⟩
  | ⟨.spqr _, _⟩, h | ⟨.ptDec, _⟩, h | ⟨.curve _, _⟩, h | ⟨.samplePt, _⟩, h =>
    absurd h Bool.false_ne_true

@[expose] def fig8AnsBack : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    (h : ((fig8Tbl ℓ Pt pe C Dh encPt encT lam) o).isSome = true) →
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote) →
    sessPrimSpec ℓ Pt (fig8ToP ℓ Pt pe C Dh encPt encT lam o h x) →
    (((fig8Tbl ℓ Pt pe C Dh encPt encT lam) o).get h).raw.denote
  | .inl (.inl _), h, _ => nomatch h
  | .inl (.inr (.inl .ptEncPk)), _, _ => fun a => a
  | .inl (.inr (.inr o)), _, _ => fun a => symOut ℓ Pt o a
  | .inr o, _, _ => fun a => grpOut ℓ Pt o a

@[expose] def fig8AnsFwd : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    (h : ((fig8Tbl ℓ Pt pe C Dh encPt encT lam) o).isSome = true) →
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote) →
    (((fig8Tbl ℓ Pt pe C Dh encPt encT lam) o).get h).raw.denote →
    sessPrimSpec ℓ Pt (fig8ToP ℓ Pt pe C Dh encPt encT lam o h x)
  | .inl (.inl _), h, _ => nomatch h
  | .inl (.inr (.inl .ptEncPk)), _, _ => fun a => a
  | .inl (.inr (.inr o)), _, _ => fun a => symOutInv ℓ Pt o a
  | .inr o, _, _ => fun a => grpOutInv ℓ Pt o a

/-- **Cover of `fig8Tbl`** (any primitive embedding `pe`). -/
@[expose] def fig8Cover : SessCover ℓ Pt pe (fig8Tbl ℓ Pt pe C Dh encPt encT lam) where
  cov := fig8Cov
  toP := fig8ToP ℓ Pt pe C Dh encPt encT lam
  cov_toP := by rintro ((_ | (⟨⟩ | o)) | o) h x; all_goals first | rfl | nomatch h
  q_eq := by rintro ((_ | (⟨⟩ | o)) | o) h x; all_goals first | rfl | nomatch h
  ofP := fig8OfP ℓ Pt pe C Dh encPt encT lam
  ofP_toP := by
    rintro ((_ | (⟨⟩ | o)) | o) h x hc
    all_goals first
      | rfl
      | exact congrArg (Sigma.mk _) (symInv_symIn ℓ Pt o x)
      | exact congrArg (Sigma.mk _) (grpInv_grpIn ℓ Pt o x)
      | nomatch h
  toP_ofP := by
    rintro ⟨(o | o | o | _ | _ | o | _), x⟩ hc
    all_goals first
      | exact congrArg (Sigma.mk _) (symIn_symInv ℓ Pt o x)
      | exact congrArg (Sigma.mk _) (grpIn_grpInv ℓ Pt o x)
      | rfl
      | exact absurd hc Bool.false_ne_true
  ansBack := fig8AnsBack ℓ Pt pe C Dh encPt encT lam
  dec_heq := by rintro ((_ | (⟨⟩ | o)) | o) h x; all_goals first | exact HEq.rfl | nomatch h
  ansFwd := fig8AnsFwd ℓ Pt pe C Dh encPt encT lam
  back_fwd := by
    rintro ((_ | (⟨⟩ | o)) | o) h x b
    all_goals first
      | rfl
      | exact symOut_symOutInv ℓ Pt o b
      | exact grpOut_grpOutInv ℓ Pt o b
      | nomatch h
  fwd_back := by
    rintro ((_ | (⟨⟩ | o)) | o) h x a
    all_goals first
      | rfl
      | exact symOutInv_symOut ℓ Pt o a
      | exact grpOutInv_grpOut ℓ Pt o a
      | nomatch h

end Fig8

end Covers

end Computational.Proofs.ReductionDsl.OpQueryPad
