/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SimRel
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.ReductionDsl.Tables
import Computational.Proofs.GameHop.StateSim

/-!
# Soundness and query bounds for the costed Libsignal salt and wire reductions

Evaluation soundness and OT-CCA query bounds for `lSaltRedProg`, `lWireRedProg`,
`slotSaltRedProg`, and `slotWireRedProg`.
-/

public section

namespace CryptoGames.Ratchet.LibsignalInst.Costed

open ReductionDsl OracleComp OracleSpec CryptoGames CryptoGames.AEAD.Costed CryptoGames.OTCCA.Costed
  CryptoGames.PRF.Costed CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalAead CryptoGames.LibsignalSession CryptoGames.SM.Construction
  CryptoGames.MACScheme CryptoGames.HKDF CBC

section PublicSimp

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (kAEAD : ℕ)

local notation "SWSig" => saltWireSig Pt ℓ
local notation "SWT" => Ty SWSig
local notation "SWOps" => saltWireOps C codec ℓ encT idOf kAEAD

omit [DecidableEq Pt] in
private theorem iface_liftP_of_fwd {S : Sig} {κ : Type} {G : OracleSpec.{0, 0} κ}
    (I : Iface S (unifSpec + G))
    (hfwd : ∀ t, I.fwdU t = (liftM (query (spec := unifSpec) t : ProbComp _) : OracleComp (unifSpec + G) _))
    {α : Type} (p : ProbComp α) :
    I.liftP p = (liftM p : OracleComp (unifSpec + G) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih =>
    simp only [Iface.liftP, simulateQ_query_bind, hfwd, monadLift_bind] at ih ⊢
    exact bind_congr ih

omit [DecidableEq Pt] in
theorem otccaIface_liftP {S : Sig} (adT msgT ctT : Ty S)
    (ideal : adT.denote → ProbComp ctT.denote) (kI : ℕ) {α : Type} (p : ProbComp α) :
    (otccaIface adT msgT ctT ideal kI).liftP p =
      (liftM p : OracleComp (unifSpec + AEADScheme.otccaSpec adT.denote msgT.denote ctT.denote) α) :=
  iface_liftP_of_fwd (otccaIface adT msgT ctT ideal kI) (fun _ => rfl) p

omit [DecidableEq Pt] in
@[simp] theorem eval_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) (ρ : Env Γ) :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

omit [DecidableEq Pt] in
@[simp] theorem eval_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = (c.eval ρ >>= fun x => k.eval (.cons x ρ)) := rfl

omit [DecidableEq Pt] in
@[simp high] theorem eval_bind_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t u : Ty S}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.bind (.ret e) k).eval ρ = k.eval (.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) (fun x => k.eval (.cons x ρ))

omit [DecidableEq Pt] in
@[simp] theorem eval_ite {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {u : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ u) (ρ : Env Γ) :
    (Comp.ite b c d).eval ρ = (if b.eval ρ = true then c.eval ρ else d.eval ρ) := rfl

omit [DecidableEq Pt] in
@[simp] theorem eval_caseOpt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a u : Ty S}
    (e : Expr O Γ (.opt a)) (n : Comp O I Γ u) (s : Comp O I (a :: Γ) u) (ρ : Env Γ) :
    (Comp.caseOpt e n s).eval ρ =
      match e.eval ρ with | Option.none => n.eval ρ | Option.some x => s.eval (.cons x ρ) := rfl

omit [DecidableEq Pt] in
@[simp] theorem eval_iter {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (ρ : Env Γ) :
    (Comp.iter n e body).eval ρ = iterM (fun a => body.eval (.cons a ρ)) n (e.eval ρ) := rfl

@[simp] theorem orE_eval {Γ : List SWT} (a b : Expr SWOps Γ .bool) (ρ : Env Γ) :
    (orE C codec ℓ encT idOf kAEAD a b).eval ρ = (a.eval ρ || b.eval ρ) := by simp [orE, Expr.eval]

@[simp] theorem isSomeE_eval {Γ : List SWT} {t : SWT} (e : Expr SWOps Γ (.opt t)) (ρ : Env Γ) :
    (isSomeE C codec ℓ encT idOf kAEAD e).eval ρ = (e.eval ρ).isSome := by
  simp only [isSomeE, Expr.eval]; cases e.eval ρ <;> rfl

omit [DecidableEq Pt] in
@[expose, simp] def encSaltSlotSt (st : SaltSlotSt Pt) : (saltSlotStTy (Pt := Pt) ℓ).denote :=
  (st.chal, st.table)

end PublicSimp

section Internals

variable {Pt : Type} [DecidableEq Pt]
  {C : Crypto} {codec : SignalMessageProtoCodec} {ℓ : ℕ} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {kAEAD kIdeal : ℕ}

local notation "SWSig" => saltWireSig Pt ℓ
local notation "SWT" => Ty SWSig
local notation "SWOps" => saltWireOps C codec ℓ encT idOf kAEAD
local notation "SaltIface" => saltRedIface C codec ℓ encT kIdeal
local notation "WireIface" => wireRedIface Pt ℓ
local notation "SlotIface" => slotOtccaIface C codec ℓ encT kIdeal
local notation "SlotCodec" => slotOtccaCodec Pt ℓ
local notation "SA" => slotAdTy Pt ℓ
local notation "LC" => lctTy Pt ℓ
local notation "LCT" => LibsignalCiphertextWithSalt32
local notation "SlotAD" => ℕ × (Header Pt × LibsignalMsgPublicPart)
local notation "OtSpec" => AEADScheme.otccaSpec SlotAD (Plain ℓ) LCT
local notation "IdxSpec" =>
  FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LCT
local notation "IdxSt" =>
  FSAEAD.Thm5.IndexedOtccaState (BitVec 256) (Header Pt × LibsignalMsgPublicPart) LCT
local notation "PrfSpec" => unifSpec + MACScheme.prfSpec Salt32 DerivedMessageKeys
local notation "WSpec" => LibsignalWireOracleSpec ℓ
local notation "SlotAdv" => AEADScheme.OTCCAAdversary SlotAD (Plain ℓ) LCT

local notation "lIdeal'" => lIdeal C codec ℓ encT
local notation "lAeadK'" => lAeadK C codec ℓ encT idOf
local notation "lAeadR'" => lAeadR C codec ℓ encT idOf
local notation "lSaltRedProg'" => lSaltRedProg C codec ℓ encT idOf kAEAD kIdeal
local notation "lWireRedProg'" => lWireRedProg C codec ℓ encT idOf kAEAD
local notation "slotSaltRedProg'" => slotSaltRedProg C codec ℓ encT idOf kAEAD kIdeal
local notation "slotWireRedProg'" => slotWireRedProg C codec ℓ encT idOf kAEAD kIdeal
local notation "slotSaltEncC'" => slotSaltEncC C codec ℓ encT idOf kAEAD kIdeal
local notation "slotSaltDecC'" => slotSaltDecC C codec ℓ encT idOf kAEAD kIdeal
local notation "slotSaltImpl'" => slotSaltImpl C codec ℓ encT idOf
local notation "slotSaltImplNF'" => slotSaltImplNF C codec ℓ encT idOf
local notation "otImplEncC'" => otImplEncC C codec ℓ encT idOf kAEAD kIdeal
local notation "otImplDecC'" => otImplDecC C codec ℓ encT idOf kAEAD kIdeal

omit [DecidableEq Pt] in
private theorem saltRedIface_liftP {α : Type} (p : ProbComp α) :
    (SaltIface).liftP p = (liftM p : OracleComp PrfSpec α) :=
  iface_liftP_of_fwd (prfIface (S := SWSig) (.base .salt) (.base .msgKey)) (fun _ => rfl) p

omit [DecidableEq Pt] in
private theorem wireRedIface_liftP {α : Type} (p : ProbComp α) :
    (WireIface).liftP p = (liftM p : OracleComp WSpec α) :=
  iface_liftP_of_fwd
    (wireIface (S := SWSig) (.base .idKeys) (.base .sigHdr) (.base .plain) (.base .rawBytes)
      (.base .rawBytes) (.base .macTag) id id) (fun _ => rfl) p

omit [DecidableEq Pt] in
private theorem slotOtccaIface_liftP {α : Type} (p : ProbComp α) :
    (SlotIface).liftP p = (liftM p : OracleComp IdxSpec α) :=
  otccaIface_liftP (S := SWSig) SA (.base .plain) LC lIdeal' kIdeal p

private theorem query_wireRed_enc {Γ : List SWT}
    (e : Expr SWOps Γ (.prod (.base .idKeys) (.prod (.base .sigHdr) (.base .plain)))) (ρ : Env Γ) :
    (queryWireEncC C codec ℓ encT idOf kAEAD e).eval ρ =
      query (spec := WSpec) (.inr (.inl ((e.eval ρ).1, (e.eval ρ).2.1, (e.eval ρ).2.2))) := by
  dsimp only [queryWireEncC, Comp.eval]
  have hdec : Option.map (fun x : List (BitVec 8) × BitVec 64 => (x.1, x.2)) = id :=
    funext fun r => by cases r <;> rfl
  change Option.map (fun x : List (BitVec 8) × BitVec 64 => (x.1, x.2)) <$>
    query (spec := WSpec) (.inr (.inl ((e.eval ρ).1, (e.eval ρ).2.1, (e.eval ρ).2.2))) = _
  rw [hdec, id_map]

private theorem run_lift_map_enc {ι : Type} {T : OracleSpec ι} {α σ₁ σ₂ : Type}
    (oa : OracleComp T α) (enc : σ₂ → σ₁) (s : σ₂) :
    (StateT.lift oa).run (enc s) = Prod.map id enc <$> (StateT.lift oa).run s := by
  simp only [StateT.run_lift, Prod.map, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind, id_eq]

private abbrev slotQueryTy : SWT := .sum (.prod SA (.base .plain)) (.prod SA LC)
private abbrev slotRdecEnc (r : (slotReplyTy (Pt := Pt) ℓ).denote) : Option LCT :=
  Sum.casesOn r id (fun _ => none)
private abbrev slotRdecDec (r : (slotReplyTy (Pt := Pt) ℓ).denote) : Option (Plain ℓ) :=
  Sum.casesOn r (fun _ => none) id

private theorem handlerImpl_slotOtcca_enc {ι : Type} {T : OracleSpec ι} {I : Iface SWSig T} {σ : SWT}
    (encB : ∀ {Γ}, Comp SWOps I (.prod SA (.base .plain) :: σ :: Γ) (.prod (slotReplyTy (Pt := Pt) ℓ) σ))
    (decB : ∀ {Γ}, Comp SWOps I (.prod SA LC :: σ :: Γ) (.prod (slotReplyTy (Pt := Pt) ℓ) σ))
    (a : SlotAD) (m : Plain ℓ) (s : σ.denote) :
    (handlerImpl (C := SlotCodec) (.caseSum .v1 encB decB) (.inr (.inl ⟨a, m⟩))).run s =
      (do let p ← (encB (Γ := [slotQueryTy (Pt := Pt) (ℓ := ℓ)])).eval
            (.cons (a, m) (.cons s (.cons (t := slotQueryTy (Pt := Pt) (ℓ := ℓ)) (Sum.inl (a, m)) .nil)))
          pure (slotRdecEnc p.1, p.2)) := by
  dsimp only [handlerImpl, slotOtccaCodec, otccaCodec, Comp.eval, Expr.v1, Expr.eval, Env.get, StateT.run_mk]
  exact bind_congr fun p => by rcases p with ⟨_ | _, _⟩ <;> rfl

private theorem handlerImpl_slotOtcca_dec {ι : Type} {T : OracleSpec ι} {I : Iface SWSig T} {σ : SWT}
    (encB : ∀ {Γ}, Comp SWOps I (.prod SA (.base .plain) :: σ :: Γ) (.prod (slotReplyTy (Pt := Pt) ℓ) σ))
    (decB : ∀ {Γ}, Comp SWOps I (.prod SA LC :: σ :: Γ) (.prod (slotReplyTy (Pt := Pt) ℓ) σ))
    (a : SlotAD) (e : LCT) (s : σ.denote) :
    (handlerImpl (C := SlotCodec) (.caseSum .v1 encB decB) (.inr (.inr ⟨a, e⟩))).run s =
      (do let p ← (decB (Γ := [slotQueryTy (Pt := Pt) (ℓ := ℓ)])).eval
            (.cons (a, e) (.cons s (.cons (t := slotQueryTy (Pt := Pt) (ℓ := ℓ)) (Sum.inr (a, e)) .nil)))
          pure (slotRdecDec p.1, p.2)) := by
  dsimp only [handlerImpl, slotOtccaCodec, otccaCodec, Comp.eval, Expr.v1, Expr.eval, Env.get, StateT.run_mk]
  exact bind_congr fun p => by rcases p with ⟨_ | _, _⟩ <;> rfl

private theorem saltOfE_eval {Γ : List SWT} (a : Expr SWOps Γ SA) (ρ : Env Γ) :
    (saltOfE C codec ℓ encT idOf kAEAD a).eval ρ = (a.eval ρ).2.2.salt := rfl

private theorem eqSaltE_eval {Γ : List SWT} (s₁ s₂ : Expr SWOps Γ (.base .salt)) (ρ : Env Γ) :
    (eqSaltE C codec ℓ encT idOf kAEAD s₁ s₂).eval ρ = (s₁.eval ρ == s₂.eval ρ) := rfl

private theorem decide_ne_salt (s₁ s₂ : Salt32) : decide (s₁ ≠ s₂) = !(s₁ == s₂) := by
  by_cases h : s₁ = s₂ <;> simp [h]

private theorem leE_eval {Γ : List SWT} (a b : Expr SWOps Γ .nat) (ρ : Env Γ) :
    (leE C codec ℓ encT idOf kAEAD a b).eval ρ = decide (a.eval ρ ≤ b.eval ρ) := by
  let x : ℕ := a.eval ρ; let y : ℕ := b.eval ρ
  change (!decide (y < x)) = decide (x ≤ y)
  by_cases h : x ≤ y <;> simp [h, show y < x ↔ ¬ x ≤ y by omega]

private theorem eqChalSomeE_eval {Γ : List SWT}
    (chal : Expr SWOps Γ (chalOptTy (Pt := Pt) ℓ))
    (aE : Expr SWOps (.prod SA LC :: Γ) SA) (eE : Expr SWOps (.prod SA LC :: Γ) LC)
    (ρ : Env Γ) (ae : SlotAD × LCT)
    (h : ∀ p : SlotAD × LCT, (aE.eval (.cons p ρ), eE.eval (.cons p ρ)) = ae) :
    (eqChalSomeE C codec ℓ encT idOf kAEAD chal aE eE).eval ρ = (chal.eval ρ == some ae) := by
  simp only [eqChalSomeE, Expr.eval]
  cases chal.eval ρ with
  | none => rfl
  | some p =>
    have hp := h p; rcases p with ⟨a₀, e₀⟩; rcases ae with ⟨a, e⟩
    have ha : aE.eval (.cons (a₀, e₀) ρ) = a := congrArg Prod.fst hp
    have he : eE.eval (.cons (a₀, e₀) ρ) = e := congrArg Prod.snd hp
    change (decide (a₀ = aE.eval _) && decide (e₀ = eE.eval _)) = (a₀ == a && e₀ == e)
    rw [ha, he]; by_cases h1 : a₀ = a <;> by_cases h2 : e₀ = e <;> simp [h1, h2]

private theorem isSlotChalSaltE_eval {Γ : List SWT}
    (chal : Expr SWOps Γ (chalOptTy (Pt := Pt) ℓ))
    (sE : Expr SWOps (.prod SA LC :: Γ) (.base .salt)) (ρ : Env Γ) (s : Salt32)
    (h : ∀ p : SlotAD × LCT, sE.eval (.cons p ρ) = s) :
    (isSlotChalSaltE C codec ℓ encT idOf kAEAD chal sE).eval ρ = isSlotChalSalt (chal.eval ρ) s := by
  simp only [isSlotChalSaltE, isSlotChalSalt, Expr.eval]
  cases chal.eval ρ with
  | none => rfl
  | some p => simp only [eqSaltE_eval, saltOfE_eval, Expr.v0, Expr.eval, Env.get, h p]

private theorem isQueryBoundP_isRight_of_isGameQuery {κ : Type} {G : OracleSpec κ} {α : Type}
    {oa : OracleComp (unifSpec + G) α} {q : ℕ} (h : oa.IsQueryBoundP (isGameQuery (G := G)) q) :
    oa.IsQueryBoundP (fun t => t.isRight = true) q :=
  Computational.Proofs.GameHop.StateSim.isQueryBoundP_congr_pred
    (fun t => by cases t <;> simp [isGameQuery]) h

/-! ## `lSaltRedProg` -/

private def lSaltRedImpl (b : Bool) :
    QueryImpl (unifSpec + OtSpec) (StateT (Option (SlotAD × LCT)) (OracleComp PrfSpec))
  | .inl n => StateT.lift (query (spec := PrfSpec) (.inl n))
  | .inr (.inl ⟨a, m⟩) => do
    if (← get).isSome then return none
    let mk ← StateT.lift (MACScheme.evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) a.2.2.salt)
    let e ← if b then StateT.lift (liftM (lIdeal' a))
      else pure ((lAeadK').enc mk ((a.1, a.2.1), a.2.2) m)
    set (some (a, e)); return some e
  | .inr (.inr ⟨a, e⟩) => do
    if b || (← get) == some (a, e) || e.2 ≠ a.2.2.salt then return none
    let mk ← StateT.lift (MACScheme.evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) a.2.2.salt)
    return (lAeadK').dec mk ((a.1, a.2.1), a.2.2) e

private theorem lSaltRedProg_step_eval (b : Bool) (t : (unifSpec + OtSpec).Domain)
    (chal : Option (SlotAD × LCT)) :
    ((lSaltRedProg').impl t).run (b, chal) =
      Prod.map id (fun c => (b, c)) <$> (lSaltRedImpl (C := C) (codec := codec) (ℓ := ℓ)
        (encT := encT) (idOf := idOf) b t).run chal := by
  have hq : ∀ {Γ} (e : Expr SWOps Γ (.base .salt)) (ρ : Env Γ),
      (querySaltPrfC C codec ℓ encT idOf kAEAD kIdeal e).eval ρ =
        MACScheme.evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) (e.eval ρ) :=
    fun _ _ => id_map _
  have hid : ∀ {Γ} (e : Expr SWOps Γ SA) (ρ : Env Γ),
      (sampleSaltIdealC C codec ℓ encT idOf kAEAD kIdeal e).eval ρ =
        (liftM (lIdeal' (e.eval ρ)) : OracleComp PrfSpec LCT) :=
    fun e ρ => saltRedIface_liftP (lIdeal' (e.eval ρ))
  rcases t with n | (⟨a, m⟩ | ⟨a, e⟩)
  · exact run_lift_map_enc _ (fun c => (b, c)) chal
  · dsimp only [CostedReduction.impl, lSaltRedProg]
    rw [handlerImpl_slotOtcca_enc]; dsimp only [lSaltEncC]
    cases chal with
    | some _ => simp [lSaltRedImpl, Expr.v1, Expr.eval, Env.get, Prod.map]
    | none =>
      cases b <;> simp only [lSaltRedImpl, eval_ite, eval_bind, eval_ret, hid, isSomeE_eval,
        encKE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_lift,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, map_eq_bind_pure_comp,
        Function.comp_def, Prod.map, id_eq] <;> simp only [hq] <;> rfl
  · dsimp only [CostedReduction.impl, lSaltRedProg]
    rw [handlerImpl_slotOtcca_dec]; dsimp only [lSaltDecC]
    have hce := eqChalSomeE_eval (C := C) (codec := codec) (ℓ := ℓ) (encT := encT) (idOf := idOf)
      (kAEAD := kAEAD) (.snd .v1) (.fst .v1) (.snd .v1)
      (.cons (a, e) (.cons (t := saltRedStTy (Pt := Pt) ℓ) (b, chal)
        (.cons (t := slotQueryTy (Pt := Pt) (ℓ := ℓ)) (Sum.inr (a, e)) .nil)))
      (a, e) (fun _ => rfl)
    by_cases hcond : ((b || chal == some (a, e)) || !(e.2 == a.2.2.salt)) = true
    · rw [eval_ite, orE_eval, orE_eval, hce]
      simp only [lSaltRedImpl, eval_ret, eqSaltE_eval, saltOfE_eval, Expr.v0,
        Expr.v1, Expr.eval, Env.get, decide_ne_salt, hcond, ↓reduceIte, StateT.run_bind,
        StateT.run_get, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq]
    · rw [eval_ite, orE_eval, orE_eval, hce]
      simp only [lSaltRedImpl, eval_bind, eval_ret, hq, eqSaltE_eval, saltOfE_eval,
        decKE, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, decide_ne_salt, hcond,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_lift,
        StateT.run_pure, pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def,
        Prod.map, id_eq]; rfl

private theorem simulateQ_run_enc {ι κ : Type} {T : OracleSpec.{0, 0} ι} {spec : OracleSpec.{0, 0} κ}
    {σ₁ σ₂ : Type} (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp T)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp T))) (enc : σ₂ → σ₁)
    (hstep : ∀ t s, (impl₁ t).run (enc s) = Prod.map id enc <$> (impl₂ t).run s) :
    ∀ {α : Type} (oa : OracleComp spec α) (s : σ₂),
      (simulateQ impl₁ oa).run (enc s) = Prod.map id enc <$> (simulateQ impl₂ oa).run s := by
  intro _ oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; simp [Prod.map]
  | query_bind t _ ih =>
    intro s
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
      OracleQuery.cont_query, map_bind]
    change (impl₁ t).run (enc s) >>= _ = (impl₂ t).run s >>= _
    rw [hstep t s, bind_map_left]; exact bind_congr fun z => ih z.1 z.2

/-! ## `lWireRedProg` helpers -/

private abbrev WRedSt := List Salt32 × List (Salt32 × DerivedMessageKeys) × Bool × Bool

private def encSalts : List Salt32 → List (Salt32 × ℕ) :=
  List.foldl (fun acc s => (s, acc.length) :: acc) []

private def encWireSt (st : WRedSt) : (wireStTy (Pt := Pt) ℓ).denote :=
  (encSalts st.1, (st.2.2.1, st.2.2.2))

private theorem foldl_encSalts_length :
    ∀ (xs : List Salt32) (acc : List (Salt32 × ℕ)),
      (xs.foldl (fun a s => (s, a.length) :: a) acc).length = acc.length + xs.length
  | [], _ => by simp
  | s :: xs, acc => by
    simp only [List.foldl_cons, foldl_encSalts_length xs ((s, acc.length) :: acc), List.length_cons]; omega

private theorem encSalts_length (xs : List Salt32) : (encSalts xs).length = xs.length := by
  simpa [encSalts] using foldl_encSalts_length xs []

private theorem encSalts_append_singleton (xs : List Salt32) (salt : Salt32) :
    encSalts (xs ++ [salt]) = (salt, xs.length) :: encSalts xs := by
  simp only [encSalts, List.foldl_append, List.foldl_cons, List.foldl_nil,
    foldl_encSalts_length, List.length_nil, Nat.zero_add]

private theorem idxOf?_append_singleton_of_none :
    ∀ (xs : List Salt32) (salt x : Salt32), xs.idxOf? salt = none →
      (xs ++ [salt]).idxOf? x = if salt == x then some xs.length else xs.idxOf? x
  | [], _, _, _ => by simp
  | y :: xs, salt, x, hnone => by
    simp only [List.idxOf?_cons] at hnone
    by_cases hys : y = salt
    · subst hys; simp at hnone
    · have hys' : (y == salt) = false := by simp [hys]
      simp only [hys', Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hnone
      simp only [List.cons_append, List.idxOf?_cons, List.length_cons,
        idxOf?_append_singleton_of_none xs salt x hnone]
      by_cases hyx : y = x
      · subst hyx; simp [show (salt == y) = false by simp [Ne.symm hys]]
      · simp only [show (y == x) = false by simp [hyx], Bool.false_eq_true, ↓reduceIte]
        cases salt == x <;> rfl

private def WireInv (n : ℕ) (st : WRedSt) : Prop :=
  st.1.length ≤ n ∧ ∀ x, (encSalts st.1).find? (fun e => e.1 == x) = (st.1.idxOf? x).map (x, ·)

private theorem WireInv.append_of_none {n : ℕ} {st : WRedSt} (hI : WireInv n st)
    {salt : Salt32} (hnone : st.1.idxOf? salt = none) (ab de : Bool) :
    WireInv (n + 1) (st.1 ++ [salt], st.2.1, ab, de) := by
  refine ⟨by simp [hI.1], fun x => ?_⟩
  rw [encSalts_append_singleton, List.find?_cons, idxOf?_append_singleton_of_none st.1 salt x hnone]
  by_cases hsx : salt = x
  · subst hsx; simp
  · simp [show (salt == x) = false by simp [hsx], hI.2 x]

private theorem wireSlotE_eval (q : ℕ) (st : WRedSt) {n : ℕ} (hI : WireInv n st) (hq : n < q)
    (salt : Salt32) {Γ : List SWT} (ρ : Env Γ) :
    (wireSlotE C codec ℓ encT idOf kAEAD q).eval (.cons salt (.cons (encSalts st.1) ρ)) =
      match st.1.idxOf? salt with
      | some idx => (idx, encSalts st.1)
      | none => (st.1.length, encSalts (st.1 ++ [salt])) := by
  have htake : (encSalts st.1).take q = encSalts st.1 :=
    List.take_of_length_le (by rw [encSalts_length]; have := hI.1; omega)
  simp only [wireSlotE, eqSaltE_eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, htake]
  rw [show (encSalts st.1).length = st.1.length from encSalts_length st.1, hI.2 salt]
  cases st.1.idxOf? salt <;> simp [encSalts_append_singleton]

private def wSlot (salt : Salt32) : StateT WRedSt (OracleComp WSpec) ℕ := do
  let st ← get
  match st.1.idxOf? salt with
  | some n => return n
  | none => set (st.1 ++ [salt], st.2.1, st.2.2.1, st.2.2.2); return st.1.length

private def wRedImpl (j : ℕ) : QueryImpl (unifSpec + OtSpec) (StateT WRedSt (OracleComp WSpec))
  | .inl n => StateT.lift (query (spec := WSpec) (.inl n))
  | .inr (.inl ⟨a, m⟩) => do
    if (← get).2.2.2 then return none
    let n ← wSlot (ℓ := ℓ) a.2.2.salt
    modify fun st => (st.1, st.2.1, st.2.2.1, true)
    if n ≠ j then modify fun st => (st.1, st.2.1, true, st.2.2.2); return none
    let r ← StateT.lift (query (spec := WSpec)
      (.inr (.inl (lIds idOf a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m))))
    return r.map fun w => (w, a.2.2.salt)
  | .inr (.inr ⟨a, e⟩) => do
    if !(← get).2.2.2 || e.2 ≠ a.2.2.salt then return none
    let n ← wSlot (ℓ := ℓ) a.2.2.salt
    if n = j then
      let r ← StateT.lift (query (spec := WSpec) (.inr (.inr (lIds idOf a.2.1.1, e.1))))
      return match r with
        | none => none
        | some (h, m) => if h = lHeader encT a.1 a.2.1 a.2.2 then some (padOrTruncatePlain ℓ m) else none
    else return none

private theorem lWireRedProg_step_eval (j q : ℕ) (t : (unifSpec + OtSpec).Domain)
    (st : WRedSt) (n : ℕ) (hI : WireInv n st) (hroom : t.isRight = true → n < q) :
    (((lWireRedProg' j q).impl t).run (encWireSt (Pt := Pt) (ℓ := ℓ) st) =
      Prod.map id (encWireSt (Pt := Pt) (ℓ := ℓ)) <$>
        (wRedImpl (ℓ := ℓ) (encT := encT) (idOf := idOf) j t).run st) ∧
    (∀ z ∈ support ((wRedImpl (ℓ := ℓ) (encT := encT) (idOf := idOf) j t).run st),
      WireInv (if t.isRight = true then n + 1 else n) z.2) := by
  have hite : ∀ {α β : Type} (p : Prop) [Decidable p] (c₁ c₂ : OracleComp WSpec α)
      (k : α → OracleComp WSpec β),
      ((if p then c₁ else c₂) >>= k) = if p then (c₁ >>= k) else (c₂ >>= k) := by
    intro _ _ _ _ _ _ _; split_ifs <;> rfl
  have hrun : ∀ {α : Type} (p : Prop) [Decidable p]
      (c₁ c₂ : StateT WRedSt (OracleComp WSpec) α) (s : WRedSt),
      (if p then c₁ else c₂).run s = if p then c₁.run s else c₂.run s := by
    intro _ _ _ _ _ _; split_ifs <;> rfl
  rcases t with m | (⟨a, msg⟩ | ⟨a, e⟩)
  · refine ⟨run_lift_map_enc _ (encWireSt (Pt := Pt) (ℓ := ℓ)) st, fun z hz => ?_⟩
    simp only [wRedImpl, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz; simpa using hI
  · have hq : n < q := hroom rfl
    dsimp only [CostedReduction.impl, lWireRedProg]; rw [handlerImpl_slotOtcca_enc]; dsimp only [lWireEncC]
    by_cases hde : st.2.2.2 = true
    · refine ⟨by simp [wRedImpl, encWireSt, Expr.v1, Expr.eval, Env.get, hde, Prod.map], fun z hz => ?_⟩
      simp only [wRedImpl, StateT.run_bind, StateT.run_get, pure_bind, hde, ↓reduceIte,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨Nat.le_succ_of_le hI.1, hI.2⟩
    · simp only [wRedImpl, wSlot, encWireSt, eval_ite, eval_bind_ret, saltOfE_eval, Expr.v0, Expr.v1,
        Expr.eval, Env.get, StateT.run_bind, StateT.run_get, pure_bind, hde, Bool.false_eq_true, ↓reduceIte]
      rw [wireSlotE_eval q st hI hq a.2.2.salt]
      cases hidx : st.1.idxOf? a.2.2.salt with
      | none =>
        simp only [eval_bind, eval_ret, Expr.v3, Expr.v5, Expr.eval, Env.get, hite, hrun,
          pure_bind, bind_assoc, slotRdecEnc, id_eq, StateT.run_set, StateT.run_pure,
          StateT.run_bind, StateT.run_modify, StateT.run_lift, encSalts_append_singleton,
          Sum.isRight, ↓reduceIte]
        rw [query_wireRed_enc]
        by_cases hnj : st.1.length = j
        · refine ⟨?_, fun z hz => ?_⟩
          · simp only [hnj, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ne_eq,
              not_true_eq_false, map_bind, map_pure, Prod.map, id_eq, encWireSt,
              encSalts_append_singleton]
            exact bind_congr fun r => by cases r <;> rfl
          · simp only [hnj, ne_eq, not_true_eq_false, ↓reduceIte, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, -, rfl⟩ := hz; exact hI.append_of_none hidx _ _
        · refine ⟨by simp [hnj, encWireSt, encSalts_append_singleton, Prod.map], fun z hz => ?_⟩
          simp only [ne_eq, hnj, not_false_eq_true, ↓reduceIte, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz; exact hI.append_of_none hidx _ _
      | some idx =>
        simp only [eval_bind, eval_ret, Expr.v3, Expr.v5, Expr.eval, Env.get, hite, hrun,
          pure_bind, bind_assoc, slotRdecEnc, id_eq, StateT.run_pure,
          StateT.run_bind, StateT.run_modify, StateT.run_lift, Sum.isRight, ↓reduceIte]
        rw [query_wireRed_enc]
        by_cases hnj : idx = j
        · refine ⟨?_, fun z hz => ?_⟩
          · simp only [hnj, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ne_eq,
              not_true_eq_false, map_bind, map_pure, Prod.map, id_eq, encWireSt]
            exact bind_congr fun r => by cases r <;> rfl
          · simp only [hnj, ne_eq, not_true_eq_false, ↓reduceIte, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, -, rfl⟩ := hz; exact ⟨Nat.le_succ_of_le hI.1, hI.2⟩
        · refine ⟨by simp [hnj, encWireSt, Prod.map], fun z hz => ?_⟩
          simp only [ne_eq, hnj, not_false_eq_true, ↓reduceIte, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz; exact ⟨Nat.le_succ_of_le hI.1, hI.2⟩
  · have hq : n < q := hroom rfl
    dsimp only [CostedReduction.impl, lWireRedProg]; rw [handlerImpl_slotOtcca_dec]; dsimp only [lWireDecC]
    by_cases hcond : (!st.2.2.2 || !(e.2 == a.2.2.salt)) = true
    · refine ⟨by simp only [wRedImpl, eval_ite, eval_ret, orE_eval, eqSaltE_eval, saltOfE_eval,
        Expr.v0, Expr.v1, Expr.eval, Env.get, encWireSt, decide_ne_salt, hcond, ↓reduceIte,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq],
        fun z hz => ?_⟩
      simp only [wRedImpl, StateT.run_bind, StateT.run_get, pure_bind, decide_ne_salt, hcond,
        ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨Nat.le_succ_of_le hI.1, hI.2⟩
    · simp only [wRedImpl, wSlot, encWireSt, eval_ite, eval_bind_ret, orE_eval, eqSaltE_eval, saltOfE_eval,
        Expr.v0, Expr.v1, Expr.eval, Env.get, decide_ne_salt, StateT.run_bind, StateT.run_get,
        pure_bind, hcond, Bool.false_eq_true, ↓reduceIte]
      rw [wireSlotE_eval q st hI hq a.2.2.salt]
      have hqd : ∀ {Γ} (eE : Expr SWOps Γ (.prod (.base .idKeys) (wireTagTy Pt ℓ))) (ρ : Env Γ),
          (queryWireDecC C codec ℓ encT idOf kAEAD eE).eval ρ =
            query (spec := WSpec) (.inr (.inr ((eE.eval ρ).1, (eE.eval ρ).2))) := fun _ _ => id_map _
      cases hidx : st.1.idxOf? a.2.2.salt with
      | none =>
        simp only [eval_bind, eval_ret, hqd, hdrOfE, eqHdrE, fitPlainE, idsOfE,
          Expr.v3, Expr.v4, Expr.v5, Expr.eval, Env.get, hite, hrun, pure_bind, bind_assoc,
          slotRdecDec, id_eq, StateT.run_set, StateT.run_pure, StateT.run_bind, StateT.run_lift,
          encSalts_append_singleton, Sum.isRight, ↓reduceIte]
        by_cases hnj : st.1.length = j
        · refine ⟨?_, fun z hz => ?_⟩
          · simp only [hnj, decide_true, ↓reduceIte, map_bind, map_pure, Prod.map, id_eq,
              encWireSt, encSalts_append_singleton]
            exact bind_congr fun r => by
              rcases r with _ | ⟨h, m⟩; · rfl
              simp only [Env.get, saltWireOps, Ops.sum, wireOps]
              by_cases hh : h = lHeader encT a.1 a.2.1 a.2.2 <;> simp [hh, Env.get]
          · simp only [hnj, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, -, rfl⟩ := hz; exact hI.append_of_none hidx _ _
        · refine ⟨by simp [hnj, encWireSt, encSalts_append_singleton, Prod.map], fun z hz => ?_⟩
          simp only [hnj, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hI.append_of_none hidx _ _
      | some idx =>
        simp only [eval_bind, eval_ret, hqd, hdrOfE, eqHdrE, fitPlainE, idsOfE,
          Expr.v3, Expr.v4, Expr.v5, Expr.eval, Env.get, hite, hrun, pure_bind, bind_assoc,
          slotRdecDec, id_eq, StateT.run_pure, StateT.run_bind, StateT.run_lift,
          Sum.isRight, ↓reduceIte]
        by_cases hnj : idx = j
        · refine ⟨?_, fun z hz => ?_⟩
          · simp only [hnj, decide_true, ↓reduceIte, map_bind, map_pure, Prod.map, id_eq, encWireSt]
            exact bind_congr fun r => by
              rcases r with _ | ⟨h, m⟩; · rfl
              simp only [Env.get, saltWireOps, Ops.sum, wireOps]
              by_cases hh : h = lHeader encT a.1 a.2.1 a.2.2 <;> simp [hh, Env.get]
          · simp only [hnj, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, -, rfl⟩ := hz; exact ⟨Nat.le_succ_of_le hI.1, hI.2⟩
        · refine ⟨by simp [hnj, encWireSt, Prod.map], fun z hz => ?_⟩
          simp only [hnj, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨Nat.le_succ_of_le hI.1, hI.2⟩

/-! ## `slotSaltRedProg` and `slotWireRedProg` helpers -/

private def encOSt (s : IdxSt) : (ostTy (Pt := Pt) ℓ).denote := (s.key, (s.b, s.chal))
private def encTbl {α β : Type} (enc : α → β) (f : ℕ → α) : ℕ → β := fun i => enc (f i)

private theorem encTbl_update {α β : Type} (enc : α → β) (f : ℕ → α) (i : ℕ) (v : α) :
    (fun j => if j = i then enc v else encTbl enc f j) = encTbl enc (Function.update f i v) := by
  funext j; by_cases h : j = i <;> simp [Function.update, encTbl, h]

private def populateOStTbl : ℕ → (ℕ → (ostTy (Pt := Pt) ℓ).denote) → List (BitVec 256) →
    ℕ → (ostTy (Pt := Pt) ℓ).denote
  | _, tbl, [] => tbl
  | idx, tbl, K :: ks =>
    populateOStTbl (idx + 1) (fun j => if j = idx then (K, (false, none)) else tbl j) ks

omit [DecidableEq Pt] in
private theorem populateOStTbl_apply :
    ∀ (ks : List (BitVec 256)) (idx : ℕ) (tbl : ℕ → (ostTy (Pt := Pt) ℓ).denote),
      (∀ j, (tbl j).2 = (false, none)) →
      ∀ j, populateOStTbl (Pt := Pt) (ℓ := ℓ) idx tbl ks j =
        (if j < idx then (tbl j).1 else ks[j - idx]?.getD (tbl j).1, (false, none))
  | [], _, tbl, htbl, j => by simp [populateOStTbl]; exact Prod.ext rfl (htbl j)
  | K :: ks, idx, tbl, htbl, j => by
    let tbl' : ℕ → (ostTy (Pt := Pt) ℓ).denote := fun i => if i = idx then (K, (false, none)) else tbl i
    have htbl' : ∀ i, (tbl' i).2 = (false, none) := fun i => by dsimp only [tbl']; split <;> [rfl; exact htbl i]
    rw [populateOStTbl, populateOStTbl_apply ks (idx + 1) tbl' htbl' j]; congr 1
    by_cases hlt : j < idx
    · simp [tbl', hlt, show j < idx + 1 by omega, show j ≠ idx by omega]
    · by_cases heq : j = idx
      · subst heq; simp [tbl']
      · simp [tbl', hlt, heq, show ¬ j < idx + 1 by omega, show j - idx = (j - (idx + 1)) + 1 by omega]

omit [DecidableEq Pt] in
private theorem populateOStTbl_initOStM (K₀ : BitVec 256) (ks : List (BitVec 256)) :
    populateOStTbl (Pt := Pt) (ℓ := ℓ) 1 (fun _ => (K₀, (false, none))) ks =
      encTbl (encOSt (Pt := Pt) (ℓ := ℓ)) (FSAEAD.Thm5.initOStM false K₀ ks) := by
  funext j
  rw [populateOStTbl_apply ks 1 (fun _ => (K₀, (false, none))) (fun _ => rfl) j]
  simp only [encTbl, encOSt, FSAEAD.Thm5.initOStM]; congr 1
  by_cases hj : j = 0
  · subst hj; rfl
  · simp [hj, show ¬ j < 1 by omega]

omit [DecidableEq Pt] in
private theorem iterM_populateOStTbl :
    ∀ (n idx : ℕ) (tbl : ℕ → (ostTy (Pt := Pt) ℓ).denote),
      iterM
        (fun a : ℕ × (ℕ → (ostTy (Pt := Pt) ℓ).denote) => do
          let K ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : OracleComp IdxSpec (BitVec 256))
          pure (a.1 + 1, fun j => if j = a.1 then (K, (false, none)) else a.2 j)) n (idx, tbl) =
      (fun ks => (idx + n, populateOStTbl (Pt := Pt) (ℓ := ℓ) idx tbl ks)) <$>
        (liftM (FSAEAD.Thm5.sampleKeys (MK := BitVec 256) n) : OracleComp IdxSpec (List (BitVec 256)))
  | 0, _, _ => by simp [iterM, FSAEAD.Thm5.sampleKeys, populateOStTbl]
  | n + 1, idx, tbl => by
    simp only [iterM, FSAEAD.Thm5.sampleKeys, monadLift_bind, monadLift_pure,
      map_bind, map_pure, bind_assoc, pure_bind]
    refine bind_congr fun K => ?_
    rw [iterM_populateOStTbl n (idx + 1) (fun j => if j = idx then (K, (false, none)) else tbl j)]
    simp only [map_eq_bind_pure_comp, Function.comp_def, populateOStTbl]
    exact bind_congr fun _ => by rw [show idx + 1 + n = idx + (n + 1) by omega]

private theorem find?_salt_eq_lookup :
    ∀ (es : List (Salt32 × DerivedMessageKeys)) (salt : Salt32),
      es.find? (fun p => salt == p.1) = (es.lookup salt).map (salt, ·)
  | [], _ => rfl
  | (s, k) :: es, salt => by
    simp only [List.find?_cons, List.lookup_cons]
    by_cases h : salt = s
    · subst h; simp
    · simp [show (salt == s) = false by simp [h], find?_salt_eq_lookup es salt]

omit [DecidableEq Pt] in
private theorem slotKeyOf_support_length (salt : Salt32) (st : SaltSlotSt Pt) :
    ∀ z ∈ support ((slotKeyOf salt).run st), z.2.table.length ≤ st.table.length + 1 := by
  intro z hz; simp only [slotKeyOf, StateT.run_mk] at hz
  cases h : st.table.lookup salt with
  | some _ => simp only [h, support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
  | none => simp only [h, support_map, Set.mem_image] at hz; obtain ⟨_, -, rfl⟩ := hz; simp

private theorem slotKeyOfC_eval (q : ℕ) (salt : Salt32) (st : SaltSlotSt Pt)
    (hst : st.table.length ≤ q) {Γ : List SWT} (ρ : Env Γ) :
    (slotKeyOfC C codec ℓ encT idOf kAEAD kIdeal q).eval (.cons salt (.cons (st.chal, st.table) ρ)) =
      liftM (Prod.map id (encSaltSlotSt ℓ) <$> (slotKeyOf salt).run st) := by
  have htake : st.table.take q = st.table := List.take_of_length_le hst
  have hfind : List.find? (α := (Ty.prod (S := SWSig) (.base .salt) (.base .msgKey)).denote)
      (fun x => salt == x.1) st.table = (st.table.lookup salt).map (salt, ·) :=
    find?_salt_eq_lookup st.table salt
  have hmk : ∀ {Δ} (ρ' : Env Δ),
      (sampleSlotMsgKeyC C codec ℓ encT idOf kAEAD kIdeal).eval ρ' =
        (liftM ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys) : OracleComp IdxSpec DerivedMessageKeys) :=
    fun _ => slotOtccaIface_liftP ($ᵗ DerivedMessageKeys)
  simp only [slotKeyOfC, slotKeyOf, StateT.run_mk, eval_caseOpt, eqSaltE_eval, Expr.v0, Expr.v1,
    Expr.eval, Env.get, htake]
  rw [hfind]
  cases st.table.lookup salt with
  | some _ => simp [Option.map, Expr.v2, Expr.eval, Env.get, encSaltSlotSt, Prod.map]
  | none =>
    simp only [Option.map, eval_bind, eval_ret, hmk, Expr.v2, Expr.eval, Env.get, encSaltSlotSt,
      map_eq_bind_pure_comp, Function.comp_def, monadLift_bind, monadLift_pure, bind_assoc,
      pure_bind, Prod.map, id_eq]

private theorem otImplEncC_eval (key : BitVec 256) (b : Bool) (chal : Option (SlotAD × LCT))
    (a : SlotAD) (m : Plain ℓ) {Γ : List SWT} (ρ : Env Γ) :
    (otImplEncC').eval (.cons (encOSt (Pt := Pt) (ℓ := ℓ) ⟨key, b, chal⟩) (.cons (a, m) ρ)) =
      liftM (Prod.map id (encOSt (Pt := Pt) (ℓ := ℓ)) <$>
        (FSAEAD.Thm5.otImpl lIdeal' lAeadR' (.inr (.inl ⟨a, m⟩))).run ⟨key, b, chal⟩) := by
  have hid : ∀ {Δ} (e : Expr SWOps Δ SA) (ρ' : Env Δ),
      (sampleSlotIdealC C codec ℓ encT idOf kAEAD kIdeal e).eval ρ' =
        (liftM (lIdeal' (e.eval ρ')) : OracleComp IdxSpec LCT) :=
    fun e ρ' => slotOtccaIface_liftP (lIdeal' (e.eval ρ'))
  cases chal with
  | some _ =>
    simp [otImplEncC, FSAEAD.Thm5.otImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      AEADScheme.otccaEncryptAdIdeal, encOSt, Expr.v0, Expr.eval, Env.get,
      StateT.run_bind, StateT.run_get, StateT.run_pure, Prod.map]
  | none =>
    cases b <;> simp only [otImplEncC, FSAEAD.Thm5.otImpl, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr, AEADScheme.otccaEncryptAdIdeal, encOSt, eval_ite, eval_bind,
      eval_ret, hid, isSomeE_eval, encRE, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_set, StateT.run_monadLift, StateT.run_pure, pure_bind, bind_assoc,
      map_eq_bind_pure_comp, Function.comp_def, monadLift_bind, monadLift_pure, Prod.map, id_eq] <;> rfl

private theorem otImplDecC_eval (key : BitVec 256) (b : Bool) (chal : Option (SlotAD × LCT))
    (a : SlotAD) (e : LCT) {Γ : List SWT} (ρ : Env Γ) :
    (otImplDecC').eval (.cons (encOSt (Pt := Pt) (ℓ := ℓ) ⟨key, b, chal⟩) (.cons (a, e) ρ)) =
      liftM (Prod.map id (encOSt (Pt := Pt) (ℓ := ℓ)) <$>
        (FSAEAD.Thm5.otImpl lIdeal' lAeadR' (.inr (.inr ⟨a, e⟩))).run ⟨key, b, chal⟩) := by
  have hce := eqChalSomeE_eval (C := C) (codec := codec) (ℓ := ℓ) (encT := encT) (idOf := idOf)
    (kAEAD := kAEAD) (.snd (.snd .v0)) (.fst .v2) (.snd .v2)
    (.cons (encOSt (Pt := Pt) (ℓ := ℓ) ⟨key, b, chal⟩) (.cons (a, e) ρ)) (a, e) (fun _ => rfl)
  dsimp only [otImplDecC, FSAEAD.Thm5.otImpl, QueryImpl.add_apply_inr, AEADScheme.otccaDecrypt]
  rw [eval_ite, orE_eval, hce]
  simp only [encOSt, eval_ret, decRE, Expr.v0, Expr.v1, Expr.eval, Env.get,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases b <;> cases chal with
  | none => simp [Prod.map]; rfl
  | some p =>
    rcases p with ⟨a₀, e₀⟩
    by_cases ha : a₀ = a <;> by_cases he : e₀ = e <;> simp [ha, he, Prod.map] <;> rfl

private theorem slotSaltDecC_eval_gen (nf b : Bool) (q : ℕ) (st : SaltSlotSt Pt)
    (hst : st.table.length ≤ q) (a : SlotAD) (e : LCT) {Γ : List SWT} (ρ : Env Γ) :
    (slotSaltDecC' nf b q).eval (.cons (encSaltSlotSt ℓ st) (.cons (a, e) ρ)) =
      liftM (Prod.map id (encSaltSlotSt ℓ) <$>
        ((if nf then slotSaltImplNF' b else slotSaltImpl' b) (.inr (.inr ⟨a, e⟩))).run st) := by
  have htail : ∀ (condE : Expr SWOps (saltSlotStTy (Pt := Pt) ℓ :: .prod SA LC :: Γ) .bool)
      (cond : Bool), condE.eval (.cons (encSaltSlotSt ℓ st) (.cons (a, e) ρ)) = cond →
      (Comp.ite (O := SWOps) (I := SlotIface) condE
        (.ret (.pair .none .v0))
        (.bind (.ret (saltOfE C codec ℓ encT idOf kAEAD (.fst .v1)))
          (.bind (slotKeyOfC C codec ℓ encT idOf kAEAD kIdeal q)
            (.ret (.pair (decKE C codec ℓ encT idOf kAEAD (.fst .v0) (.fst .v3) (.snd .v3)) (.snd .v0)))))).eval
        (.cons (encSaltSlotSt ℓ st) (.cons (a, e) ρ)) =
      liftM (Prod.map id (encSaltSlotSt ℓ) <$>
        ((if cond then pure none else do
            let mk ← slotKeyOf a.2.2.salt
            pure ((lAeadK').dec mk ((a.1, a.2.1), a.2.2) e) :
          StateT (SaltSlotSt Pt) ProbComp (Option (Plain ℓ))).run st)) := by
    intro condE cond hce; rw [eval_ite, hce]
    cases cond
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_bind, eval_ret, saltOfE_eval,
        Expr.v0, Expr.v1, Expr.eval, Env.get, encSaltSlotSt, pure_bind]
      rw [slotKeyOfC_eval q a.2.2.salt st hst]
      simp only [decKE, Expr.v3, Expr.eval, Env.get, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, Function.comp_def, monadLift_bind, monadLift_pure, bind_assoc,
        pure_bind, encSaltSlotSt, Prod.map, id_eq]; rfl
    · simp [Expr.v0, Expr.eval, Env.get, StateT.run_pure, encSaltSlotSt, Prod.map]
  have hce := eqChalSomeE_eval (C := C) (codec := codec) (ℓ := ℓ) (encT := encT) (idOf := idOf)
    (kAEAD := kAEAD) (.fst .v0) (.fst .v2) (.snd .v2) (.cons (encSaltSlotSt ℓ st) (.cons (a, e) ρ))
    (a, e) (fun _ => rfl)
  have hss := isSlotChalSaltE_eval (C := C) (codec := codec) (ℓ := ℓ) (encT := encT) (idOf := idOf)
    (kAEAD := kAEAD) (.fst .v0) (saltOfE C codec ℓ encT idOf kAEAD (.fst .v2))
    (.cons (t := saltSlotStTy (Pt := Pt) ℓ) (encSaltSlotSt ℓ st) (.cons (t := .prod SA LC) (a, e) ρ))
    a.2.2.salt (fun _ => by simp only [saltOfE_eval, Expr.v2, Expr.eval, Env.get])
  cases nf
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [slotSaltDecC, slotSaltImpl, slotSaltImplNF]; rw [eval_ite]
    by_cases hs : e.2 = a.2.2.salt
    · simp only [eqSaltE_eval, saltOfE_eval, Expr.v1, Expr.eval, Env.get, hs, ne_eq,
        not_true_eq_false, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_get, pure_bind]
      refine htail _ _ ?_
      simp only [orE_eval]
      rw [hce]
      try rw [show ((isSlotChalSaltE C codec ℓ encT idOf kAEAD (.fst .v0)
          (saltOfE C codec ℓ encT idOf kAEAD (.fst .v2))).not).eval
          (.cons (t := saltSlotStTy (Pt := Pt) ℓ) (encSaltSlotSt ℓ st) (.cons (t := .prod SA LC) (a, e) ρ)) =
          !isSlotChalSalt st.chal a.2.2.salt from congrArg (!·) hss]
      rfl
    · have hsf : (e.2 == a.2.2.salt) = false := by simp [hs]
      simp only [eqSaltE_eval, saltOfE_eval, Expr.v0, Expr.v1, Expr.eval, Env.get, hs, hsf,
        ne_eq, not_false_eq_true, Bool.not_false, ↓reduceIte, eval_ret, StateT.run_pure,
        encSaltSlotSt, Prod.map, map_pure, monadLift_pure, id_eq]

private theorem slotSaltImpl_support_length_gen (nf b : Bool) (t : (OtSpec).Domain) (st : SaltSlotSt Pt) :
    ∀ z ∈ support (((if nf then slotSaltImplNF' b else slotSaltImpl' b) (.inr t)).run st),
      z.2.table.length ≤ st.table.length + 1 := by
  intro z hz
  rcases t with ⟨a, m⟩ | ⟨a, e⟩
  · cases nf <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, slotSaltImpl, slotSaltImplNF,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
      · simp only [StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨mk, st₁⟩, hmk, hz⟩ := hz
        have hlen := slotKeyOf_support_length a.2.2.salt st (mk, st₁) hmk
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hlen
        · simp only [↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_modify,
            StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hz
          obtain ⟨_, -, rfl⟩ := hz; exact hlen)
  · cases nf <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, slotSaltImpl, slotSaltImplNF] at hz
      split at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
      · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
        split at hz
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
        · simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hz
          obtain ⟨⟨mk, st₁⟩, hmk, rfl⟩ := hz
          exact slotKeyOf_support_length a.2.2.salt st (mk, st₁) hmk)

private theorem mem_support_liftM_probComp {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    (p : ProbComp α) (z : α) :
    z ∈ support (liftM p : OracleComp (unifSpec + G) α) ↔ z ∈ support p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    simp only [monadLift_bind, mem_support_bind_iff]
    exact ⟨fun ⟨u, _, hz⟩ => ⟨u, mem_support_query t u, (ih u).mp hz⟩,
      fun ⟨u, _, hz⟩ => ⟨u, mem_support_query (spec := unifSpec + G) (Sum.inl t) u, (ih u).mpr hz⟩⟩

private theorem slotRedHandleC_step_eval {SL SR : Type} {slTy srTy : SWT} (k : ℕ)
    (encL : SL → slTy.denote) (encR : SR → srTy.denote)
    (implL : QueryImpl IdxSpec (StateT SL ProbComp))
    (implR : QueryImpl IdxSpec (StateT SR ProbComp))
    (encLC : ∀ {Γ}, Comp SWOps SlotIface (slTy :: .prod SA (.base .plain) :: Γ) (.prod (.opt LC) slTy))
    (decLC : ∀ {Γ}, Comp SWOps SlotIface (slTy :: .prod SA LC :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encRC : ∀ {Γ}, Comp SWOps SlotIface (srTy :: .prod SA (.base .plain) :: Γ) (.prod (.opt LC) srTy))
    (decRC : ∀ {Γ}, Comp SWOps SlotIface (srTy :: .prod SA LC :: Γ) (.prod (.opt (.base .plain)) srTy))
    (s : (ℕ → SL) × (ℕ → SR)) (t : (IdxSpec).Domain)
    (hEncL : t.isRight = true → ∀ i a m {Γ} (ρ : Env Γ),
      encLC.eval (.cons (encL (s.1 i)) (.cons (a, m) ρ)) =
        liftM (Prod.map id encL <$> (implL (.inr (.inl ⟨a, m⟩))).run (s.1 i)))
    (hDecL : t.isRight = true → ∀ i a e {Γ} (ρ : Env Γ),
      decLC.eval (.cons (encL (s.1 i)) (.cons (a, e) ρ)) =
        liftM (Prod.map id encL <$> (implL (.inr (.inr ⟨a, e⟩))).run (s.1 i)))
    (hEncR : t.isRight = true → ∀ i a m {Γ} (ρ : Env Γ),
      encRC.eval (.cons (encR (s.2 i)) (.cons (a, m) ρ)) =
        liftM (Prod.map id encR <$> (implR (.inr (.inl ⟨a, m⟩))).run (s.2 i)))
    (hDecR : t.isRight = true → ∀ i a e {Γ} (ρ : Env Γ),
      decRC.eval (.cons (encR (s.2 i)) (.cons (a, e) ρ)) =
        liftM (Prod.map id encR <$> (implR (.inr (.inr ⟨a, e⟩))).run (s.2 i))) :
    ((handlerImpl (C := SlotCodec)
      (slotRedHandleC C codec ℓ encT idOf kAEAD kIdeal k encLC decLC encRC decRC) t).run
      (encTbl encL s.1, encTbl encR s.2)) =
    Prod.map id (Prod.map (encTbl encL) (encTbl encR)) <$>
      (FSAEAD.Thm5.slotRedImpl implL implR k t).run s := by
  have hqe : ∀ {Γ} (x : (Ty.prod (S := SWSig) SA (.base .plain)).denote) (ρ : Env Γ),
      (querySlotEncC C codec ℓ encT idOf kAEAD kIdeal (.var .zero)).eval (.cons x ρ) =
        query (spec := IdxSpec) (.inr (.inl x)) := fun _ _ => id_map _
  have hqd : ∀ {Γ} (x : (Ty.prod (S := SWSig) SA LC).denote) (ρ : Env Γ),
      (querySlotDecC C codec ℓ encT idOf kAEAD kIdeal (.var .zero)).eval (.cons x ρ) =
        query (spec := IdxSpec) (.inr (.inr x)) := fun _ _ => id_map _
  rcases t with n | (⟨h, m⟩ | ⟨h, e⟩)
  · exact run_lift_map_enc _ (Prod.map (encTbl encL) (encTbl encR)) s
  all_goals
    dsimp only [slotRedHandleC]
    first | rw [handlerImpl_slotOtcca_enc]; dsimp only [slotRedEncC]
          | rw [handlerImpl_slotOtcca_dec]; dsimp only [slotRedDecC]
    by_cases hk : h.1 = k + 1
    · simp only [FSAEAD.Thm5.slotRedImpl, eval_ite, eval_bind, eval_ret, hqe, hqd, Expr.v0,
        Expr.v2, Expr.eval, Env.get, hk, decide_true, ↓reduceIte, StateT.run_lift,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map, id_eq]; rfl
    · have hcond_eq : (decide (1 ≤ h.1) && decide (h.1 ≤ k)) = decide (1 ≤ h.1 ∧ h.1 ≤ k) := by
        by_cases h1 : 1 ≤ h.1 <;> by_cases h2 : h.1 ≤ k <;> simp [h1, h2]
      by_cases hr : 1 ≤ h.1 ∧ h.1 ≤ k <;> (
        simp only [FSAEAD.Thm5.slotRedImpl, eval_ite, eval_bind, eval_ret, pure_bind, leE_eval,
          Expr.v0, Expr.v1, Expr.eval, Env.get, encTbl, hk, decide_false, Bool.false_eq_true,
          ↓reduceIte, hcond_eq, hr, decide_true, Bool.true_and, and_self, StateT.run_mk, bind_assoc]
        first | rw [hEncR rfl h.1 h m] | rw [hDecR rfl h.1 h e]
              | rw [hEncL rfl h.1 h m] | rw [hDecL rfl h.1 h e]
        simp only [slotRdecEnc, slotRdecDec, Expr.v2, Expr.v3, Expr.eval, Env.get,
          map_eq_bind_pure_comp, Function.comp_def, monadLift_bind, monadLift_pure, bind_assoc,
          pure_bind, Prod.map, id_eq, encTbl_update])

omit [DecidableEq Pt] in
private theorem slotRedImpl_preserve_inv {SL SR : Type}
    (implL : QueryImpl IdxSpec (StateT SL ProbComp))
    (implR : QueryImpl IdxSpec (StateT SR ProbComp))
    (IL : ℕ → SL → Prop) (IR : ℕ → SR → Prop)
    (hML : ∀ {n s}, IL n s → IL (n + 1) s) (hMR : ∀ {n s}, IR n s → IR (n + 1) s)
    (hL : ∀ t s n, IL n s → ∀ z ∈ support ((implL (.inr t)).run s), IL (n + 1) z.2)
    (hR : ∀ t s n, IR n s → ∀ z ∈ support ((implR (.inr t)).run s), IR (n + 1) z.2)
    (k : ℕ) (t : (IdxSpec).Domain) (s : (ℕ → SL) × (ℕ → SR)) (n : ℕ)
    (hI : (∀ i, IL n (s.1 i)) ∧ (∀ i, IR n (s.2 i))) :
    ∀ z ∈ support ((FSAEAD.Thm5.slotRedImpl implL implR k t).run s),
      (∀ i, IL (if t.isRight = true then n + 1 else n) (z.2.1 i)) ∧
      (∀ i, IR (if t.isRight = true then n + 1 else n) (z.2.2 i)) := by
  intro z hz
  rcases t with m | (⟨h, msg⟩ | ⟨h, e⟩)
  · simp only [FSAEAD.Thm5.slotRedImpl, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz; exact hI
  all_goals
    simp only [FSAEAD.Thm5.slotRedImpl] at hz
    split_ifs at hz
    · simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, rfl⟩ := hz; exact ⟨fun i => hML (hI.1 i), fun i => hMR (hI.2 i)⟩
    all_goals
      simp only [StateT.run_mk, mem_support_liftM_probComp, support_map, Set.mem_image] at hz
      obtain ⟨⟨ans, st'⟩, hst, rfl⟩ := hz
      refine ⟨fun i => ?_, fun i => ?_⟩
      all_goals
        first
        | exact hML (hI.1 i)
        | exact hMR (hI.2 i)
        | (by_cases hi : i = h.1
           · subst hi; first | simpa using hR _ _ n (hI.2 h.1) (ans, st') hst
                             | simpa using hL _ _ n (hI.1 h.1) (ans, st') hst
           · simp only [Function.update_of_ne hi]; first | exact hMR (hI.2 i) | exact hML (hI.1 i))

private theorem slotRed_sim_helper {SL SR : Type} {slTy srTy : SWT} (k q : ℕ)
    (encL : SL → slTy.denote) (encR : SR → srTy.denote)
    (implL : QueryImpl IdxSpec (StateT SL ProbComp))
    (implR : QueryImpl IdxSpec (StateT SR ProbComp))
    (encLC : ∀ {Γ}, Comp SWOps SlotIface (slTy :: .prod SA (.base .plain) :: Γ) (.prod (.opt LC) slTy))
    (decLC : ∀ {Γ}, Comp SWOps SlotIface (slTy :: .prod SA LC :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encRC : ∀ {Γ}, Comp SWOps SlotIface (srTy :: .prod SA (.base .plain) :: Γ) (.prod (.opt LC) srTy))
    (decRC : ∀ {Γ}, Comp SWOps SlotIface (srTy :: .prod SA LC :: Γ) (.prod (.opt (.base .plain)) srTy))
    (IL : ℕ → SL → Prop) (IR : ℕ → SR → Prop)
    (hML : ∀ {n s}, IL n s → IL (n + 1) s) (hMR : ∀ {n s}, IR n s → IR (n + 1) s)
    (hL : ∀ t s n, IL n s → ∀ z ∈ support ((implL (.inr t)).run s), IL (n + 1) z.2)
    (hR : ∀ t s n, IR n s → ∀ z ∈ support ((implR (.inr t)).run s), IR (n + 1) z.2)
    (hEL : ∀ {n} s, IL n s → n < q → ∀ a m {Γ} (ρ : Env Γ),
      encLC.eval (.cons (encL s) (.cons (a, m) ρ)) = liftM (Prod.map id encL <$> (implL (.inr (.inl ⟨a, m⟩))).run s))
    (hDL : ∀ {n} s, IL n s → n < q → ∀ a e {Γ} (ρ : Env Γ),
      decLC.eval (.cons (encL s) (.cons (a, e) ρ)) = liftM (Prod.map id encL <$> (implL (.inr (.inr ⟨a, e⟩))).run s))
    (hER : ∀ {n} s, IR n s → n < q → ∀ a m {Γ} (ρ : Env Γ),
      encRC.eval (.cons (encR s) (.cons (a, m) ρ)) = liftM (Prod.map id encR <$> (implR (.inr (.inl ⟨a, m⟩))).run s))
    (hDR : ∀ {n} s, IR n s → n < q → ∀ a e {Γ} (ρ : Env Γ),
      decRC.eval (.cons (encR s) (.cons (a, e) ρ)) = liftM (Prod.map id encR <$> (implR (.inr (.inr ⟨a, e⟩))).run s))
    (B : SlotAdv) (hB : B.IsQueryBoundP (isGameQuery (G := OtSpec)) q)
    (s0 : (ℕ → SL) × (ℕ → SR)) (h0 : (∀ i, IL 0 (s0.1 i)) ∧ (∀ i, IR 0 (s0.2 i))) :
    (simulateQ (handlerImpl (C := SlotCodec)
        (slotRedHandleC C codec ℓ encT idOf kAEAD kIdeal k encLC decLC encRC decRC)) B).run
      (Prod.map (encTbl encL) (encTbl encR) s0) =
    Prod.map id (Prod.map (encTbl encL) (encTbl encR)) <$>
      (simulateQ (FSAEAD.Thm5.slotRedImpl implL implR k) B).run s0 :=
  simulateQ_run_enc_of_bound _ _ (Prod.map (encTbl encL) (encTbl encR))
    (fun t => t.isRight = true) q (fun n s => (∀ i, IL n (s.1 i)) ∧ (∀ i, IR n (s.2 i)))
    (fun t s n hI hroom =>
      ⟨slotRedHandleC_step_eval k encL encR implL implR encLC decLC encRC decRC s t
        (fun ht i => hEL (s.1 i) (hI.1 i) (hroom ht)) (fun ht i => hDL (s.1 i) (hI.1 i) (hroom ht))
        (fun ht i => hER (s.2 i) (hI.2 i) (hroom ht)) (fun ht i => hDR (s.2 i) (hI.2 i) (hroom ht)),
       slotRedImpl_preserve_inv _ _ IL IR hML hMR hL hR k t s n hI⟩)
    B q (isQueryBoundP_isRight_of_isGameQuery hB) s0 0 h0 (by omega)

end Internals

/-! ## Public soundness and query-bound theorems -/

section PublicTheorems

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (kAEAD kIdeal : ℕ)

local notation "SWSig" => saltWireSig Pt ℓ
local notation "SWT" => Ty SWSig
local notation "LCT" => LibsignalCiphertextWithSalt32
local notation "SlotAD" => ℕ × (Header Pt × LibsignalMsgPublicPart)
local notation "OtSpec" => AEADScheme.otccaSpec SlotAD (Plain ℓ) LCT
local notation "IdxSpec" =>
  FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LCT
local notation "SlotAdv" => AEADScheme.OTCCAAdversary SlotAD (Plain ℓ) LCT
local notation "lSaltRedProg'" => lSaltRedProg C codec ℓ encT idOf kAEAD kIdeal
local notation "lWireRedProg'" => lWireRedProg C codec ℓ encT idOf kAEAD
local notation "slotSaltRedProg'" => slotSaltRedProg C codec ℓ encT idOf kAEAD kIdeal
local notation "slotWireRedProg'" => slotWireRedProg C codec ℓ encT idOf kAEAD kIdeal
local notation "slotSaltEncC'" => slotSaltEncC C codec ℓ encT idOf kAEAD kIdeal
local notation "slotSaltDecC'" => slotSaltDecC C codec ℓ encT idOf kAEAD kIdeal
local notation "slotSaltImpl'" => slotSaltImpl C codec ℓ encT idOf
local notation "slotSaltImplNF'" => slotSaltImplNF C codec ℓ encT idOf

theorem lSaltRedProg_eval (B : SlotAdv) :
    (lSaltRedProg').eval (fun _ => B) () = lSaltRed C codec ℓ encT idOf B := by
  have hsim := fun (b : Bool) =>
    simulateQ_run_enc (lSaltRedProg').impl
      (lSaltRedImpl (C := C) (codec := codec) (ℓ := ℓ) (encT := encT) (idOf := idOf) b)
      (fun c => (b, c)) (lSaltRedProg_step_eval b) B none
  have hsb : ∀ {Γ} (ρ : Env Γ),
      (sampleSaltBoolC C codec ℓ encT idOf kAEAD kIdeal).eval ρ =
        (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (unifSpec + MACScheme.prfSpec Salt32 DerivedMessageKeys) Bool) :=
    fun _ => saltRedIface_liftP ($ᵗ Bool)
  dsimp only [CostedReduction.eval, lSaltRed, StateT.run']
  simp only [lSaltRedProg, lSaltInitC, eval_bind, eval_ret, hsb, Expr.v0, Expr.eval, Env.get,
    bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  change (do let q ← (simulateQ (lSaltRedProg').impl B).run (b, none)
             (lSaltRedProg').finish.eval (.cons q.2 (.cons q.1 .nil))) = _
  rw [hsim b, bind_map_left, bind_map_left]
  exact bind_congr fun x => by
    simp [lSaltRedProg, lSaltFinishC, eqBoolE, Expr.v0, Expr.v1, Expr.eval, Env.get, Prod.map]
    cases b <;> cases x.1 <;> rfl

theorem lWireRedProg_eval (j q : ℕ) (B : SlotAdv)
    (hB : B.IsQueryBoundP (isGameQuery (G := OtSpec)) q) :
    (lWireRedProg' j q).eval (fun _ => B) () = lWireRed C codec ℓ encT idOf j B := by
  have hsim := simulateQ_run_enc_of_bound (lWireRedProg' j q).impl
    (wRedImpl (ℓ := ℓ) (encT := encT) (idOf := idOf) j) (encWireSt (Pt := Pt) (ℓ := ℓ))
    (fun t => t.isRight = true) q WireInv (lWireRedProg_step_eval j q)
    B q (isQueryBoundP_isRight_of_isGameQuery hB) ([], [], false, false) 0 ⟨le_rfl, fun _ => rfl⟩ (by omega)
  have hwb : ∀ {Γ} (ρ : Env Γ),
      (sampleWireBoolC C codec ℓ encT idOf kAEAD).eval ρ =
        (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (LibsignalWireOracleSpec ℓ) Bool) :=
    fun _ => wireRedIface_liftP ($ᵗ Bool)
  dsimp only [CostedReduction.eval, lWireRed]
  change (do let q_1 ← (simulateQ (lWireRedProg' j q).impl B).run (encWireSt (Pt := Pt) (ℓ := ℓ) ([], [], false, false))
             (lWireRedProg' j q).finish.eval (.cons q_1.2 (.cons q_1.1 .nil))) = _
  rw [hsim, bind_map_left]
  refine bind_congr fun ⟨b', st⟩ => ?_
  simp only [lWireRedProg, lWireFinishC, encWireSt, Prod.map, id_eq, eval_ite, eval_ret, orE_eval,
    Expr.v0, Expr.v1, Expr.eval, Env.get, hwb]
  by_cases hj : j = 0
  · subst hj; rfl
  · simp [hj]

theorem slotSaltEncC_eval (b : Bool) (q : ℕ) (st : SaltSlotSt Pt) (hst : st.table.length ≤ q)
    (a : SlotAD) (m : Plain ℓ) {Γ : List SWT} (ρ : Env Γ) :
    (slotSaltEncC' b q).eval (.cons (encSaltSlotSt ℓ st) (.cons (a, m) ρ)) =
      liftM (Prod.map id (encSaltSlotSt ℓ) <$> (slotSaltImpl' b (.inr (.inl ⟨a, m⟩))).run st) := by
  have hid : ∀ {Δ} (e : Expr (saltWireOps C codec ℓ encT idOf kAEAD) Δ (slotAdTy Pt ℓ)) (ρ' : Env Δ),
      (sampleSlotIdealC C codec ℓ encT idOf kAEAD kIdeal e).eval ρ' =
        (liftM (lIdeal C codec ℓ encT (e.eval ρ')) : OracleComp IdxSpec LCT) :=
    fun e ρ' => slotOtccaIface_liftP (lIdeal C codec ℓ encT (e.eval ρ'))
  cases hchal : st.chal with
  | some _ =>
    simp [slotSaltEncC, slotSaltImpl, encSaltSlotSt, Expr.v0, Expr.eval, Env.get, hchal,
      StateT.run_bind, StateT.run_get, StateT.run_pure, Prod.map]
  | none =>
    dsimp only [slotSaltEncC, slotSaltImpl, encSaltSlotSt]; rw [eval_ite]
    simp only [isSomeE_eval, Expr.v0, Expr.v1, Expr.eval, Env.get, hchal, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, eval_bind, eval_ret, saltOfE_eval,
      StateT.run_bind, StateT.run_get, pure_bind]
    rw [← hchal, slotKeyOfC_eval q a.2.2.salt st hst]
    simp only [map_eq_bind_pure_comp, Function.comp_def, monadLift_bind, monadLift_pure,
      bind_assoc, pure_bind]
    refine bind_congr fun _ => ?_
    cases b <;> (simp only [eval_ite, eval_bind, eval_ret, hid, encKE, Expr.v3, Expr.v4, Expr.eval,
      Env.get, encSaltSlotSt, Prod.map, id_eq, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_modify, StateT.run_lift, StateT.run_pure, pure_bind, bind_assoc, monadLift_bind,
      monadLift_pure]; try rfl)

theorem slotSaltDecC_false_eval (b : Bool) (q : ℕ) (st : SaltSlotSt Pt)
    (hst : st.table.length ≤ q) (a : SlotAD) (e : LCT) {Γ : List SWT} (ρ : Env Γ) :
    (slotSaltDecC' false b q).eval (.cons (encSaltSlotSt ℓ st) (.cons (a, e) ρ)) =
      liftM (Prod.map id (encSaltSlotSt ℓ) <$> (slotSaltImpl' b (.inr (.inr ⟨a, e⟩))).run st) :=
  slotSaltDecC_eval_gen false b q st hst a e ρ

theorem slotSaltDecC_true_eval (b : Bool) (q : ℕ) (st : SaltSlotSt Pt)
    (hst : st.table.length ≤ q) (a : SlotAD) (e : LCT) {Γ : List SWT} (ρ : Env Γ) :
    (slotSaltDecC' true b q).eval (.cons (encSaltSlotSt ℓ st) (.cons (a, e) ρ)) =
      liftM (Prod.map id (encSaltSlotSt ℓ) <$> (slotSaltImplNF' b (.inr (.inr ⟨a, e⟩))).run st) :=
  slotSaltDecC_eval_gen true b q st hst a e ρ

theorem slotSaltImpl_support_length (b : Bool) (t : (OtSpec).Domain) (st : SaltSlotSt Pt) :
    ∀ z ∈ support ((slotSaltImpl' b (.inr t)).run st), z.2.table.length ≤ st.table.length + 1 :=
  slotSaltImpl_support_length_gen false b t st

theorem slotSaltImplNF_support_length (b : Bool) (t : (OtSpec).Domain) (st : SaltSlotSt Pt) :
    ∀ z ∈ support ((slotSaltImplNF' b (.inr t)).run st), z.2.table.length ≤ st.table.length + 1 :=
  slotSaltImpl_support_length_gen true b t st

theorem slotSaltRedProg_eval (N k q : ℕ) (B : SlotAdv)
    (hB : B.IsQueryBoundP (isGameQuery (G := OtSpec)) q) :
    (slotSaltRedProg' N k q).eval (fun _ => B) () = slotSaltRed C codec ℓ encT idOf N k B := by
  have hsim := fun (K₀ : BitVec 256) (ks : List (BitVec 256)) =>
    slotRed_sim_helper (C := C) (codec := codec) (ℓ := ℓ) (encT := encT) (idOf := idOf)
      (kAEAD := kAEAD) (kIdeal := kIdeal) k q (encOSt (Pt := Pt) (ℓ := ℓ)) (encSaltSlotSt ℓ)
      (FSAEAD.Thm5.otImpl (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)) (slotSaltImpl' false)
      (otImplEncC C codec ℓ encT idOf kAEAD kIdeal) (otImplDecC C codec ℓ encT idOf kAEAD kIdeal)
      (slotSaltEncC' false q) (slotSaltDecC' false false q)
      (fun _ _ => True) (fun n st => st.table.length ≤ n)
      (fun _ => trivial) Nat.le_succ_of_le (fun _ _ _ _ _ _ => trivial)
      (fun t st n hst z hz => (slotSaltImpl_support_length C codec ℓ encT idOf false t st z hz).trans
        (Nat.add_le_add_right hst 1))
      (fun s _ _ => otImplEncC_eval s.key s.b s.chal)
      (fun s _ _ => otImplDecC_eval s.key s.b s.chal)
      (fun s hs hq => slotSaltEncC_eval C codec ℓ encT idOf kAEAD kIdeal false q s (by omega))
      (fun s hs hq => slotSaltDecC_false_eval C codec ℓ encT idOf kAEAD kIdeal false q s (by omega))
      B hB (FSAEAD.Thm5.initOStM false K₀ ks, fun _ => {}) ⟨fun _ => trivial, fun _ => le_rfl⟩
  have hsd : ∀ {Γ} (ρ : Env Γ),
      (sampleSlotSeedC C codec ℓ encT idOf kAEAD kIdeal).eval ρ =
        (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : OracleComp IdxSpec (BitVec 256)) :=
    fun _ => slotOtccaIface_liftP ($ᵗ (BitVec 256))
  have hinit : (slotSaltRedProg' N k q).init.eval (.cons () .nil) =
      (do let K₀ ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : OracleComp IdxSpec (BitVec 256))
          let ks ← (liftM (FSAEAD.Thm5.sampleKeys (MK := BitVec 256) N) : OracleComp IdxSpec (List (BitVec 256)))
          pure ((), Prod.map (encTbl (encOSt (Pt := Pt) (ℓ := ℓ))) (encTbl (encSaltSlotSt ℓ))
            (FSAEAD.Thm5.initOStM false K₀ ks, fun _ => {}))) := by
    simp only [slotSaltRedProg, slotSaltInitC, eval_bind, eval_iter, eval_ret,
      emptySaltSlotStE, Expr.v0, Expr.v1, Expr.eval, Env.get, hsd]
    refine bind_congr fun K₀ => ?_
    rw [iterM_populateOStTbl (Pt := Pt) (ℓ := ℓ) N 1 (fun _ => (K₀, (false, none))), bind_map_left]
    refine bind_congr fun ks => ?_
    dsimp only [Prod.map]; rw [populateOStTbl_initOStM (Pt := Pt) (ℓ := ℓ) K₀ ks]; rfl
  dsimp only [CostedReduction.eval, slotSaltRed]
  change (do let p ← (slotSaltRedProg' N k q).init.eval (.cons () .nil)
             let q_1 ← (simulateQ (slotSaltRedProg' N k q).impl B).run p.2
             (slotSaltRedProg' N k q).finish.eval (.cons q_1.2 (.cons q_1.1 .nil))) = _
  rw [hinit]; simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  refine bind_congr fun K₀ => bind_congr fun ks => ?_
  exact (congrArg (· >>= fun q_1 => pure q_1.1) (hsim K₀ ks)).trans (by rw [bind_map_left])

theorem slotWireRedProg_eval (k q : ℕ) (B : SlotAdv)
    (hB : B.IsQueryBoundP (isGameQuery (G := OtSpec)) q) :
    (slotWireRedProg' k q).eval (fun _ => B) () = slotWireRed C codec ℓ encT idOf k B := by
  have hsim := slotRed_sim_helper (C := C) (codec := codec) (ℓ := ℓ) (encT := encT) (idOf := idOf)
    (kAEAD := kAEAD) (kIdeal := kIdeal) k q (encSaltSlotSt ℓ) (encSaltSlotSt ℓ)
    (slotSaltImplNF' false) (slotSaltImpl' true)
    (slotSaltEncC' false q) (slotSaltDecC' true false q)
    (slotSaltEncC' true q) (slotSaltDecC' false true q)
    (fun n st => st.table.length ≤ n) (fun n st => st.table.length ≤ n)
    Nat.le_succ_of_le Nat.le_succ_of_le
    (fun t st n hst z hz => (slotSaltImplNF_support_length C codec ℓ encT idOf false t st z hz).trans
      (Nat.add_le_add_right hst 1))
    (fun t st n hst z hz => (slotSaltImpl_support_length C codec ℓ encT idOf true t st z hz).trans
      (Nat.add_le_add_right hst 1))
    (fun s hs hq => slotSaltEncC_eval C codec ℓ encT idOf kAEAD kIdeal false q s (by omega))
    (fun s hs hq => slotSaltDecC_true_eval C codec ℓ encT idOf kAEAD kIdeal false q s (by omega))
    (fun s hs hq => slotSaltEncC_eval C codec ℓ encT idOf kAEAD kIdeal true q s (by omega))
    (fun s hs hq => slotSaltDecC_false_eval C codec ℓ encT idOf kAEAD kIdeal true q s (by omega))
    B hB (fun _ => {}, fun _ => {}) ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  dsimp only [CostedReduction.eval, slotWireRed]
  change (do let q_1 ← (simulateQ (slotWireRedProg' k q).impl B).run
               (Prod.map (encTbl (encSaltSlotSt ℓ)) (encTbl (encSaltSlotSt ℓ)) (fun _ => {}, fun _ => {}))
             (slotWireRedProg' k q).finish.eval (.cons q_1.2 (.cons q_1.1 .nil))) = _
  refine (congrArg (· >>= fun q_1 => pure q_1.1) hsim).trans ?_
  rw [bind_map_left, map_eq_bind_pure_comp]; rfl

theorem slotWireRedProg_queries (k q : ℕ) (B : SlotAdv)
    (hB : B.IsQueryBoundP (isGameQuery (G := OtSpec)) q) :
    ((slotWireRedProg' k q).eval (fun _ => B) ()).IsQueryBoundP (isGameQuery (G := OtSpec)) q := by
  have h := CostedReduction.queryBound_eval (slotWireRedProg' k q)
    (isGameQuery (G := OtSpec)) (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
    (fun _ => by simp [Iface.withSamp, otccaIface, isGameQuery]) (fun _ => B) q (fun _ => hB) ()
  refine h.mono (le_of_eq ?_)
  simp [CostedReduction.totalQueries, slotWireRedProg, slotRedHandleC, slotRedEncC, slotRedDecC,
    slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotIdealC, sampleSlotMsgKeyC,
    querySlotEncC, querySlotDecC, Comp.queries]

end PublicTheorems

end CryptoGames.Ratchet.LibsignalInst.Costed
