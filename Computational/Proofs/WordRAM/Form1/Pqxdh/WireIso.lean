/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.SaltKey

/-!
# Native-to-DSL wire sections (`WireIso` + `BridgeCompatJ`) for all PQXDH interfaces (L5)

Untrusted, proofs only. Supplies:
1. `WireSec W T J`: right-inverse wire section inducing `domCodec`, `pairCodec`, `wireIso`,
   `bridgeCompat`, `reSamp`, and `pair_encode_split`.
2. Concrete `WireSec` instances onto all four trusted `HeadlineRAM` challenger wire specs.
3. Semantics- and cost-identical tag inclusions `pqPrimToAuthC`/`R2` and `pqSigDdhToAuthC`/`R`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec TargetWireBridge)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid pqAtomicSig PTag drKeyOfV pqPrimIface pqSigAndDdhIface
  handlerImpl runFuel)
open _root_.SignalPqxdh (PrimQuery primSpec PrimBaseSpec sigAndDdhSpec prfMsgKeysSpec
  prfHmacSpec effectiveHkdfSaltBytes)
open _root_.SignalPqxdh.Costed (msgKeysV msgKeysOfV FirstMsgPTag AuthPTag pqAuthPrimIface
  sigAndDdhOracle saltKeyEnc pqAuthSigAndDdhIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (saltKeyB_toList_some)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireBridge)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)

/-! ## 1. Generic weak wire section (`WireSec`) -/

section Generic

/-- A right-inverse wire section of a trusted wire spec `W` into a `ReductionDsl` interface `J`
over target `T`. Unlike `OpQuery.WireBij`, `ofQ_toQ` and `back_fwd` are not required. -/
structure WireSec {S : Sig} {ιW ιT : Type} (W : OracleSpec ιW) (T : OracleSpec ιT)
    (J : Iface S T) where
  toQ : (g : J.Tag) → (J.dom g).denote → W.Domain
  ofQ : W.Domain → (Σ g : J.Tag, (J.dom g).denote)
  toQ_ofQ : ∀ q : W.Domain, toQ (ofQ q).1 (ofQ q).2 = q
  ansFwd : (g : J.Tag) → (x : (J.dom g).denote) → (J.cod g).denote → W.Range (toQ g x)
  ansBack : (g : J.Tag) → (x : (J.dom g).denote) → W.Range (toQ g x) → (J.cod g).denote
  fwd_back : ∀ g x (a : W.Range (toQ g x)), ansFwd g x (ansBack g x a) = a

namespace WireSec

variable {S : Sig} {ιW ιT : Type} {W : OracleSpec ιW} {T : OracleSpec ιT} {J : Iface S T}

/-- Pull-back query `BitCodec` on `(wireSpec J).Domain`. -/
@[expose, reducible] def domCodec [BitCodec W.Domain] (B : WireSec W T J) :
    BitCodec (Σ g : J.Tag, (J.dom g).denote) where
  encode gx := BitCodec.encode (B.toQ gx.1 gx.2)
  decode bs := (BitCodec.decode (α := W.Domain) bs).map (fun p => (B.ofQ p.1, p.2))

/-- Answer transport along `toQ_ofQ`. -/
@[expose] def ansOfQ (B : WireSec W T J) (q : W.Domain) (a : W.Range q) :
    (J.cod (B.ofQ q).1).denote :=
  B.ansBack (B.ofQ q).1 (B.ofQ q).2 ((B.toQ_ofQ q).symm ▸ a)

/-- Pull-back query/answer pair `BitCodec` on `Σ q, (wireSpec J).Range q`. -/
@[expose, reducible] def pairCodec [BitCodec (Σ q : W.Domain, W.Range q)] (B : WireSec W T J) :
    BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q) where
  encode qa := BitCodec.encode
    (⟨B.toQ qa.1.1 qa.1.2, B.ansFwd qa.1.1 qa.1.2 qa.2⟩ : Σ q : W.Domain, W.Range q)
  decode bs := (BitCodec.decode (α := Σ q : W.Domain, W.Range q) bs).map
    (fun p => (⟨B.ofQ p.1.1, B.ansOfQ p.1.1 p.1.2⟩, p.2))

/-- `WireTransport.WireIso` induced by a `WireSec` under its pull-back codecs. -/
@[expose] def wireIso [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : WireSec W T J) :
    @WireIso _ _ (wireSpec J) W B.domCodec B.pairCodec _ _ :=
  @WireIso.mk _ _ (wireSpec J) W B.domCodec B.pairCodec _ _
    (fun q => B.toQ q.1 q.2)
    (fun q a => B.ansBack q.1 q.2 a)
    (fun bs => by
      show _ = Option.map _ (Option.map _ _)
      rw [Option.map_map]
      rcases BitCodec.decode (α := W.Domain) bs with _ | ⟨q, rest⟩
      · rfl
      · simp [B.toQ_ofQ])
    (fun _ => rfl)
    (fun q a => by
      show _ = BitCodec.encode (⟨B.toQ q.1 q.2, B.ansFwd q.1 q.2 (B.ansBack q.1 q.2 a)⟩ :
        Σ q : W.Domain, W.Range q)
      rw [B.fwd_back])

theorem bridgeCompat [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : WireSec W T J) (b' : TargetWireBridge W T)
    (hU : ∀ u, b'.fwdUnif u = J.fwdU u)
    (hC : ∀ g x, B.ansBack g x <$> b'.fwdChal (B.toQ g x) =
      J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _)) :
    @BridgeCompatJ _ _ _ J B.domCodec B.pairCodec _ _ _ _ B.wireIso b' := by
  rintro (u | ⟨g, x⟩)
  · simp [WireIso.impl, TargetWireBridge.toQueryImpl, wireBridge, hU]
  · simp only [WireIso.impl, simulateQ_map, wireBridge]
    refine Eq.trans ?_ (hC g x)
    simp [TargetWireBridge.toQueryImpl]; rfl

/-- Re-implementing samplers (`reSampI J f`) preserves `WireSec` definitionally. -/
@[expose] def reSamp (B : WireSec W T J) (f : SampFn J) : WireSec W T (reSampI J f) where
  toQ := B.toQ
  ofQ := B.ofQ
  toQ_ofQ := B.toQ_ofQ
  ansFwd := B.ansFwd
  ansBack := B.ansBack
  fwd_back := B.fwd_back

theorem reSamp_bridgeCompat [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : WireSec W T J) (f : SampFn J) {b' : TargetWireBridge W T}
    (h : @BridgeCompatJ _ _ _ J B.domCodec B.pairCodec _ _ _ _ B.wireIso b') :
    @BridgeCompatJ _ _ _ (reSampI J f) (B.reSamp f).domCodec (B.reSamp f).pairCodec _ _ _ _
      (B.reSamp f).wireIso b' := by
  rintro (u | ⟨g, x⟩) <;> [exact h (.inl u); exact h (.inr ⟨g, x⟩)]

/-- Prefix-split helper for `QueryGN` under `B.domCodec` and `B.pairCodec`. -/
theorem pair_encode_split [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : WireSec W T J) (ansEnc : (q : W.Domain) → W.Range q → List Bool)
    (hW : ∀ q a, BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
      BitCodec.encode q ++ ansEnc q a)
    (g : J.Tag) (x : (J.dom g).denote) (y : (J.cod g).denote) :
    @BitCodec.encode _ B.pairCodec ⟨⟨g, x⟩, y⟩ =
      @BitCodec.encode _ B.domCodec ⟨g, x⟩ ++ ansEnc (B.toQ g x) (B.ansFwd g x y) :=
  hW (B.toQ g x) (B.ansFwd g x y)

end WireSec

end Generic

/-! ## 2. Concrete `WireSec` instances for all four PQXDH challenger wires -/

section PqxdhWires

/-- Canonical right-inverse section `PrimQuery → Σ t : AuthPTag, t.dom.denote` (`m := 1`). -/
@[expose] def authPTagOfPrim : PrimQuery → Σ t : AuthPTag, t.dom.denote
  | .x25519 sk pk => ⟨.inl .x25519, (sk, pk)⟩
  | .x25519Base sk => ⟨.inl .x25519Base, sk⟩
  | .isCanonical pk => ⟨.inl .isCanonical, pk⟩
  | .pow8 pk => ⟨.inl .pow8, pk⟩
  | .sigPkGen sk => ⟨.inl .sigPkGen, sk⟩
  | .sigSign sk m r => ⟨.inl (.sigSign 1), (sk, m, r)⟩
  | .sigVerify pk m sg => ⟨.inl (.sigVerify 1), (pk, m, sg)⟩
  | .kemKeyGen seed => ⟨.inl .kemKeyGen, seed⟩
  | .kemEncaps pk r => ⟨.inl .kemEncaps, (pk, r)⟩
  | .kemDecaps sk ct => ⟨.inl .kemDecaps, (sk, ct)⟩
  | .hkdfDerive96 ikm => ⟨.inl (.hkdfDerive96 1), ikm⟩
  | .rootCreateChain rk dh => ⟨.inr .rootCreateChain, (rk, dh)⟩
  | .chainKdfSeed ck => ⟨.inr .chainKdfSeed, ck⟩
  | .chainKdfNext ck => ⟨.inr .chainKdfNext, ck⟩
  | .spqrInitSend p r => ⟨.inr (.spqrInitSend 1 1), (p, r)⟩
  | .spqrInitRecv p m => ⟨.inr (.spqrInitRecv 1 1), (p, m)⟩
  | .deriveMsgKeys k s => ⟨.inr (.deriveMsgKeys 1), (k, s)⟩
  | .aeadEnc mk ad pt => ⟨.inr (.aeadEnc 1 1 1), (msgKeysV mk, ad, pt)⟩
  | .aeadDec mk ad ct => ⟨.inr (.aeadDec 1 1 1), (msgKeysV mk, ad, ct)⟩

theorem authPTag_enc_ofPrim (q : PrimQuery) :
    (authPTagOfPrim q).1.enc (authPTagOfPrim q).2 = q := by
  cases q with
  | aeadEnc mk _ _ | aeadDec mk _ _ => cases mk; rfl
  | _ => rfl

/-- Forward answer inverse of `PTag.dec` (definitionally matching `PqAnsBridge.ptagAnsFwd`). -/
@[expose] def ptagAnsFwd :
    (t : PTag) → (x : (t.dom (ℓ := 0) (Pt := Empty)).denote) →
      (t.cod (ℓ := 0) (Pt := Empty)).denote → primSpec (t.enc (ℓ := 0) (Pt := Empty) x)
  | .x25519, _, r => r
  | .x25519Base, _, r => r
  | .isCanonical, _, r => r
  | .pow8, _, r => r
  | .sigPkGen, _, r => r
  | .sigSign _, _, r => r
  | .sigVerify _, _, r => r
  | .kemKeyGen, _, r => r
  | .kemEncaps, _, r => r
  | .kemDecaps, _, r => r
  | .hkdfDerive96 _, _, r => drKeyOfV r

/-- Forward answer inverse of `FirstMsgPTag.dec` (definitionally matching
`PqAnsBridge.fmTagAnsFwd`). -/
@[expose] def fmTagAnsFwd :
    (t : FirstMsgPTag) → (x : t.dom.denote) → t.cod.denote → primSpec (t.enc x)
  | .rootCreateChain, _, r => r
  | .chainKdfSeed, _, r => r
  | .chainKdfNext, _, r => r
  | .spqrInitSend _ _, _, r => r
  | .spqrInitRecv _ _, _, r => r
  | .deriveMsgKeys _, _, r => msgKeysOfV r
  | .aeadEnc _ _ _, _, r => r
  | .aeadDec _ _ _, _, r => r

/-- Forward answer inverse of `AuthPTag.dec`. -/
@[expose] def authPTagAnsFwd :
    (t : AuthPTag) → (x : t.dom.denote) → t.cod.denote → primSpec (t.enc x)
  | .inl t => ptagAnsFwd t
  | .inr t => fmTagAnsFwd t

theorem authPTag_fwd_back (t : AuthPTag) (x : t.dom.denote) (a : primSpec (t.enc x)) :
    authPTagAnsFwd t x (t.dec x a) = a := by
  rcases t with t | t <;> cases t <;> rfl

/-- 1. `pqAuthPrimIface` ↔ `primSpec`. -/
@[expose] def pqAuthPrimWireSec : WireSec primSpec PrimBaseSpec pqAuthPrimIface where
  toQ := AuthPTag.enc
  ofQ := authPTagOfPrim
  toQ_ofQ := authPTag_enc_ofPrim
  ansFwd := authPTagAnsFwd
  ansBack := AuthPTag.dec
  fwd_back := authPTag_fwd_back

/-- 2. `pqAuthSigAndDdhIface` ↔ `primSpec + sigAndDdhSpec`. -/
@[expose] def pqAuthSigDdhWireSec :
    WireSec (primSpec + sigAndDdhSpec) (PrimBaseSpec + sigAndDdhSpec) pqAuthSigAndDdhIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr (.inl _), msg => .inr (.inl (.sign msg))
    | .inr (.inr ()), x => .inr (.inr x)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrim q).1, (authPTagOfPrim q).2⟩
    | .inr (.inl (.sign msg)) => ⟨.inr (.inl 1), msg⟩
    | .inr (.inr x) => ⟨.inr (.inr ()), x⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrim q)
    | .inr (.inl (.sign _)) | .inr (.inr _) => rfl
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr (.inl _), _, y | .inr (.inr ()), _, y => y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr (.inl _), _, a | .inr (.inr ()), _, a => a
  fwd_back
    | .inl t, x, a => authPTag_fwd_back t x a
    | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl

/-- Right inverse of `effectiveHkdfSaltBytes` on 32-byte vectors (`some v.toList`). -/
theorem effectiveHkdfSaltBytes_some_toList (v : List.Vector UInt8 32) :
    effectiveHkdfSaltBytes (some v.toList) = v := by
  apply List.Vector.toList_injective
  have hv : v.toList.length ≤ 32 := by rw [v.toList_length]
  rw [saltKeyB_toList_some hv, v.toList_length]; simp

/-- 3. `pqPrfMkIface` ↔ `primSpec + prfMsgKeysSpec`. -/
@[expose] def pqPrfMkWireSec :
    WireSec (primSpec + prfMsgKeysSpec) (PrimBaseSpec + prfMsgKeysSpec) pqPrfMkIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr _, salt? => .inr (saltKeyEnc salt?)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrim q).1, (authPTagOfPrim q).2⟩
    | .inr (.derive v) => ⟨.inr (32 : ℕ+), some v.toList⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrim q)
    | .inr (.derive v) => by
        show Sum.inr (SignalPqxdh.PrfMsgKeysQuery.derive (effectiveHkdfSaltBytes (some v.toList))) = _
        rw [effectiveHkdfSaltBytes_some_toList]
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr _, _, y => msgKeysOfV y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr _, _, a => msgKeysV a
  fwd_back
    | .inl t, x, a => authPTag_fwd_back t x a
    | .inr _, _, a => by cases a; rfl

/-- 4. `pqPrfHmacIface` ↔ `primSpec + prfHmacSpec`. -/
@[expose] def pqPrfHmacWireSec :
    WireSec (primSpec + prfHmacSpec) (PrimBaseSpec + prfHmacSpec) pqPrfHmacIface where
  toQ
    | .inl t, x => .inl (t.enc x)
    | .inr _, msg => .inr (.eval msg)
  ofQ
    | .inl q => ⟨.inl (authPTagOfPrim q).1, (authPTagOfPrim q).2⟩
    | .inr (.eval msg) => ⟨.inr (1 : ℕ+), msg⟩
  toQ_ofQ
    | .inl q => congrArg Sum.inl (authPTag_enc_ofPrim q)
    | .inr (.eval _) => rfl
  ansFwd
    | .inl t, x, y => authPTagAnsFwd t x y
    | .inr _, _, y => y
  ansBack
    | .inl t, x, a => t.dec x a
    | .inr _, _, a => a
  fwd_back
    | .inl t, x, a => authPTag_fwd_back t x a
    | .inr _, _, _ => rfl

end PqxdhWires

/-! ## 3. Tag-inclusion lifts (`KeyInd` 11-prim → `Auth` 19-prim interfaces) -/

section TagLift

variable {O : Ops pqAtomicSig} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}

/-- Embed a `Comp` over `pqPrimIface` (`PTag`) into `pqAuthPrimIface` (`PTag ⊕ FirstMsgPTag`). -/
@[expose] def pqPrimToAuthC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp O pqPrimIface Γ t → Comp O pqAuthPrimIface Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (pqPrimToAuthC c) (pqPrimToAuthC k)
  | _, _, .ite b c d => .ite b (pqPrimToAuthC c) (pqPrimToAuthC d)
  | _, _, .caseOpt e n s => .caseOpt e (pqPrimToAuthC n) (pqPrimToAuthC s)
  | _, _, .caseSum e l r => .caseSum e (pqPrimToAuthC l) (pqPrimToAuthC r)
  | _, _, .sample s e => .sample (I := pqAuthPrimIface) s e
  | _, _, .query g e => .query (I := pqAuthPrimIface) (.inl g) e
  | _, _, .iter n e body => .iter n e (pqPrimToAuthC body)
  | _, _, .findM K l p => .findM K l (pqPrimToAuthC p)
  | _, _, .anyM K l p => .anyM K l (pqPrimToAuthC p)
  | _, _, .mapM K l f => .mapM K l (pqPrimToAuthC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (pqPrimToAuthC p) mk
  | _, _, .foldM K l z f => .foldM K l z (pqPrimToAuthC f)

private theorem pqPrimToAuthC_eval {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp O pqPrimIface Γ t) (ρ : Env Γ) : (pqPrimToAuthC c).eval ρ = c.eval ρ := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp [pqPrimToAuthC, Comp.eval, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [pqPrimToAuthC, Comp.eval]; split <;> [exact ih1 _; exact ih2 _]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [pqPrimToAuthC, Comp.eval]; congr 1; funext x; exact ih (.cons x ρ)
  | foldM _ _ _ _ ih =>
    simp only [pqPrimToAuthC, Comp.eval]; congr 1; funext x acc; exact ih (.cons x (.cons acc ρ))

@[simp] theorem pqPrimToAuthC_cost {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp O pqPrimIface Γ t) : (pqPrimToAuthC c).cost = c.cost := by
  induction c <;> simp_all [pqPrimToAuthC, Comp.cost, AuthPTag.qCost]

/-- Embed a two-stage `pqPrimIface` reduction into `pqAuthPrimIface`. -/
@[expose] def pqPrimToAuthR2
    (R : TwoStageCostedReduction O pqPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out where
  σ := R.σ
  π := R.π
  init := pqPrimToAuthC R.init
  handlePre := pqPrimToAuthC R.handlePre
  chDone := pqPrimToAuthC R.chDone
  resume := pqPrimToAuthC R.resume
  handlePost := pqPrimToAuthC R.handlePost
  finish := pqPrimToAuthC R.finish

private theorem pqPrimToAuthR2_run1
    (R : TwoStageCostedReduction O pqPrimIface G Cd rIn aIn aOut ch rIn2 out)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (s : R.σ.denote) :
    (pqPrimToAuthR2 R).run1 dflt oa fuel s = R.run1 dflt oa fuel s := by
  induction oa using OracleComp.inductionOn generalizing fuel s with
  | pure _ => rfl
  | query_bind t k ih =>
    rcases t with n | t
    · simp only [TwoStageCostedReduction.run1, construct_query_bind]
      exact bind_congr fun u => ih u fuel s
    · cases fuel with
      | zero => rfl
      | succ fuel =>
        unfold TwoStageCostedReduction.run1
        rw [construct_query_bind, construct_query_bind]
        dsimp only [pqPrimToAuthR2]; rw [pqPrimToAuthC_eval]
        refine bind_congr fun r => ?_
        rcases r with ⟨v, s'⟩ | ⟨_, _, _⟩ <;> [exact ih (Cd.rdec t v) fuel s'; rfl]

@[simp] theorem pqPrimToAuthR2_eval1
    (R : TwoStageCostedReduction O pqPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    (pqPrimToAuthR2 R).eval1 Adv x fuel dflt = R.eval1 Adv x fuel dflt := by
  unfold TwoStageCostedReduction.eval1; dsimp only [pqPrimToAuthR2]; rw [pqPrimToAuthC_eval]
  refine bind_congr fun p => ?_
  have hr := pqPrimToAuthR2_run1 R dflt (Adv p.1) fuel p.2
  dsimp only [pqPrimToAuthR2] at hr; rw [hr]
  refine bind_congr fun m => ?_
  rcases m with ⟨b, s'⟩ | ⟨_, _, _, _, _⟩ <;> [simp only [pqPrimToAuthC_eval]; rfl]

@[simp] theorem pqPrimToAuthR2_eval2
    (R : TwoStageCostedReduction O pqPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    (pqPrimToAuthR2 R).eval2 m y fuel dflt = R.eval2 m y fuel dflt := by
  unfold TwoStageCostedReduction.eval2; dsimp only [pqPrimToAuthR2]
  rcases m with ⟨b, s⟩ | ⟨t, c, p, s, k⟩
  · simp only [pure_bind, pqPrimToAuthC_eval]
  · dsimp only; rw [pqPrimToAuthC_eval]
    have hrf : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (n : ℕ) (st : R.σ.denote),
        runFuel (C := Cd) (pqPrimToAuthC R.handlePost) dflt oa n st =
          runFuel (C := Cd) R.handlePost dflt oa n st := by
      intro oa; induction oa using OracleComp.inductionOn with
      | pure _ => intros; rfl
      | query_bind q' k' ih =>
        intro n st; rcases q' with u | q'
        · unfold runFuel; rw [construct_query_bind, construct_query_bind]
          exact bind_congr fun v => ih v n st
        · cases n with
          | zero => rfl
          | succ n =>
            unfold runFuel; rw [construct_query_bind, construct_query_bind]; dsimp only
            rw [pqPrimToAuthC_eval]; exact bind_congr fun r => ih (Cd.rdec q' r.1) n r.2
    refine bind_congr fun q => ?_
    rw [hrf]; exact bind_congr fun _ => pqPrimToAuthC_eval R.finish _

@[simp] theorem pqPrimToAuthR2_totalCost
    (R : TwoStageCostedReduction O pqPrimIface G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (pqPrimToAuthR2 R).totalCost q = R.totalCost q := by
  simp [TwoStageCostedReduction.totalCost, pqPrimToAuthR2]

/-- Embed a query node over `pqSigAndDdhIface` into `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhQueryToAuth {Γ : List (Ty pqAtomicSig)} :
    (g : PTag ⊕ (ℕ+ ⊕ Unit)) → ReductionDsl.Expr O Γ (pqSigAndDdhIface.dom g) →
      Comp O pqAuthSigAndDdhIface Γ (pqSigAndDdhIface.cod g)
  | Sum.inl t, e => .query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl t)) e
  | Sum.inr (Sum.inl m), e => .query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inl m)) e
  | Sum.inr (Sum.inr ()), e => .query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inr ())) e

/-- Embed a `Comp` over `pqSigAndDdhIface` into `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhToAuthC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp O pqSigAndDdhIface Γ t → Comp O pqAuthSigAndDdhIface Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (pqSigDdhToAuthC c) (pqSigDdhToAuthC k)
  | _, _, .ite b c d => .ite b (pqSigDdhToAuthC c) (pqSigDdhToAuthC d)
  | _, _, .caseOpt e n s => .caseOpt e (pqSigDdhToAuthC n) (pqSigDdhToAuthC s)
  | _, _, .caseSum e l r => .caseSum e (pqSigDdhToAuthC l) (pqSigDdhToAuthC r)
  | _, _, .sample s e => .sample (I := pqAuthSigAndDdhIface) s e
  | _, _, .query g e => pqSigDdhQueryToAuth g e
  | _, _, .iter n e body => .iter n e (pqSigDdhToAuthC body)
  | _, _, .findM K l p => .findM K l (pqSigDdhToAuthC p)
  | _, _, .anyM K l p => .anyM K l (pqSigDdhToAuthC p)
  | _, _, .mapM K l f => .mapM K l (pqSigDdhToAuthC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (pqSigDdhToAuthC p) mk
  | _, _, .foldM K l z f => .foldM K l z (pqSigDdhToAuthC f)

private theorem pqSigDdhToAuthC_eval {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp O pqSigAndDdhIface Γ t) (ρ : Env Γ) : (pqSigDdhToAuthC c).eval ρ = c.eval ρ := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with _ | (_ | ⟨⟩) <;> rfl
  | bind _ _ ih1 ih2 =>
    simp only [pqSigDdhToAuthC, Comp.eval, ih1]; exact bind_congr fun x => ih2 (.cons x ρ)
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [pqSigDdhToAuthC, Comp.eval]; split <;> [exact ih1 _; exact ih2 _]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [pqSigDdhToAuthC, Comp.eval]; congr 1; funext x; exact ih (.cons x ρ)
  | foldM _ _ _ _ ih =>
    simp only [pqSigDdhToAuthC, Comp.eval]; congr 1; funext x acc; exact ih (.cons x (.cons acc ρ))

@[simp] theorem pqSigDdhToAuthC_cost {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp O pqSigAndDdhIface Γ t) : (pqSigDdhToAuthC c).cost = c.cost := by
  induction c with
  | query g _ =>
    rcases g with _ | (_ | ⟨⟩) <;>
      simp [pqSigDdhToAuthC, pqSigDdhQueryToAuth, Comp.cost, AuthPTag.qCost, sigAndDdhOracle]
  | _ => simp_all [pqSigDdhToAuthC, Comp.cost]

/-- Embed a single-stage `pqSigAndDdhIface` reduction into `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhToAuthR
    (R : CostedReduction O pqSigAndDdhIface G Cd rIn aIn aOut out) :
    CostedReduction O pqAuthSigAndDdhIface G Cd rIn aIn aOut out where
  σ := R.σ
  init := pqSigDdhToAuthC R.init
  handle := pqSigDdhToAuthC R.handle
  finish := pqSigDdhToAuthC R.finish

@[simp] theorem pqSigDdhToAuthR_eval
    (R : CostedReduction O pqSigAndDdhIface G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (pqSigDdhToAuthR R).eval Adv x = R.eval Adv x := by
  unfold CostedReduction.eval CostedReduction.impl; dsimp only [pqSigDdhToAuthR]
  have hh : handlerImpl (C := Cd) (pqSigDdhToAuthC R.handle) = handlerImpl (C := Cd) R.handle := by
    funext q; rcases q with u | t
    · rfl
    · apply StateT.ext; intro s; simp only [handlerImpl, pqSigDdhToAuthC_eval]; rfl
  rw [pqSigDdhToAuthC_eval, hh]
  exact bind_congr fun p => bind_congr fun _ => pqSigDdhToAuthC_eval R.finish _

end TagLift

end Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso
