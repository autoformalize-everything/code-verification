/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import natFieldsFit/dslMaps/v1SessionRedsHaltedClamped appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AllGameQueries appears in public signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForge
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicSoundness
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedHalt

/-!
# Shared `AllGameQueries` Combinators & Parametric Preservation for FS / SM Self-Reductions
**Not trusted.** Provides shared `AllGameQueries` / `AllQueriesAndPost` / `noQueryB` combinators
and parametric preservation theorems for `pubRed`, `slotSaltRed`, `slotWireRed`, `fig8.challSim`,
`fig8.privRedB`, and `challSimDF`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (pubRed pubRedImpl)
open CryptoGames.LibsignalSM (Fig8Adv lBlank)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lPubOf)
open CryptoGames.Ratchet.LibsignalInst.Costed (otImplDecC otImplEncC querySlotDecC querySlotEncC
  sampleSlotIdealC sampleSlotMsgKeyC sampleSlotSeedC slotKeyOfC slotRedDecC slotRedEncC
  slotRedHandleC slotSaltDecC slotSaltEncC slotSaltInitC slotSaltRedProg)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoGames.SM.Construction (Header)
open CryptoGames.SM.Construction.DeliverForge (challSimDF'Paper simChallDF'Paper simCoinsDF
  simCorrDFPaper simDeliverDF simDeliverForgeDF simImplDF'Paper simInjectDF simOraclesDF'Paper
  simTransmitDF'Paper)
open CryptoGames.SM.Thm1 (Mirror challSim)
open CryptoGames.SM.ThmB (privRedB)
open CryptoVerification.E2E (Fig8AdvDF SlotAdv idsOf ratchetFsAdapterBudgetN
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedRaw_fig8 v1SessionRedsPaper_challSimDF_eval)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SlotG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv LCt evalTwoStage1 pubToAD)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open MainSecurity (RAMWidthOK ramTime ramTimeK)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty UniformSamplerTag Var anyML atomicSig consumeFirstML fig8PubAdV
  fig8SmCodec fig8SmCodecDF findML foldML fsaeadPubCodec fsaeadRatchetCodec handlerImpl iterM lctV
  lpubT lpubV mapML runFuel slotAdOfV slotAdV slotOtccaCodec slotOtccaTargetIface wireSaltCtOfV
  wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsSlotSaltRedAtomic
  fsSlotWireRedAtomic slotSwMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1
  compilePureComp compilePureExpr fig8PubAdOfV_fig8PubAdV mapPureCtx mapPureVar
  wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec sampleIdealComp
  sampleMsgKeyComp sampleU64Comp)
open Computational.Proofs.ReductionDsl.FsAtomicSoundness (fsPubRedAtomic_eval_eq)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed mapTy)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic compileSmDFAtomic fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesEval (fig8RedsInst_challSim_eval
  fig8RedsInst_privRedB_eval)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)

namespace Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-! ## 1. `RAMWidthOK` arithmetic & `fig8Sm` `.nat`-leaf lemmas -/

/-- `RAMWidthOK w T n` implies `T < 2 ^ w`. -/
theorem lt_two_pow_of_ramWidthOK {w T n : ℕ} (hW : RAMWidthOK w T n) : T < 2 ^ w := by
  unfold RAMWidthOK at hW
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2)
    (by omega : Nat.log 2 ((T + n + 1) * (w + 1)) < w)
  have hle : T + n + 1 ≤ (T + n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  omega

/-- Under `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, `fsQ q + maxForwardJumps + 2 < 2 ^ w`. -/
theorem fsSlotBound_lt_two_pow_of_ramWidthOK {ℓ w n qep q : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    fsQ q + maxForwardJumps + 2 < 2 ^ w := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hAdap : 2 ^ 24 * (q + 3) ≤ ratchetFsAdapterBudgetN (q + 2) (qep + 1) := by
    unfold ratchetFsAdapterBudgetN; omega
  have hTime : ratchetFsAdapterBudgetN (q + 2) (qep + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK; omega
  have hFsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hMj : maxForwardJumps = 25000 := rfl; omega
private theorem natLeavesFit_lpubT {ℓ w : ℕ} {Pt : Type} (p : LibsignalMsgPublicPart) :
    Ty.NatLeavesFit w (lpubT (ℓ := ℓ) (Pt := Pt)) (lpubV p) := by
  dsimp only [lpubT, lpubV, Ty.NatLeavesFit]
  refine ⟨trivial, trivial, trivial, ?_⟩; cases p.addrs <;> trivial
theorem natFieldsFit_fig8Sm_tr {ℓ w : ℕ} {Pt : Type} (p : Party)
    (pm : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inl (p, pm, r))))) :=
  ⟨trivial, ⟨natLeavesFit_lpubT pm.1, trivial⟩, by cases r <;> trivial⟩
theorem natFieldsFit_fig8Sm_ch {ℓ w : ℕ} {Pt : Type} (p : Party)
    (pm0 pm1 : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc
      (.inl (.inl (.inl (.inr (p, pm0, pm1, r))))) :=
  ⟨trivial, ⟨natLeavesFit_lpubT pm0.1, trivial⟩, ⟨natLeavesFit_lpubT pm1.1, trivial⟩,
    by cases r <;> trivial⟩
theorem natFieldsFit_fig8SmDF_tr {ℓ w : ℕ} {Pt : Type} (p : Party)
    (pm : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc
      (.inl (.inl (.inl (.inl (.inl (p, pm, r)))))) := natFieldsFit_fig8Sm_tr p pm r

/-! ## 2. Generic `AllGameQueries`, `AllQueriesAndPost`, and `noQueryB` combinators -/
section AllGameQueriesCombinators
section OracleComb
variable {κ α β : Type} {G : OracleSpec κ}
theorem allGameQueries_bind_support {P : G.Domain → Prop}
    {x : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hx : AllGameQueries P x) (hk : ∀ a ∈ support x, AllGameQueries P (k a)) :
    AllGameQueries P (x >>= k) := by
  induction x using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a (by simp)
  | query_bind qy _ ih =>
    rcases qy with _ | _ <;> simp only [AllGameQueries, bind_assoc, construct_query_bind] at hx ih ⊢
    · exact fun v => ih v (hx v) fun a ha =>
        hk a (by rw [mem_support_bind_iff]; exact ⟨v, mem_support_query _ v, ha⟩)
    · exact ⟨hx.1, fun v => ih v (hx.2 v) fun a ha =>
        hk a (by rw [mem_support_bind_iff]; exact ⟨v, mem_support_query _ v, ha⟩)⟩
theorem allGameQueries_bind {P : G.Domain → Prop}
    {x : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hx : AllGameQueries P x) (hk : ∀ a, AllGameQueries P (k a)) :
    AllGameQueries P (x >>= k) := allGameQueries_bind_support hx fun a _ => hk a
theorem allGameQueries_map {P : G.Domain → Prop}
    (f : α → β) {oa : OracleComp (unifSpec + G) α} (h : AllGameQueries P oa) :
    AllGameQueries P (f <$> oa) := by
  rw [map_eq_bind_pure_comp]; exact allGameQueries_bind h fun _ => trivial
theorem allGameQueries_mono {P Q : G.Domain → Prop} (hPQ : ∀ t, P t → Q t)
    {oa : OracleComp (unifSpec + G) α} (h : AllGameQueries P oa) : AllGameQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih =>
    rcases qy with _ | t
    · exact fun v => ih v (h v)
    · exact ⟨hPQ t h.1, fun v => ih v (h.2 v)⟩
theorem allGameQueries_and {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α} :
    AllGameQueries (fun t => P t ∧ Q t) oa ↔ AllGameQueries P oa ∧ AllGameQueries Q oa := by
  refine ⟨fun h => ⟨allGameQueries_mono (fun _ hpq => hpq.1) h,
    allGameQueries_mono (fun _ hpq => hpq.2) h⟩, ?_⟩
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind qy _ ih =>
    rcases qy with _ | _
    · exact fun ⟨hP, hQ⟩ v => ih v ⟨hP v, hQ v⟩
    · exact fun ⟨hP, hQ⟩ => ⟨⟨hP.1, hQ.1⟩, fun v => ih v ⟨hP.2 v, hQ.2 v⟩⟩
theorem allGameQueries_true (oa : OracleComp (unifSpec + G) α) : AllGameQueries (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih => rcases qy with _ | _ <;> [exact ih; exact ⟨trivial, ih⟩]
theorem allGameQueries_coin {P : G.Domain → Prop} (n : ℕ) :
    AllGameQueries P (query (spec := unifSpec + G) (.inl n)) := by
  change AllGameQueries P (liftM ((unifSpec + G).query (.inl n)))
  rw [← bind_pure (liftM ((unifSpec + G).query (.inl n)))]; exact fun _ => trivial
theorem allGameQueries_query_inr {P : G.Domain → Prop} (t : G.Domain) (ht : P t) :
    AllGameQueries P (query (spec := unifSpec + G) (.inr t)) := by
  change AllGameQueries P (liftM ((unifSpec + G).query (.inr t)))
  rw [← bind_pure (liftM ((unifSpec + G).query (.inr t)))]; exact ⟨ht, fun _ => trivial⟩
theorem allGameQueries_map_query_inr {P : G.Domain → Prop} (t : G.Domain)
    (f : G.Range t → β) (ht : P t) :
    AllGameQueries P (f <$> (liftM ((unifSpec + G).query (.inr t)) : OracleComp (unifSpec + G) _)) :=
  allGameQueries_map f (allGameQueries_query_inr t ht)
theorem allGameQueries_liftP {S : Sig} {I : Iface S (unifSpec + G)}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    (P : G.Domain → Prop) (p : ProbComp α) : AllGameQueries P (I.liftP p) := by
  unfold Iface.liftP
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind n _ ih =>
    rw [simulateQ_query_bind]
    exact allGameQueries_bind (by simpa [hfwd n] using allGameQueries_coin (G := G) (P := P) n) ih
private theorem allGameQueries_probComp_liftM (P : G.Domain → Prop) (p : ProbComp α) :
    AllGameQueries P (liftM p : OracleComp (unifSpec + G) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind n mx ih =>
    change AllGameQueries P
      (query (spec := unifSpec + G) (.inl n) >>= fun u => (liftM (mx u) : OracleComp (unifSpec + G) α))
    exact allGameQueries_bind (allGameQueries_coin n) ih

/-- Combined game-query predicate `P` and support postcondition `Q` on `oa`. -/
@[expose] def AllQueriesAndPost (P : G.Domain → Prop) (Q : α → Prop)
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  AllGameQueries P oa ∧ ∀ a ∈ support oa, Q a
theorem allQueriesAndPost_pure {P : G.Domain → Prop} {Q : α → Prop} {a : α} (hq : Q a) :
    AllQueriesAndPost P Q (pure a) := ⟨trivial, fun _ hx => (eq_of_mem_support_pure a hx) ▸ hq⟩
theorem allQueriesAndPost_bind {P : G.Domain → Prop} {R : α → Prop} {Q : β → Prop}
    {x : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hx : AllQueriesAndPost P R x) (hk : ∀ a, R a → AllQueriesAndPost P Q (k a)) :
    AllQueriesAndPost P Q (x >>= k) :=
  ⟨allGameQueries_bind_support hx.1 fun a ha => (hk a (hx.2 a ha)).1, fun b hb => by
    obtain ⟨a, ha, hb'⟩ := mem_support_bind_peel x k hb; exact (hk a (hx.2 a ha)).2 b hb'⟩
theorem allQueriesAndPost_bind_of_queries {P : G.Domain → Prop} {Q : β → Prop}
    {x : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hx : AllGameQueries P x) (hk : ∀ a, AllQueriesAndPost P Q (k a)) :
    AllQueriesAndPost P Q (x >>= k) :=
  allQueriesAndPost_bind ⟨hx, fun _ _ => trivial⟩ fun a _ => hk a
theorem allQueriesAndPost_map {P : G.Domain → Prop} {Q : β → Prop} (f : α → β)
    {x : OracleComp (unifSpec + G) α} (hx : AllQueriesAndPost P (fun a => Q (f a)) x) :
    AllQueriesAndPost P Q (f <$> x) := by
  rw [map_eq_bind_pure_comp]; exact allQueriesAndPost_bind hx fun _ ha => allQueriesAndPost_pure ha
private theorem allGameQueries_iterM {P : G.Domain → Prop}
    {f : α → OracleComp (unifSpec + G) α} (hf : ∀ a, AllGameQueries P (f a)) :
    ∀ (m : ℕ) (a : α), AllGameQueries P (iterM f m a)
  | 0, _ => trivial | m + 1, a => allGameQueries_bind (hf a) (allGameQueries_iterM hf m)
private theorem allGameQueries_findML {P : G.Domain → Prop}
    {p : α → OracleComp (unifSpec + G) Bool} (hp : ∀ x, AllGameQueries P (p x)) :
    ∀ xs : List α, AllGameQueries P (findML p xs)
  | [] => trivial | x :: xs => allGameQueries_bind (hp x) fun b => by cases b <;> [exact allGameQueries_findML hp xs; exact trivial]
private theorem allGameQueries_anyML {P : G.Domain → Prop}
    {p : α → OracleComp (unifSpec + G) Bool} (hp : ∀ x, AllGameQueries P (p x)) :
    ∀ xs : List α, AllGameQueries P (anyML p xs)
  | [] => trivial | x :: xs => allGameQueries_bind (hp x) fun b => by cases b <;> [exact allGameQueries_anyML hp xs; exact trivial]
private theorem allGameQueries_mapML {P : G.Domain → Prop}
    {f : α → OracleComp (unifSpec + G) β} (hf : ∀ x, AllGameQueries P (f x)) :
    ∀ xs : List α, AllGameQueries P (mapML f xs)
  | [] => trivial | x :: xs => allGameQueries_bind (hf x) fun _ => allGameQueries_bind (allGameQueries_mapML hf xs) fun _ => trivial
private theorem allGameQueries_consumeFirstML {P : G.Domain → Prop}
    {p : α → OracleComp (unifSpec + G) Bool} (hp : ∀ x, AllGameQueries P (p x)) (mk : α → α) :
    ∀ xs : List α, AllGameQueries P (consumeFirstML p mk xs)
  | [] => trivial | x :: xs => allGameQueries_bind (hp x) fun b => by
      cases b <;> [exact allGameQueries_bind (allGameQueries_consumeFirstML hp mk xs) fun _ => trivial; exact trivial]
private theorem allGameQueries_foldML {P : G.Domain → Prop}
    {f : α → β → OracleComp (unifSpec + G) β} (hf : ∀ x b, AllGameQueries P (f x b)) :
    ∀ (b : β) (xs : List α), AllGameQueries P (foldML f b xs)
  | _, [] => trivial | b, x :: xs => allGameQueries_bind (hf x b) fun b' => allGameQueries_foldML hf b' xs
end OracleComb
private theorem allGameQueries_simulateQ_state {κ₁ κ₂ σ α : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂} {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (impl : QueryImpl (unifSpec + G₁) (StateT σ (OracleComp (unifSpec + G₂))))
    (hCoin : ∀ n s, AllGameQueries P₂ ((impl (.inl n)).run s))
    (hGame : ∀ t s, P₁ t → AllGameQueries P₂ ((impl (.inr t)).run s))
    {oa : OracleComp (unifSpec + G₁) α} (hoa : AllGameQueries P₁ oa) :
    ∀ s : σ, AllGameQueries P₂ ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind qy _ ih =>
    intro s; rw [simulateQ_query_bind, StateT.run_bind]
    rcases qy with n | t <;> simp only [AllGameQueries, construct_query_bind] at hoa
    · exact allGameQueries_bind (hCoin n s) fun p => ih p.1 (hoa p.1) p.2
    · exact allGameQueries_bind (hGame t s hoa.1) fun p => ih p.1 (hoa.2 p.1) p.2

/-- Any `Comp` whose static target-query count is `0` trivially satisfies `AllGameQueries P`. -/
theorem allGameQueries_comp_of_queries_zero {S : Sig} {O : Ops S} {κ : Type}
    {G : OracleSpec κ} {I : Iface S (unifSpec + G)}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n)) (P : G.Domain → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 → ∀ ρ : Env Γ, AllGameQueries P (c.eval ρ)
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample s e, _, ρ => allGameQueries_liftP hfwd P (I.smp.samp s (e.eval ρ))
  | _, _, .query _ _, hq, _ => by simp [Comp.queries] at hq
  | _, _, .bind c k, hq, ρ => by
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
    exact allGameQueries_bind (allGameQueries_comp_of_queries_zero hfwd P c hq.1 ρ)
      fun x => allGameQueries_comp_of_queries_zero hfwd P k hq.2 (.cons x ρ)
  | _, _, .ite _ c d, hq, ρ => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; simp only [Comp.eval]
    split_ifs <;> exact allGameQueries_comp_of_queries_zero hfwd P _ (by first | exact hq.1 | exact hq.2) ρ
  | _, _, .caseOpt e n s, hq, ρ => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; simp only [Comp.eval]
    cases e.eval ρ <;> exact allGameQueries_comp_of_queries_zero hfwd P _ (by first | exact hq.1 | exact hq.2) _
  | _, _, .caseSum e l r, hq, ρ => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; simp only [Comp.eval]
    cases e.eval ρ <;> exact allGameQueries_comp_of_queries_zero hfwd P _ (by first | exact hq.1 | exact hq.2) _
  | _, _, .iter m _ b, hq, ρ => by
    cases m; · exact trivial
    simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
    exact allGameQueries_iterM (fun a => allGameQueries_comp_of_queries_zero hfwd P b hq (.cons a ρ)) _ _
  | _, _, .findM K _ b, hq, ρ | _, _, .anyM K _ b, hq, ρ | _, _, .mapM K _ b, hq, ρ => by
    cases K; · exact trivial
    simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
    first
    | exact allGameQueries_findML (fun x => allGameQueries_comp_of_queries_zero hfwd P b hq (.cons x ρ)) _
    | exact allGameQueries_anyML (fun x => allGameQueries_comp_of_queries_zero hfwd P b hq (.cons x ρ)) _
    | exact allGameQueries_mapML (fun x => allGameQueries_comp_of_queries_zero hfwd P b hq (.cons x ρ)) _
  | _, _, .consumeFirstM K _ b _, hq, ρ => by
    cases K; · exact trivial
    simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
    exact allGameQueries_consumeFirstML (fun x => allGameQueries_comp_of_queries_zero hfwd P b hq (.cons x ρ)) _ _
  | _, _, .foldM K _ _ b, hq, ρ => by
    cases K; · exact trivial
    simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
    exact allGameQueries_foldML (fun x acc => allGameQueries_comp_of_queries_zero hfwd P b hq (.cons x (.cons acc ρ))) _ _

/-- Boolean check that a `Comp` contains zero `.query` nodes. -/
@[expose] def noQueryB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noQueryB c && noQueryB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQueryB b
theorem queries_zero_of_noQueryB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : noQueryB c = true) :
    c.queries (fun _ => 1) (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => cases hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc; simp [Comp.queries, ih1 h1, ih2 h2]
  | iter m _ _ ih | findM m _ _ ih | anyM m _ _ ih | mapM m _ _ ih
  | consumeFirstM m _ _ _ ih | foldM m _ _ _ ih => cases m <;> simp [Comp.queries, ih hc]
theorem allGameQueries_of_noQueryB {S : Sig} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I : Iface S (unifSpec + G)}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    {P : G.Domain → Prop} {Γ : List (Ty S)} {t : Ty S}
    {c : Comp O I Γ t} (ρ : Env Γ) (hq : noQueryB c = true := by rfl) :
    AllGameQueries P (c.eval ρ) :=
  allGameQueries_comp_of_queries_zero hfwd P c (queries_zero_of_noQueryB c hq) ρ
private theorem queries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {wTag : I.Tag → ℕ} {wSamp : I.smp.Samp → ℕ} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      (c.renameM ξ).queries wTag wSamp = c.queries wTag wSamp
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, _, .bind c k | _, _, _, _, .ite _ c k | _, _, _, _, .caseOpt _ c k
  | _, _, _, _, .caseSum _ c k => by simp [Comp.renameM, Comp.queries, queries_renameM _ c, queries_renameM _ k]
  | _, _, _, _, .iter _ _ b | _, _, _, _, .findM _ _ b | _, _, _, _, .anyM _ _ b
  | _, _, _, _, .mapM _ _ b | _, _, _, _, .consumeFirstM _ _ b _ | _, _, _, _, .foldM _ _ _ b => by
    simp [Comp.renameM, Comp.queries, queries_renameM _ b]
theorem queries_compilePureComp_eq_zero {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hsmp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 → (compilePureComp M c).queries (fun _ => 1) (fun _ => 0) = 0
  | _, _, .ret _, _ => rfl
  | _, _, .sample s _, _ => by
    simp only [compilePureComp, Comp.queries, compWkTop1, queries_renameM, hsmp s, Nat.zero_add]
  | _, _, .query _ _, hq => by simp [Comp.queries] at hq
  | _, _, .bind c k, hq => by
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
    simp [compilePureComp, Comp.queries, queries_compilePureComp_eq_zero M hsmp c hq.1,
      queries_compilePureComp_eq_zero M hsmp k hq.2]
  | _, _, .ite _ c d, hq | _, _, .caseOpt _ c d, hq | _, _, .caseSum _ c d, hq => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
    simp [compilePureComp, Comp.queries, queries_compilePureComp_eq_zero M hsmp c hq.1,
      queries_compilePureComp_eq_zero M hsmp d hq.2]
  | _, _, .iter m _ p, hq | _, _, .findM m _ p, hq | _, _, .anyM m _ p, hq
  | _, _, .mapM m _ p, hq | _, _, .consumeFirstM m _ p _, hq | _, _, .foldM m _ _ p, hq => by
    cases m; · simp [compilePureComp, Comp.queries]
    simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
    simp [compilePureComp, Comp.queries, queries_compilePureComp_eq_zero M hsmp p hq]
private theorem allGameQueries_eval_of_handle {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G₁ Cd rIn aIn aOut out)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (hInit : ∀ ρ, AllGameQueries P₂ (R.init.eval ρ))
    (hHandle : ∀ s t, P₁ t → AllGameQueries P₂ (R.handle.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (hFinish : ∀ ρ, AllGameQueries P₂ (R.finish.eval ρ))
    (A : aIn.denote → OracleComp (unifSpec + G₁) aOut.denote) (x : rIn.denote)
    (hA : ∀ a, AllGameQueries P₁ (A a)) : AllGameQueries P₂ (R.eval A x) := by
  unfold CostedReduction.eval
  refine allGameQueries_bind (hInit (.cons x .nil)) fun ⟨a, s⟩ =>
    allGameQueries_bind (allGameQueries_simulateQ_state R.impl
      (fun n _ => by
        simp only [CostedReduction.impl, handlerImpl, StateT.run_lift, hfwd n]
        exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
      (fun t s' ht => by
        simp only [CostedReduction.impl, handlerImpl, StateT.run, StateT.mk]
        exact allGameQueries_bind (hHandle s' t ht) fun _ => trivial)
      (hA a) s) fun ⟨b, s'⟩ => hFinish (.cons s' (.cons b .nil))
theorem allGameQueries_eval_of_zero {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G₁ Cd rIn aIn aOut out} {P₂ : G₂.Domain → Prop}
    {A : aIn.denote → OracleComp (unifSpec + G₁) aOut.denote} {x : rIn.denote}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    (hi : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hh : R.handle.queries (fun _ => 1) (fun _ => 0) = 0)
    (hf : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) : AllGameQueries P₂ (R.eval A x) :=
  allGameQueries_eval_of_handle R hfwd (allGameQueries_comp_of_queries_zero hfwd P₂ _ hi)
    (fun _ _ _ => allGameQueries_comp_of_queries_zero hfwd P₂ _ hh _)
    (allGameQueries_comp_of_queries_zero hfwd P₂ _ hf) A x fun a => allGameQueries_true (A a)
private theorem allGameQueries_runFuel {S : Sig} {O : Ops S} {κ₁ κ₂ α : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁} {σ : Ty S}
    (h : Comp O I [σ, Cd.Q] (.prod Cd.R σ))
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (hh : ∀ s t, P₁ t → AllGameQueries P₂ (h.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (dflt : α) {oa : OracleComp (unifSpec + G₁) α} (hoa : AllGameQueries P₁ oa) :
    ∀ (fuel : ℕ) (s : σ.denote), AllGameQueries P₂ (runFuel h dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; exact trivial
  | query_bind qy mx ih =>
    intro fuel s; rcases qy with n | t <;> simp only [AllGameQueries, construct_query_bind] at hoa
    · rw [show runFuel h dflt (liftM ((unifSpec + G₁).query (.inl n)) >>= mx) fuel s =
          (I.fwdU n >>= fun u => runFuel h dflt (mx u) fuel s) by simp only [runFuel, construct_query_bind], hfwd n]
      exact allGameQueries_bind (allGameQueries_coin n) fun u => ih u (hoa u) fuel s
    · cases fuel; · exact trivial
      simp only [runFuel, construct_query_bind]
      exact allGameQueries_bind (hh s t hoa.1) fun p => ih (Cd.rdec t p.1) (hoa.2 _) _ p.2
private theorem allGameQueries_run1_fin {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G₁ Cd rIn aIn aOut ch rIn2 out)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (hPre : ∀ s t, P₁ t → AllGameQueries P₂ (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (dflt : aOut.denote)
    (fin : Mid G₁ aOut.denote R.π.denote R.σ.denote ch.denote → OracleComp (unifSpec + G₂) out.denote)
    (hDone : ∀ b s', AllGameQueries P₂ (fin (.done b s')))
    (hPaused : ∀ t c p s' (mx : (unifSpec + G₁).Range (.inr t) → OracleComp (unifSpec + G₁) aOut.denote),
      (∀ u, AllGameQueries P₁ (mx u)) → AllGameQueries P₂ (fin (.paused t c p s' mx)))
    {oa : OracleComp (unifSpec + G₁) aOut.denote} (hoa : AllGameQueries P₁ oa) :
    ∀ (f1 : ℕ) (s : R.σ.denote), AllGameQueries P₂ (R.run1 dflt oa f1 s >>= fin) := by
  induction oa using OracleComp.inductionOn with
  | pure b => intro _ s0; simp only [TwoStageCostedReduction.run1, construct_pure, pure_bind]; exact hDone b s0
  | query_bind qy mx ih =>
    intro f1 s0; rcases qy with n | t <;> simp only [AllGameQueries, construct_query_bind] at hoa
    · rw [show R.run1 dflt (liftM ((unifSpec + G₁).query (.inl n)) >>= mx) f1 s0 =
          (I.fwdU n >>= fun u => R.run1 dflt (mx u) f1 s0) by
            simp only [TwoStageCostedReduction.run1, construct_query_bind], hfwd n, bind_assoc]
      exact allGameQueries_bind (allGameQueries_coin n) fun u => ih u (hoa u) f1 s0
    · cases f1 with
      | zero => simp only [TwoStageCostedReduction.run1, construct_query_bind, pure_bind]; exact hDone dflt s0
      | succ f =>
        rw [show R.run1 dflt (liftM ((unifSpec + G₁).query (.inr t)) >>= mx) (f + 1) s0 =
            (R.handlePre.eval (.cons s0 (.cons (Cd.qenc t) .nil)) >>= fun res =>
              match res with
              | .inl (v, s') => R.run1 dflt (mx (Cd.rdec t v)) f s'
              | .inr (c, p, s') => pure (.paused t c p s' mx)) by
              simp only [TwoStageCostedReduction.run1, construct_query_bind]
              exact bind_congr fun res => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl, bind_assoc]
        refine allGameQueries_bind (hPre s0 t hoa.1) fun res => ?_
        rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · exact ih (Cd.rdec t v) (hoa.2 _) f s'
        · simp only [pure_bind]; exact hPaused t c p s' mx hoa.2

/-- Two-stage `evalTwoStage1` preserves `AllGameQueries` from `P₁` to `P₂`. -/
theorem allGameQueries_evalTwoStage1_of_handlePre {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁} {rIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G₁ Cd rIn .unit aOut .unit .unit out)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (hInit : ∀ ρ, AllGameQueries P₂ (R.init.eval ρ))
    (hPre : ∀ s t, P₁ t → AllGameQueries P₂ (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (hChDone : ∀ ρ, AllGameQueries P₂ (R.chDone.eval ρ))
    (hResume : ∀ ρ, AllGameQueries P₂ (R.resume.eval ρ))
    (hPost : ∀ s t, P₁ t → AllGameQueries P₂ (R.handlePost.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (hFinish : ∀ ρ, AllGameQueries P₂ (R.finish.eval ρ))
    (fuel : ℕ) (dflt : aOut.denote) (A : Unit → OracleComp (unifSpec + G₁) aOut.denote)
    (x : rIn.denote) (hA : ∀ a, AllGameQueries P₁ (A a)) :
    AllGameQueries P₂ (evalTwoStage1 R fuel dflt A x) := by
  unfold evalTwoStage1 TwoStageCostedReduction.eval1; simp only [bind_assoc]
  refine allGameQueries_bind (hInit (.cons x .nil)) fun ⟨a, s⟩ =>
    allGameQueries_run1_fin R hfwd hPre dflt _
      (fun b s' => by
        simp only [bind_assoc, pure_bind, TwoStageCostedReduction.eval2]
        exact allGameQueries_bind (hChDone (.cons s' (.cons b .nil))) fun _ =>
          hFinish (.cons s' (.cons b (.cons () .nil))))
      (fun t c p s' mx hmx => by
        simp only [pure_bind, TwoStageCostedReduction.eval2]
        exact allGameQueries_bind (hResume (.cons s' (.cons p (.cons () .nil)))) fun vs =>
          allGameQueries_bind (allGameQueries_runFuel R.handlePost hfwd hPost dflt
            (hmx (Cd.rdec t vs.1)) fuel vs.2) fun bs => hFinish (.cons bs.2 (.cons bs.1 (.cons () .nil))))
      (hA a) fuel s
end AllGameQueriesCombinators

/-! ## 3. Parametric FS reductions (`pubRed`, `slotSaltRed`, `slotWireRed`) -/
section FsProofs
variable {Pt : Type} [DecidableEq Pt] {ℓ w : ℕ}
omit [DecidableEq Pt] in
theorem sampleIdealComp_queries_zero {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} (C : Crypto) (encT : Pt → PublicKey)
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      Comp (ReductionDsl.atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsampU : ∀ {Γ} (b : ReductionDsl.AtomicBaseUnif),
      (sampU (Γ := Γ) b).queries (fun _ => 1) (fun _ => 0) = 0) :
    (sampleIdealComp ℓ Pt C encT sampU).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [sampleIdealComp, sampleU64Comp, Comp.queries, hsampU]
private theorem slotSwMacroBundle_samp_queries_zero (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (s) :
    (((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries (fun _ => 1) (fun _ => 0)) = 0 := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · exact sampleIdealComp_queries_zero C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit) (fun _ => rfl)
  · rfl
  · rfl
  · simp [slotSwMacroBundle, sampleMsgKeyComp, Comp.queries]
  · rfl

/-- Parametric preservation for `fsCostedRedsInst.pubRed` across arbitrary `P_in` / `P_out`. -/
theorem fsPubRed_pres_of (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) {P_in : (FsG Pt ℓ).Domain → Prop} {P_out : (FsPubG Pt ℓ).Domain → Prop}
    (hTr : ∀ h p m, P_in (.inl (.inl (.inl (.inl (.inl (h, (p, m))))))) →
      P_out (.inl (.inl (.inl (.inl (.inl ((h, p), m)))))))
    (hCh : ∀ h p0 m0 p1 m1, P_in (.inl (.inl (.inl (.inl (.inr (h, ((p0, m0), (p1, m1)))))))) →
      P_out (.inl (.inl (.inl (.inl (.inr ((h, p0), (m0, m1))))))))
    (hCs : P_in (.inl (.inl (.inl (.inr ())))) → P_out (.inl (.inl (.inl (.inr ())))))
    (hCr : P_in (.inl (.inl (.inr ()))) → P_out (.inl (.inl (.inr ()))))
    (hDl : ∀ h c p, lPubOf protoSignalCodec c.2 = some p → P_in (.inl (.inr (h, c))) →
      P_out (.inl (.inr ((h, p), c))))
    (hIj : ∀ h c p, lPubOf protoSignalCodec c.2 = some p → P_in (.inr (h, c)) → P_out (.inr ((h, p), c)))
    (X : FsAdv Pt ℓ) (hX : AllGameQueries (G := FsG Pt ℓ) P_in X) :
    AllGameQueries (G := FsPubG Pt ℓ) P_out
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).pubRed).eval (fun _ => X) ()) := by
  dsimp only [fsCostedRedsInst]; split_ifs with hℓ
  · rw [fsPubRedAtomic_eval_eq C ℓ encT X]; unfold pubToAD pubRed; rw [StateT.run'_eq]
    refine allGameQueries_map Prod.fst (allGameQueries_simulateQ_state
      (pubRedImpl (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2))
      (fun n _ => by simp only [pubRedImpl, StateT.run_lift]; exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
      (fun t _ ht => ?_) hX false)
    rcases t with (((((⟨h, p, m⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h, c⟩) | ⟨h, c⟩) <;>
      dsimp only [pubRedImpl]
    · simp only [StateT.run_lift]; exact allGameQueries_bind (allGameQueries_query_inr _ (hTr h p m ht)) fun _ => trivial
    · simp only [StateT.run_lift]; exact allGameQueries_bind (allGameQueries_query_inr _ (hCh h p0 m0 p1 m1 ht)) fun _ => trivial
    · simp only [StateT.run_lift]; exact allGameQueries_bind (allGameQueries_query_inr _ (hCs ht)) fun _ => trivial
    · simp only [StateT.run_bind, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_query_inr _ (hCr ht)) fun rc => by
        cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
    · rcases hp : lPubOf protoSignalCodec c.2 with _ | p
      · exact trivial
      · simp only [StateT.run_lift]; exact allGameQueries_bind (allGameQueries_map _ (allGameQueries_query_inr _ (hDl h c p hp ht))) fun _ => trivial
    · rcases hp : lPubOf protoSignalCodec c.2 with _ | p
      · simp [AllGameQueries, StateT.run_get]
      · simp only [StateT.run_lift]; exact allGameQueries_bind (allGameQueries_map _ (allGameQueries_query_inr _ (hIj h c p hp ht))) fun _ => trivial
  · exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl

/-- `pubRed` on `fsCostedRedsInst` preserves `natFieldsFit w` unconditionally. -/
theorem fsPubRed_pres_natFit (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) (X : FsAdv Pt ℓ)
    (hX : AllGameQueries (G := FsG Pt ℓ) (natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := FsPubG Pt ℓ) (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc)
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).pubRed).eval (fun _ => X) ()) :=
  fsPubRed_pres_of C encT idOf qR
    (fun _ _ _ ht => by simp only [natFieldsFit, fig8PubAdV, Ty.NatLeavesFit] at ht ⊢; exact ⟨⟨ht.1, natLeavesFit_lpubT _⟩, trivial⟩)
    (fun _ _ _ _ _ ht => by simp only [natFieldsFit, fig8PubAdV, Ty.NatLeavesFit] at ht ⊢; exact ⟨⟨ht.1, natLeavesFit_lpubT _⟩, trivial, trivial⟩)
    (fun _ => trivial) (fun _ => trivial)
    (fun _ _ _ _ ht => by simp only [natFieldsFit, fig8PubAdV, lctV, Ty.NatLeavesFit] at ht ⊢; exact ⟨⟨ht.1, natLeavesFit_lpubT _⟩, ht.2⟩)
    (fun _ _ _ _ ht => by simp only [natFieldsFit, fig8PubAdV, lctV, Ty.NatLeavesFit] at ht ⊢; exact ⟨⟨ht.1, natLeavesFit_lpubT _⟩, ht.2⟩)
    X hX
omit [DecidableEq Pt] in
private theorem slotAdOfV_slotAdV_eq (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) :
    slotAdOfV (ℓ := ℓ) (Pt := Pt) (slotAdV a) = a := by
  rcases a with ⟨_, _⟩; simp [slotAdOfV, slotAdV, fig8PubAdOfV_fig8PubAdV]
private theorem allGameQueries_cpc_ite_pair {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀} {P : G.Domain → Prop}
    {b : Expr O₀ Γ .bool} {c d : Comp O₀ I₀ Γ t} {ρ : Env (mapPureCtx M.baseTy Γ)}
    (hc : AllGameQueries P ((compilePureComp M c).eval ρ))
    (hd : AllGameQueries P ((compilePureComp M d).eval ρ)) :
    AllGameQueries P ((compilePureComp M (.ite b c d)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]; cases (compilePureExpr M b).eval ρ <;> assumption
section SlotHandle
variable (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
local notation "SWOps" => CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1
local notation "SWIf" => CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1
local notation "SWAd" => CryptoGames.AEAD.Costed.slotAdTy Pt ℓ
local notation "SWCt" => CryptoGames.AEAD.Costed.lctTy Pt ℓ
private theorem allGameQueries_slotRedHandle_any (k : ℕ) (P_slot : (SlotG Pt ℓ).Domain → Prop)
    {slTy srTy : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (encL : ∀ {Γ}, Comp SWOps SWIf (slTy :: .prod SWAd (.base .plain) :: Γ) (.prod (.opt SWCt) slTy))
    (decL : ∀ {Γ}, Comp SWOps SWIf (slTy :: .prod SWAd SWCt :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp SWOps SWIf (srTy :: .prod SWAd (.base .plain) :: Γ) (.prod (.opt SWCt) srTy))
    (decR : ∀ {Γ}, Comp SWOps SWIf (srTy :: .prod SWAd SWCt :: Γ) (.prod (.opt (.base .plain)) srTy))
    (hencL : ∀ {Γ}, (encL (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hdecL : ∀ {Γ}, (decL (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hencR : ∀ {Γ}, (encR (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hdecR : ∀ {Γ}, (decR (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (s : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) (.prod (.tbl slTy) (.tbl srTy))).denote)
    (t : (SlotG Pt ℓ).Domain) (ht : P_slot t) :
    AllGameQueries (G := SlotG Pt ℓ) P_slot
      ((compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)).eval
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) := by
  let M := slotSwMacroBundle (Pt := Pt) C ℓ encT idOf
  have hsmp := slotSwMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  have hZero : ∀ {Γ u v t'} (e : Expr _ Γ u) (c : Comp _ _ (u :: Γ) v) (ρ),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      (k' : Comp _ _ (v :: u :: Γ) t') → k'.queries (fun _ => 1) (fun _ => 0) = 0 →
      AllGameQueries (G := SlotG Pt ℓ) P_slot ((compilePureComp M (.bind (.ret e) (.bind c k'))).eval ρ) :=
    fun e c ρ hc k' hk' => by
      dsimp only [compilePureComp, Comp.eval]; rw [pure_bind]
      exact allGameQueries_bind
        (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero M hsmp c hc) _)
        fun _ => allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero M hsmp k' hk') _
  dsimp only [slotRedHandleC, compilePureComp, Comp.eval]
  rcases t with ⟨a, m⟩ | ⟨a, c⟩
  · dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Expr.eval, Env.get, Expr.v1,
      slotOtccaCodec, slotRedEncC, querySlotEncC]
    refine allGameQueries_cpc_ite_pair M (allGameQueries_bind ?_ fun _ => trivial)
      (allGameQueries_cpc_ite_pair M (hZero _ _ _ hencR _ rfl) (hZero _ _ _ hencL _ rfl))
    dsimp only [M, slotSwMacroBundle, compilePureComp, compWkTop1, Comp.renameM, Comp.eval,
      compilePureExpr, mapPureVar, Expr.eval, Env.get, Expr.v0, slotOtccaTargetIface]; rw [pure_bind]
    exact allGameQueries_map_query_inr (P := P_slot) (Sum.inl (slotAdOfV (slotAdV a), m)) _
      (by rwa [slotAdOfV_slotAdV_eq])
  · dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Expr.eval, Env.get, Expr.v1,
      slotOtccaCodec, slotRedDecC, querySlotDecC]
    refine allGameQueries_cpc_ite_pair M (allGameQueries_bind ?_ fun _ => trivial)
      (allGameQueries_cpc_ite_pair M (hZero _ _ _ hdecR _ rfl) (hZero _ _ _ hdecL _ rfl))
    dsimp only [M, slotSwMacroBundle, compilePureComp, compWkTop1, Comp.renameM, Comp.eval,
      compilePureExpr, mapPureVar, Expr.eval, Env.get, Expr.v0, slotOtccaTargetIface]; rw [pure_bind]
    exact allGameQueries_map_query_inr (P := P_slot) (Sum.inr (slotAdOfV (slotAdV a), wireSaltCtOfV (wireSaltCtV c))) _
      (by rwa [slotAdOfV_slotAdV_eq, wireSaltCtOfV_wireSaltCtV])
end SlotHandle
private theorem fsSlotRed_pres_all (isWire : Bool) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR m : ℕ) (P_slot : (SlotG Pt ℓ).Domain → Prop) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ) P_slot X) :
    AllGameQueries (G := SlotG Pt ℓ) P_slot
      (((let r := fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR
         if isWire then r.slotWireRed m else r.slotSaltRed m)).eval (fun _ => X) ()) := by
  have hsmp := slotSwMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  cases isWire <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [fsCostedRedsInst] <;> split_ifs <;>
    [exact allGameQueries_eval_of_handle (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m) (fun _ => rfl)
       (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero _ hsmp _
         (by simp [slotSaltRedProg, slotSaltInitC, sampleSlotSeedC, Comp.queries])))
       (fun s t ht => allGameQueries_slotRedHandle_any C encT idOf (m / 2) P_slot _ _ _ _
         (by simp [otImplEncC, sampleSlotIdealC, Comp.queries]) (by simp [otImplDecC, Comp.queries])
         (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
         (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries]) s t ht)
       (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero _ hsmp _ rfl))
       (fun _ => X) () (fun _ => hX);
     exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl;
     exact allGameQueries_eval_of_handle (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m) (fun _ => rfl)
       (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero _ hsmp _ rfl))
       (fun s t ht => allGameQueries_slotRedHandle_any C encT idOf (m / 2) P_slot _ _ _ _
         (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
         (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries])
         (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
         (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries]) s t ht)
       (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ (queries_compilePureComp_eq_zero _ hsmp _ rfl))
       (fun _ => X) () (fun _ => hX);
     exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl]
theorem fsSlotSaltRed_pres_all (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR m : ℕ) (P_slot : (SlotG Pt ℓ).Domain → Prop) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ) P_slot X) :
    AllGameQueries (G := SlotG Pt ℓ) P_slot
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).slotSaltRed m).eval (fun _ => X) ()) :=
  fsSlotRed_pres_all false C encT idOf qR m P_slot X hX
theorem fsSlotWireRed_pres_all (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR m : ℕ) (P_slot : (SlotG Pt ℓ).Domain → Prop) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ) P_slot X) :
    AllGameQueries (G := SlotG Pt ℓ) P_slot
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).slotWireRed m).eval (fun _ => X) ()) :=
  fsSlotRed_pres_all true C encT idOf qR m P_slot X hX
theorem fsSlotSaltRed_pres_natFit (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR m : ℕ) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ) (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ) (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).slotSaltRed m).eval (fun _ => X) ()) :=
  fsSlotSaltRed_pres_all C encT idOf qR m _ X hX
theorem fsSlotWireRed_pres_natFit (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR m : ℕ) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ) (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ) (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).slotWireRed m).eval (fun _ => X) ()) :=
  fsSlotWireRed_pres_all C encT idOf qR m _ X hX
end FsProofs

/-! ## 4. Parametric SM self-reductions (`challSim`, `privRedB`, `challSimDF`) -/
section SmSelfProofs
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w : ℕ}
local macro "sim_state_tail" hq:term:max : tactic =>
  `(tactic| (
    exact allGameQueries_bind (allGameQueries_query_inr _ $hq) fun rc => by
      first
      | (rcases rc.1 with _ | (_ | ⟨_, _, _⟩) <;>
           simp [AllGameQueries, StateT.run_set, StateT.run_pure])
      | (cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure])))
local macro "sim_tr_tail" hq:term:max ep:term:max : tactic =>
  `(tactic| (
    exact allGameQueries_bind (allGameQueries_query_inr _ $hq) fun rc => by
      rcases rc.1 with _ | _ <;> cases _ : $ep <;>
        simp [AllGameQueries, StateT.run_set, StateT.run_pure]))
local macro "sim_dl_tail" hq:term:max s:ident P:ident c:ident : tactic =>
  `(tactic| (
    exact allGameQueries_bind (allGameQueries_query_inr _ $hq) fun rc => by
      rcases rc.1 with _ | (_ | ⟨_, _, _⟩) <;> cases ($s).inTransit ($P).other $c <;>
        simp [AllGameQueries, StateT.run_set, StateT.run_pure]))
local macro "sim_run_setup" impl:term:max simImplId:ident simCoinsId:ident hX:ident
    t:ident s:ident ht:ident : tactic =>
  `(tactic| (
    refine allGameQueries_bind (allGameQueries_probComp_liftM _ ($ᵗ Bool)) fun b => ?_
    rw [StateT.run'_eq, bind_map_left]
    refine allGameQueries_bind (allGameQueries_simulateQ_state $impl
      (fun n _ => by simp only [$simImplId:ident, QueryImpl.add_apply_inl, $simCoinsId:ident, StateT.run_lift]
                     exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
      (fun $t $s $ht => ?_) $hX ({ st := fun _ => (), b } : Mirror _ _)) fun _ => trivial))
omit [Zero Pt] [SampleableType Pt] in
private theorem allGameQueries_thm1_challSim_of (Δ qep : ℕ) {P_in P_out : (Fig8G Pt ℓ).Domain → Prop}
    (hTr : ∀ P m r, P_in (.inl (.inl (.inl (.inl (P, m, r))))) → P_out (.inl (.inl (.inl (.inl (P, m, r))))))
    (hCh : ∀ P m0 m1 r (b : Bool), P_in (.inl (.inl (.inl (.inr (P, m0, m1, r))))) →
      P_out (.inl (.inl (.inl (.inl (P, if b then m1 else m0, r))))))
    (hDl : ∀ P c, P_in (.inl (.inl (.inr (P, c)))) → P_out (.inl (.inl (.inr (P, c)))))
    (hIj : ∀ P c, P_in (.inl (.inr (P, c))) → P_out (.inl (.inr (P, c))))
    (hCr : ∀ P, P_in (.inr P) → P_out (.inr P))
    (X : Fig8Adv Pt ℓ) (hX : AllGameQueries (G := Fig8G Pt ℓ) P_in X) :
    AllGameQueries (G := Fig8G Pt ℓ) P_out (challSim Δ qep X) := by
  unfold challSim CryptoGames.SM.Thm1.simRun; simp only [bind_assoc]
  sim_run_setup (CryptoGames.SM.Thm1.simImpl Δ qep (fun _ => none) none)
    CryptoGames.SM.Thm1.simImpl CryptoGames.SM.Thm1.simCoins hX t s ht
  rcases t with ((((⟨P, m, r⟩ | ⟨P, m0, m1, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) <;>
    simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.Thm1.simTransmit, CryptoGames.SM.Thm1.simChall,
      CryptoGames.SM.Thm1.simDeliver, CryptoGames.SM.Thm1.simInject, CryptoGames.SM.Thm1.simCorr,
      StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
  · sim_tr_tail (hTr P m r ht) (s.epMgmt Δ qep P r.isSome)
  · cases s.epMgmt Δ qep P r.isSome; · exact trivial
    simp only []; split; · exact trivial
    simp only [CryptoGames.SM.Thm1.simSend, StateT.run_bind, StateT.run_lift]; sim_state_tail (hCh P m0 m1 r s.b ht)
  · sim_dl_tail (hDl P c ht) s P c
  · sim_state_tail (hIj P c ht)
  · sim_state_tail (hCr P ht)
omit [Zero Pt] [SampleableType Pt] in
private theorem allGameQueries_thmB_privRedB_of (Δ qep i : ℕ) {P_in P_out : (Fig8G Pt ℓ).Domain → Prop}
    (hTr : ∀ P m r, P_in (.inl (.inl (.inl (.inl (P, m, r))))) → P_out (.inl (.inl (.inl (.inl (P, m, r))))))
    (hChCh : ∀ P pub0 m0 pub1 m1 r m0' m1' (b : Bool),
      P_in (.inl (.inl (.inl (.inr (P, (pub0, m0), (pub1, m1), r))))) →
      P_out (.inl (.inl (.inl (.inr (P, (if b then pub1 else pub0, m0'), (if b then pub1 else pub0, m1'), r))))))
    (hChTr : ∀ P pub0 m0 pub1 m1 r m' (b : Bool),
      P_in (.inl (.inl (.inl (.inr (P, (pub0, m0), (pub1, m1), r))))) →
      P_out (.inl (.inl (.inl (.inl (P, (if b then pub1 else pub0, m'), r))))))
    (hDl : ∀ P c, P_in (.inl (.inl (.inr (P, c)))) → P_out (.inl (.inl (.inr (P, c)))))
    (hIj : ∀ P c, P_in (.inl (.inr (P, c))) → P_out (.inl (.inr (P, c))))
    (hCr : ∀ P, P_in (.inr P) → P_out (.inr P))
    (X : Fig8Adv Pt ℓ) (hX : AllGameQueries (G := Fig8G Pt ℓ) P_in X) :
    AllGameQueries (G := Fig8G Pt ℓ) P_out (privRedB Δ qep i (lBlank ℓ) X) := by
  unfold privRedB CryptoGames.SM.ThmB.simRun; simp only [bind_assoc]
  sim_run_setup (CryptoGames.SM.ThmB.simImpl Δ qep (fun t => if t < i then some (lBlank ℓ) else none)
    (some (i, lBlank ℓ))) CryptoGames.SM.ThmB.simImpl CryptoGames.SM.ThmB.simCoins hX t s ht
  rcases t with ((((⟨P, m, r⟩ | ⟨P, ⟨pub0, pl0⟩, ⟨pub1, pl1⟩, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) <;>
    simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, CryptoGames.SM.ThmB.simTransmit, CryptoGames.SM.ThmB.simChall,
      CryptoGames.SM.ThmB.simDeliver, CryptoGames.SM.ThmB.simInject, CryptoGames.SM.ThmB.simCorr,
      StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
  · sim_tr_tail (hTr P m r ht) (s.epMgmt Δ qep P r.isSome)
  · cases s.epMgmt Δ qep P r.isSome; · exact trivial
    simp only []; split; · exact trivial
    simp only [CryptoGames.SM.ThmB.simSend]; split <;> simp only [StateT.run_bind, StateT.run_lift]
    · sim_state_tail (by cases hb : s.b <;> simpa [hb, lBlank] using hChCh P pub0 pl0 pub1 pl1 r _ _ s.b ht)
    · sim_state_tail (by
        split_ifs <;> cases hb : s.b <;>
          first | simpa [hb, lBlank] using hChTr P pub0 pl0 pub1 pl1 r _ true ht
                | simpa [hb, lBlank] using hChTr P pub0 pl0 pub1 pl1 r _ false ht)
  · sim_dl_tail (hDl P c ht) s P c
  · sim_state_tail (hIj P c ht)
  · sim_state_tail (hCr P ht)
omit [Zero Pt] [SampleableType Pt] in
private theorem allGameQueries_challSimDF'Paper_of (Δ qep : ℕ) {P_in P_out : (Fig8DFG Pt ℓ).Domain → Prop}
    (hTr : ∀ P m r, P_in (.inl (.inl (.inl (.inl (.inl (P, m, r)))))) → P_out (.inl (.inl (.inl (.inl (.inl (P, m, none)))))))
    (hCh : ∀ P m0 m1 r (b : Bool), P_in (.inl (.inl (.inl (.inl (.inr (P, m0, m1, r)))))) →
      P_out (.inl (.inl (.inl (.inl (.inl (P, if b then m1 else m0, none)))))))
    (hDl : ∀ P c, P_in (.inl (.inl (.inl (.inr (P, c))))) → P_out (.inl (.inl (.inl (.inr (P, c))))))
    (hIj : ∀ P c, P_in (.inl (.inl (.inr (P, c)))) → P_out (.inl (.inl (.inr (P, c)))))
    (hCr : ∀ P, P_in (.inl (.inr P)) → P_out (.inl (.inr P)))
    (hDf : ∀ P c1 c2, P_in (.inr (P, c1, c2)) → P_out (.inr (P, c1, c2)))
    (X : Fig8AdvDF Pt ℓ) (hX : AllGameQueries (G := Fig8DFG Pt ℓ) P_in X) :
    AllGameQueries (G := Fig8DFG Pt ℓ) P_out (challSimDF'Paper Δ qep X) := by
  unfold challSimDF'Paper
  refine allGameQueries_bind (allGameQueries_probComp_liftM _ ($ᵗ Bool)) fun b => ?_
  rw [StateT.run'_eq]
  refine allGameQueries_map Prod.fst (allGameQueries_simulateQ_state (simImplDF'Paper Δ qep)
    (fun n _ => by simp only [simImplDF'Paper, QueryImpl.add_apply_inl, simCoinsDF, StateT.run_lift]
                   exact allGameQueries_bind (allGameQueries_coin n) fun _ => trivial)
    (fun t s ht => ?_) hX ({ st := fun _ => (), b } : Mirror _ _))
  rcases t with (((((⟨P, m, r⟩ | ⟨P, m0, m1, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c1, c2⟩) <;>
    simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simTransmitDF'Paper, simChallDF'Paper, simDeliverDF, simInjectDF, simCorrDFPaper,
      simDeliverForgeDF, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
  · sim_tr_tail (hTr P m r ht) (s.epMgmt Δ qep P false)
  · cases s.epMgmt Δ qep P false; · exact trivial
    simp only []; split; · exact trivial
    simp only [StateT.run_bind, StateT.run_lift]; sim_state_tail (hCh P m0 m1 r s.b ht)
  · sim_dl_tail (hDl P c ht) s P c
  · sim_state_tail (hIj P c ht)
  · split; · exact trivial
    simp only [StateT.run_bind, StateT.run_lift]; sim_state_tail (hCr P ht)
  · sim_state_tail (hDf P c1 c2 ht)
section SessionSelf
variable (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)
local notation "SRed" =>
  dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
local macro "self_qep_split" qep:ident q:ident hqep:ident : tactic =>
  `(tactic| (
    rw [v1SessionRedsHaltedClamped_eq]
    by_cases $hqep : $qep ≤ $q + 4 <;>
      [rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam $hqep];
       rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge $hqep)]]))
theorem fig8ChallSim_pres_of {P_in P_out : (Fig8G Pt ℓ).Domain → Prop}
    (hTr : ∀ P m r, P_in (.inl (.inl (.inl (.inl (P, m, r))))) → P_out (.inl (.inl (.inl (.inl (P, m, r))))))
    (hCh : ∀ P m0 m1 r (b : Bool), P_in (.inl (.inl (.inl (.inr (P, m0, m1, r))))) →
      P_out (.inl (.inl (.inl (.inl (P, if b then m1 else m0, r))))))
    (hDl : ∀ P c, P_in (.inl (.inl (.inr (P, c)))) → P_out (.inl (.inl (.inr (P, c)))))
    (hIj : ∀ P c, P_in (.inl (.inr (P, c))) → P_out (.inl (.inr (P, c))))
    (hCr : ∀ P, P_in (.inr P) → P_out (.inr P))
    (X : Fig8Adv Pt ℓ) (hqX : MakesAtMostQueries X q) (hX : AllGameQueries (G := Fig8G Pt ℓ) P_in X) :
    AllGameQueries (G := Fig8G Pt ℓ) P_out ((SRed).fig8.challSim X) := by
  have hInst : ∀ qep1, AllGameQueries (G := Fig8G Pt ℓ) P_out
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qep1 q).challSim.eval (fun _ => X) ()) :=
    fun qep1 => by
      by_cases hℓ : ℓ < 10 ^ 6
      · rw [fig8RedsInst_challSim_eval Dh encPt C protoSignalCodec ℓ hℓ encT (idsOf idA idB) lam qep1 q X hqX]
        exact allGameQueries_thm1_challSim_of (2 + 1) qep1 hTr hCh hDl hIj hCr X hX
      · dsimp only [fig8RedsInst, compileSmAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
        exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl
  dsimp only [dslMaps, DslMaps.fig8DslMaps]; self_qep_split qep q hqep
  · rw [v1SessionRedsHaltedRaw_fig8]; exact hInst (qep + 1)
  · simp only [SessionCostedHalt.clampSessionCostedReductions_fig8_challSim, v1SessionRedsHaltedRaw_fig8]
    exact hInst ((q + 4) + 1)
theorem fig8PrivRedB_pres_of (i : ℕ) {P_in P_out : (Fig8G Pt ℓ).Domain → Prop}
    (hTr : ∀ P m r, P_in (.inl (.inl (.inl (.inl (P, m, r))))) → P_out (.inl (.inl (.inl (.inl (P, m, r))))))
    (hChCh : ∀ P pub0 m0 pub1 m1 r m0' m1' (b : Bool),
      P_in (.inl (.inl (.inl (.inr (P, (pub0, m0), (pub1, m1), r))))) →
      P_out (.inl (.inl (.inl (.inr (P, (if b then pub1 else pub0, m0'), (if b then pub1 else pub0, m1'), r))))))
    (hChTr : ∀ P pub0 m0 pub1 m1 r m' (b : Bool),
      P_in (.inl (.inl (.inl (.inr (P, (pub0, m0), (pub1, m1), r))))) →
      P_out (.inl (.inl (.inl (.inl (P, (if b then pub1 else pub0, m'), r))))))
    (hDl : ∀ P c, P_in (.inl (.inl (.inr (P, c)))) → P_out (.inl (.inl (.inr (P, c)))))
    (hIj : ∀ P c, P_in (.inl (.inr (P, c))) → P_out (.inl (.inr (P, c))))
    (hCr : ∀ P, P_in (.inr P) → P_out (.inr P))
    (X : Fig8Adv Pt ℓ) (hqX : MakesAtMostQueries X q) (hX : AllGameQueries (G := Fig8G Pt ℓ) P_in X) :
    AllGameQueries (G := Fig8G Pt ℓ) P_out ((SRed).fig8.privRedB i X) := by
  have hInst : ∀ qep1, AllGameQueries (G := Fig8G Pt ℓ) P_out
      (((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qep1 q).privRedB i).eval (fun _ => X) ()) :=
    fun qep1 => by
      by_cases hℓ : ℓ < 10 ^ 6
      · rw [fig8RedsInst_privRedB_eval Dh encPt C protoSignalCodec ℓ hℓ encT (idsOf idA idB) lam qep1 q i X hqX]
        exact allGameQueries_thmB_privRedB_of (2 + 1) qep1 i hTr hChCh hChTr hDl hIj hCr X hX
      · dsimp only [fig8RedsInst, compileSmAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
        exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl
  dsimp only [dslMaps, DslMaps.fig8DslMaps]; self_qep_split qep q hqep
  · rw [v1SessionRedsHaltedRaw_fig8]; exact hInst (qep + 1)
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds]; split_ifs <;>
      [(rw [v1SessionRedsHaltedRaw_fig8]; exact hInst ((q + 4) + 1));
       (dsimp only [dummyFig8CostedReds]; exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl)]
theorem outerChallSimDF_pres_of {P_in P_out : (Fig8DFG Pt ℓ).Domain → Prop}
    (hTr : ∀ P m r, P_in (.inl (.inl (.inl (.inl (.inl (P, m, r)))))) → P_out (.inl (.inl (.inl (.inl (.inl (P, m, none)))))))
    (hCh : ∀ P m0 m1 r (b : Bool), P_in (.inl (.inl (.inl (.inl (.inr (P, m0, m1, r)))))) →
      P_out (.inl (.inl (.inl (.inl (.inl (P, if b then m1 else m0, none)))))))
    (hDl : ∀ P c, P_in (.inl (.inl (.inl (.inr (P, c))))) → P_out (.inl (.inl (.inl (.inr (P, c))))))
    (hIj : ∀ P c, P_in (.inl (.inl (.inr (P, c)))) → P_out (.inl (.inl (.inr (P, c)))))
    (hCr : ∀ P, P_in (.inl (.inr P)) → P_out (.inl (.inr P)))
    (hDf : ∀ P c1 c2, P_in (.inr (P, c1, c2)) → P_out (.inr (P, c1, c2)))
    (X : Fig8AdvDF Pt ℓ) (hqX : X.IsQueryBoundP (· matches Sum.inr _) q)
    (hX : AllGameQueries (G := Fig8DFG Pt ℓ) P_in X) :
    AllGameQueries (G := Fig8DFG Pt ℓ) P_out ((SRed).challSimDF X) := by
  have hRaw : ∀ qep0, AllGameQueries (G := Fig8DFG Pt ℓ) P_out
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep0 q).challSimDF.eval (fun _ => X) ()) :=
    fun qep0 => by
      rw [v1SessionRedsHaltedRaw_eq]; dsimp only []
      by_cases hℓ : ℓ < 10 ^ 6
      · have hqX' : CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF X q := by
          unfold CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF
          convert hqX; rename_i qx; cases qx <;> rfl
        rw [v1SessionRedsPaper_challSimDF_eval ℓ hℓ C K idA idB Dh encPt encT decT lam qep0 q X hqX']
        exact allGameQueries_challSimDF'Paper_of (2 + 1) (qep0 + 1) hTr hCh hDl hIj hCr hDf X hX
      · dsimp only [CryptoVerification.E2E.v1SessionRedsPaper, challSimDF'PaperAtomicProg,
          compileSmDFAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
        exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl
  dsimp only [dslMaps]; self_qep_split qep q hqep
  · exact hRaw qep
  · simp only [SessionCostedHalt.clampSessionCostedReductions_challSimDF]; exact hRaw (q + 4)
theorem fig8ChallSim_pres_natFit (X : Fig8Adv Pt ℓ) (hqX : MakesAtMostQueries X q)
    (hX : AllGameQueries (G := Fig8G Pt ℓ) (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8G Pt ℓ) (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      ((SRed).fig8.challSim X) :=
  fig8ChallSim_pres_of C K idA idB Dh encPt encT decT lam qep q (fun P m r _ => natFieldsFit_fig8Sm_tr P m r)
    (fun P _ _ r _ _ => natFieldsFit_fig8Sm_tr P _ r) (fun _ _ ht => ht) (fun _ _ ht => ht)
    (fun _ _ => trivial) X hqX hX
theorem fig8PrivRedB_pres_natFit (i : ℕ) (X : Fig8Adv Pt ℓ) (hqX : MakesAtMostQueries X q)
    (hX : AllGameQueries (G := Fig8G Pt ℓ) (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8G Pt ℓ) (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      ((SRed).fig8.privRedB i X) :=
  fig8PrivRedB_pres_of C K idA idB Dh encPt encT decT lam qep q i (fun P m r _ => natFieldsFit_fig8Sm_tr P m r)
    (fun P _ _ _ _ r _ _ _ _ => natFieldsFit_fig8Sm_ch P _ _ r)
    (fun P _ _ _ _ r _ _ _ => natFieldsFit_fig8Sm_tr P _ r) (fun _ _ ht => ht) (fun _ _ ht => ht)
    (fun _ _ => trivial) X hqX hX
theorem outerChallSimDF_pres_natFit (X : Fig8AdvDF Pt ℓ)
    (hqX : X.IsQueryBoundP (· matches Sum.inr _) q)
    (hX : AllGameQueries (G := Fig8DFG Pt ℓ) (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc) X) :
    AllGameQueries (G := Fig8DFG Pt ℓ) (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc)
      ((SRed).challSimDF X) :=
  outerChallSimDF_pres_of C K idA idB Dh encPt encT decT lam qep q (fun P m _ _ => natFieldsFit_fig8SmDF_tr P m none)
    (fun P _ _ _ _ _ => natFieldsFit_fig8SmDF_tr P _ none) (fun _ _ ht => ht) (fun _ _ ht => ht)
    (fun _ _ => trivial) (fun _ _ _ ht => ht) X hqX hX
end SessionSelf
end SmSelfProofs

end Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
