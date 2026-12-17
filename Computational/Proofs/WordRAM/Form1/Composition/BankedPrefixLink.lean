/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker -- proof-setup: allow-public-import RAMPhaseMPrimWordsAt, sessMPrimLeafPredsEqOn, SessMixMapsPurePreds, SessionRAMLinkWAbs, slotMultiWireAnsFit, AdvEqW, Classes, WFits appear in public definitions

/-!
# `PrefixCtx` `768`-Bit Codec & Slack Interface (`BankedPrefixLink`)

Provides `sessionStepTimeMax_ge_nIO`, `encode_prefixCtx_eq_take_768`, `ramRunHaltsTimedWords`,
`RAMPhaseHaltsTimedWords`, `PrefixSessMPrimRAMWithinSlack`, and
`SessionPrefixChainInLeafClassesSlack` for `#67 COMP-SESS-1`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMCfg RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt evalRAMPhase instBitCodecBitVec instBitCodecProd
  instBitCodecVector ramLoad ramProgramBits ramQueryPreOK ramStepWithin supportAnsAt unpackWords)
open _root_.MainSecurity.RAMBound (ramTime)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes SessAdv stageOneAsProbComp)
open CryptoVerification.E2E.RAM (PrefixCtx SessPrimArgs SessionRAMFamily sessionWireMin)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA SessionGroupAndKemOK
  mprimAnsBudget sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax
  sessionTimeH simMPrimAdv)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (decode_prefixCtx_take_768)
open Computational.Proofs.WordRAM.Session.AbstractBridge (slotMultiWireAnsFit)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW Classes WFits)

/-- `sessionStepTimeMax ℓ qep qInst n` dominates `3072 * (sessionIOBound ℓ qep n + 1)`. -/
theorem sessionStepTimeMax_ge_nIO (ℓ qep qInst n : ℕ) :
    3072 * (sessionIOBound ℓ qep n + 1) ≤ sessionStepTimeMax ℓ qep qInst n := by
  unfold sessionStepTimeMax ramTime
  have hQ : 3 * (sessionIOBound ℓ qep n + 1) ≤ (qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h1024 : 3072 * (sessionIOBound ℓ qep n + 1) ≤
      1024 * ((qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1)) := by
    rw [show (3072 : ℕ) * _ = 1024 * (3 * (sessionIOBound ℓ qep n + 1)) by ring]
    exact Nat.mul_le_mul_left 1024 hQ
  exact le_trans h1024 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

private theorem testBit_bitsToNat :
    ∀ (bs : List Bool) (i : ℕ) (hi : i < bs.length), (bitsToNat bs).testBit i = bs[i]
  | [], _, hi => by simp at hi
  | b :: _, 0, _ => by cases b <;> simp [bitsToNat]
  | b :: tl, i + 1, hi => by
      have hDiv : ((if b then 1 else 0) + 2 * bitsToNat tl) / 2 = bitsToNat tl := by
        cases b <;> (simp; try omega)
      rw [Nat.testBit_succ]
      change (((if b then 1 else 0) + 2 * bitsToNat tl) / 2).testBit i = tl[i]'(by simp at hi; omega)
      rw [hDiv]; exact testBit_bitsToNat tl i (by simp at hi; omega)

private theorem encode_of_decode_bitVec (m : ℕ) {bs rem : List Bool} {v : BitVec m}
    (h : BitCodec.decode (α := BitVec m) bs = some (v, rem)) :
    BitCodec.encode v = bs.take m ∧ rem = bs.drop m := by
  unfold BitCodec.decode instBitCodecBitVec at h; dsimp only at h
  split at h
  · simp at h
  · rename_i hlt; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hsLen : (bs.take m).length = m := List.length_take_of_le (Nat.le_of_not_lt hlt)
    refine ⟨?_, rfl⟩
    change (List.ofFn fun i : Fin m =>
      (BitVec.ofNat m (bitsToNat (bs.take m))).getLsbD i.val) = bs.take m
    apply List.ext_getElem (by simp [hsLen]) fun i hi1 _ => by
      have hiM : i < m := by simpa using hi1
      simp only [List.getElem_ofFn, BitVec.getLsbD_ofNat, hiM, decide_true, Bool.true_and]
      exact testBit_bitsToNat (bs.take m) i (by omega)

private theorem encode_of_decode_vector_bitVec8 :
    ∀ (m : ℕ) {bs rem : List Bool} {v : List.Vector (BitVec 8) m},
      instBitCodecVector.decodeVector (α := BitVec 8) m bs = some (v, rem) →
      BitCodec.encode v = bs.take (8 * m) ∧ rem = bs.drop (8 * m)
  | 0, _, _, _, h => by
      simp only [instBitCodecVector.decodeVector, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  | m + 1, bs, _, _, h => by
      simp only [instBitCodecVector.decodeVector] at h
      rcases hx : BitCodec.decode (α := BitVec 8) bs with _ | ⟨x, r1⟩ <;> rw [hx] at h
      · simp at h
      · dsimp only [Bind.bind, Option.bind] at h
        rcases hxs : instBitCodecVector.decodeVector (α := BitVec 8) m r1 with _ | ⟨xs, r2⟩ <;>
          rw [hxs] at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          obtain ⟨hEx, rfl⟩ := encode_of_decode_bitVec 8 hx
          obtain ⟨hExs, rfl⟩ := encode_of_decode_vector_bitVec8 m hxs
          have hMul : 8 * (m + 1) = 8 + 8 * m := by omega
          exact ⟨by
            change (x ::ᵥ xs).toList.flatMap BitCodec.encode = bs.take (8 * (m + 1))
            rw [List.Vector.toList_cons, List.flatMap_cons, hEx, hMul, List.take_add]
            exact congrArg (bs.take 8 ++ ·) hExs,
            by rw [List.drop_drop, hMul, Nat.add_comm 8]⟩

private theorem encode_of_decode_identityKey {bs rem : List Bool} {ik : IdentityKey}
    (h : BitCodec.decode (α := IdentityKey) bs = some (ik, rem)) :
    BitCodec.encode ik = bs.take 256 ∧ rem = bs.drop 256 := by
  simp only [BitCodec.decode, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨_, _⟩, ⟨⟨_, _⟩, hv, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩ := h
  exact encode_of_decode_vector_bitVec8 32 hv

private theorem encode_of_decode_prod {α β : Type} [BitCodec α] [BitCodec β] {n m : ℕ}
    (hα : ∀ {bs rem : List Bool} {a : α},
      BitCodec.decode bs = some (a, rem) → BitCodec.encode a = bs.take n ∧ rem = bs.drop n)
    (hβ : ∀ {bs rem : List Bool} {b : β},
      BitCodec.decode bs = some (b, rem) → BitCodec.encode b = bs.take m ∧ rem = bs.drop m)
    {bs rem : List Bool} {p : α × β} (h : BitCodec.decode bs = some (p, rem)) :
    BitCodec.encode p = bs.take (n + m) ∧ rem = bs.drop (n + m) := by
  unfold BitCodec.decode instBitCodecProd at h; dsimp only at h
  rcases h1 : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩ <;> rw [h1] at h
  · simp at h
  · dsimp only [Bind.bind, Option.bind] at h
    rcases h2 : BitCodec.decode (α := β) r1 with _ | ⟨b, r2⟩ <;> rw [h2] at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      obtain ⟨hEa, rfl⟩ := hα h1; obtain ⟨hEb, rfl⟩ := hβ h2
      exact ⟨by change BitCodec.encode a ++ BitCodec.encode b = bs.take (n + m)
                rw [hEa, hEb, List.take_add],
        by rw [List.drop_drop]⟩

/-- Any bitstring `bs` that decodes to `(ctx : PrefixCtx, rem)` has length `≥ 768` and its
`768`-bit prefix `bs.take 768` is bit-for-bit identical to `BitCodec.encode ctx`. -/
theorem encode_prefixCtx_eq_take_768 {bs rem : List Bool} {ctx : PrefixCtx}
    (h : BitCodec.decode (α := PrefixCtx) bs = some (ctx, rem)) :
    768 ≤ bs.length ∧ BitCodec.encode ctx = bs.take 768 :=
  ⟨(decode_prefixCtx_take_768 h).1,
   (encode_of_decode_prod encode_of_decode_identityKey
      (encode_of_decode_prod encode_of_decode_identityKey (encode_of_decode_bitVec 256)) h).1⟩

/-- Step-inductive halting certificate extending `ramRunHaltsStepAtTimed` with cumulative
`false :: _` (`MPrimGA`) `.query` I/O words `wAcc` (`c'.time - c.time - 1`). -/
@[expose] def ramRunHaltsTimedWords {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop) :
    ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _ => False
  | fuel + 1, wAcc, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' =>
            let dw :=
              match p[c.pc]? with
              | some (.query ptr len _ _) =>
                  if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                      some false then
                    c'.time - c.time - 1
                  else 0
              | _ => 0
            ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel (wAcc + dw) c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ c'.time c'.queries wAcc

/-- Phase-level counterpart of `ramRunHaltsTimedWords` starting at `wAcc = 0`. -/
@[expose] def RAMPhaseHaltsTimedWords {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsTimedWords spec w p T Q S ansBudget memOK post T 0 c₀

/-- **Slack-aware 2-stage native prefix predicate (`PrefixSessMPrimRAMWithinSlack`).** -/
@[expose] def PrefixSessMPrimRAMWithinSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w n_sess nAns T_ki D_B q_sm c_pref : ℕ) {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) : Prop :=
  (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) q_sm) ∧
  (∀ o ∈ support oa_ram, AllGameQueriesFit n_sess (A_sm_ram o)) ∧
  ∃ (r T_exec c_exec W_mp : ℕ) (p₁ p₂ : RAMProgram r) (encSt : St → RAMSnapshot r) (Sp : ℕ),
    ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B ∧
    T_exec + 600 * c_exec + 12 * W_mp + 20000 ≤ T_ki ∧
    c_exec ≤ c_pref ∧
    RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r) [] ∧
    RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ,
          t₁ + T₂ ≤ T_exec ∧
          q₁ + c₂ ≤ c_exec ∧
          w₁ + W₂ ≤ W_mp ∧
          RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
            snap₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            snap₁ [])
      (RAMSnapshot.empty r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false)
      p₁ T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r) [] ∧
    (∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) ∧
    (∃ (ctx₀ : PrefixCtx)
        (g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × St))
        (g₂ : PrefixCtx × St → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool),
      IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0 ∧
      (∀ o ∈ support g₁, IsQueryBoundP (g₂ o) (fun q => q matches .inr (.inr _)) q_sm) ∧
      IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inl _)) c_pref ∧
      eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        ((fun p : List Bool × RAMSnapshot r => (decodeOrDefault ctx₀ p.1, p.2)) <$>
          evalRAMPhase w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r) [])
        (Prod.map id encSt <$> g₁) ∧
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) =ᵈ oa_ram ∧
      (∀ o ∈ support g₁,
        eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          (Prod.fst <$> evalRAMPhase w RAMMacros.none p₂ T_exec (encSt o.2) [] >>=
            fun out => pure (decodeOrDefault false out))
          (g₂ o)) ∧
      (∀ o ∈ support oa_ram,
        eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
          (A_sm_ram o) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o))))

/-- Slack-aware counterpart of `SessionPrefixChainInLeafClasses`. -/
@[expose] def SessionPrefixChainInLeafClassesSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey)
    (decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_ki D_B c_pref : ℕ),
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
    Fits w D_B →
    ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
      PrefixSessMPrimRAMWithinSlack ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
      let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let T_H := sessionTimeH ℓ qep qInst T_ki n
      let D_H := sessionDescH D_sess D_B
      let c_H := c_pref + sessionPrimCap ℓ qep qInst
      SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H)
        (fun o => (D w nIO hWin C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q).toMaps
          P_args w q qep)
        A_sm_ram ∧
      ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
        SessionRAMLinkWAbs ℓ w nIO WF (D w nIO hWin) Kc ∧
        slotMultiWireAnsFit ℓ (WF C qep q).slot ∧
        ∀ X, (Kc C qep q).slot X →
          ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ nIO) X₀

end Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
