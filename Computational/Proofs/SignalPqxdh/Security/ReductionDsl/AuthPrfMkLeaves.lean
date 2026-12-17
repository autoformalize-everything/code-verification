/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfMkShallow -- proof-setup: allow-public-import

/-!
# Leaf List-Length Bounds for the Shallow `PrfMsgKeys` Step

Proves `mkPre_leaves` and `MkCont.post_leaves`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthPrf

open _root_.ReductionDsl
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.AuthSubHops1to3
open OracleSpec OracleComp

theorem finishAuthSendMkPrim_bounded {S : Setup} {n : Nat} (sid : SessionId S)
    (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes) (drKey : DRKey) (rk1 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg msgPlain : Bytes)
    (hst : AuthHybridStateFixed S) (deriveMessageKeys : MessageKeys) (hB : AuthListsBounded n hst) :
    AllLeaves (fun p => AuthListsBounded (n + 1) p.2)
      (finishAuthSendMkPrim S sid uEntry peerPrincipal? bundle m0 m1 ekASk ekAPk ss kemCt
        ephASk ephAPk drKey rk1 mkSeed ck1_1 spqrSalt? pqRatchetMsg msgPlain hst deriveMessageKeys) := by
  unfold finishAuthSendMkPrim
  exact AllLeaves.bind_const _ fun _ =>
    AllLeaves.bind (finishAuthHybridSendPrim_bounded (hB := hB.toAuthHybridListsBounded)
      (hRo := Nat.le_succ_of_le hB.roCache_le) (hRoot := Nat.le_succ_of_le hB.rootRoCache_le) ..)
      fun _ hp => AllLeaves.pure ⟨hp, Nat.le_succ_of_le hB.mkSaltCache_le⟩

private theorem finishAuthRecvMkSlotsPrim_bounded {S : Setup} {n : Nat} (msg : PreKeyMsg)
    (prep : PreparedAuthRecvPrim S) (drKey : DRKey) (rk1 ck1_1 : Bytes) (recvCount' : Nat)
    (mkSaltCache' : List ((SessionId S × Option Bytes) × (Nat × MessageKeys)))
    (slots' : AuthSlotState) (deriveMessageKeys : MessageKeys)
    (hP : PreparedRecvBounded n prep) (hc : mkSaltCache'.length ≤ n + 1) :
    AllLeaves (fun p => AuthListsBounded (n + 1) p.2)
      (finishAuthRecvMkSlotsPrim S msg prep drKey rk1 ck1_1 recvCount' mkSaltCache' slots' deriveMessageKeys) := by
  unfold finishAuthRecvMkSlotsPrim
  refine AllLeaves.bind_const _ fun pt? => AllLeaves.bind (recvFinishTagRunPrim_bounded _ _ _ hP.tag_bounded ?_)
    fun _ hp => AllLeaves.pure ⟨hp, hc⟩
  intro _ _ _ _ _ _ h
  cases pt? with
  | none => cases h
  | some _ =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h
    exact ⟨Nat.le_succ_of_le hP.roCache_le, Nat.le_succ_of_le hP.rootRoCache_le⟩

theorem MkCont.post_leaves {S : Setup} {n : Nat} (c : MkCont S) (mk : MessageKeys) (hc : c.Bounded n) :
    AllLeaves (fun p => AuthListsBounded (n + 1) p.2) (c.post mk) := by
  cases c with
  | send _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact finishAuthSendMkPrim_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc
  | recv _ _ _ _ _ _ _ slots ci? =>
    exact finishAuthRecvMkSlotsPrim_bounded _ _ _ _ _ _ _ slots _ hc.1
      (by have := hc.2; cases ci? with | none => simp; omega | some _ => simp; omega)

@[expose] def PrepSendOk {S : Setup} (n : Nat) : PreparedAuthSend S → Prop
  | .done _ hst' => AuthListsBounded (n + 1) hst'
  | .idealMk .. => True

theorem prepareAuthSendMkPrim_bounded {S : Setup} {n : Nat}
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridStateFixed S) (hB : AuthListsBounded n hst) :
    AllLeaves (PrepSendOk n) (prepareAuthSendMkPrim S sid u bundle m0 m1 hst) := by
  have hD : ∀ r, PrepSendOk n (.done r hst) := fun _ => hB.mono (Nat.le_succ n)
  unfold prepareAuthSendMkPrim
  dsimp only
  iterate 3 refine AllLeaves.ite _ (fun _ => AllLeaves.pure (hD _)) fun _ => ?_
  cases hst.toAuthHybridState.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact AllLeaves.pure (hD _)
  | some p =>
    rcases p with ⟨_, _⟩
    iterate 2 refine AllLeaves.bind_const _ fun _ => AllLeaves.ite _ (fun _ => AllLeaves.pure (hD _)) fun _ => ?_
    iterate 7 refine AllLeaves.bind_const _ fun _ => ?_
    refine AllLeaves.ite _ (fun _ => AllLeaves.pure (hD _)) fun _ => AllLeaves.bind_const _ fun enc? => ?_
    rcases enc? with _ | ⟨_, _⟩
    · exact AllLeaves.pure (hD _)
    iterate 3 refine AllLeaves.bind_const _ fun _ => ?_
    refine AllLeaves.ite _ (fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ =>
        AllLeaves.bind_const _ fun r? => match r? with
          | none => AllLeaves.pure (hD _)
          | some _ => AllLeaves.pure trivial)
      fun _ => ?_
    iterate 4 refine AllLeaves.bind_const _ fun _ => ?_
    refine AllLeaves.bind (AllLeaves.embedUnif (evalHkdfRoPure_length_le _ _ hB.roCache_le)) fun ⟨_, _⟩ hRo =>
      AllLeaves.bind_const _ fun _ =>
      AllLeaves.bind (AllLeaves.embedUnif (evalRootKdfRoPure_length_le _ _ _ hB.rootRoCache_le)) fun ⟨⟨_, _⟩,
        _⟩ hRoot =>
      AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun r? => ?_
    rcases r? with _ | ⟨_, _, _⟩
    · exact AllLeaves.pure (hD _)
    exact AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ =>
      AllLeaves.bind (finishAuthHybridSendPrim_bounded (hB := hB.toAuthHybridListsBounded) (hRo := hRo)
        (hRoot := hRoot) ..)
        fun _ hp => AllLeaves.pure ⟨hp, Nat.le_succ_of_le hB.mkSaltCache_le⟩

@[expose] def MkLeafOk {S : Setup} (n : Nat) (sc : Bool) (R : Prop) : MkPre S → Prop
  | .inl (_, hst') => AuthListsBounded (n + 1) hst'
  | .inr (_, c) => c.Bounded n ∧ (c.isSend = true → sc = false) ∧ (c.isSend = false → R)

theorem mkSendPre_leaves {S : Setup} {n : Nat} (R : Prop) (idx : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridStateFixed S) (sc : Bool) (hB : AuthListsBounded n hst) :
    AllLeaves (MkLeafOk n sc R) (mkSendPre S idx sid u bundle m0 m1 hst sc) := by
  unfold mkSendPre
  refine AllLeaves.bind (prepareAuthSendMkPrim_bounded sid u bundle m0 m1 hst hB) fun prep hprep => ?_
  cases prep with
  | done _ _ => exact AllLeaves.pure hprep
  | idealMk _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only
    have hB' : AuthListsBounded n { hst with slots := (hst.slots.allocSend sid).2 } :=
      ⟨hB.toAuthHybridListsBounded, hB.mkSaltCache_le⟩
    refine AllLeaves.ite _ (fun hc => AllLeaves.bind_const _ fun _ => AllLeaves.pure
        ⟨hB', ⟨fun _ => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact hc.1, fun h => by simp [MkCont.isSend] at h⟩⟩)
      fun _ => AllLeaves.ite _
        (fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ =>
          AllLeaves.bind (finishAuthSendMkPrim_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB') fun ⟨_, _⟩ hp =>
            AllLeaves.pure hp)
        (fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ =>
          AllLeaves.bind (finishAuthSendMkPrim_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB') fun ⟨_, _⟩ hp =>
            AllLeaves.pure hp)

private theorem mkUnmatchedSlotsPre_leaves {S : Setup} {n : Nat} {R : Prop} (hR : R) (idx : Nat)
    (msg : PreKeyMsg) (prep : PreparedAuthRecvPrim S) (drKey : DRKey) (rk1 : Bytes)
    (spqrSalt? : Option Bytes) (rSlot recvCount' : Nat) (cache : AuthMkSaltCache S)
    (slots' : AuthSlotState) (sc : Bool) (hP : PreparedRecvBounded n prep) (hC : cache.length ≤ n) :
    AllLeaves (MkLeafOk n sc R)
      (mkUnmatchedSlotsPre S idx msg prep drKey rk1 spqrSalt? rSlot recvCount' cache slots' sc) := by
  have hFinB : ∀ ck mk, AllLeaves (MkLeafOk n sc R) (do
      let (r, h) ← finishAuthRecvMkSlotsPrim S msg prep drKey rk1 ck recvCount' cache slots' mk
      return Sum.inl (r, h)) :=
    fun _ _ => AllLeaves.bind (finishAuthRecvMkSlotsPrim_bounded _ _ _ _ _ _ _ slots' _ hP (Nat.le_succ_of_le hC))
      fun ⟨_, _⟩ hp => AllLeaves.pure hp
  unfold mkUnmatchedSlotsPre
  exact AllLeaves.ite _
    (fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.ite _
      (fun _ => AllLeaves.pure ⟨⟨hP, hC⟩, ⟨fun h => by simp [MkCont.isSend] at h, fun _ => hR⟩⟩)
      (fun _ => AllLeaves.bind_const _ fun _ => hFinB _ _))
    (fun _ => AllLeaves.ite _
      (fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => hFinB _ _)
      (fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ =>
        hFinB _ _))

private theorem mkMatchedSameEphSlotsPre_leaves {S : Setup} {n : Nat} {R : Prop} (hR : R)
    (idx : Nat) (msg : PreKeyMsg) (prep : PreparedAuthRecvPrim S)
    (s : IdealAuthSession S) (sIdx : Nat) (spqrSalt? : Option Bytes) (recvCount : Nat)
    (cache : AuthMkSaltCache S) (slots : AuthSlotState) (sc : Bool)
    (hP : PreparedRecvBounded n prep) (hC : cache.length ≤ n) :
    AllLeaves (MkLeafOk n sc R)
      (mkMatchedSameEphSlotsPre S idx msg prep s sIdx spqrSalt? recvCount cache slots) := by
  have hFin : ∀ c (hc : c.length ≤ n + 1) mk, AllLeaves (MkLeafOk n sc R)
      (do
        let (r, h) ← finishAuthRecvMkSlotsPrim S msg prep s.drKey s.rk1 s.ck1_1 (recvCount + 1) c slots mk
        return Sum.inl (r, h)) :=
    fun _ hc _ => AllLeaves.bind (finishAuthRecvMkSlotsPrim_bounded _ _ _ _ _ _ _ slots _ hP hc) fun ⟨_, _⟩ hp =>
      AllLeaves.pure hp
  unfold mkMatchedSameEphSlotsPre
  dsimp only
  refine AllLeaves.ite _
    (fun _ => AllLeaves.ite _ (fun _ => hFin _ (Nat.le_succ_of_le hC) _) fun _ => ?_)
    (fun _ => AllLeaves.ite _
      (fun _ => AllLeaves.ite _ (fun _ => hFin _ (Nat.le_succ_of_le hC) _) fun _ => ?_)
      (fun _ => AllLeaves.bind_const _ fun _ => hFin _ (Nat.le_succ_of_le hC) _))
  · cases cache.find? (fun (k, _) => mkSaltKeyMatch k s.sid spqrSalt?) with
    | some _ => exact hFin _ (Nat.le_succ_of_le hC) _
    | none => exact AllLeaves.pure ⟨⟨hP, hC⟩, ⟨fun h => by simp [MkCont.isSend] at h, fun _ => hR⟩⟩
  · cases cache.find? (fun (k, _) => mkSaltKeyMatch k s.sid spqrSalt?) with
    | some _ => exact hFin _ (Nat.le_succ_of_le hC) _
    | none =>
      exact AllLeaves.bind_const _ fun _ => hFin _ (by simp; omega) _

theorem mkRecvPre_leaves {S : Setup} {n : Nat} {R : Prop} (hR : R) (idx : Nat)
    (msg : PreKeyMsg) (prep? : Option (PreparedAuthRecvPrim S))
    (hst : AuthHybridStateFixed S) (sc : Bool) (hB : AuthListsBounded n hst)
    (hprep : ∀ prep, prep? = some prep → PreparedRecvBounded n prep) :
    AllLeaves (MkLeafOk n sc R) (mkRecvPre S idx msg prep? hst sc) := by
  have hMk : hst.mkSaltCache.length ≤ n + 1 := Nat.le_succ_of_le hB.mkSaltCache_le
  unfold mkRecvPre
  cases prep? with
  | none => exact AllLeaves.pure ⟨(hB.mono (Nat.le_succ n)).toAuthHybridListsBounded, hMk⟩
  | some prep =>
    have hP := hprep prep rfl
    have hTagNone : AllLeaves (MkLeafOk n sc R) (do
        let (resp, hst') ← prep.finishTag.runPrim S true none
        return Sum.inl (resp, AuthHybridStateFixed.mk hst' (hst.recvCount + 1) hst.mkSaltCache hst.slots)) :=
      AllLeaves.bind (recvFinishTagRunPrim_bounded _ _ _ hP.tag_bounded fun _ _ _ _ _ _ h => by cases h)
        fun ⟨_, _⟩ hp => AllLeaves.pure ⟨hp, hMk⟩
    dsimp only
    refine AllLeaves.ite _ (fun _ => ?_) fun _ => ?_
    · cases prep.matchedSess? with
      | some _ =>
        exact AllLeaves.ite _
          (fun _ => AllLeaves.bind_const _ fun r? => match r? with
            | none => hTagNone
            | some _ => mkMatchedSameEphSlotsPre_leaves hR _ _ _ _ _ _ _ _ _ sc hP hB.mkSaltCache_le)
          (fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun r? => match r? with
            | none => hTagNone
            | some _ => mkUnmatchedSlotsPre_leaves hR _ _ _ _ _ _ _ _ _ _ sc hP hB.mkSaltCache_le)
      | none =>
        exact AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun r? =>
          match r? with
          | none => hTagNone
          | some _ => mkUnmatchedSlotsPre_leaves hR _ _ _ _ _ _ _ _ _ _ sc hP hB.mkSaltCache_le
    · refine AllLeaves.bind (AllLeaves.embedUnif (evalHkdfRoPure_length_le _ _ hP.roCache_le)) fun ⟨_, _⟩ hRo =>
        AllLeaves.bind (AllLeaves.embedUnif (evalRootKdfRoPure_length_le _ _ _ hP.rootRoCache_le)) fun ⟨⟨_, _⟩,
          _⟩ hRoot =>
        AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun r? => ?_
      rcases r? with _ | ⟨_, _⟩
      · exact hTagNone
      refine AllLeaves.bind_const _ fun _ => AllLeaves.bind_const _ fun pt? =>
        AllLeaves.bind (recvFinishTagRunPrim_bounded _ _ _ hP.tag_bounded ?_) fun ⟨_, _⟩ hp =>
          AllLeaves.pure ⟨hp, hMk⟩
      intro _ _ _ _ _ _ h
      cases pt? with
      | none => cases h
      | some _ =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, _, rfl, rfl⟩ := h
        exact ⟨hRo, hRoot⟩

theorem mkPre_leaves {S : Setup} {n : Nat} (idx : Nat) (q : AuthQuery S)
    (hst : AuthHybridStateFixed S) (sc : Bool) (hB : AuthListsBounded n hst) :
    AllLeaves (fun (p : MkPre S) => match p with
        | .inl (_, hst') => AuthListsBounded (n + 1) hst'
        | .inr (_, c) => c.Bounded n ∧ (c.isSend = true → sc = false) ∧
            (c.isSend = false → isAuthRecvQuery (.inr q : Nat ⊕ AuthQuery S)))
      (mkPre S idx q hst sc) := by
  have hB' : AuthListsBounded (n + 1) hst := hB.mono (Nat.le_succ n)
  suffices h : AllLeaves (MkLeafOk n sc (isAuthRecvQuery (.inr q : Nat ⊕ AuthQuery S))) (mkPre S idx q hst sc) from
    AllLeaves.mono h fun p hp => by rcases p with ⟨_, _⟩ | ⟨_, _⟩ <;> exact hp
  have hOther : ∀ q', AllLeaves (MkLeafOk n sc (isAuthRecvQuery (.inr q : Nat ⊕ AuthQuery S)))
      (Sum.inl <$> AuthSubHops1to3.stepAuthOtherPrim S q' hst) := fun q' => by
    rw [map_eq_bind_pure_comp]
    exact AllLeaves.bind (stepAuthOtherPrim_bounded q' hst hB) fun ⟨_, _⟩ hp => AllLeaves.pure hp
  cases q <;> unfold mkPre
  case sendOPK | sendNoOPK =>
    exact AllLeaves.ite _ (fun _ => AllLeaves.pure hB') fun _ =>
      mkSendPre_leaves _ idx _ _ _ _ _ hst sc hB
  case recvOPK =>
      exact AllLeaves.bind (prepareAuthHybridRecvOPKPrim_bounded _ _ _ _ _ hB.toAuthHybridListsBounded) fun _ =>
      mkRecvPre_leaves trivial idx _ _ hst sc hB
  case recvNoOPK =>
      exact AllLeaves.bind (prepareAuthHybridRecvNoOPKPrim_bounded _ _ _ _ _ hB.toAuthHybridListsBounded) fun _ =>
      mkRecvPre_leaves trivial idx _ _ hst sc hB
  all_goals exact hOther _

end SignalPqxdh.Security.ReductionDsl.AuthPrf
