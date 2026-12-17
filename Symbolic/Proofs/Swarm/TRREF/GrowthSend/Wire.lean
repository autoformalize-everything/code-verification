/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.TRREF.GrowthRecv.HelpersB -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SHARED.StateSizePure

/-!
# SPQR V1 Send-Path Chain Weight & Parameter Preservation

Proves chain weight growth and `params` preservation under `Chain.sendKey`
(`chain_sendKey_weight_and_params`) and the trivial `inner = none` send growth bound.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF

open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open Symbolic.Swarm.TRREF.GrowthRecv

theorem spqr_send_inner_none_growth (st : Bytes) :
    SpqrOooBounded ([] : Bytes) ∧ ([] : Bytes).length ≤ st.length + 2^14 :=
  ⟨spqrOooBounded_nil, Nat.zero_le _⟩

private theorem clearSendNextPrefix_le1_weight_le {n : Nat} (hn : n ≤ 1)
    (links : List ChainEpoch) :
    (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32
      ((Chain.clearSendNextPrefix n links).map linkToPb)).length ≤
    (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (links.map linkToPb)).length + 44 := by
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · simp [Chain.clearSendNextPrefix]
  · cases links with
    | nil => simp [Chain.clearSendNextPrefix]
    | cons x xs =>
      simp only [Chain.clearSendNextPrefix, List.map, encodeRepeatedMessage_cons, List.length_append]
      have hclear : (EpochDirectionPB.encodeRaw x.send.clearNext.intoPb).length ≤
          (EpochDirectionPB.encodeRaw x.send.intoPb).length + 0 := by
        simp only [ChainEpochDirection.clearNext, ChainEpochDirection.intoPb,
          EpochDirectionPB.encodeRaw, List.length_append]
        have hempty : Proto.encodeBytesField 2#32 [] = [] := rfl
        rw [hempty, List.length_nil]; omega
      have hlink := linkToPb_modify_send_le x x.send.clearNext 0 hclear
      dsimp only [linkToPb] at hlink ⊢; omega

private theorem nextKey_encodeRaw_le {hkdf : HkdfFn} {ced ced' : ChainEpochDirection}
    {out : BitVec 32 × Bytes} (h : ced.nextKey hkdf = .ok (ced', out)) :
    (EpochDirectionPB.encodeRaw ced'.intoPb).length ≤
      (EpochDirectionPB.encodeRaw ced.intoPb).length + 76 := by
  unfold ChainEpochDirection.nextKey ChainEpochDirection.nextKeyInternal at h
  rcases except_bind_eq_ok h with ⟨⟨next', ctr', out0⟩, hnk, h⟩
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩
  split at hnk; · contradiction
  split at hnk; · contradiction
  rcases Prod.mk.inj (Except.ok.inj hnk) with ⟨rfl, _⟩
  simp only [ChainEpochDirection.intoPb, EpochDirectionPB.encodeRaw, List.length_append]
  have := encodeUint32Field_length_le 1#32 ctr'
  have := encodeBytesField_length_le 2#32
    ((hkdf (List.replicate 32 0#8) ced.next
      (CryptoGames.HMAC.toBEBytes 4 (ced.ctr + 1#32) ++ chainNextInfo) 64).take 32)
  have : ((hkdf (List.replicate 32 0#8) ced.next
      (CryptoGames.HMAC.toBEBytes 4 (ced.ctr + 1#32) ++ chainNextInfo) 64).take 32).length ≤ 32 := by
    simp
  omega

theorem chain_sendKey_weight_and_params {hkdf : HkdfFn} {c1 c2 : Chain} {ep : Epoch}
    {out : BitVec 32 × Bytes} (h : c1.sendKey hkdf ep = .ok (c2, out)) :
    chainWeight c2.intoPb ≤ chainWeight c1.intoPb + 164 ∧ c2.params = c1.params := by
  unfold Chain.sendKey at h; split at h; · contradiction
  rcases except_bind_eq_ok h with ⟨epochIndex0, _, h⟩; dsimp only at h
  generalize hself1 :
    (if (c1.sendEpoch != ep) = true then
      let dropCount := epochIndex0 - EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH
      let epochIndex' := epochIndex0 - dropCount
      let links1 := c1.links.drop dropCount
      let links2 := Chain.clearSendNextPrefix epochIndex' links1
      ({ c1 with sendEpoch := ep, links := links2 }, epochIndex')
    else (c1, epochIndex0)) = pair1 at h
  rcases pair1 with ⟨self1, epochIndex⟩
  have hself1_le :
      (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (self1.links.map linkToPb)).length ≤
      (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (c1.links.map linkToPb)).length + 44 ∧
      self1.nextRoot = c1.nextRoot ∧ self1.params = c1.params := by
    split at hself1
    · rcases Prod.mk.inj hself1 with ⟨rfl, _⟩; refine ⟨?_, rfl, rfl⟩
      have hle1 : epochIndex0 - (epochIndex0 - EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH) ≤ 1 := by
        simp only [EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH]; omega
      have hc := clearSendNextPrefix_le1_weight_le hle1
        (c1.links.drop (epochIndex0 - EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH))
      have hd := encodeRepeatedMessage_drop_le ChainEpochPB.encodeRaw 3#32
        (epochIndex0 - EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH) (c1.links.map linkToPb)
      rw [← List.map_drop] at hd; dsimp only at hc hd ⊢; omega
    · rcases Prod.mk.inj hself1 with ⟨rfl, _⟩; exact ⟨by omega, rfl, rfl⟩
  dsimp only at h
  cases hget : self1.links[epochIndex]? with
  | none => simp [hget] at h
  | some link =>
    rw [hget] at h; dsimp only [Bind.bind, Except.bind] at h
    rcases except_bind_eq_ok h with ⟨⟨send', out'⟩, hnk, h⟩
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩
    have hnk_len := nextKey_encodeRaw_le (ChainResult.ofPanic_eq_ok.mp hnk)
    have hmod := linkToPb_modify_send_le link send' 76 hnk_len
    have hget_map : (self1.links.map linkToPb)[epochIndex]? = some (linkToPb link) := by
      rw [List.getElem?_map, hget]; rfl
    have hset := encodeRepeatedMessage_set_le ChainEpochPB.encodeRaw 3#32 120
      (self1.links.map linkToPb) epochIndex (linkToPb link) (linkToPb { link with send := send' })
      hget_map (by omega)
    rcases hself1_le with ⟨hlinks_le, hroot_eq, hparams_eq⟩
    refine ⟨?_, hparams_eq⟩
    change (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32
      ((self1.links.set epochIndex { link with send := send' }).map linkToPb)).length +
      self1.nextRoot.length ≤
      (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (c1.links.map linkToPb)).length +
      c1.nextRoot.length + 164
    rw [List.map_set, hroot_eq]; omega

end Symbolic.Swarm.TRREF
