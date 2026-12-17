/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import transitive re-export for downstream FS callers
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AllGameQueries appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import BitCodec/Fig8G appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs  -- proof-setup: allow-public-import transitive re-export for downstream FS callers
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-!
# Shared Target-Query Characterizations & `BitCodec` Bounds for FS Reductions
**Not trusted.** Exports `QueryFits`, `AllGameQueriesFit` combinators, `lPubOf protoSignalCodec`
encoded-length dominance (`encode_lPubOf_le_encode_lct`), `encode_lBlank_len`, and
`fig8EqualPubChall`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.LibsignalSession (ProtoSignalMessage PublicKey SignalMessage macLength
  signalWireCodec)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lPubOf)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalProtoCodec (WireType decodeKey decodeLoop decodeVarint
  decodeVarintAux emptyProtoSignalMessage mergeBytes mergeField mergeUint32 protoSignalCodec
  recursionLimit skipBytes skipField skipGroup skipScalar)
open CryptoVerification.LibsignalSession (LCt)
open MainSecurity (AllGameQueriesFit BitCodec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bv8_list_len
  encode_nat_len_le encode_option_none_len encode_option_some_len encode_plain_len encode_prod_len
  encode_salt32_len)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)

namespace Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs

/-! ## 1. Reusable `AllGameQueries` and `AllGameQueriesFit` combinators -/

/-- Named predicate wrapper for `(BitCodec.encode t).length ≤ B`. -/
@[expose] def QueryFits {α : Type} [BitCodec α] (B : ℕ) (t : α) : Prop :=
  (BitCodec.encode t).length ≤ B
theorem allGameQueriesFit_eq {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain] (B : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit B oa = AllGameQueries (QueryFits B) oa := rfl
theorem allGameQueries_mono {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} (hPQ : ∀ t, P t → Q t)
    {oa : OracleComp (unifSpec + G) α} (h : AllGameQueries P oa) : AllGameQueries Q oa :=
  SessPresNatFitProofs.allGameQueries_mono hPQ h
theorem allGameQueriesFit_mono {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain] {B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) {α : Type} {oa : OracleComp (unifSpec + G) α} (h : AllGameQueriesFit B₁ oa) :
    AllGameQueriesFit B₂ oa := allGameQueries_mono (fun _ ht => Nat.le_trans ht hB) h
theorem allGameQueries_and {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α} :
    AllGameQueries (fun t => P t ∧ Q t) oa ↔ AllGameQueries P oa ∧ AllGameQueries Q oa :=
  SessPresNatFitProofs.allGameQueries_and

/-! ## 2. `BitCodec` bit-length bounds for `lPubOf protoSignalCodec`, `lBlank`, and `ℕ` -/
theorem encode_nat_len_le_of_lt_two_pow {w i : ℕ} (hw192 : w ≤ 192) (hi : i < 2 ^ w) :
    (BitCodec.encode i).length ≤ 388 := by
  have hlen := encode_nat_len_le i
  have h192 : i + 1 ≤ 2 ^ 192 := by
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192; omega
  by_cases hi1 : i + 1 < 2 ^ 192
  · have hlog : Nat.log 2 (i + 1) < 192 := Nat.log_lt_of_lt_pow (by positivity) hi1; omega
  · have heq : i + 1 = 2 ^ 192 := by omega
    rw [heq, Nat.log_pow (by decide : 1 < 2)] at hlen; omega
theorem encode_lBlank_len (ℓ : ℕ) (pm : LibsignalMsgPublicPart × Plain ℓ) :
    (BitCodec.encode (lBlank ℓ pm)).length = (BitCodec.encode pm).length := by
  rcases pm with ⟨_, _⟩; simp only [lBlank, encode_prod_len, encode_plain_len]
private def protoPubBytes (m : ProtoSignalMessage) : ℕ :=
  (m.pqRatchet.getD []).length + (m.addresses.getD []).length
private theorem decodeVarintAux_rest_le :
    ∀ (bs : List (BitVec 8)) (i : ℕ) (acc : BitVec 64) (v : BitVec 64) (rest : List (BitVec 8)),
      decodeVarintAux i acc bs = some (v, rest) → rest.length ≤ bs.length
  | [], _, _, _, _, h => by simp [decodeVarintAux] at h
  | b :: bs, i, acc, v, rest, h => by
    unfold decodeVarintAux at h; dsimp only at h
    split_ifs at h with h1 h2 h3
    · injection h with hp; rcases Prod.mk.inj hp with ⟨_, rfl⟩; exact Nat.le_succ _
    · exact Nat.le_trans (decodeVarintAux_rest_le bs (i + 1) _ v rest h) (Nat.le_succ _)
private theorem decodeVarint_rest_le {bs rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = some (v, rest)) : rest.length ≤ bs.length :=
  decodeVarintAux_rest_le bs 0 0 v rest h
private theorem decodeKey_rest_le {bs rest : List (BitVec 8)} {tw : ℕ × WireType}
    (h : decodeKey bs = some (tw, rest)) : rest.length ≤ bs.length := by
  unfold decodeKey at h
  rcases hdv : decodeVarint bs with _ | ⟨key, r⟩ <;> rw [hdv] at h
  · cases h
  · dsimp only at h
    rcases hwt : WireType.ofNat? (key.toNat % 8) with _ | wt <;> rw [hwt] at h
    · split_ifs at h
    · dsimp only at h; split_ifs at h
      injection h with hp; rcases Prod.mk.inj hp with ⟨_, rfl⟩; exact decodeVarint_rest_le hdv
private theorem skipBytes_rest_le {n : ℕ} {bs rest : List (BitVec 8)}
    (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  unfold skipBytes at h; split_ifs at h; injection h with h'; subst h'
  simp only [List.length_drop]; omega
private theorem skipScalar_rest_le {wt : WireType} {bs rest : List (BitVec 8)}
    (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  cases wt with
  | varint =>
    unfold skipScalar at h
    rcases hdv : decodeVarint bs with _ | ⟨_, r⟩ <;> rw [hdv] at h
    · cases h
    · injection h with h'; subst h'; exact decodeVarint_rest_le hdv
  | sixtyFourBit | thirtyTwoBit => unfold skipScalar at h; exact skipBytes_rest_le h
  | lengthDelimited =>
    unfold skipScalar at h
    rcases hdv : decodeVarint bs with _ | ⟨len, r⟩ <;> rw [hdv] at h
    · cases h
    · exact Nat.le_trans (skipBytes_rest_le h) (decodeVarint_rest_le hdv)
  | startGroup | endGroup => simp [skipScalar] at h
private theorem skipField_and_skipGroup_rest_le :
    ∀ fuel : ℕ,
      (∀ depth tag wt bs rest, skipField fuel depth tag wt bs = some rest → rest.length ≤ bs.length) ∧
      (∀ depth tag bs rest, skipGroup fuel depth tag bs = some rest → rest.length ≤ bs.length)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [skipField] at h, fun _ _ _ _ h => by simp [skipGroup] at h⟩
  | fuel + 1 => by
    obtain ⟨ihF, ihG⟩ := skipField_and_skipGroup_rest_le fuel
    refine ⟨fun depth tag wt bs rest h => ?_, fun depth tag bs rest h => ?_⟩
    · unfold skipField at h; split_ifs at h
      cases wt with
      | endGroup => simp at h
      | startGroup => exact ihG depth tag bs rest h
      | _ => exact skipScalar_rest_le h
    · unfold skipGroup at h
      rcases hdk : decodeKey bs with _ | ⟨⟨itag, iwt⟩, r1⟩ <;> rw [hdk] at h
      · cases h
      · have hr1 := decodeKey_rest_le hdk
        cases iwt with
        | endGroup => dsimp only at h; split_ifs at h; injection h with h'; subst h'; exact hr1
        | _ =>
          dsimp only at h
          rcases hsf : skipField fuel (depth - 1) itag _ r1 with _ | r2 <;> rw [hsf] at h
          · cases h
          · exact Nat.le_trans (ihG depth tag r2 rest h) (Nat.le_trans (ihF _ _ _ _ _ hsf) hr1)
private theorem mergeBytes_len_le {wt : WireType} {bs v rest : List (BitVec 8)}
    (h : mergeBytes wt bs = some (v, rest)) : v.length + rest.length ≤ bs.length := by
  unfold mergeBytes at h; split_ifs at h
  rcases hdv : decodeVarint bs with _ | ⟨len, r⟩ <;> rw [hdv] at h
  · cases h
  · dsimp only at h; split_ifs at h; injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    have hr := decodeVarint_rest_le hdv; simp only [List.length_take, List.length_drop]; omega
private theorem mergeUint32_rest_le {wt : WireType} {bs rest : List (BitVec 8)} {v : BitVec 32}
    (h : mergeUint32 wt bs = some (v, rest)) : rest.length ≤ bs.length := by
  unfold mergeUint32 at h; split_ifs at h
  rcases hdv : decodeVarint bs with _ | ⟨_, r⟩ <;> rw [hdv] at h
  · cases h
  · injection h with hp; rcases Prod.mk.inj hp with ⟨_, rfl⟩; exact decodeVarint_rest_le hdv
private theorem mergeField_pubBytes_le {m m' : ProtoSignalMessage} {tag : ℕ} {wt : WireType}
    {bs rest : List (BitVec 8)} (h : mergeField m tag wt bs = some (m', rest)) :
    protoPubBytes m' + rest.length ≤ protoPubBytes m + bs.length := by
  match tag with
  | 1 | 4 | 5 | 6 =>
    unfold mergeField at h
    rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩ <;> rw [hm] at h
    · cases h
    · injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hmb := mergeBytes_len_le hm; dsimp only [protoPubBytes, Option.getD]; omega
  | 2 | 3 =>
    unfold mergeField at h
    rcases hm : mergeUint32 wt bs with _ | ⟨v, r⟩ <;> rw [hm] at h
    · cases h
    · injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hmu := mergeUint32_rest_le hm; dsimp only [protoPubBytes]; omega
  | 0 | _ + 7 =>
    unfold mergeField at h
    rcases hsf : skipField (2 * bs.length + 2) recursionLimit _ wt bs with _ | r <;> rw [hsf] at h
    · cases h
    · injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hsr := (skipField_and_skipGroup_rest_le (2 * bs.length + 2)).1 _ _ _ _ _ hsf; omega
private theorem decodeLoop_pubBytes_le :
    ∀ (fuel : ℕ) (m m_out : ProtoSignalMessage) (bs : List (BitVec 8)),
      decodeLoop fuel m bs = some m_out → protoPubBytes m_out ≤ protoPubBytes m + bs.length
  | _, _, _, [], h => by unfold decodeLoop at h; injection h with h'; subst h'; simp
  | 0, _, _, _ :: _, h => by simp [decodeLoop] at h
  | fuel + 1, m, m_out, b :: bs, h => by
    unfold decodeLoop at h
    rcases hdk : decodeKey (b :: bs) with _ | ⟨⟨tag, wt⟩, rest⟩ <;> rw [hdk] at h
    · cases h
    · dsimp only at h
      rcases hmf : mergeField m tag wt rest with _ | ⟨m', rest'⟩ <;> rw [hmf] at h
      · cases h
      · have h1 := decodeKey_rest_le hdk; have h2 := mergeField_pubBytes_le hmf
        have h3 := decodeLoop_pubBytes_le fuel m' m_out rest' h; omega

/-- Exact bit-length dominance of `lPubOf protoSignalCodec`: the native `BitCodec` encoding of
`p` never exceeds that of `c`. -/
theorem encode_lPubOf_le_encode_lct {c : LCt} {p : LibsignalMsgPublicPart}
    (hp : lPubOf protoSignalCodec c = some p) :
    (BitCodec.encode p).length ≤ (BitCodec.encode c).length := by
  unfold lPubOf signalWireCodec at hp; dsimp only at hp
  rcases htry : SignalMessage.tryFrom protoSignalCodec (c.1.1 ++ List.replicate macLength 0) with
    _ | msg <;> rw [htry] at hp
  · cases hp
  · injection hp with hp'; subst hp'
    unfold SignalMessage.tryFrom at htry; simp only [bind, Except.bind] at htry; split_ifs at htry
    rcases hdec : protoSignalCodec.decode
        (((c.1.1 ++ List.replicate macLength 0).take
          ((c.1.1 ++ List.replicate macLength 0).length - macLength)).drop 1) with _ | pm <;>
      rw [hdec] at htry
    · cases htry
    · dsimp only at htry
      rcases hrk : pm.ratchetKey with _ | rk <;> rw [hrk] at htry; · cases htry
      dsimp only at htry
      rcases hds : PublicKey.deserialize rk with _ | srk <;> rw [hds] at htry; · cases htry
      dsimp only at htry
      rcases hctr : pm.counter with _ | ctr <;> rw [hctr] at htry; · cases htry
      dsimp only at htry
      rcases hct : pm.ciphertext with _ | ct <;> rw [hct] at htry; · cases htry
      simp only [pure, Except.pure] at htry; injection htry with hmsg; subst hmsg
      have hpm := decodeLoop_pubBytes_le _ emptyProtoSignalMessage pm _ hdec
      have hslice : (((c.1.1 ++ List.replicate macLength 0).take
          ((c.1.1 ++ List.replicate macLength 0).length - macLength)).drop 1).length ≤ c.1.1.length := by
        simp only [List.length_drop, List.length_take, List.length_append, List.length_replicate]; omega
      have hempty : protoPubBytes emptyProtoSignalMessage = 0 := rfl
      have hbytes : (pm.pqRatchet.getD []).length + (pm.addresses.getD []).length ≤ c.1.1.length := by
        rw [hempty] at hpm; dsimp only [protoPubBytes] at hpm; omega
      have hlenP : (BitCodec.encode (⟨pm.previousCounter.getD 0, pm.pqRatchet.getD [], c.2,
          pm.addresses⟩ : LibsignalMsgPublicPart)).length =
          32 + (9 * (pm.pqRatchet.getD []).length + 1) + 256 + (BitCodec.encode pm.addresses).length := by
        change (BitCodec.encode (pm.previousCounter.getD 0, pm.pqRatchet.getD [], c.2, pm.addresses)).length = _
        simp only [encode_prod_len, encode_bitvec_len, encode_bv8_list_len, encode_salt32_len]; omega
      have hlenC : (BitCodec.encode c).length = (9 * c.1.1.length + 1) + 64 + 256 := by
        rcases c with ⟨⟨_, _⟩, _⟩
        simp only [encode_prod_len, encode_bv8_list_len, encode_bitvec_len, encode_salt32_len]
      dsimp only [SignalMessage.header]; rw [hlenP, hlenC]
      rcases haddr : pm.addresses with _ | addr <;> simp only [haddr, Option.getD] at hbytes ⊢
      · rw [encode_option_none_len]; omega
      · rw [encode_option_some_len, encode_bv8_list_len]; omega

/-- Equal-public-part predicate on `Fig8G Pt ℓ` `.ch` queries (`m0.1 = m1.1`). -/
@[expose] def fig8EqualPubChall {Pt : Type} {ℓ : ℕ} : (Fig8G Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => m0.1 = m1.1
  | _ => True

end Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
