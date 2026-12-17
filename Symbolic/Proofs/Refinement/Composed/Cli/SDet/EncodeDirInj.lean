/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.SDet.Defs
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.CodecInj
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg

/-!
# Directory Encoding Equivalence and Injectivity

Proves that `PqPartyEquiv` characterizes equality of `filesOf (encodeDir P st)` snapshots for
`PqParty` states in `PqxdhPartyInSpecDomain`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli.SDet

open DY.Libsignal (HwBytes)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.RecordCodecs
open CryptoVerification.E2E
open CryptoVerification.SignalSession

/-! ## Key-ID injectivity and keyed `Nodup` lookup -/

private theorem keyId_inj {i j : BitVec 32} (h : toString i.toNat = toString j.toNat) : i = j :=
  BitVec.eq_of_toNat_eq (toString_nat_inj h)

private theorem keyId_suf_inj (suf : String) {i j : BitVec 32}
    (h : toString i.toNat ++ suf = toString j.toNat ++ suf) : i = j := by
  have hl := congrArg String.toList h; simp only [String.toList_append] at hl
  have hlen : (toString i.toNat).toList.length = (toString j.toNat).toList.length := by
    have := congrArg List.length hl; simp only [List.length_append] at this; omega
  exact keyId_inj (by
    rw [← String.ofList_toList (s := toString i.toNat),
      ← String.ofList_toList (s := toString j.toNat), (List.append_inj hl hlen).1])

private theorem toString_ne_baseKeys (i j : BitVec 32) :
    toString i.toNat ≠ toString j.toNat ++ ".base-keys" := fun h =>
  (toString_nat_seg i.toNat).2.1 (by
    rw [h, String.toList_append]; exact List.mem_append.mpr (.inr (by decide)))

private theorem filesOf_encodeDir_eq_pFold (P : PEParams) (st : PqParty) (p : String) :
    filesOf (encodeDir P st) p = pFold (Arm64.normalizePath p) (encodeDir P st) none :=
  filesOf_eq_optFold (regularFileList_encodeDir P st) p

private theorem pFold_map_keyed {V : Type} (dir : String) (pathOf : BitVec 32 → String)
    (valOf : BitVec 32 → V → HwBytes)
    (hpath : ∀ i, Arm64.normalizePath (pathOf i) = [dir, toString i.toNat])
    {l : List (BitVec 32 × V)} (hnodup : (l.map (·.1)).Nodup) (id : BitVec 32) :
    pFold [dir, toString id.toNat] (l.map fun (i, v) => (pathOf i, valOf i v)) none =
      (l.lookup id).map (valOf id) := by
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨i, v⟩
    obtain ⟨hi_nin, hrest_nd⟩ := List.nodup_cons.mp hnodup
    by_cases hid : id = i
    · subst hid
      have hnone : pFold [dir, toString id.toNat]
          (rest.map fun (j, w) => (pathOf j, valOf j w)) none = none :=
        pFold_eq_none_of_forall_ne fun f hf heq => by
          rcases List.mem_map.mp hf with ⟨⟨j, w⟩, hjw, rfl⟩
          have hij := keyId_inj (List.cons.inj (List.cons.inj (heq.trans (hpath j))).2).1
          subst hij; exact hi_nin (List.mem_map.mpr ⟨(id, w), hjw, rfl⟩)
      simp only [List.map_cons, pFold, List.foldl_cons, beq_iff_eq.mpr (hpath id).symm,
        ↓reduceIte, List.lookup, beq_self_eq_true, Option.map_some]
      change pFold [dir, toString id.toNat] _ (some (valOf id v)) = _
      rw [pFold_or, hnone]; rfl
    · have hbeq_p : ([dir, toString id.toNat] == Arm64.normalizePath (pathOf i)) = false :=
        beq_false_of_ne fun heq =>
          hid (keyId_inj (List.cons.inj (List.cons.inj (heq.trans (hpath i))).2).1)
      simp only [List.map_cons, pFold, List.foldl_cons, hbeq_p, Bool.false_eq_true, ↓reduceIte,
        List.lookup, beq_false_of_ne hid]
      exact ih hrest_nd

private theorem pFold_map_keyed_eq {V : Type} (dir : String) (pathOf : BitVec 32 → String)
    (valOf : BitVec 32 → V → HwBytes)
    (hpath : ∀ i, Arm64.normalizePath (pathOf i) = [dir, toString i.toNat])
    {l₁ l₂ : List (BitVec 32 × V)}
    (hnd₁ : (l₁.map (·.1)).Nodup) (hnd₂ : (l₂.map (·.1)).Nodup)
    (hlk : ∀ id, l₁.lookup id = l₂.lookup id) (q : List String) :
    pFold q (l₁.map fun (i, v) => (pathOf i, valOf i v)) none =
    pFold q (l₂.map fun (i, v) => (pathOf i, valOf i v)) none := by
  by_cases hq : ∃ id : BitVec 32, q = [dir, toString id.toNat]
  · rcases hq with ⟨id, rfl⟩
    rw [pFold_map_keyed dir pathOf valOf hpath hnd₁ id,
      pFold_map_keyed dir pathOf valOf hpath hnd₂ id, hlk id]
  · have hnone : ∀ l : List (BitVec 32 × V),
        pFold q (l.map fun (i, v) => (pathOf i, valOf i v)) none = none := fun l =>
      pFold_eq_none_of_forall_ne fun f hf heq => by
        rcases List.mem_map.mp hf with ⟨⟨i, _⟩, _, rfl⟩; exact hq ⟨i, heq.trans (hpath i)⟩
    rw [hnone l₁, hnone l₂]

private abbrev KyberLrVal := PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)

private def kyberLrEntries (l : List (BitVec 32 × KyberLrVal)) : List (String × HwBytes) :=
  (l.map fun (i, k, seen) =>
    [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten

private theorem pFold_kyberLr (isBase : Bool) {l : List (BitVec 32 × KyberLrVal)}
    (hnodup : (l.map (·.1)).Nodup) (id : BitVec 32) :
    pFold ["last-resort-kyber-pre-keys",
      if isBase then toString id.toNat ++ ".base-keys" else toString id.toNat]
      (kyberLrEntries l) none =
      (l.lookup id).map (fun p => if isBase then baseKeysBytes p.2 else kyberRecordBytes id p.1) := by
  let seg := if isBase then toString id.toNat ++ ".base-keys" else toString id.toNat
  have hrec_eq : ∀ j, ["last-resort-kyber-pre-keys", seg] =
      Arm64.normalizePath (lastResortKyberPreKeyFile j) → isBase = false ∧ id = j := fun j h => by
    have h2 := (List.cons.inj (List.cons.inj (h.trans (norm_lastResortKyberPreKeyFile j))).2).1
    cases isBase
    · exact ⟨rfl, keyId_inj h2⟩
    · exact absurd h2.symm (toString_ne_baseKeys j id)
  have hbk_eq : ∀ j, ["last-resort-kyber-pre-keys", seg] =
      Arm64.normalizePath (baseKeysFile j) → isBase = true ∧ id = j := fun j h => by
    have h2 := (List.cons.inj (List.cons.inj (h.trans (norm_baseKeysFile j))).2).1
    cases isBase
    · exact absurd h2 (toString_ne_baseKeys id j)
    · exact ⟨rfl, keyId_suf_inj ".base-keys" h2⟩
  change pFold ["last-resort-kyber-pre-keys", seg] (kyberLrEntries l) none = _
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨i, k, seen⟩
    obtain ⟨hi_nin, hrest_nd⟩ := List.nodup_cons.mp hnodup
    by_cases hid : id = i
    · subst hid
      have hnone : pFold ["last-resort-kyber-pre-keys", seg] (kyberLrEntries rest) none = none :=
        pFold_eq_none_of_forall_ne fun f hf heq => by
          rcases List.mem_flatten.mp hf with ⟨pair, hp, hfp⟩
          rcases List.mem_map.mp hp with ⟨⟨j, kj, sj⟩, hj, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp
          have hij : id = j := by
            rcases hfp with rfl | rfl
            · exact (hrec_eq j heq).2
            · exact (hbk_eq j heq).2
          subst hij; exact hi_nin (List.mem_map.mpr ⟨(id, kj, sj), hj, rfl⟩)
      have hstep : pFold ["last-resort-kyber-pre-keys", seg]
          [(lastResortKyberPreKeyFile id, kyberRecordBytes id k), (baseKeysFile id, baseKeysBytes seen)] none =
          some (if isBase then baseKeysBytes seen else kyberRecordBytes id k) := by
        cases isBase <;> dsimp only [seg]
        · have hb : (["last-resort-kyber-pre-keys", toString id.toNat] ==
              Arm64.normalizePath (baseKeysFile id)) = false :=
            beq_false_of_ne fun h => Bool.noConfusion (hbk_eq id h).1
          simp only [pFold, List.foldl_cons, List.foldl_nil,
            beq_iff_eq.mpr (norm_lastResortKyberPreKeyFile id).symm, hb, Bool.false_eq_true, ↓reduceIte]
        · simp only [pFold, List.foldl_cons, List.foldl_nil,
            beq_iff_eq.mpr (norm_baseKeysFile id).symm, ↓reduceIte]
      change pFold ["last-resort-kyber-pre-keys", seg]
          ([(lastResortKyberPreKeyFile id, kyberRecordBytes id k), (baseKeysFile id, baseKeysBytes seen)] ++
            kyberLrEntries rest) none = _
      rw [pFold_append_none, hnone, Option.none_or, hstep]
      simp only [List.lookup, beq_self_eq_true, Option.map_some]
    · have hr : (["last-resort-kyber-pre-keys", seg] ==
          Arm64.normalizePath (lastResortKyberPreKeyFile i)) = false :=
        beq_false_of_ne fun h => hid (hrec_eq i h).2
      have hb : (["last-resort-kyber-pre-keys", seg] ==
          Arm64.normalizePath (baseKeysFile i)) = false :=
        beq_false_of_ne fun h => hid (hbk_eq i h).2
      simp only [kyberLrEntries, List.map_cons, List.flatten_cons, List.cons_append, List.nil_append,
        pFold, List.foldl_cons, hr, hb, Bool.false_eq_true, ↓reduceIte, List.lookup,
        beq_false_of_ne hid]
      exact ih hrest_nd

private theorem pFold_kyberLr_eq {l₁ l₂ : List (BitVec 32 × KyberLrVal)}
    (hnd₁ : (l₁.map (·.1)).Nodup) (hnd₂ : (l₂.map (·.1)).Nodup)
    (hlk : ∀ id, l₁.lookup id = l₂.lookup id) (q : List String) :
    pFold q (kyberLrEntries l₁) none = pFold q (kyberLrEntries l₂) none := by
  by_cases h1 : ∃ b : Bool, ∃ id : BitVec 32,
      q = ["last-resort-kyber-pre-keys", if b then toString id.toNat ++ ".base-keys" else toString id.toNat]
  · rcases h1 with ⟨b, id, rfl⟩
    rw [pFold_kyberLr b hnd₁ id, pFold_kyberLr b hnd₂ id, hlk id]
  · have hnone : ∀ l : List (BitVec 32 × KyberLrVal), pFold q (kyberLrEntries l) none = none :=
      fun l => pFold_eq_none_of_forall_ne fun f hf heq => by
        rcases List.mem_flatten.mp hf with ⟨pair, hp, hfp⟩
        rcases List.mem_map.mp hp with ⟨⟨i, _, _⟩, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp
        rcases hfp with rfl | rfl
        · exact h1 ⟨false, i, heq.trans (norm_lastResortKyberPreKeyFile i)⟩
        · exact h1 ⟨true, i, heq.trans (norm_baseKeysFile i)⟩
    rw [hnone l₁, hnone l₂]

/-! ## Head-tag block decomposition of `encodeDir` -/

private def dirBlocks (P : PEParams) (st : PqParty) : List (String × List (String × HwBytes)) :=
  [("address", [(addressFile, textBytes (partyAddress st.party).text)]),
   ("identity-key-pair", [(identityKeyPairFile, IdentityKeyPairStructure.encode
      ⟨djbKey (keyPairOf P.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩)]),
   ("registration-id", [(registrationIdFile, le32 st.me.regId)]),
   ("identities", match st.peerId with
      | some k => [(identityFile (partyAddressName st.party.other), k.serialize)]
      | none => []),
   ("sessions", match st.session with
      | some (x, g) => [(sessionFile (partyAddress st.party.other), encodeRecordUnderExtras (fun _ => x) g)]
      | none => []),
   ("signed-pre-keys", st.signed.map fun (i, k) => (signedPreKeyFile i, signedRecordBytes P.C i k)),
   ("one-time-pre-keys", st.oneTime.map fun (i, k) =>
      (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes P.C i sk | none => [])),
   ("one-time-kyber-pre-keys", st.kyberOneTime.map fun (i, k) =>
      (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])),
   ("last-resort-kyber-pre-keys", kyberLrEntries st.kyberLastResort)]

private theorem dirBlocks_entry_head (P : PEParams) (st : PqParty)
    {b : String × List (String × HwBytes)} (hb : b ∈ dirBlocks P st)
    {f : String × HwBytes} (hf : f ∈ b.2) : (Arm64.normalizePath f.1).head? = some b.1 := by
  unfold dirBlocks at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.mem_singleton] at hf; subst hf; dsimp only; decide
  · rw [List.mem_singleton] at hf; subst hf; dsimp only; decide
  · rw [List.mem_singleton] at hf; subst hf; dsimp only; decide
  · dsimp only at hf ⊢; cases hp : st.peerId with
    | none => simp [hp] at hf
    | some _ => simp only [hp, List.mem_singleton] at hf; subst hf; dsimp only; cases st.party <;> decide
  · dsimp only at hf ⊢; cases hs : st.session with
    | none => simp [hs] at hf
    | some _ => simp only [hs, List.mem_singleton] at hf; subst hf; exact norm_sessionFile_party_head _
  · rcases List.mem_map.mp hf with ⟨⟨_, _⟩, _, rfl⟩; dsimp only; rw [norm_signedPreKeyFile]; rfl
  · rcases List.mem_map.mp hf with ⟨⟨_, _⟩, _, rfl⟩; dsimp only; rw [norm_oneTimePreKeyFile]; rfl
  · rcases List.mem_map.mp hf with ⟨⟨_, _⟩, _, rfl⟩; dsimp only; rw [norm_oneTimeKyberPreKeyFile]; rfl
  · rcases List.mem_flatten.mp hf with ⟨_, hp, hfp⟩
    rcases List.mem_map.mp hp with ⟨⟨_, _, _⟩, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp
    rcases hfp with rfl | rfl <;>
      first | (dsimp only; rw [norm_lastResortKyberPreKeyFile]; rfl) | (dsimp only; rw [norm_baseKeysFile]; rfl)

private theorem pFold_select_block {bs : List (String × List (String × HwBytes))}
    (hnd : (bs.map (·.1)).Nodup)
    (hhd : ∀ b ∈ bs, ∀ f ∈ b.2, (Arm64.normalizePath f.1).head? = some b.1)
    {tag : String} {blk : List (String × HwBytes)} (hlk : bs.lookup tag = some blk)
    {q : List String} (hq : q.head? = some tag) :
    pFold q ((bs.map (·.2)).flatten) none = pFold q blk none := by
  induction bs with
  | nil => simp [List.lookup] at hlk
  | cons tl rest ih =>
    rcases tl with ⟨t, l⟩
    obtain ⟨ht_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.flatten_cons, pFold_append_none]
    by_cases htag : tag = t
    · subst htag; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk; subst hlk
      have hrest_none : pFold q ((rest.map (·.2)).flatten) none = none :=
        pFold_eq_none_of_forall_ne fun f hf heq => by
          rcases List.mem_flatten.mp hf with ⟨_, hp, hfl⟩
          rcases List.mem_map.mp hp with ⟨⟨t', l''⟩, hmem_r, rfl⟩
          have htt := Option.some.inj (hq.symm.trans (heq ▸ hhd (t', l'') (List.mem_cons_of_mem _ hmem_r) f hfl))
          subst htt; exact ht_nin (List.mem_map.mpr ⟨(tag, l''), hmem_r, rfl⟩)
      rw [hrest_none, Option.none_or]
    · simp only [List.lookup, beq_false_of_ne htag] at hlk
      have hl_none : pFold q l none = none := pFold_eq_none_of_forall_ne fun f hf heq =>
        htag (Option.some.inj (hq.symm.trans (heq ▸ hhd (t, l) List.mem_cons_self f hf)))
      rw [hl_none, Option.or_none]
      exact ih hrest_nd (fun b hb => hhd b (List.mem_cons_of_mem _ hb)) hlk

private theorem filesOf_encodeDir_block (P : PEParams) (st : PqParty)
    {tag : String} {blk : List (String × HwBytes)}
    (hlk : (dirBlocks P st).lookup tag = some blk)
    {p : String} (hp : (Arm64.normalizePath p).head? = some tag) :
    filesOf (encodeDir P st) p = pFold (Arm64.normalizePath p) blk none := by
  have hflat : ((dirBlocks P st).map (·.2)).flatten = encodeDir P st := by
    simp only [dirBlocks, encodeDir, kyberLrEntries, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]; rfl
  rw [filesOf_encodeDir_eq_pFold, ← hflat]
  exact pFold_select_block (by simp only [dirBlocks, List.map_cons, List.map_nil]; decide)
    (fun _ hb _ hf => dirBlocks_entry_head P st hb hf) hlk hp

/-! ## Main theorems -/

theorem filesOf_encodeDir_eq_of_pqPartyEquiv (P : PEParams) {st st' : PqParty}
    (h : PqPartyEquiv st st') (p : String) :
    filesOf (encodeDir P st) p = filesOf (encodeDir P st') p := by
  let q := Arm64.normalizePath p
  rw [filesOf_encodeDir_eq_pFold, filesOf_encodeDir_eq_pFold]
  change pFold q (encodeDir P st) none = pFold q (encodeDir P st') none
  have h_sig := pFold_map_keyed_eq "signed-pre-keys" signedPreKeyFile (signedRecordBytes P.C)
    norm_signedPreKeyFile h.signed_nodup.1 h.signed_nodup.2 h.signed_lookup q
  have h_ot := pFold_map_keyed_eq "one-time-pre-keys" oneTimePreKeyFile
    (fun i k => match k with | some sk => oneTimeRecordBytes P.C i sk | none => [])
    norm_oneTimePreKeyFile h.oneTime_nodup.1 h.oneTime_nodup.2 h.oneTime_lookup q
  have h_kot := pFold_map_keyed_eq "one-time-kyber-pre-keys" oneTimeKyberPreKeyFile
    (fun i k => match k with | some k => kyberRecordBytes i k | none => [])
    norm_oneTimeKyberPreKeyFile h.kyberOneTime_nodup.1 h.kyberOneTime_nodup.2 h.kyberOneTime_lookup q
  have h_klr := pFold_kyberLr_eq h.kyberLastResort_nodup.1 h.kyberLastResort_nodup.2
    h.kyberLastResort_lookup q
  have h_sess_l :
      (match st.session with
        | some (x, g) => [(sessionFile (partyAddress st.party.other),
            encodeRecordUnderExtras (fun _ => x) g)]
        | none => []) =
      (match st'.session with
        | some (x, g) => [(sessionFile (partyAddress st'.party.other),
            encodeRecordUnderExtras (fun _ => x) g)]
        | none => []) := by
    rw [h.party_eq]
    have hsr := h.session_rel
    generalize hs : st.session = s0 at hsr ⊢
    generalize hs' : st'.session = s1 at hsr ⊢
    cases hsr with
    | none => rfl
    | some hse => dsimp only; rw [encodeRecordX_eq_of_pqSessionEquiv hse]
  have h_sess := congrArg (pFold q · none) h_sess_l
  unfold encodeDir; simp only [pFold_append_none]
  exact congrArg₂ Option.or h_klr (congrArg₂ Option.or h_kot (congrArg₂ Option.or h_ot
    (congrArg₂ Option.or h_sig (congrArg₂ Option.or h_sess
      (congrArg₂ Option.or (by rw [h.peerId_eq, h.party_eq]) (by rw [h.party_eq, h.me_eq]))))))

private theorem lookup_eq_of_keyed_block {V : Type} (P : PEParams) {st st' : PqParty}
    (hfiles : ∀ p, filesOf (encodeDir P st) p = filesOf (encodeDir P st') p)
    (dir : String) (pathOf : BitVec 32 → String) (valOf : BitVec 32 → V → HwBytes)
    (hpath : ∀ i, Arm64.normalizePath (pathOf i) = [dir, toString i.toNat])
    {l l' : List (BitVec 32 × V)}
    (hlk : (dirBlocks P st).lookup dir = some (l.map fun (i, v) => (pathOf i, valOf i v)))
    (hlk' : (dirBlocks P st').lookup dir = some (l'.map fun (i, v) => (pathOf i, valOf i v)))
    (hnd : (l.map (·.1)).Nodup) (hnd' : (l'.map (·.1)).Nodup)
    (hinj : ∀ id v₀ v₁, valOf id v₀ = valOf id v₁ → v₀ = v₁) (id : BitVec 32) :
    l.lookup id = l'.lookup id := by
  have hs := hfiles (pathOf id)
  have hhd : (Arm64.normalizePath (pathOf id)).head? = some dir := by rw [hpath]; rfl
  rw [filesOf_encodeDir_block P st hlk hhd, filesOf_encodeDir_block P st' hlk' hhd, hpath,
    pFold_map_keyed dir pathOf valOf hpath hnd id,
    pFold_map_keyed dir pathOf valOf hpath hnd' id] at hs
  cases h0 : l.lookup id <;> cases h1 : l'.lookup id <;>
    simp only [h0, h1, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hs
  · rfl
  · exact congrArg some (hinj id _ _ hs)

theorem pqPartyEquiv_of_filesOf_encodeDir_weak {P : PEParams} {st st' : PqParty}
    (hsess_wf : ∀ x g, st.session = some (x, g) →
      g.party = st.party ∧ (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31)
    (hsess_wf' : ∀ x g, st'.session = some (x, g) →
      g.party = st'.party ∧ (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31)
    (hnd : (st.signed.map (·.1)).Nodup ∧ (st.oneTime.map (·.1)).Nodup ∧
      (st.kyberOneTime.map (·.1)).Nodup ∧ (st.kyberLastResort.map (·.1)).Nodup)
    (hnd' : (st'.signed.map (·.1)).Nodup ∧ (st'.oneTime.map (·.1)).Nodup ∧
      (st'.kyberOneTime.map (·.1)).Nodup ∧ (st'.kyberLastResort.map (·.1)).Nodup)
    (hfiles : ∀ p, filesOf (encodeDir P st) p = filesOf (encodeDir P st') p) :
    PqPartyEquiv st st' := by
  obtain ⟨hnd_s, hnd_ot, hnd_kot, hnd_klr⟩ := hnd
  obtain ⟨hnd_s', hnd_ot', hnd_kot', hnd_klr'⟩ := hnd'
  have hroot : ∀ {p tag : String} {v v' : HwBytes},
      (dirBlocks P st).lookup tag = some [(p, v)] → (dirBlocks P st').lookup tag = some [(p, v')] →
      (Arm64.normalizePath p).head? = some tag → v = v' := fun {p _ _ _} h1 h2 hhd => by
    have h := hfiles p
    rw [filesOf_encodeDir_block P st h1 hhd, filesOf_encodeDir_block P st' h2 hhd] at h
    simpa only [pFold, List.foldl_cons, List.foldl_nil, beq_self_eq_true, ↓reduceIte,
      Option.some.injEq] using h
  have hparty : st.party = st'.party := by
    have ha := hroot (p := addressFile) (tag := "address") rfl rfl (by decide)
    cases hp : st.party <;> cases hp' : st'.party <;> rw [hp, hp'] at ha <;>
      first | rfl | exact absurd ha textBytes_addrE_A_ne_B | exact absurd ha.symm textBytes_addrE_A_ne_B
  have hme : st.me = st'.me := by
    have hid := identityKeyPair_encode_inj P.C (hroot (p := identityKeyPairFile) (tag := "identity-key-pair") rfl rfl (by decide))
    have hri := le32_inj (hroot (p := registrationIdFile) (tag := "registration-id") rfl rfl (by decide))
    cases hm : st.me; cases hm' : st'.me; rw [hm, hm'] at hid hri; dsimp only at hid hri; rw [hid, hri]
  have hpeer : st.peerId = st'.peerId := by
    have hip := hfiles (identityFile (partyAddressName st.party.other))
    have hhd : (Arm64.normalizePath (identityFile (partyAddressName st.party.other))).head? =
        some "identities" := by cases st.party <;> decide
    rw [filesOf_encodeDir_block P st rfl hhd, filesOf_encodeDir_block P st' rfl hhd, ← hparty] at hip
    cases hp0 : st.peerId <;> cases hp1 : st'.peerId <;>
      simp only [hp0, hp1, pFold, List.foldl_cons, List.foldl_nil, beq_self_eq_true, ↓reduceIte,
        Option.some.injEq, reduceCtorEq] at hip
    · rfl
    · exact congrArg some (identityKey_serialize_inj hip)
  have hsess : Option.Rel (fun p p' => PqSessionEquiv p.1 p.2 p'.1 p'.2) st.session st'.session := by
    have hsp := hfiles (sessionFile (partyAddress st.party.other))
    have hhd : (Arm64.normalizePath (sessionFile (partyAddress st.party.other))).head? =
        some "sessions" := norm_sessionFile_party_head _
    rw [filesOf_encodeDir_block P st rfl hhd, filesOf_encodeDir_block P st' rfl hhd, ← hparty] at hsp
    cases hs0 : st.session <;> cases hs1 : st'.session
    · exact .none
    · simp [hs0, hs1, pFold] at hsp
    · simp [hs0, hs1, pFold] at hsp
    · rename_i xg0 xg1; rcases xg0 with ⟨x, g⟩; rcases xg1 with ⟨x', g'⟩
      simp only [hs0, hs1, pFold, List.foldl_cons, List.foldl_nil, beq_self_eq_true, ↓reduceIte,
        Option.some.injEq] at hsp
      obtain ⟨hg_pty, hlen⟩ := hsess_wf x g hs0
      obtain ⟨hg'_pty, hlen'⟩ := hsess_wf' x' g' hs1
      exact .some (pqSessionEquiv_of_encodeRecordX_eq (hg_pty.trans (hparty.trans hg'_pty.symm))
        hlen hlen' hsp)
  have hopt_inj : ∀ {α : Type} {f : α → HwBytes}, (∀ a, f a ≠ []) →
      (∀ {a b}, f a = f b → a = b) → ∀ v₀ v₁ : Option α,
        (match v₀ with | some a => f a | none => []) =
        (match v₁ with | some a => f a | none => []) → v₀ = v₁ := fun hne hinj v₀ v₁ h => by
    cases v₀ <;> cases v₁ <;> dsimp only at h
    · rfl
    · exact absurd h.symm (hne _)
    · exact absurd h (hne _)
    · exact congrArg some (hinj h)
  have hlk_klr : ∀ id, st.kyberLastResort.lookup id = st'.kyberLastResort.lookup id := fun id => by
    have hprobe : ∀ (isBase : Bool) (path : String),
        Arm64.normalizePath path = ["last-resort-kyber-pre-keys",
          if isBase then toString id.toNat ++ ".base-keys" else toString id.toNat] →
        (st.kyberLastResort.lookup id).map (fun p => if isBase then baseKeysBytes p.2 else kyberRecordBytes id p.1) =
        (st'.kyberLastResort.lookup id).map (fun p => if isBase then baseKeysBytes p.2 else kyberRecordBytes id p.1) :=
      fun isBase path hnorm => by
        have h := hfiles path
        have hhd : (Arm64.normalizePath path).head? = some "last-resort-kyber-pre-keys" := by rw [hnorm]; rfl
        rw [filesOf_encodeDir_block P st rfl hhd, filesOf_encodeDir_block P st' rfl hhd, hnorm,
          pFold_kyberLr isBase hnd_klr id, pFold_kyberLr isBase hnd_klr' id] at h
        exact h
    have hrec := hprobe false (lastResortKyberPreKeyFile id) (norm_lastResortKyberPreKeyFile id)
    have hbk := hprobe true (baseKeysFile id) (norm_baseKeysFile id)
    cases h0 : st.kyberLastResort.lookup id <;> cases h1 : st'.kyberLastResort.lookup id <;>
      simp only [h0, h1, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hrec hbk
    · rfl
    · rename_i p0 p1; rcases p0 with ⟨k0, s0⟩; rcases p1 with ⟨k1, s1⟩
      dsimp only at hrec hbk; rw [kyberRecordBytes_inj id hrec, baseKeysBytes_inj hbk]
  exact ⟨hparty, hme, hpeer, hsess,
    lookup_eq_of_keyed_block P hfiles "signed-pre-keys" signedPreKeyFile (signedRecordBytes P.C)
      norm_signedPreKeyFile rfl rfl hnd_s hnd_s' (fun id _ _ => signedRecordBytes_inj P.C id),
    lookup_eq_of_keyed_block P hfiles "one-time-pre-keys" oneTimePreKeyFile
      (fun i k => match k with | some sk => oneTimeRecordBytes P.C i sk | none => [])
      norm_oneTimePreKeyFile rfl rfl hnd_ot hnd_ot'
      (fun id v₀ v₁ h => hopt_inj (oneTimeRecordBytes_ne_nil P.C id) (oneTimeRecordBytes_inj P.C id)
        v₀ v₁ (by cases v₀ <;> cases v₁ <;> exact h)),
    lookup_eq_of_keyed_block P hfiles "one-time-kyber-pre-keys" oneTimeKyberPreKeyFile
      (fun i k => match k with | some k => kyberRecordBytes i k | none => [])
      norm_oneTimeKyberPreKeyFile rfl rfl hnd_kot hnd_kot'
      (fun id v₀ v₁ h => hopt_inj (kyberRecordBytes_ne_nil id) (kyberRecordBytes_inj id)
        v₀ v₁ (by cases v₀ <;> cases v₁ <;> exact h)),
    hlk_klr, ⟨hnd_s, hnd_s'⟩, ⟨hnd_ot, hnd_ot'⟩, ⟨hnd_kot, hnd_kot'⟩, ⟨hnd_klr, hnd_klr'⟩⟩

theorem pqPartyEquiv_of_filesOf_encodeDir {P : PEParams} {st st' : PqParty}
    (hwf : PqxdhPartyInSpecDomain P st) (hwf' : PqxdhPartyInSpecDomain P st')
    (hfiles : ∀ p, filesOf (encodeDir P st) p = filesOf (encodeDir P st') p) :
    PqPartyEquiv st st' :=
  pqPartyEquiv_of_filesOf_encodeDir_weak
    (fun x g h => ⟨(hwf.1 x g h).2.1, (hwf.1 x g h).2.2⟩)
    (fun x g h => ⟨(hwf'.1 x g h).2.1, (hwf'.1 x g h).2.2⟩) hwf.2.2 hwf'.2.2 hfiles

end DY.Libsignal.Composed.Refinement.Cli.SDet
