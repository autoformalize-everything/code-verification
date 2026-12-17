/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound  -- proof-setup: allow-public-import statements use `primCap`, `primVal`
public import Computational.Proofs.WordRAM.Form1.PqTagCap  -- proof-setup: allow-public-import statements use `fsWordAg`
public import Computational.Proofs.WordRAM.Form1.PqTagCapSig  -- proof-setup: allow-public-import statements use `sigBg`
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import statements use `gdhReal`, `sigReal`

/-!
# PQ primitive answers inside per-tag caps (`PqPrimAnsBg`, lane L3/ADV)

Untrusted, proofs only. Provides `primBg`, `primBg_default`, `primBg_primBaseImpl`,
`sigBg_default_all`, `sigBg_gdhReal`, and `sigBg_sigReal`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (PTag pqPrimIface pqSigAndDdhIface)
open SignalPqxdh (Primitives Bytes primImpl PrimBaseSpec primBaseImpl sigAndDdhSpec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primVal
  primImpl_eq_pure)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (sigBg)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (primCap primCap_le primVal_encode_le
  default_encode_le sig_encode_le ddh_encode_le sigSign_length)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (gdhReal sigReal)

namespace Computational.Proofs.WordRAM.Form1.PqPrimAnsBg

/-- Per-tag answer caps for `pqPrimIface`: `w` bits at `bool` codomains, `nAns` elsewhere. -/
@[expose] def primBg (w nAns : Nat) : PTag → Nat
  | .isCanonical | .sigVerify _ => w
  | _ => nAns

variable {w nAns : Nat}

private theorem primCap_le_primBg (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag) :
    primCap w g ≤ primBg w nAns g := by
  cases g <;> first | exact le_rfl | exact primCap_le h12 h16 _

private theorem primCap_le_sigBg (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag) :
    primCap w g ≤ sigBg w nAns (.inl g) := by
  cases g <;> first | exact le_rfl | exact primCap_le h12 h16 _

/-- `hd` on `pqPrimIface`: `capQ₀` default answers satisfy `fsWordAg … primBg`. -/
theorem primBg_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag)
    (x : (pqPrimIface.dom g).denote) :
    fsWordAg w pqPrimIface (primBg w nAns) g x
      (pqPrimIface.dec g x (default : PrimBaseSpec.Range (pqPrimIface.enc g x))) :=
  (default_encode_le hw g x).trans (primCap_le_primBg h12 h16 g)

/-- `himpl` on `pqPrimIface` in `support` form. -/
theorem primBg_primBaseImpl {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag)
    (x : (pqPrimIface.dom g).denote) (u : PrimBaseSpec.Range (pqPrimIface.enc g x))
    (hu : u ∈ support (primBaseImpl P (pqPrimIface.enc g x))) :
    fsWordAg w pqPrimIface (primBg w nAns) g x (pqPrimIface.dec g x u) := by
  rw [show primBaseImpl P (pqPrimIface.enc g x) =
      pure (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) g x)) from primImpl_eq_pure P _,
    support_pure, Set.mem_singleton_iff] at hu; subst hu
  exact (primVal_encode_le hP hw g x).trans (primCap_le_primBg h12 h16 g)

private theorem sigBg_sign (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (m : ℕ+)
    (x : (pqSigAndDdhIface.dom (.inr (.inl m))).denote)
    (v : (pqSigAndDdhIface.cod (.inr (.inl m))).denote) (hv : List.length (α := UInt8) v ≤ 64) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) (.inr (.inl m)) x v := by
  have := sig_encode_le hw m v hv; change _ ≤ nAns; omega

/-- Full `hd` on `pqSigAndDdhIface`. -/
theorem sigBg_default_all (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) g x
      (pqSigAndDdhIface.dec g x
        (default : (PrimBaseSpec + sigAndDdhSpec).Range (pqSigAndDdhIface.enc g x))) := by
  rcases g with t | (m | ⟨⟩)
  · exact (default_encode_le hw t x).trans (primCap_le_sigBg h12 h16 t)
  · exact sigBg_sign hw h12 h16 m x [] (Nat.zero_le 64)
  · exact ddh_encode_le hw _

/-- Full `himpl` on `pqSigAndDdhIface` for `gdhReal`. -/
theorem sigBg_gdhReal {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote)
    (u : (PrimBaseSpec + sigAndDdhSpec).Range (pqSigAndDdhIface.enc g x))
    (hu : u ∈ support (gdhReal P isValidDhTriple sc (pqSigAndDdhIface.enc g x))) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) g x (pqSigAndDdhIface.dec g x u) := by
  rcases g with t | (m | ⟨⟩)
  · rw [show gdhReal P isValidDhTriple sc (pqSigAndDdhIface.enc (.inl t) x) =
        pure (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) t x)) from primImpl_eq_pure P _,
      support_pure, Set.mem_singleton_iff] at hu; subst hu
    exact (primVal_encode_le hP hw t x).trans (primCap_le_sigBg h12 h16 t)
  · change u ∈ support (SignalPqxdh.sampleRandom64 >>= fun r => pure (P.sigSign sc x r)) at hu
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
    obtain ⟨r, -, rfl⟩ := hu
    exact sigBg_sign hw h12 h16 m x _ (sigSign_length hP sc x r).le
  · exact ddh_encode_le hw _

/-- Full stateful `himpl` on `pqSigAndDdhIface` for `sigReal`. -/
theorem sigBg_sigReal {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote) (s : List Bytes)
    (p : (PrimBaseSpec + sigAndDdhSpec).Range (pqSigAndDdhIface.enc g x) × List Bytes)
    (hp : p ∈ support ((sigReal P isValidDhTriple sk (pqSigAndDdhIface.enc g x)).run s)) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) g x (pqSigAndDdhIface.dec g x p.1) := by
  rcases g with t | (m | ⟨⟩)
  · rw [show (sigReal P isValidDhTriple sk (pqSigAndDdhIface.enc (.inl t) x)).run s =
        pure (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) t x), s) from by
        change (StateT.lift (primImpl P (PTag.enc (ℓ := 0) (Pt := Empty) t x))).run s = _
        rw [primImpl_eq_pure, StateT.run_lift, pure_bind],
      support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact (primVal_encode_le hP hw t x).trans (primCap_le_sigBg h12 h16 t)
  · change p ∈ support ((do
        let r ← liftM SignalPqxdh.sampleRandom64; let sig := P.sigSign sk x r
        modify (x :: ·); return sig : StateT (List Bytes) _ Bytes).run s) at hp
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_modify,
      StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hp
    obtain ⟨r, -, rfl⟩ := hp
    exact sigBg_sign hw h12 h16 m x _ (sigSign_length hP sk x r).le
  · exact ddh_encode_le hw p.1

end Computational.Proofs.WordRAM.Form1.PqPrimAnsBg
