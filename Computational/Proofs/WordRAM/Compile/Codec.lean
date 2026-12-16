/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import

/-! # Frame/register-parametric codec block contracts `SerFOK` / `DesFOK` (untrusted). -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Codec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordBits writeWords
  packBits)
open _root_.ReductionDsl (Sig Ty)
open RamLib.Spec (BlockSpec BlockAt)
open Interface (numRegs regHp regFp Repr)
open SpecG (WordsAt)
open Phase (regX regC regT regOut regSt DesPre DesPost DesOK)
open Prims (exec execs SafeAll Safe straight_spec)
open Templates.Common (det_seq block_mono)
open OracleComp OracleSpec

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

@[expose] def SerFPre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb : Nat)
    (src cur : Fin numRegs) (tS : Nat) (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.regs src) ∧
  c.data.regs regHp ≤ c.data.regs cur ∧ Fits w (c.data.regs cur + tS)

@[expose] def SerFPost (cur lenR : Fin numRegs) (Keep : Fin numRegs → Prop) (tS : Nat) {t : Ty S}
    (Out : Nat → List Nat → t.denote → Prop) (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws : List Nat, Out (c'.data.regs lenR) ws v ∧ ws.length ≤ tS ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs cur) ws ∧
    c'.data.regs cur = c.data.regs cur + ws.length ∧
    c'.data.regs regHp = c.data.regs regHp ∧ c'.queries = c.queries ∧
    ∀ i, Keep i → c'.data.regs i = c.data.regs i

@[expose] def SerFOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (src cur lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (SerFPre w enc hb src cur (tS v) t v)
      (SerFPost cur lenR Keep (tS v) Out v) (tS v) (fun c => pure (some (g c)))

@[expose] def DesFPre (w hb : Nat) (inp inLen : Fin numRegs) (tD : Nat) (bs : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs inLen = bs.length ∧ WordsAt c.data.mem (c.data.regs inp) (packBits w bs) ∧
  c.data.regs inp + (packBits w bs).length ≤ c.data.regs regHp ∧
  0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + tD)

@[expose] def DesFPost (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb : Nat)
    (dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : Nat) (t : Ty S) (v : t.denote)
    (c c' : RAMCfg numRegs) : Prop :=
  Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.regs dstR) ∧
  c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + tD ∧
  (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧ c'.queries = c.queries ∧
  ∀ i, Keep i → c'.data.regs i = c.data.regs i

@[expose] def DesFOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (inp inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  ∀ bs v, In bs v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (DesFPre w hb inp inLen (tD bs.length) bs)
      (DesFPost w enc hb dstR Keep (tD bs.length) t v) (tD bs.length) (fun c => pure (some (g c)))

@[expose] def desPrologue : List (RAMInstr numRegs) := [.const regC 1, .const regT 0, .load regT regT]

theorem desPrologue_exec (c : RAMCfg numRegs) :
    (execs desPrologue c).data.regs regC = 1 ∧ (execs desPrologue c).data.regs regT = c.data.mem 0 ∧
    (execs desPrologue c).data.regs regHp = c.data.regs regHp ∧
    (execs desPrologue c).data.regs regSt = c.data.regs regSt ∧
    (execs desPrologue c).data.mem = c.data.mem := by
  simp [desPrologue, exec, MainSecurity.RAMData.set, Function.update, regC, regT, regHp, regSt]

theorem DesFOK.toDesOK {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB T : Nat} {Keep : Fin numRegs → Prop} {t : Ty S}
    {tD : Nat → Nat} {In : List Bool → t.denote → Prop} (hpro : BlockAt p o desPrologue)
    (h : DesFOK (spec := spec) w M enc p (o + 3) len HB regC regT regX Keep t tD In)
    (hst : Keep regSt) (hT : ∀ bs v, In bs v → tD bs.length ≤ T) :
    DesOK (spec := spec) w M enc p o (3 + len) HB (3 + T) t In := by
  intro bs v hin
  obtain ⟨g, hg⟩ := h bs v hin
  have hTb := hT bs v hin
  have hA := block_mono (straight_spec (spec := spec) w M p desPrologue o hpro)
    (Pre' := DesPre w HB (3 + T) bs)
    (Post' := fun c c' => c' = execs desPrologue c ∧ DesPre w HB (3 + T) bs c)
    (fun c _ hc => by
      have h1 : Fits w 1 :=
        Phase.fits_mono (show 1 ≤ c.data.regs regHp + (3 + T) by omega) hc.2.2.2.2
      simp [desPrologue, SafeAll, Safe, Phase.fits_mono (Nat.zero_le 1) h1, h1])
    (fun c c' _ hc _ h' => ⟨h', hc⟩) le_rfl
  refine ⟨_, block_mono (det_seq hA hg ?_) (fun _ _ h => h) ?_ (Nat.add_le_add_left hTb 3)⟩
  · rintro c - - - ⟨-, hm, hpk, h0, hHB, hF⟩
    obtain ⟨hC, hTr, hHp, -, hmem⟩ := desPrologue_exec c
    refine ⟨by rw [hTr, hm 0 (by omega)]; rfl, fun k hk => ?_, by rw [hC, hHp]; omega, h0,
      by omega, Phase.fits_mono (by omega) hF⟩
    rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]; simp [List.getElem?_eq_getElem hk]
  · rintro c c'' - - - ⟨⟨-, -⟩, rfl, hR, hle, hle', hbelow, -, hK⟩
    obtain ⟨-, -, hHp, hSt, hmem⟩ := desPrologue_exec c
    exact ⟨hR, by omega, by omega, fun a ha => by rw [hbelow a (by omega), hmem],
      by rw [hK _ hst, hSt]⟩

end Computational.Proofs.WordRAM.Compile.Codec
