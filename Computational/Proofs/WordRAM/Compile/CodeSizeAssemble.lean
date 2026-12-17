/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizePhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Whole-transducer code size (`CodeSizeAssemble`, untrusted). -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeAssemble

open _root_.MainSecurity (RAMInstr)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface GameCodec CostedReduction)
open Interface (numRegs compSize)
open CodeSize (wideSum wideSum_append wideSum_cons wideBits fmax compNodes compNodes_le compLitW_le)
open CodeSizeCompile (SmallP smallP_append wideSum_of_smallP ExtW ExtL)
open CodeSizeComp (ExtWC ExtLC compileComp_genW compLen_le_nodes)
open Phase (stStoreCode pairLoadCode serPreCode serPostCode finLoadCode)
open CompileRed (PhaseCode compilePhase compilePhase_length phaseProg)
open CompileCodec (CodecCode initPC handlePC finishPC)
open CodeSizePhase (sp_stStore sp_pairLoad sp_serPre sp_serPost sp_finLoad sp_heapBase)
open ExprCompile (ExtCode)
open CompCompile (ExtCodeC compLen compReq)
open OracleSpec

section Caps

variable {S : Sig}

@[expose] def CodecSmall (cc : CodecCode S) (N : Nat) : Prop :=
  (∀ t o, o + cc.desLen t ≤ N → SmallP N (cc.des t o)) ∧
    (∀ t o, o + cc.serLen t ≤ N → SmallP N (cc.ser t o))

@[expose] def PCCaps (N cP : Nat) (pc : PhaseCode) : Prop :=
  pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
    ∀ k ∈ pc.offs, k ≤ N

private theorem mkPCCaps {N cP : Nat} (hN : 15 ≤ N) {pc : PhaseCode}
    (hpre : SmallP N pc.pre) (hsuf : SmallP N pc.suf)
    (hlen : pc.pre.length + pc.suf.length ≤ cP) (hoff : ∀ k ∈ pc.offs, k ≤ N) :
    PCCaps N cP pc :=
  ⟨hlen, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], hoff⟩

theorem initPC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB HB dst room xMax lB : Nat} {Xt At : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hHB : HB ≤ N)
    (hdst : dst ≤ N) (hend : 1 + cc.desLen Xt + 5 + lB + 7 + 2 + cc.serLen At ≤ N) :
    PCCaps N (cc.desLen Xt + cc.serLen At + 18) (initPC cc w FB HB dst room xMax lB Xt At) :=
  mkPCCaps hN
    (smallP_append.mpr ⟨sp_heapBase hHB, smallP_append.mpr ⟨hc.1 Xt 1 (by omega), sp_stStore hFB (by omega)⟩⟩)
    (smallP_append.mpr ⟨sp_pairLoad hdst (by omega), smallP_append.mpr ⟨sp_serPre,
      smallP_append.mpr ⟨hc.2 At _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [initPC, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      pairLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [initPC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem handlePC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Qt Rt : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Qt + 5 + lB + 7 + 2 + cc.serLen Rt ≤ N) :
    PCCaps N (cc.desLen Qt + cc.serLen Rt + 18) (handlePC cc w FB dst room xMax lB Qt Rt) :=
  mkPCCaps hN
    (smallP_append.mpr ⟨hc.1 Qt 0 (by omega), sp_stStore hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_pairLoad hdst (by omega), smallP_append.mpr ⟨sp_serPre,
      smallP_append.mpr ⟨hc.2 Rt _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [handlePC, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      pairLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [handlePC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem finishPC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Bt Ot : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Bt + 5 + lB + 3 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen Bt + cc.serLen Ot + 18) (finishPC cc w FB dst room xMax lB Bt Ot) :=
  mkPCCaps hN
    (smallP_append.mpr ⟨hc.1 Bt 0 (by omega), sp_stStore hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_finLoad hdst, smallP_append.mpr ⟨sp_serPre,
      smallP_append.mpr ⟨hc.2 Ot _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [finishPC, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      finLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [finishPC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem PCCaps.mono {N cP cP' : Nat} {pc : PhaseCode} (h : PCCaps N cP pc) (hc : cP ≤ cP') :
    PCCaps N cP' pc := ⟨Nat.le_trans h.1 hc, h.2⟩

end Caps

section Size

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

theorem compilePhase_caps {N w C : Nat} (E : ExtCode O) (EC : ExtCodeC O I) (hN : 15 ≤ N)
    (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL C E)
    (hECL : ExtLC C EC) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length ≤ pc.pre.length + pc.suf.length + C * compSize cm + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤ wideSum N pc.pre + wideSum N pc.suf + 2 * compSize cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho hd hl
  have := compLen_le_nodes E EC hC52 hEL hECL cm
  have := compNodes_le cm; have := compLitW_le cm
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 :=
    ite_eq_left (by have := pc.ptr.isLt; have := pc.len.isLt; simp only [fmax, numRegs] at *; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  have : C * compNodes cm ≤ C * compSize cm := by bound_solve
  exact ⟨by rw [compilePhase_length, h1]; omega,
    by simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; omega⟩

structure CodecLayoutOK (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (N FB HB dst cP : Nat) :
    Prop where
  fb : FB ≤ N
  hb : HB ≤ N
  dstN : dst ≤ N
  cpI : cc.desLen rIn + cc.serLen aIn + 18 ≤ cP
  cpS : cc.desLen Cd.Q + cc.serLen Cd.R + 18 ≤ cP
  cpF : cc.desLen aOut + cc.serLen out + 18 ≤ cP
  endI : 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2 + cc.serLen aIn ≤ N
  endS : cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2 + cc.serLen Cd.R ≤ N
  endF : cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2 + cc.serLen out ≤ N
  reqI : dst + compReq E EC R.init ≤ N
  reqS : dst + compReq E EC R.handle ≤ N
  reqF : dst + compReq E EC R.finish ≤ N

end Size

end Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
