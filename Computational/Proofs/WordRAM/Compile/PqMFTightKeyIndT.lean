/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Normalizer-generic `KeyInd` phase budget (`PqMFTightKeyIndT`, untrusted). -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightKeyIndT

open OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Ty Comp pqAtomicSig pqAtomicOps pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open CodeSize (compNodes compLitW)
open CodeSizeDepth (compOpW)
open CompCompile (compLen compReq)
open PqSampR (pqSampR)
open PqMFTable (pqEMF)
open ReSamp (SampFn reSampI reSampC)
open PqMFTightKeyInd (KStats compKSB pqTightCompLen pqOpW1954 compKS_bounds_of_ksb
  compLen_pqECNatReSamp_le compReq_pqECNatReSamp_le_nodes compNodes_reSampC pqTightCompLen_reSampC
  compSamps_reSampC compQueries_reSampC compLitW_reSampC compOpW_reSampC compLitW_le_two_size_nodes)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compSamps compQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp)

structure KiTNormBounds
    (N : ∀ {Γ t}, Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (dN dL dW dO : Nat) : Prop where
  bounds : ∀ {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
    compNodes (N c) ≤ compNodes c + dN * compQueries c ∧
      pqTightCompLen (N c) ≤ pqTightCompLen c + dL * compQueries c ∧
      compSamps (N c) ≤ compSamps c ∧ compQueries (N c) ≤ compQueries c ∧
      compLitW (N c) ≤ compLitW c + dW * compQueries c ∧
      compOpW pqOpW1954 (N c) ≤ compOpW pqOpW1954 c + dO * compQueries c

theorem KiTNormBounds.mono
    {N : ∀ {Γ t}, Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    {dN dL dW dO dN' dL' dW' dO' : Nat}
    (h : KiTNormBounds N dN dL dW dO) (hN : dN ≤ dN') (hL : dL ≤ dL') (hW : dW ≤ dW') (hO : dO ≤ dO') :
    KiTNormBounds N dN' dL' dW' dO' := ⟨fun c => by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.bounds c
  have : dN * compQueries c ≤ dN' * compQueries c := by bound_solve
  have : dL * compQueries c ≤ dL' * compQueries c := by bound_solve
  have : dW * compQueries c ≤ dW' * compQueries c := by bound_solve
  have : dO * compQueries c ≤ dO' * compQueries c := by bound_solve
  exact ⟨by omega, by omega, b3, b4, by omega, by omega⟩⟩

theorem kiT_phase_all {ιW : Type} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {B : PqIfaceAnsBridge pqAuthSigAndDdhIface Wspec}
    {N : ∀ {Γ t}, Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    {dN dL dW dO : Nat} (hN : KiTNormBounds N dN dL dW dO)
    {w cap : Nat} (hw : 64 ≤ w) (f : SampFn pqAuthSigAndDdhIface)
    (hI : (reSampI pqAuthSigAndDdhIface f).smp = pqSampR w (by omega))
    (Sr : PqIfaceQuerySer B w) {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    {K : KStats} (hc : compKSB K c = true) :
    let cm := reSampC f (N c); let EC := pqECNatReSamp w (by omega) f hI Sr cap
    compLen (pqEMF w) EC cm ≤ K.len + (dL + 420) * K.qrys ∧
      compReq (pqEMF w) EC cm ≤ 7 * (K.nodes + dN * K.qrys) ∧
      compLitW cm ≤ 2 * c.size + 2 * K.nodes + dW * K.qrys ∧
      compOpW pqOpW1954 cm ≤ K.opW + dO * K.qrys ∧
      compSamps cm ≤ K.samps ∧ compQueries cm ≤ K.qrys := by
  intro cm EC; obtain ⟨hN0, hL0, hS0, hQ0, hO0⟩ := compKS_bounds_of_ksb hc
  obtain ⟨cN, cL, cS, cQ, cW, cO⟩ := hN.bounds c
  have hl := compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr cm
  have hr := compReq_pqECNatReSamp_le_nodes (cap := cap) hw f hI Sr cm
  have hlw := compLitW_le_two_size_nodes c
  simp only [cm, EC, compNodes_reSampC, pqTightCompLen_reSampC, compSamps_reSampC,
    compQueries_reSampC, compLitW_reSampC, compOpW_reSampC] at hl hr ⊢
  have : dL * compQueries c ≤ dL * K.qrys := by bound_solve
  have : 420 * compQueries (N c) ≤ 420 * K.qrys := by bound_solve
  have : dN * compQueries c ≤ dN * K.qrys := by bound_solve
  have : dW * compQueries c ≤ dW * K.qrys := by bound_solve
  have : dO * compQueries c ≤ dO * K.qrys := by bound_solve
  change compOpW pqOpW1954 c ≤ K.opW at hO0; rw [Nat.add_mul]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem add_req_le_20T {d r M : Nat} (hd : d ≤ 680000) (hr : r ≤ M) (hM : M ≤ 365000) :
    d + r ≤ 2 ^ 20 := by omega

theorem add_len_le_20T {cP l S : Nat} (hcP : cP ≤ 12000) (hl : l ≤ S) (hS : S ≤ 905000) :
    cP + l ≤ 2 ^ 20 := by omega

theorem sum3_leT {a1 a2 a3 b1 b2 b3 B : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (hB : b1 + b2 + b3 ≤ B) :
    a1 + a2 + a3 ≤ B := by omega

theorem lit3_leT {w1 w2 w3 s1 s2 s3 sz n1 n2 n3 a1 a2 a3 : Nat}
    (h1 : w1 ≤ 2 * s1 + 2 * n1 + a1) (h2 : w2 ≤ 2 * s2 + 2 * n2 + a2) (h3 : w3 ≤ 2 * s3 + 2 * n3 + a3)
    (hszEq : s1 + s2 + s3 = sz) (hsz : sz ≤ 18500000) (hn : n1 + n2 + n3 ≤ 25000)
    (ha : a1 + a2 + a3 ≤ 64 * 280) : w1 + w2 + w3 ≤ 2 * 18500000 + 2 * 25000 + 64 * 280 := by omega

theorem close_1stage_35T {d cP W L Lit Op Smp Qry : Nat}
    (hcP : cP ≤ 12000) (hW : W ≤ 1000000) (hL : L ≤ 900000)
    (hLit : Lit ≤ 2 * 18500000 + 2 * 25000 + 64 * 280) (hOp : Op ≤ 10000000)
    (hSmp : Smp ≤ 85) (hQry : Qry ≤ 280)
    (hd : d ≤ 3 * (12 + 44 + (cP + 1) * 88) + W + L * 88 + Lit + Op +
      Smp * (47 * 386) + Qry * (5 * 386)) : d ≤ 2 ^ 27 ∧ 256 * d ≤ 2 ^ 35 := by omega

end Computational.Proofs.WordRAM.Compile.PqMFTightKeyIndT
