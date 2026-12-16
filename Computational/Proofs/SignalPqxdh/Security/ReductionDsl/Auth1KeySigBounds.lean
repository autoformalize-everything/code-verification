/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeSig -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHop
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopA
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC1
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3b
import Computational.Proofs.SignalPqxdh.Security.AuthHopInterface
import Computational.Proofs.SignalPqxdh.Security.CollisionsA
import Computational.Proofs.SignalPqxdh.Security.CollisionsB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhD
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemProofs
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import Computational.Proofs.SignalPqxdh.Security.RoKemHopB
import Computational.Proofs.SignalPqxdh.Security.SigHop
import Computational.Proofs.SignalPqxdh.Security.SigHopA
import Computational.Proofs.SignalPqxdh.Security.SigHopB
import Computational.Proofs.SignalPqxdh.Security.SigHopC

/-!
# Syntactic Bounds for the One-Key `Auth` Sig Dispatch Layer

**Checked by Lean.** Proves cost and query-count bounds for the forgery-extraction and
pre-dispatch blocks (`extractC`, `a1sSendCheckC`, and `a1sPreC`) of `sigAuth1KeyProg`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open OracleSpec OracleComp

section
set_option allowUnsafeReducibility true
attribute [implicit_reducible] sigAndDdhOracle
end

section Pre

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}

theorem extractC_queries_prim {Γa Γb Γc Γd : List (Ty pqSig)}
    [Ext Γa Δ] [Ext Γb Δ] [Ext Γc Δ] [Ext Γd Δ]
    (tp : Var Γa .nat) (tpk : Var Γb (B 32)) (st : Var Γc authStateTy) (bu : Var Γd preKeyBundleTy) :
    (extractC S K (Δ := Δ) tp tpk st bu).queries KeyIndGapDh.wPrimBase KeyIndGapDh.wsZeroBase =
    2 * min K S.N_dh + 2 := by
  show (extractC S K (Δ := Δ) tp tpk st bu).queries primW primWS = _
  simp only [extractC, honestPeerC_queries, bindV, Comp.queryPrim, primW, Comp.queries]
  omega

theorem extractB5C_queries_prim {Γa Γb Γc Γd : List (Ty pqSig)}
    [Ext Γa Δ] [Ext Γb Δ] [Ext Γc Δ] [Ext Γd Δ]
    (tp : Var Γa .nat) (tpk : Var Γb (B 32)) (st : Var Γc authStateTy) (bu : Var Γd preKeyBundleTy) :
    (extractB5C S K (Δ := Δ) tp tpk st bu).queries KeyIndGapDh.wPrimBase KeyIndGapDh.wsZeroBase =
    2 * min K S.N_dh + 2 := by
  simp [extractB5C, Comp.iteC, extractC_queries_prim, Comp.queries]

theorem a1sSendCheckC_sigQueries [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (x : Var Γ₂ sendQTy) :
    (a1sSendCheckC S K (Δ := Δ) s x).queries
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := by
  simp [a1sSendCheckC, extractB5C, Comp.iteC, bindV, letV, Comp.letC, Comp.queries]

theorem a1sSendCheckC_ddhQueries [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (x : Var Γ₂ sendQTy) :
    (a1sSendCheckC S K (Δ := Δ) s x).queries
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := by
  simp [a1sSendCheckC, extractB5C, Comp.iteC, bindV, letV, Comp.letC, Comp.queries]

theorem a1sSendCheckC_primQueries [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (x : Var Γ₂ sendQTy) :
    (a1sSendCheckC S K (Δ := Δ) s x).queries
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight =
    2 * min K S.N_dh + 2 := by
  simp [a1sSendCheckC, bindV, letV, Comp.letC, Comp.queries, extractB5C_queries_prim]

theorem a1sPreC_costUB_le_tight [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sPreC S K (Δ := Δ) s q).costUB ≤ 25000 + 412 * min K S.N_dh + 8000 * K := by
  have hb64 : bits 64 = 7 := by decide
  have hb1568 : bits 1568 = 11 := by decide
  simp only [a1sPreC, a1sSendCheckC, a1sTp, a1sTpk, a1sBase, a1sG, a1sMk, fsBase,
    KeyIndGapDh.liftBase_costUB, extractB5C, bundleLenOkE, extractC, honestPeerC_costUB,
    bindV, letV, caseSumV, eAny, eCaseOpt, Comp.iteC, natEq, isSomeE, aNone, Expr.boolAnd,
    Expr.bytesLen, Expr.litNat, Expr.noneE, stSpks, sbSpkPk, sbPqspkPk,
    buIkB, buSpkB, buSpkSig, buPqspkB, buPqspkSig, Comp.letC, costUB_encEC, costUB_encKEM,
    costUB_bytesWiden_33_1536, costUB_bytesBeq, costUB_queryPrim, Ty.wd, v, Comp.costUB, Expr.costUB,
    PNat.val_ofNat]
  simp only [pqxdhOps, Ops.sum, Sum.elim_inl, pqBytesOps, PNat.val_ofNat, bits_32, hb64, hb1568]
  omega

theorem a1sPreC_costUB_le [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sPreC S K (Δ := Δ) s q).costUB ≤ 25000 + 412 * S.N_dh + 8000 * K := by
  have := a1sPreC_costUB_le_tight S K (Δ := Δ) s q
  have := Nat.min_le_right K S.N_dh
  omega

theorem a1sPreC_sigQueries [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sPreC S K (Δ := Δ) s q).queries
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := by
  simp [a1sPreC, caseSumV, a1sSendCheckC_sigQueries, Comp.queries]

theorem a1sPreC_ddhQueries [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sPreC S K (Δ := Δ) s q).queries
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := by
  simp [a1sPreC, caseSumV, a1sSendCheckC_ddhQueries, Comp.queries]

theorem a1sPreC_primQueries_le_tight [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sPreC S K (Δ := Δ) s q).queries
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤
    2 * min K S.N_dh + 2 := by
  simp [a1sPreC, caseSumV, a1sSendCheckC_primQueries, Comp.queries]

theorem a1sPreC_primQueries_le [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sPreC S K (Δ := Δ) s q).queries
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤
    2 * S.N_dh + 2 := by
  have := a1sPreC_primQueries_le_tight S K (Δ := Δ) s q
  have := Nat.min_le_right K S.N_dh
  omega

end Pre

end SignalPqxdh.Security.ReductionDsl.AuthHs
