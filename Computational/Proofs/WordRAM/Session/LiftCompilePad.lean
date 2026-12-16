/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryPad  -- proof-setup: allow-public-import statements mention padIface/padPrimBij/padCoinIface/coinWireBij
public import Computational.Proofs.WordRAM.Session.LiftCompileSess2  -- proof-setup: allow-public-import statements mention liftRestRed/liftRestRed2/BridgeCompatJ/compileRed2B
public import Computational.Proofs.WordRAM.Session.WireSurjIso  -- proof-setup: allow-public-import statements mention WireSurj/WireIso.ofSurj
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import statements mention runAdv/runAdv2/runCoin2/AdvRedOK/AdvRed2OK/CoinRed2OK

/-!
# Lift-and-compile with a **partial** table onto the Session wires (SC2)

Untrusted, proofs only. Provides `padWireSurj`, `pad_bridgeCompat`, `coin_bridgeCompat`, and
primitive `AnsOK` discharge for `P.simAdv W` and `P.simCoin`.
-/

public section

set_option autoImplicit false

open _root_.MainSecurity (BitCodec)
open _root_.MainSecurity.RAMBound (unifBridge)
open _root_.ReductionDsl (Ops Iface atomicSig)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl AnsOK)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl TblOK PrimDet fsTbl fsTbl_ok)
open Computational.Proofs.ReductionDsl.OpQueryPad (SessCover padIface padPrimBij
  coinEmb primEmbR padCoinIface coinWireBij)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij WireIso.ofBij_bridge)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj WireSurj.lift WireIso.ofSurj
  WireIso.ofSurj_bridge)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)
open CryptoVerification.E2E.RAM (SessPrimArgs)
open SessionPrim (sessPrimSpec sessPrimImpl isSessPrimSample)

namespace Computational.Proofs.WordRAM.Session.LiftCompilePad

open OracleComp OracleSpec

/-! ## 1. Assumption & coin-target wire bridges -/

section Bridges

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- The padded wire surjection: the cover's primitive bijection lifted with a `W`-surjection. -/
@[expose] def padWireSurj (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
    {O : Ops (atomicSig ℓ Pt)} {tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W))}
    (c : SessCover ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) tbl)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireSurj W I) :
    WireSurj (sessPrimSpec ℓ Pt + W) (padIface ℓ Pt W c I) :=
  WireSurj.lift (padPrimBij ℓ Pt W c I) hI

/-- **Bridge compatibility of `padWireSurj`** with `unifBridge (sessPrimSpec + W)`. -/
theorem pad_bridgeCompat {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W))}
    {c : SessCover ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) tbl}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u))) :
    @BridgeCompatJ _ _ _ (padIface ℓ Pt W c I)
      (padWireSurj ℓ Pt W c I hI).domCodec (padWireSurj ℓ Pt W c I hI).pairCodec _ _ _ _
      (WireIso.ofSurj (padWireSurj ℓ Pt W c I hI))
      (unifBridge (sessPrimSpec ℓ Pt + W)) :=
  WireIso.ofSurj_bridge _ _
    (fun u => by
      show _ = simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)
      rw [hIU u]; simp [unifBridge, TEmbed.impl, TEmbed.mid])
    (fun _ => rfl)

/-- **Bridge compatibility of `coinWireBij`** with `unifBridge (sessPrimSpec)`. -/
theorem coin_bridgeCompat {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt)}
    {c : SessCover ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) tbl}
    {I : Iface (atomicSig ℓ Pt) unifSpec} [IsEmpty I.Tag]
    (hIU : ∀ u, I.fwdU u = (liftM (unifSpec.query u) : OracleComp unifSpec (unifSpec.Range u))) :
    @BridgeCompatJ _ _ _ (padCoinIface ℓ Pt c I)
      (coinWireBij ℓ Pt c I).domCodec (coinWireBij ℓ Pt c I).pairCodec _ _ _ _
      (WireIso.ofBij (coinWireBij ℓ Pt c I)) (unifBridge (sessPrimSpec ℓ Pt)) :=
  WireIso.ofBij_bridge _ _
    (fun u => by
      show _ = simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl (I.fwdU u)
      rw [hIU u]; simp [unifBridge, TEmbed.impl, coinEmb])
    (fun _ => rfl)

end Bridges

/-! ## 2. Primitive answerer discharge (`AnsOK` for `P.simAdv` and `P.simCoin`) -/

section AnsOK

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (P : SessPrimArgs ℓ Pt)

/-- `P.simAdv W` answers every non-sampling `sessPrimSpec` query by `SessOp.eval`. -/
theorem primDet_simAdv {ιW : Type} (W : OracleSpec ιW) :
    PrimDet ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W)
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam (P.simAdv W) := by
  rintro ⟨o, x⟩ h
  cases o <;>
    simp_all [SessPrimArgs.simAdv, SessPrimArgs.impl, sessPrimImpl, TEmbed.primL, isSessPrimSample]

/-- `P.simCoin` answers every non-sampling `sessPrimSpec` query by `SessOp.eval`. -/
theorem primDet_simCoin :
    PrimDet ℓ Pt (primEmbR (sessPrimSpec ℓ Pt))
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam P.simCoin := by
  rintro ⟨o, x⟩ h
  cases o <;>
    simp_all [SessPrimArgs.simCoin, SessPrimArgs.impl, sessPrimImpl, primEmbR, isSessPrimSample]

/-- Any `TblOK` table over `P.simAdv W` gives `AnsOK` (with `noStbl`). -/
theorem ansOK_simAdv_of_tblOK {ιW : Type} {W : OracleSpec ιW} {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W))}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (ht : TblOK O tbl (P.simAdv W)) :
    AnsOK I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) (P.simAdv W) where
  emb | .inl _ | .inr _ => by simp [TEmbed.mid, SessPrimArgs.simAdv]
  op := ht.ansOp
  samp _ h := nomatch h

/-- Any `TblOK` table over `P.simCoin` gives `AnsOK` (with `noStbl`). -/
theorem ansOK_simCoin_of_tblOK {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt)}
    (I : Iface (atomicSig ℓ Pt) unifSpec) (ht : TblOK O tbl P.simCoin) :
    AnsOK I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) P.simCoin where
  emb _ := by simp [coinEmb, SessPrimArgs.simCoin]
  op := ht.ansOp
  samp _ h := nomatch h

/-- `AnsOK` of `fsTbl` against `P.simAdv W`. -/
theorem ansOK_fsTbl_simAdv {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    AnsOK I (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) P.C P.encT) (noStbl I) (P.simAdv W) :=
  ansOK_simAdv_of_tblOK P I (fsTbl_ok (primDet_simAdv P W))

/-- `AnsOK` of `fsTbl` against `P.simCoin`. -/
theorem ansOK_fsTbl_simCoin (I : Iface (atomicSig ℓ Pt) unifSpec) :
    AnsOK I (coinEmb (sessPrimSpec ℓ Pt))
      (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) P.C P.encT) (noStbl I) P.simCoin :=
  ansOK_simCoin_of_tblOK P I (fsTbl_ok (primDet_simCoin P))

end AnsOK

end Computational.Proofs.WordRAM.Session.LiftCompilePad
