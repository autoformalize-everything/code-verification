/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import ProofLib.Solvers

/-!
# Per-Tag `LenGuard` Native Query Compiler (`PqQuerySerG`, L5)

Untrusted, proofs only (`Computational/Proofs/`). Generalizes `Native.PqQuerySer.nativeQueryCode`
and `KernelSimCompile.pqECNatReSamp` from a uniform `cap : Nat` to a per-tag answer-length cap
`capG : I.Tag → Nat`:
1. `queryPrimOKN_on_tag` (§1): tag-local guard wrapper over `CanonComp.queryPrimOKN_on_tag`.
2. `nativeAnsAG`, `nativeQueryCodeG`, and `pqECNatReSampG` (§2).
3. Concrete per-tag `auSigDdhCapG` (§3) and RES-compatible `au*CapG` bundles (§4).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG

open OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMInstr RAMMacros RAMProgram ShortAnsAt packBits)
open _root_.ReductionDsl (Comp Iface Ops Sig pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (prfHmacSpec prfMsgKeysSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs regFp wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regC regT regX)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.SerI (serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfHmacQuerySer pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrimOKCOn ansBridgeReSamp querySerReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqChalAnsBudget pqPrimAnsBudget)

/-! ## 1. Tag-local guard generalization of `CanonComp.queryPrimOKN_on` -/

section TagLocalGuard

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S_sig.Base) → S_sig.den b → List Bool}

/-- **Tag-local guard `queryPrimOKN_on`:** delegates to `CanonComp.queryPrimOKN_on_tag`. -/
theorem queryPrimOKN_on_tag {A A_g : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (Q : (I.dom g).denote → Prop) (hAg : ∀ x y, A_g g x y ↔ A g x y)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, Q x → BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A_g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKCOn (O := O) Q w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12) :=
  CanonComp.queryPrimOKN_on_tag (O := O) (A := A) (A_g := A_g) hw g Q hAg hlS hlG hlD hKS2 hKD
    hS hOut hdec hG hD hsplitN hL hmG hmD

end TagLocalGuard

/-! ## 2. Per-tag `nativeAnsAG`, `nativeQueryCodeG`, and `pqECNatReSampG` -/

section PerTagQuerySer

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- Per-tag native answer-bit cap predicate. -/
@[expose] def nativeAnsAG (B : PqIfaceAnsBridge I W) (capG : I.Tag → Nat) : AnsPred I :=
  fun g _ y => (layEnc sEnc (B.codLay g) y).length ≤ capG g

/-- Native `QueryCode I` assembled with per-tag `pqLenGuardBlk (capG g)`. -/
@[expose] def nativeQueryCodeG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (hw : 0 < w) (capG : I.Tag → Nat) : QueryCode I where
  gQ g := (Sr.nativeQueryCode hw (capG g)).gQ g
  lQ g := (Sr.nativeQueryCode hw (capG g)).lQ g
  rQ g := (Sr.nativeQueryCode hw (capG g)).rQ g
  XQ g := (Sr.nativeQueryCode hw (capG g)).XQ g

theorem queryWG {B : PqIfaceAnsBridge I W} {w N : Nat} (Sr : PqIfaceQuerySer B w)
    {capG : I.Tag → Nat} (hw : 0 < w) (h8 : 8 ≤ N) (hwN : w ≤ N) (hcap : ∀ g, capG g ≤ N) :
    QueryW N (nativeQueryCodeG Sr hw capG) where
  primW g := (Sr.queryW hw h8 hwN (hcap g)).primW g

theorem queryLG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (hw : 0 < w) (capG : I.Tag → Nat) :
    QueryL 1145 (nativeQueryCodeG Sr hw capG) where
  len_le g := (Sr.queryL hw (capG g)).len_le g

theorem queryRG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (hw : 0 < w) (capG : I.Tag → Nat) :
    QueryR 3 (nativeQueryCodeG Sr hw capG) where
  req_le g := (Sr.queryR hw (capG g)).req_le g

/-- Per-tag argument-relativized `PrimOKCOn` for `nativeQueryCodeG Sr hw capG`. -/
theorem pqQuerySer_primOKCOnG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    {O : Ops pqAtomicSig} {capG : I.Tag → Nat} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w (capG g)) (Q : (I.dom g).denote → Prop)
    (hencQ : ∀ x, BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) =
      BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++
          layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Q x → BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, [])) :
    PrimOKCOn (O := O) Q w M sEnc (nativeAnsAG B capG)
      ((nativeQueryCodeG Sr hw capG).gQ g) ((nativeQueryCodeG Sr hw capG).lQ g)
      ((nativeQueryCodeG Sr hw capG).rQ g) (fun _ => Comp.query g (.var .zero))
      ((nativeQueryCodeG Sr hw capG).XQ g) := by
  have h0 : PrimOKCOn (O := O) Q w M sEnc (nativeAnsAG B capG)
      (codeQueryN (Sr.serCode g) (pqLenGuardBlk (capG g)) (B.desCode w hw g) (Sr.serLen g) 5)
      (Sr.serLen g + 5 + B.desLen w hw g + 12) 1 (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g
        2 * Sr.serTime g x + Lx + 4 + ndesSlopeTD (B.codLay g) w (capG g) + 12) :=
    queryPrimOKN_on_tag (O := O) (A := nativeAnsAG B capG) (A_g := B.nativeAnsA (capG g))
      (L := fun x => (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g)
      (Lsuf := fun _ => capG g) (KeepD := (· = regFp))
      (In := fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length)
      hw g Q (fun _ _ => Iff.rfl) (Sr.serCode_length g) (pqLenGuardBlk_length (capG g))
      (B.desCode_length w hw g) serKeepN_regFp_regQ rfl
      (fun p o hb hblk => Sr.serFOK hw g M p o hb hblk)
      (fun _ _ x ⟨hws, hn⟩ => by rw [hencQ x]; exact ⟨hws, hn⟩)
      hdec (fun _ _ hblk => B.lenGuard_aGuardOK hsplit hcap hblk)
      (fun p o hb hblk => B.desFOKN_of_fits hw g M p o hb hblk)
      (fun x y hy => ⟨layEnc sEnc (B.codLay g) y, ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
      (fun x y hy => by rw [hsplit g x y, List.length_append]; dsimp only [nativeAnsAG] at hy; bound_solve)
      (fun _ _ _ => le_rfl) (ndesSlopeTD_mono (B.codLay g) w)
  exact h0.mono_time fun x => by
    dsimp only [nativeQueryCodeG, PqIfaceQuerySer.nativeQueryCode]; rw [hencQ x]

/-- Generic native re-sampled macro-free `ExtCodeC` bundle with per-tag `capG`. -/
@[expose] def pqECNatReSampG {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (capG : I.Tag → Nat) :
    ExtCodeC pqAtomicOps (reSampI I f) :=
  asmExtCodeC (atomicSampCodeR w hw hI) (nativeQueryCodeG (querySerReSamp Sr f) hw capG)
    concreteCompMapCfmCode

theorem pqECNatReSampG_sampX {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (capG : I.Tag → Nat)
    (s : (reSampI I f).smp.Samp) (x : ((reSampI I f).smp.sDom s).denote) :
    (pqECNatReSampG w hw f hI Sr capG).sampX s x = 6 := by
  change (atomicSampCodeR w hw hI).XS s x + 6 = 6
  generalize reSampI I f = J at hI s x
  cases J; dsimp only [pqSampR] at hI; subst hI; rfl

theorem pqECNatReSampG_queryX_bits_le {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (pqECNatReSampG w hw f hI Sr capG).queryX g x ≤
      49 * (BitCodec.encode (B.toQ g x)).length + 68 * capG g + w + 14306 := by
  have hxq := (querySerReSamp Sr f).XQ_bits_le hw (capG g) g x
  change (nativeQueryCodeG (querySerReSamp Sr f) hw capG).XQ g x + 6 ≤ _
  dsimp only [nativeQueryCodeG, ansBridgeReSamp] at hxq ⊢
  bound_solve

end PerTagQuerySer

/-! ## 3. Concrete `auSigDdhCapG nIO` on `pqAuthSigAndDdhIface` -/

private theorem bool_layEnc_len (b : Bool) :
    (layEnc sEnc (Native.Layout.Lay.bool (S := pqAtomicSig)) b).length = 1 := by
  rw [Native.PqAnsBridge.bool_layEnc]; cases b <;> rfl

/-- Per-tag answer cap on `pqAuthSigAndDdhIface`: `8` on 1-bit `Bool` DDH, `4 * nIO` elsewhere. -/
@[expose] def auSigDdhCapG (nIO : Nat) : pqAuthSigAndDdhIface.Tag → Nat
  | .inr (.inr ()) => 8
  | _ => 4 * nIO

theorem auSigDdh_nativeAnsAG_eq {nIO : Nat} (h8 : 8 ≤ 4 * nIO) :
    nativeAnsAG pqAuthSigDdhAnsBridge (auSigDdhCapG nIO) =
      pqAuthSigDdhAnsBridge.nativeAnsA (4 * nIO) := by
  funext g x y
  rcases g with _ | (_ | ⟨⟩)
  · rfl
  · rfl
  · apply propext
    dsimp only [nativeAnsAG, PqIfaceAnsBridge.nativeAnsA, auSigDdhCapG]
    have hlen : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay (.inr (.inr ()))) y).length = 1 :=
      bool_layEnc_len y
    rw [hlen]; constructor <;> intro _ <;> bound_solve

theorem auSigDdhCapG_le {nIO : Nat} (h8 : 8 ≤ 4 * nIO) (g : pqAuthSigAndDdhIface.Tag) :
    auSigDdhCapG nIO g ≤ 4 * nIO := by
  rcases g with _ | (_ | ⟨⟩) <;> dsimp only [auSigDdhCapG] <;> bound_solve

/-- Native macro-free `ExtCodeC` on `reSampI pqAuthSigAndDdhIface` with cap `auSigDdhCapG nIO`. -/
@[expose] def pqECNatAuthSigDdhG (w : Nat) (hw : 0 < w) (nIO : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) (auSigDdhCapG nIO)

/-! ## 4. RES-Compatible Per-Tag `Auth` Answer Caps (`2 ^ 17` / `2 ^ 18` / `8` / `cap`) -/

/-- Per-tag answer-bit cap on `AuthPTag`: `8` on `Bool`, `cap` on SPQR/AEAD, `2 ^ 18` on KEM
keygen/encaps, `2 ^ 17` on all other fixed-output primitive tags. -/
@[expose] def auPTagCapG (cap : Nat) : AuthPTag → Nat
  | .inl .isCanonical | .inl (.sigVerify _) => 8
  | .inr (.spqrInitSend _ _) | .inr (.spqrInitRecv _ _)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => cap
  | .inl .kemKeyGen | .inl .kemEncaps => 2 ^ 18
  | _ => 2 ^ 17

/-- Per-tag answer-bit cap on `pqAuthPrimIface` (`Auth` `shcr`, `ck`, `cpa`). -/
abbrev auAuthPrimCapG (cap : Nat) : pqAuthPrimIface.Tag → Nat :=
  auPTagCapG cap

/-- Per-tag answer-bit cap on `pqAuthSigAndDdhIface`. -/
@[expose] def auAuthSigDdhCapG (cap : Nat) : pqAuthSigAndDdhIface.Tag → Nat
  | .inl t => auPTagCapG cap t
  | .inr (.inl _) => 2 ^ 17
  | .inr (.inr ()) => 8

/-- Per-tag answer-bit cap on `pqPrfMkIface`. -/
@[expose] def auPrfMkCapG (cap : Nat) : pqPrfMkIface.Tag → Nat
  | .inl t => auPTagCapG cap t
  | .inr _ => 2 ^ 17

/-- Per-tag answer-bit cap on `pqPrfHmacIface`. -/
@[expose] def auPrfHmacCapG (cap : Nat) : pqPrfHmacIface.Tag → Nat
  | .inl t => auPTagCapG cap t
  | .inr _ => 2 ^ 17

theorem auPTagCapG_le {cap : Nat} (h18 : 2 ^ 18 ≤ cap) (t : AuthPTag) :
    auPTagCapG cap t ≤ cap := by
  rcases t with t | t <;> cases t <;> dsimp only [auPTagCapG] <;> bound_solve

theorem auAuthSigDdhCapG_le {cap : Nat} (h18 : 2 ^ 18 ≤ cap) (g : pqAuthSigAndDdhIface.Tag) :
    auAuthSigDdhCapG cap g ≤ cap := by
  rcases g with t | (_ | ⟨⟩)
  · exact auPTagCapG_le h18 t
  · dsimp only [auAuthSigDdhCapG]; bound_solve
  · dsimp only [auAuthSigDdhCapG]; bound_solve

theorem auPrfMkCapG_le {cap : Nat} (h18 : 2 ^ 18 ≤ cap) (g : pqPrfMkIface.Tag) :
    auPrfMkCapG cap g ≤ cap := by
  rcases g with t | _
  · exact auPTagCapG_le h18 t
  · dsimp only [auPrfMkCapG]; bound_solve

theorem auPrfHmacCapG_le {cap : Nat} (h18 : 2 ^ 18 ≤ cap) (g : pqPrfHmacIface.Tag) :
    auPrfHmacCapG cap g ≤ cap := by
  rcases g with t | _
  · exact auPTagCapG_le h18 t
  · dsimp only [auPrfHmacCapG]; bound_solve

/-- Generic bridge: `ShortAnsAt W ansW` implies `(layEnc sEnc (B.codLay g) y).length ≤ ansW`. -/
theorem layEnc_le_of_shortAnsAt {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) {ansW : W.Domain → Nat} {g : I.Tag} {x : (I.dom g).denote}
    {y : (I.cod g).denote} (h : ShortAnsAt W ansW (B.toQ g x) (B.ansFwd g x y)) :
    (layEnc sEnc (B.codLay g) y).length ≤ ansW (B.toQ g x) := by
  unfold ShortAnsAt at h
  rw [B.pair_encode_split g x y, List.length_append] at h
  bound_solve

/-- Identifies the 4 variable-size SPQR/AEAD `AuthPTag`s. -/
@[expose] def isVarAuthPTag : AuthPTag → Bool
  | .inr (.spqrInitSend _ _) | .inr (.spqrInitRecv _ _)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => true
  | _ => false

private theorem auPTagCapG_of_layEnc_le {cap : Nat} (t : AuthPTag) (x : t.dom.denote)
    (y : t.cod.denote)
    (hlen : (layEnc sEnc (pqAuthPrimAnsBridge.codLay t) y).length ≤ pqPrimAnsBudget (t.enc x))
    (hVar : isVarAuthPTag t = true → pqPrimAnsBudget (t.enc x) ≤ cap) :
    nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap) t x y := by
  dsimp only [nativeAnsAG, auAuthPrimCapG]
  rcases t with t0 | t0
  · cases t0 with
    | isCanonical | sigVerify _ =>
      dsimp only [auPTagCapG]
      change (layEnc sEnc (Native.Layout.Lay.bool (S := pqAtomicSig)) y).length ≤ 8
      rw [bool_layEnc_len]; decide
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ | kemKeyGen | kemEncaps | kemDecaps
    | hkdfDerive96 _ =>
      dsimp only [AuthPTag.enc, _root_.ReductionDsl.PTag.enc, pqPrimAnsBudget, auPTagCapG]
        at hlen ⊢
      bound_solve
  · cases t0 with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
      dsimp only [AuthPTag.enc, SignalPqxdh.Costed.FirstMsgPTag.enc, pqPrimAnsBudget, auPTagCapG]
        at hlen ⊢
      bound_solve
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
      have hv := hVar rfl
      dsimp only [auPTagCapG] at hlen hv ⊢; bound_solve

/-- **RES-compatibility lemma on `AuthPTag`.** -/
theorem auPTagCapG_of_shortAnsAt {cap : Nat} (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote)
    (hShort : ShortAnsAt primSpec pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ t x)
      (pqAuthPrimAnsBridge.ansFwd t x y))
    (hVar : isVarAuthPTag t = true → pqPrimAnsBudget (t.enc x) ≤ cap) :
    nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap) t x y :=
  auPTagCapG_of_layEnc_le t x y (layEnc_le_of_shortAnsAt pqAuthPrimAnsBridge hShort) hVar

/-- **RES-compatibility lemma on `pqAuthSigAndDdhIface`.** -/
theorem auAuthSigDdhCapG_of_shortAnsAt {cap : Nat} (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hShort : ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
      (pqAuthSigDdhAnsBridge.toQ g x) (pqAuthSigDdhAnsBridge.ansFwd g x y))
    (hVar : (match g with | .inl t => isVarAuthPTag t | .inr _ => false) = true →
      pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ g x) ≤ cap) :
    nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap) g x y := by
  rcases g with t | (_ | ⟨⟩)
  · exact auPTagCapG_of_layEnc_le t x y (layEnc_le_of_shortAnsAt pqAuthSigDdhAnsBridge hShort) hVar
  · exact layEnc_le_of_shortAnsAt pqAuthSigDdhAnsBridge hShort
  · dsimp only [nativeAnsAG, auAuthSigDdhCapG]
    have hb : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay (.inr (.inr ()))) y).length = 1 :=
      bool_layEnc_len y
    rw [hb]; decide

/-- **RES-compatibility lemma on `pqPrfMkIface`.** -/
theorem auPrfMkCapG_of_shortAnsAt {cap : Nat} (g : pqPrfMkIface.Tag)
    (x : (pqPrfMkIface.dom g).denote) (y : (pqPrfMkIface.cod g).denote)
    (hShort : ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget
      (pqPrfMkAnsBridge.toQ g x) (pqPrfMkAnsBridge.ansFwd g x y))
    (hVar : (match g with | .inl t => isVarAuthPTag t | .inr _ => false) = true →
      pqChalAnsBudget (pqPrfMkAnsBridge.toQ g x) ≤ cap) :
    nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG cap) g x y := by
  rcases g with t | _
  · exact auPTagCapG_of_layEnc_le t x y (layEnc_le_of_shortAnsAt pqPrfMkAnsBridge hShort) hVar
  · exact layEnc_le_of_shortAnsAt pqPrfMkAnsBridge hShort

/-- **RES-compatibility lemma on `pqPrfHmacIface`.** -/
theorem auPrfHmacCapG_of_shortAnsAt {cap : Nat} (g : pqPrfHmacIface.Tag)
    (x : (pqPrfHmacIface.dom g).denote) (y : (pqPrfHmacIface.cod g).denote)
    (hShort : ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
      (pqPrfHmacAnsBridge.toQ g x) (pqPrfHmacAnsBridge.ansFwd g x y))
    (hVar : (match g with | .inl t => isVarAuthPTag t | .inr _ => false) = true →
      pqChalAnsBudget (pqPrfHmacAnsBridge.toQ g x) ≤ cap) :
    nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG cap) g x y := by
  rcases g with t | _
  · exact auPTagCapG_of_layEnc_le t x y (layEnc_le_of_shortAnsAt pqPrfHmacAnsBridge hShort) hVar
  · exact layEnc_le_of_shortAnsAt pqPrfHmacAnsBridge hShort

/-- Concrete native macro-free `ExtCodeC` bundles with RES-compatible per-tag `Auth` caps. -/
@[expose] def pqECNatAuthPrimG (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthPrimQuerySer hw) (auAuthPrimCapG cap)

@[expose] def pqECNatAuthSigDdhCapG (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) (auAuthSigDdhCapG cap)

@[expose] def pqECNatPrfMkG (w : Nat) (hw6 : 6 ≤ w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by bound_solve))) :=
  pqECNatReSampG w (by bound_solve) (pqBaseSampFn w (by bound_solve)) rfl (pqPrfMkQuerySer hw6)
    (auPrfMkCapG cap)

@[expose] def pqECNatPrfHmacG (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqPrfHmacQuerySer hw) (auPrfHmacCapG cap)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
