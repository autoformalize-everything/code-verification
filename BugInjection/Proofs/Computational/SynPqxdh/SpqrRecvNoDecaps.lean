/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2c
import LibsignalBinary.Proofs.Spqr.PoolAlloc3b1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3b
import LibsignalBinary.Proofs.Spqr.PoolAlloc3c1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3c
import LibsignalBinary.Proofs.Spqr.PoolAlloc3d
import LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc3e
import LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc3f
import LibsignalBinary.Proofs.Spqr.PoolAlloc3g
import LibsignalBinary.Proofs.Spqr.PoolAlloc4
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
import BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec

/-!
# Excuse-Free Pooled `spqr::recv` on Zero-Chunk `.noHeaderReceived` (`SynPqxdh.SpqrRecvNoDecaps`)

Thin specialization of `Tier1b.SpqrRecvNoDecaps.cli_spqr_recv_noDecaps_pool_of_nonProtocol`
for `(spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0, synPqMsg0)`, plus the shared
decaps-free pool environment helpers (`poolEnv`, `poolExtDepsNoDecaps`, `poolSibDeps`,
`poolDeps_sn_le`, `statesRecv_nonNoHdr_vacuous`) used by `SynPqxdh.NaturalBug17SpqrRecv`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails GName Reaches SepPersistent SepProp StackBelow
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left
  regsOwn sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngBlock MallocngIface callocNonOomSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Message MlKem States recv spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi spqrV1Init
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (
  hmacPhysCost hmacSlotsCost libcruxHmacSha256VecSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (abiCallOk_frame_conseq)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SpqrPoolEnv)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  SpqrPoolExtDeps SpqrPooledSiblingDeps authUpdateLe32Phys authUpdateLe32Slots
  calloc_mShared_ok mSharedSha mSharedSha_block mSharedSha_freeStackNeed mSharedSha_heap
  mSharedSha_mallocStackNeed
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtCtx CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full cli_memcpy_uninit_of_nonProtocol
  cli_memmove_in_buf_of_nonProtocol cli_memset_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_calloc_allzerop nonProtocol_to_cryptoFull nonProtocol_to_panicHook
  nonProtocol_to_runtime nonProtocol_to_spqrExtRo nonProtocol_to_spqrFull nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2 cliShaHwStorageInv)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk (spqrRecv_zeroChunk synPqMsg0)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGtVDec (spqrV1Init_noEkSentCt1)

private theorem abiCallOk_of_stackNeed_ge_2p64 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (hsn : 2 ^ 64 ≤ spec.stackNeed) :
    AbiCallOk onExit entry ctx spec := fun rb cap _ hcap => by
  refine Reaches.mono_pre
    (P' := ⌜cap ≤ rb.sp.toNat⌝ ∗
      (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗ spec.pre rb))
    (by unfold StackBelow; sep_perm)
    (Reaches.pure_left fun hle => False.elim (by have := rb.sp.isLt; omega))

/-- Vacuous `States::recv` discharge when `physNeed = MAX_MALLOC_REQ + 1` exceeds `m.Heap`'s cap. -/
theorem statesRecv_nonNoHdr_vacuous {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl}
    (hheapMax : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (pa sa stackNeed : Nat) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg emp emp
        pa sa (MAX_MALLOC_REQ + 1) 0 stackNeed) := fun rb cap _ _ => by
  dsimp only [statesRecvCt1AckByteSpec]
  refine Reaches.mono_pre
    (P' := ⌜MAX_MALLOC_REQ + 1 ≤ pa ∧ pa ≤ MAX_MALLOC_REQ⌝ ∗ emp)
    ?_ (Reaches.pure_left fun ⟨h1, h2⟩ => False.elim (by omega))
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      !(st.recv K msg).isPanic ∧ MAX_MALLOC_REQ + 1 ≤ pa ∧ 0 ≤ sa⌝ ∗
    (m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit outPtr 0x3c0 ∗
      StatesOwn m.Block selfPtr .full st ∗
      LibsignalBinary.Proofs.Spqr.MsgCodecDefs.MessageOwnCt1AckByte msgPtr dqMsg msg ∗ emp))) ?_
  refine pure_sepConj_elim_left fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hge, _⟩ => ?_
  refine Entails.trans (AtomSep.sepConj_elim_left (m.Heap pa sa) _) ?_
  refine Entails.trans (hheapMax pa sa) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact pure_sepConj_elim_left fun hle => pure_sepConj_intro_left ⟨hge, hle⟩ Entails.rfl

section PoolNoDecaps

variable {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)} (hfull : LibsignalCliFullPlacement pl entryAddr)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)

def poolEnv : SpqrPoolEnv (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx γ where
  hplM := hfull.mallocng
  muslDeps := LibsignalBinary.Proofs.Cli.MainExecStartup1.cliMuslAllocDepsGib2
    _ hfull.cliAll hfull.extra.sym_errno
  auxvPtr := AtomSep.Process.execveAuxvPtr sp0
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
  pairs := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentAuxvEntries
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i) phdrAddr 56 phnum entryAddr
  randPtr := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
  rand16 := (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i).init.auxv.randomBytes
  secureByte := 0#8
  hplR := hfull.runtime
  hrt := nonProtocol_to_runtime hstat
  hm := hm

private theorem hmac_mShared_ok (gid0 ma0 m0 paFloor saFloor : Nat)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let env := poolEnv hfull i Q sp0 γ hstat hm
    AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extLibcruxHmacSym) ctx
      (LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps.libcruxHmacSha256CallSpec realCrypto.F
        (env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
        sretPtr keyPtr dataPtr dqKey dqData key data pa sa hmacPhysCost hmacSlotsCost 5152) := by
  intro onExit env
  let mS := env.mShared gid0 ma0 m0 paFloor saFloor
  have ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  have hvec :=
    (LibsignalBinary.Proofs.Crypto.Top.crypto_full_satisfies hfull.cryptoFull).sym.libcrux_hmac_sha256_vec_ok
      mS sretPtr keyPtr dqKey key dataPtr dqData data (some 32#64) CALLOC_ALLZEROP_ZERO_MAX
      pa sa 4928 (by decide) env.hplR
      (Entails.trans (nonProtocol_to_cryptoFull hstat)
        (LibsignalBinary.Proofs.Crypto.BundleSpec.cryptoFullLoadedCtx_sym pl))
      env.hrt (env.hmShared gid0 ma0 m0 paFloor saFloor)
      (calloc_mShared_ok env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c
        (cli_memset_uninit_of_nonProtocol hfull hstat) gid0 ma0 m0 paFloor saFloor pa sa)
  change AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.libcruxHmacSym) ctx _
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps.libcruxHmacSha256CallSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8, hk32, hd32, hkb, hdb, hsr_al, hsr24, hpa, hsa⟩
  have hx5_1 : rb.x5.truncate 32 &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by
    have h8 : rb.x5.toNat % 256 = 1 := by
      simpa [BitVec.truncate, BitVec.toNat_setWidth] using congrArg BitVec.toNat hx5
    change (rb.x5.toNat % 2 ^ 32) &&& 1 = 1; rw [Nat.and_one_is_mod]; omega)
  refine Reaches.conseq ?_ (fun _ => ?_)
    (hvec rb 5152 hsp (by
      dsimp [libcruxHmacSha256VecSpec]
      rw [SpqrPoolEnv.mShared_mallocStackNeed, SpqrPoolEnv.mShared_freeStackNeed]; decide))
  · dsimp only [libcruxHmacSha256VecSpec,
      LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.libcruxHmacSha256Spec,
      LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.EncodeTagOpt]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1,
        by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide))],
        hk32, hkb, hx3,
        by rw [hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hd32 (by decide))],
        hd32, hdb, ⟨hx5_1, hx6⟩, hx8, hsr_al, hsr24, hpa, hsa⟩ Entails.rfl)))
  · refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [libcruxHmacSha256VecSpec,
      LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.hmacTagOutLen, realCrypto]
    rw [SpqrPoolEnv.mShared_block,
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress]
    refine sepExists_elim fun outPtr => pure_sepConj_elim_left fun ⟨honz, _, _, hobnd⟩ => ?_
    let tagBs :=
      (CryptoGames.HMAC.hmacWith CryptoVerification.LibsignalSpqrV1.sha256Compress key data).take 32
    have htag32 : tagBs.length = 32 := by
      rw [List.length_take, LibsignalBinary.Proofs.Crypto.Sha2.HaclPure.hmacWith_length]; decide
    refine Entails.trans ?_ (sepExists_intro _ (pa - hmacPhysCost))
    refine Entails.trans ?_ (sepExists_intro _ (sa - hmacSlotsCost))
    have hpack : (ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
        ptsToU64 (sretPtr + 16#64) .full 32#64 ∗ ptsTo outPtr .full tagBs ∗
        ptsToUninit (outPtr + 32#64) 0 ∗ MallocngBlock γ outPtr 32) ⊢
        SpqrByteVecOwn (MallocngBlock γ) sretPtr .full tagBs := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ 32)
      refine Entails.trans ?_ (sepExists_intro _ outPtr)
      simp only [htag32, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self]
      exact pure_sepConj_intro_left ⟨hsr24, Nat.le_refl 32, by decide, honz, hobnd⟩ (by sep_perm)
    exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩
      (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hpack) (by sep_perm)))

def poolExtDepsNoDecaps (hrt : RuntimeSatisfiesModule pl) (hplRtFmt : CliRuntimeFmtPlacement pl)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) :
    SpqrPoolExtDeps realCrypto.F realPqxdhPrims.K (poolEnv hfull i Q sp0 γ hstat hm)
      (cliShaHwStorageInv pl) :=
  let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
  let env := poolEnv hfull i Q sp0 γ hstat hm
  let cf := LibsignalBinary.Proofs.Crypto.Top.crypto_full_satisfies hfull.cryptoFull
  let hinc768 := Entails.trans
    (Entails.trans (nonProtocol_to_cryptoFull hstat)
      (LibsignalBinary.Proofs.Crypto.BundleSpec.cryptoFullLoadedCtx_mlkem pl))
    (LibsignalBinary.Proofs.Crypto.MlKem.Top.mlkemLoadedCtx_inc768 pl)
  let ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  let hspqr := nonProtocol_to_spqrFull hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstat
  let hcomp := LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3.cli_sha256_compress_spqr_ok
    hfull i Q sp0 γ hstat hm
  { compressSN := 208, validatePkSN := 5824, encaps2SN := 6128, decapsSN := 2 ^ 64
    fmtPhys := LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Phys
    fmtSlots := LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Slots
    fmtSN := 16384, allocZeroedSN := 4928, hmacSN := 5152, authUpdateSN := 13088
    authUpdatePhys := authUpdateLe32Phys, authUpdateSlots := fun _ => authUpdateLe32Slots
    auth_update_phys_ge := LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.authUpdateLe32Phys_ge_32
    compress_ok := hcomp
    validate_pk_ok := fun hdrP ekP dqH dqE hdr ek =>
      cf.mlkem.inc768.validate_pk_call_ok hinc768 5824 hdrP ekP dqH dqE hdr ek (Nat.le_refl _)
    encaps2_ok := fun esP ekP srP dqEs dqEk esV ekV =>
      cf.mlkem.inc768.encaps2_call_ok hinc768 6128 esP ekP srP dqEs dqEk esV ekV (Nat.le_refl _)
    decaps_ok := fun _ _ _ _ _ _ _ _ _ _ => abiCallOk_of_stackNeed_ge_2p64 (Nat.le_refl _)
    fmt_u8_shared_ok := fun g m1 m2 pf sf argsP valP srP val pa sa => by
      have hms := SpqrPoolEnv.mShared_mallocStackNeed env g m1 m2 pf sf
      have hrs := SpqrPoolEnv.mShared_reallocStackNeed env g m1 m2 pf sf
      exact LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.alloc_fmt_format_inner_u8_ok
        (env.mShared g m1 m2 pf sf) argsP valP srP .full val pa sa 16384
        (by dsimp only [LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Stack,
              LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1.allocCliWriteStrStack]
            rw [hms, hrs]; decide)
        ⟨by rw [hrs]; decide, by rw [hms, hrs]; decide⟩ hplRtFmt hrt hfull.panicHook
        (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.panicHookExtraPlacement_of_full hfull)
        env.hrt hctxRtFmt (nonProtocol_to_panicHook hstat)
        (Entails.trans hspqr (by extract_loaded_ctx))
        (env.hmShared g m1 m2 pf sf)
    alloc_zeroed_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.rust_alloc_zeroed_callout_mShared_ok
        env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c hmemsetU g m1 m2 pf sf
    hmac_shared_ok := hmac_mShared_ok hfull i Q sp0 γ hstat hm
    auth_update_shared_ok := fun g m1 m2 pf sf selfP kP dqK auth ep k pa sa hk32 =>
      let mSha := mSharedSha env (cliShaHwStorageInv pl) g m1 m2 pf sf
      let hmS := env.hmShared g m1 m2 pf sf
      let hkdf : LibsignalBinary.Proofs.Spqr.KdfAuthDefs.SpqrKdfAuthExtDeps
          realCrypto.F onExit pl ctx mSha 4880 4928 1680 208 :=
        { shim_ok :=
            LibsignalBinary.Proofs.Runtime.AllocShims.rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt
          alloc_ok := fun a s => mSharedSha_mallocStackNeed env (cliShaHwStorageInv pl) g m1 m2 pf sf ▸
            LibsignalBinary.Proofs.Runtime.AllocShims.rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hmS
          alloc_zeroed_ok := fun a s =>
            LibsignalBinary.Proofs.Runtime.AllocShims.rust_alloc_zeroed_in_runtime_ctx
              mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s 4928 env.hplR env.hrt
              (abiCallOk_frame_conseq (cliShaHwStorageInv pl)
                (calloc_mShared_ok env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c
                  hmemsetU g m1 m2 pf sf a s)
                (Nat.le_refl _)
                (fun _ => by
                  dsimp only [VerifiedLibraries.RustStd.callocNonOomSpec, callocNonOomSpec,
                    mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
                (fun _ _ => by
                  dsimp only [VerifiedLibraries.RustStd.callocNonOomSpec, callocNonOomSpec,
                    mSha, mSharedSha_heap, mSharedSha_block]; sep_perm))
          dealloc_ok := fun p r a s => mSharedSha_freeStackNeed env (cliShaHwStorageInv pl) g m1 m2 pf sf ▸
            LibsignalBinary.Proofs.Runtime.AllocShims.rust_dealloc_block_in_runtime_ctx
              mSha p r a s env.hplR env.hrt hmS
          memcpy_ok := cli_memcpy_uninit_of_nonProtocol hfull hstat
          memset_ok := cli_memset_of_nonProtocol hfull hstat
          compress_ok := LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.compress_mSharedSha_ok
            env (cliShaHwStorageInv pl) hcomp g m1 m2 pf sf }
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.auth_update_le32_sym_ok hfull.spqrFull hspqr
        (nonProtocol_to_spqrExtRo hstat) hkdf selfP kP dqK auth ep k pa sa hk32 }

noncomputable def poolSibDeps (lseFlag : BitVec 8)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) :
    SpqrPooledSiblingDeps (poolEnv hfull i Q sp0 γ hstat hm) (cliShaHwStorageInv pl) :=
  let env := poolEnv hfull i Q sp0 γ hstat hm
  let hspqr := nonProtocol_to_spqrFull hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocol hfull hstat
  let hmemmoveB := cli_memmove_in_buf_of_nonProtocol hfull hstat
  { decodeSN := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSN
    decodePhys := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolPhys
      realCrypto.F realPqxdhPrims.K
    decodeSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSlots
      realCrypto.F realPqxdhPrims.K
    encodeBytesSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolSN
    encodeBytesPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolPhys
    encodeBytesSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolSlots
    addChunkSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolSN
    addChunkPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolPhys
    addChunkSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolSlots
    decodedMsgSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolSN 32
    decodedMsgPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolPhys
    decodedMsgSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolSlots
    encFromPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSN
    encFromPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys
    encFromPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots
    decFromPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSN
    decFromPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys
    decFromPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots
    encIntoPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSN
    encIntoPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys
    encIntoPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots
    decIntoPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSN
    decIntoPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys
    decIntoPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots
    decode_state_shared_ok := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqr_decode_state_shared_sym_ok
      realCrypto.F realPqxdhPrims.K
      { env := env, hpl := hfull.spqrFull, hctx := hspqr, hro := nonProtocol_to_spqrExtRo hstat,
        hplW := hfull.wire, hwctx := nonProtocol_to_wire hstat }
    poly_encode_bytes_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3b.poly_encode_bytes_shared_ok env g m1 m2 pf sf
        hfull.spqrFull hspqr
    poly_add_chunk_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3c.poly_add_chunk_shared_ok env g m1 m2 pf sf
        hfull.spqrFull hspqr hmemmoveB
    poly_decoded_msg_once_ok := fun g m1 m2 pf sf selfP srP dqD dec optMsg pa sa =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.poly_decoded_msg_mSharedOnce_sha_ok env
        (cliShaHwStorageInv pl) g m1 m2 pf sf selfP srP dqD dec optMsg pa sa _ _ _
        (LibsignalBinary.Proofs.Spqr.PoolAlloc3g.poly_decoded_msg_mSharedOnce_ok env g m1 m2 pf sf
          hfull.spqrFull hspqr hmemsetU hmemmoveB (pl.symAddr "__aarch64_have_lse_atomics")
          lseFlag 32 hlse
          (LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes.cli_spqrCpuInitDeps_of_nonProtocol
            hfull i Q sp0 γ .discarded lseFlag hstat hm)
          selfP srP dqD dec optMsg pa sa)
    poly_enc_from_pb_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3e.poly_encoder_from_pb_shared_ok env g m1 m2 pf sf
        hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_dec_from_pb_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3f.poly_decoder_from_pb_shared_ok env g m1 m2 pf sf
        hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_enc_into_pb_shared_ok := fun g m1 m2 pf sf oP sP enc pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.poly_encoder_into_pb_shared_ok env g m1 m2 pf sf
        hfull.spqrFull hspqr oP sP enc pa sa
    poly_dec_into_pb_shared_ok := fun g m1 m2 pf sf oP sP dec pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.poly_decoder_into_pb_shared_ok env g m1 m2 pf sf
        hfull.spqrFull hspqr oP sP dec pa sa }

theorem poolDeps_sn_le (hrt : RuntimeSatisfiesModule pl) (hplRtFmt : CliRuntimeFmtPlacement pl)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) (lseFlag : BitVec 8)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) :
    let sib := poolSibDeps hfull i Q sp0 γ hstat hm lseFlag hlse
    let ext := poolExtDepsNoDecaps hfull i Q sp0 γ hstat hm hrt hplRtFmt hctxRtFmt
    sib.encFromPbSN ≤ 10000 ∧ sib.decFromPbSN ≤ 10000 ∧
    sib.encIntoPbSN ≤ 10000 ∧ sib.decIntoPbSN ≤ 10000 ∧
    ext.compressSN = 208 ∧ ext.fmtSN = 16384 ∧ ext.allocZeroedSN = 4928 ∧
    ext.hmacSN = 5152 ∧ ext.authUpdateSN = 13088 := by
  exact ⟨by dsimp only [poolSibDeps]; decide, by dsimp only [poolSibDeps]; decide,
    by dsimp only [poolSibDeps]; decide, by dsimp only [poolSibDeps]; decide,
    rfl, rfl, rfl, rfl, rfl⟩

end PoolNoDecaps

/-- Excuse-free pooled `.gib2` `spqr::recv` contract restricted to zero-chunk initial `.b2a`
inputs `(spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0, synPqMsg0)` (`0-sorry`). -/
theorem cli_spqr_recv_zeroChunk_pool_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
        (fun s m => m = synPqMsg0 ∧ ∃ pqr0, s = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0)
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) :=
  Tier1b.SpqrRecvNoDecaps.cli_spqr_recv_noDecaps_pool_of_nonProtocol
    (spqrRecvTerm := fun s m => m = synPqMsg0 ∧
      ∃ pqr0, s = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0)
    (fun _ _ ⟨_, pqr0, hst⟩ => hst ▸ spqrV1Init_noEkSentCt1 .b2a pqr0)
    hfull hrt hplRtFmt i Q sp0 γ lseFlag hstat hctxRtFmt hlse hlog hm
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

/-- Panic-branch discharge for `spqr::recv` on zero-chunk initial `.b2a` inputs: vacuous because
`spqrRecv_zeroChunk` proves `recv` returns `.ok`, never `.panic` (`0-sorry`). -/
theorem spqr_recv_zeroChunk_not_panic {stBs msgBs : List (BitVec 8)}
    (hterm : msgBs = synPqMsg0 ∧ ∃ pqr0, stBs = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0)
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      stBs msgBs).isPanic = true) : False := by
  rcases hterm with ⟨rfl, pqr0, rfl⟩
  obtain ⟨_, hok⟩ := spqrRecv_zeroChunk realCrypto.F realPqxdhPrims.K pqr0
  rw [hok] at hpan
  cases hpan

end BugInjection.Proofs.Computational.SynPqxdh.SpqrRecvNoDecaps
