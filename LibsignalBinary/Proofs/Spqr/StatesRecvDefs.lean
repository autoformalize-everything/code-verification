/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv`, `init_inner`, & Top-Level API Contracts (`StatesRecvDefs`)

Shared ownership predicates, `AtomSep.Reaches.materialize_uninit` wrappers, and canonical `AbiSpec`
contracts for ([LibsignalBinary](../../../README.md)):
- `States::recv(outPtr @ x0, selfPtr @ x1, msgPtr @ x2)` (`0x3c0 = 960` B output),
- `spqr::init_inner(outPtr @ x0, ver @ w1, dir @ w2, authPtr @ x3, authLen @ x4)` (`0xe0 = 224` B),
- `spqr::initial_state(paramsPtr @ x0, sretPtr @ x8)` (`0x20 = 32` B `ByteVecResultOwn`),
- `spqr::recv(stateVecPtr @ x0, msgVecPtr @ x1, sretPtr @ x8)` (`0x30 = 48` B `RecvResultOwn`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec Dfrac SepProp MachineRegs
  ptsTo ptsToU64 ptsToUninit Reaches
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem EpochSecret Version Direction Params Recv Error
  States V1Recv Message SpqrApiResult PqRatchetState V1State
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  initInner initialState recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord
  SpqrByteVecOwn SpqrOptByteVecOwn
  MessageOwn ParamsOwn SpqrErrorOwn ByteVecResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPqRatchetInnerPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn)
open LibsignalBinary.Generated.Spqr (
  rNvMNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6statesNtB2_6States4recvAtom
  rNvCs9vWyNfiRYgx_4spqr10init_innerAtom
  rNvCs9vWyNfiRYgx_4spqr13initial_stateAtom
  rNvCs9vWyNfiRYgx_4spqr4recvAtom
)

/-! ## 1. Atom Abbreviations & `Reaches.materialize_uninit` Wrappers -/

abbrev statesRecvAtom :=
  rNvMNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6statesNtB2_6States4recvAtom
#derive_code_word_tree statesRecvAtom
abbrev spqrInitInnerAtom :=
  rNvCs9vWyNfiRYgx_4spqr10init_innerAtom
abbrev spqrInitialStateAtom :=
  rNvCs9vWyNfiRYgx_4spqr13initial_stateAtom
abbrev spqrRecvAtom :=
  rNvCs9vWyNfiRYgx_4spqr4recvAtom

/-- Materialize `ptsToUninit addr len` at position 4 of a `Reaches` precondition into
`ptsTo addr .full bs` (`bs.length = len`) via `AtomSep.Reaches.materialize_uninit`, so stack/sret
slots with uninitialized padding bytes cleanly satisfy `∃ₛ tail, ptsTo ... tail` postconditions
and LLVM speculative enum-padding loads. -/
theorem reaches_materialize_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit addr len ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ C ∗ ptsToUninit addr len ∗ rest) ⊢
    (ptsToUninit addr len ∗ (A ∗ B ∗ C ∗ rest))) ?_
  refine Reaches.materialize_uninit addr len fun bs hbs => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ptsTo addr .full bs ∗ (A ∗ B ∗ C ∗ rest)) ⊢
    (A ∗ B ∗ C ∗ ptsTo addr .full bs ∗ rest)) (hk bs hbs)

/-- Materialize `ptsToUninit addr len` at position 5 of a `Reaches` precondition into
`ptsTo addr .full bs` (`bs.length = len`). -/
theorem reaches_materialize_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsToUninit addr len ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ C ∗ D ∗ ptsToUninit addr len ∗ rest) ⊢
    (ptsToUninit addr len ∗ (A ∗ B ∗ C ∗ D ∗ rest))) ?_
  refine Reaches.materialize_uninit addr len fun bs hbs => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ptsTo addr .full bs ∗ (A ∗ B ∗ C ∗ D ∗ rest)) ⊢
    (A ∗ B ∗ C ∗ D ∗ ptsTo addr .full bs ∗ rest)) (hk bs hbs)

/-! ## 2. `Option<EpochSecret>`, `States::recv`, & `spqr::recv` Result Envelopes -/

/-- Niche-encoded `Option<spqr::EpochSecret>` (`0x20 = 32` B at `ptr`, align `8`):
`-1` (`vecNoneNicheWord` in `es.secret.cap`) at `+0x00` with `24` B padding when `none`;
`EpochSecretOwn` (`es.secret.cap < 2^63`) when `some es`. -/
@[expose] def OptEpochSecretOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (optEs : Option EpochSecret) : SepProp :=
  match optEs with
  | none =>
    ∃ₛ pad : List (BitVec 8),
      ⌜ptr.toNat + 0x20 ≤ 2 ^ 64 ∧ pad.length = 24⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq pad
  | some es => EpochSecretOwn block ptr dq es

/-- `Result<V1Recv, spqr::Error>` (`0x3c0 = 960` B at `outPtr`, align `8`), returned via `x0` by
`States::recv`:
- `Ok(v)` => `StatesOwn` (`0x3a0 = 928` B at `+0x00..+0x3a0`, `[outPtr] ≠ -1`) followed by
  `OptEpochSecretOwn` (`0x20 = 32` B at `+0x3a0..+0x3c0`);
- `Err(err)` => `-1` (`vecNoneNicheWord`) at `+0x00`, `SpqrErrorOwn` (`24` B at `+0x08..+0x20`),
  and `928` B tail at `+0x20..+0x3c0`. -/
@[expose] def StatesRecvResultOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (V1Recv spqrPolyApi (spqrAuthApi F))) : SepProp :=
  match res with
  | .ok v =>
    StatesOwn block outPtr dq v.state ∗
    OptEpochSecretOwn block (outPtr + 0x3a0#64) dq v.key
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧ tail.length = 928⌝ ∗
      ptsToU64 outPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (outPtr + 8#64) dq err ∗
      ptsTo (outPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-- `Result<spqr::Recv, spqr::Error>` (`0x30 = 48` B at `sretPtr`, align `8`), returned via `x8`
by `spqr::recv`:
- `Ok(r)` => `SpqrByteVecOwn` (`r.state`, `24` B at `+0x00..+0x18`, `[sretPtr] ≠ -1`) followed by
  `SpqrOptByteVecOwn` (`r.key`, `24` B at `+0x18..+0x30`);
- `Err(err)` => `-1` (`vecNoneNicheWord`) at `+0x00`, `SpqrErrorOwn` (`24` B at `+0x08..+0x20`),
  and `16` B tail at `+0x20..+0x30`. -/
@[expose] def RecvResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : SpqrApiResult Recv) : SepProp :=
  match res with
  | .ok r =>
    ⌜sretPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
    SpqrByteVecOwn block sretPtr dq r.state ∗
    SpqrOptByteVecOwn block (sretPtr + 0x18#64) dq r.key
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-! ## 3. Canonical `AbiSpec` Contracts (`States::recv`, `init_inner`, `initial_state`, `recv`) -/

/-- ABI contract for `States::recv(outPtr @ x0, selfPtr @ x1, msgPtr @ x2)` (`statesRecvAtom`). -/
@[expose] def statesRecvSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (extraPre extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      !(st.recv K msg).isPanic ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x3c0 ∗
    StatesOwn block selfPtr .full st ∗
    MessageOwn msgPtr dqMsg msg ∗
    heap physAvail slotsAvail ∗
    extraPre
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      StatesRecvResultOwn (F := F) block outPtr .full (st.recv K msg) ∗
      ptsToUninit selfPtr 0x3a0 ∗
      MessageOwn msgPtr dqMsg msg ∗
      heap physAfter slotsAfter ∗
      extraPost

#derive_abi_frames statesRecvSpec

/-- Pure `Option PqRatchetState.Inner` produced by `spqr::init_inner` (`initInner (spqrDeps F K)`
never panics because `States.init_a` and `States.init_b` always succeed). -/
@[expose] def initInnerPbVal (F : ShaCompress) (K : MlKem)
    (v : Version) (d : Direction) (authKey : List (BitVec 8)) : Option PqRatchetState.Inner :=
  match initInner (spqrDeps F K) v d authKey with
  | .ok opt => opt.map PqRatchetState.Inner.v1
  | .error _ => none

/-- ABI contract for `spqr::init_inner(outPtr @ x0, ver @ w1, dir @ w2, authPtr @ x3, authLen @ x4)`
(`spqrInitInnerAtom`). Note that `w1` carries `v.toI32` (`0` for `.v0`, `1` for `.v1`) and `w2`
carries `d.toI32` (`0` for `.a2b`, `1` for `.b2a`) zero-extended to `x1`/`x2`. -/
@[expose] def spqrInitInnerSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr authPtr : BitVec 64) (dqKey : Dfrac)
    (v : Version) (d : Direction) (authKey : List (BitVec 8))
    (extraPre extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1.truncate 32 = v.toI32 ∧
      rb.x2.truncate 32 = d.toI32 ∧
      rb.x3 = authPtr ∧
      rb.x4 = BitVec.ofNat 64 authKey.length ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧
      authPtr ≠ 0#64 ∧ authKey.length < 2 ^ 62 ∧
      authPtr.toNat + authKey.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0xe0 ∗
    ptsTo authPtr dqKey authKey ∗
    heap physAvail slotsAvail ∗
    extraPre
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      OptPqRatchetInnerPBOwn block outPtr .full (initInnerPbVal F K v d authKey) ∗
      ptsTo authPtr dqKey authKey ∗
      heap physAfter slotsAfter ∗
      extraPost

#derive_abi_frames spqrInitInnerSpec

/-- Pure `Except Error (List (BitVec 8))` refinement of `initialState (spqrDeps F K) params`. -/
@[expose] def initialStateRes (F : ShaCompress) (K : MlKem) (params : Params) :
    Except Error (List (BitVec 8)) :=
  match initialState (spqrDeps F K) params with
  | .ok bs => .ok bs
  | .error (.err e) => .error e
  | .error (.panic _) => .error .stateDecode

/-- Exported ABI contract for `spqr::initial_state(paramsPtr @ x0, sretPtr @ x8)`
(`spqrInitialStateSym`). -/
@[expose] def spqrInitialStateSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac) (params : Params)
    (extraPre extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = paramsPtr ∧ rb.x8 = sretPtr ∧
      paramsPtr ≠ 0#64 ∧ paramsPtr.toNat % 8 = 0 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      params.authKey.length < 2 ^ 61 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x20 ∗
    ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
    heap physAvail slotsAvail ∗
    extraPre
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ByteVecResultOwn block sretPtr .full (initialStateRes F K params) ∗
      ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
      heap physAfter slotsAfter ∗
      extraPost

#derive_abi_frames spqrInitialStateSpec

/-- Exported ABI contract for `spqr::recv(stateVecPtr @ x0, msgVecPtr @ x1, sretPtr @ x8)`
(`spqrRecvSym`). -/
@[expose] def spqrRecvSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8))
    (extraPre extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let res := recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs
    ⌜rb.x0 = stateVecPtr ∧ rb.x1 = msgVecPtr ∧ rb.x8 = sretPtr ∧
      stateVecPtr ≠ 0#64 ∧ stateVecPtr.toNat % 8 = 0 ∧ stateVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgVecPtr ≠ 0#64 ∧ msgVecPtr.toNat % 8 = 0 ∧ msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      stateBs.length < 2 ^ 61 ∧ msgBs.length < 2 ^ 61 ∧
      !res.isPanic ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x30 ∗
    SpqrByteVecOwn block stateVecPtr dqSt stateBs ∗
    SpqrByteVecOwn block msgVecPtr dqMsg msgBs ∗
    heap physAvail slotsAvail ∗
    extraPre
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      RecvResultOwn block sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs) ∗
      SpqrByteVecOwn block stateVecPtr dqSt stateBs ∗
      SpqrByteVecOwn block msgVecPtr dqMsg msgBs ∗
      heap physAfter slotsAfter ∗
      extraPost

#derive_abi_frames spqrRecvSpec

end LibsignalBinary.Proofs.Spqr.StatesRecvDefs
