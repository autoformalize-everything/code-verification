/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2.Generic
public import ProofLib.IPM.Core
public import ProofLib.VDec.V2.WPGeneric

/-!
# Architecture-Neutral C/Rust GPR ABI Descriptor (`ProofLib.ABI.V2.CAbiArch`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Proof`, zero ISA-specific
  imports).
- **Purpose**: Extends `VDec.V2.V2Arch Prop_` with the architecture-neutral C/Rust GPR calling
  convention (`cSig`, `maxRegArgs`, `fnSpecAt_pers`, `allocasUninit_nil`, `argsMatchSig_cSig_i64`)
  and typed specification constructors (`CAbiArch.fn0`..`fn8`, `CAbiArch.fn0_void`..`fn8_void`,
  `CAbiArch.fn0_pair`..`fn4_pair`, `CAbiArch.frame`), enabling multi-architecture subroutine specs
  and polymorphic IPM proofs to be authored once over any `(A : CAbiArch Prop_)` and instantiated
  by concrete ISA backends such as `arm64CAbiArch`.
-/

set_option autoImplicit false

public section

namespace AtomSep.ABI.V2

open AtomSep.IPM VDec.IR VDec.V2

/-- Architecture-neutral C/Rust GPR calling-convention extension of `VDec.V2.V2Arch`.
    Packages the ISA-specific `cSig` constructor, persistence of `FnSpecAt`, empty-alloca
    reduction, and entry-argument matching for `.i64` GPR arguments. -/
structure CAbiArch (Prop_ : Type) extends V2Arch Prop_ where
  /-- Maximum number of 64-bit GPR arguments passed directly in registers (`8` on AArch64,
      `6` on SysV AMD64). -/
  maxRegArgs : Nat
  /-- Standard C/Rust calling-convention signature with `nArgs` 64-bit GPR arguments,
      `nRets` 64-bit GPR returns, and `stackNeed` bytes of callee stack headroom. -/
  cSig : (nArgs nRets : Nat) → (stackNeed : Nat := 0) → CallSig
  /-- Every `FnSpecAt` assertion is persistent in `logic`. -/
  fnSpecAt_pers : ∀ (envCtx : EnvCtx) (addr : BitVec 64) (spec : GenericCallSpec CallSig Prop_),
    logic.Persistent (FnSpecAt envCtx addr spec)
  /-- Empty stack-alloca list evaluates to `logic.emp`. -/
  allocasUninit_nil : ∀ (ab : AllocaId → BitVec 64) (idx : Nat),
    allocasUninit ab [] idx = logic.emp
  /-- Entry arguments matching `cSig nArgs nRets stackNeed` (for `nArgs ≤ maxRegArgs`)
      consist of exactly `nArgs` `.i64` values. -/
  argsMatchSig_cSig_i64 : ∀ {nArgs nRets stackNeed : Nat} {args : List Val},
    nArgs ≤ maxRegArgs →
    argsMatchSig (cSig nArgs nRets stackNeed) args →
    args.length = nArgs ∧ ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x
  /-- Direct monotonicity / consequence on `FnSpecAt` for matching C ABI signatures
      (`cSig nArgs nRets stack1 → cSig nArgs nRets stack2` with `stack1 ≤ stack2`), strengthening
      `pre` and weakening `post` without leaving `CAbiArch`. -/
  fnSpecAt_cSig_mono : ∀ {envCtx : EnvCtx} {entry : BitVec 64}
    {nArgs nRets stack1 stack2 : Nat}
    {pre1 pre2 : List AbiVal → Prop_}
    {post1 post2 : List AbiVal → List AbiVal → Prop_},
    stack1 ≤ stack2 →
    (∀ args, logic.Entails (pre2 args) (pre1 args)) →
    (∀ args rets, logic.Entails (post1 args rets) (post2 args rets)) →
    logic.Entails
      (FnSpecAt envCtx entry { sig := cSig nArgs nRets stack1, pre := pre1, post := post1 })
      (FnSpecAt envCtx entry { sig := cSig nArgs nRets stack2, pre := pre2, post := post2 })
  /-- Ramified consequence on `FnSpecAt` for matching C ABI signatures: strengthens `pre`, weakens
      `post`, relaxes `stackNeed`, and threads arbitrary `args`-dependent pure facts or spatial
      frames from `pre2 args` into `post2 args rets`. -/
  fnSpecAt_cSig_conseq : ∀ {envCtx : EnvCtx} {entry : BitVec 64}
    {nArgs nRets stack1 stack2 : Nat}
    {pre1 pre2 : List AbiVal → Prop_}
    {post1 post2 : List AbiVal → List AbiVal → Prop_},
    stack1 ≤ stack2 →
    (∀ args, logic.Entails (pre2 args)
      (logic.sepConj (pre1 args)
        (logic.sepForallT fun rets => logic.sepImp (post1 args rets) (post2 args rets)))) →
    logic.Entails
      (FnSpecAt envCtx entry { sig := cSig nArgs nRets stack1, pre := pre1, post := post1 })
      (FnSpecAt envCtx entry { sig := cSig nArgs nRets stack2, pre := pre2, post := post2 })
  /-- Direct resource framing on `FnSpecAt` (`spec → spec.frame R`) without leaving `CAbiArch`. -/
  fnSpecAt_frame : ∀ (envCtx : EnvCtx) (entry : BitVec 64)
    (spec : GenericCallSpec CallSig Prop_) (R : Prop_),
    logic.Entails (FnSpecAt envCtx entry spec)
      (FnSpecAt envCtx entry
        { sig := spec.sig
          pre := fun args => logic.sepConj (spec.pre args) R
          post := fun args rets => logic.sepConj (spec.post args rets) R })

/-- Automatic `IsPersistent` witness for `A.FnSpecAt` so `#hFn` persistent introduction works
    natively in polymorphic IPM proofs over any `(A : CAbiArch Prop_)`. -/
instance instIsPersistentFnSpecAt {Prop_ : Type} (A : CAbiArch Prop_)
    (envCtx : A.EnvCtx) (addr : BitVec 64) (spec : GenericCallSpec A.CallSig Prop_) :
    @AtomSep.IPM.IsPersistent Prop_ A.logic (A.FnSpecAt envCtx addr spec) :=
  @AtomSep.IPM.IsPersistent.mk Prop_ A.logic (A.FnSpecAt envCtx addr spec)
    (A.fnSpecAt_pers envCtx addr spec)

namespace CAbiArch

open CallSpec (a64)

/-- Frame an invariant resource `R` onto both `pre` and `post` of a `GenericCallSpec`. -/
@[expose, reducible] def frame {Prop_ : Type} (A : CAbiArch Prop_)
    (s : GenericCallSpec A.CallSig Prop_) (R : Prop_) : GenericCallSpec A.CallSig Prop_ where
  sig  := s.sig
  pre  := fun args => A.logic.sepConj (s.pre args) R
  post := fun args rets => A.logic.sepConj (s.post args rets) R

/-- Context-threaded monotonicity on `FnSpecAt` for matching C ABI signatures. -/
theorem fnSpecAt_cSig_mono_ctx {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {entry : BitVec 64} {ctx : Prop_}
    {nArgs nRets stack1 stack2 : Nat}
    {pre1 pre2 : List AbiVal → Prop_}
    {post1 post2 : List AbiVal → List AbiVal → Prop_}
    (hstack : stack1 ≤ stack2)
    (hpre : ∀ args, A.logic.Entails (pre2 args) (pre1 args))
    (hpost : ∀ args rets, A.logic.Entails (post1 args rets) (post2 args rets))
    (hok : A.logic.Entails ctx
      (A.FnSpecAt envCtx entry { sig := A.cSig nArgs nRets stack1, pre := pre1, post := post1 })) :
    A.logic.Entails ctx
      (A.FnSpecAt envCtx entry { sig := A.cSig nArgs nRets stack2, pre := pre2, post := post2 }) :=
  A.logic.entails_trans hok (A.fnSpecAt_cSig_mono hstack hpre hpost)

/-- Context-threaded ramified consequence on `FnSpecAt` for matching C ABI signatures. -/
theorem fnSpecAt_cSig_conseq_ctx {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {entry : BitVec 64} {ctx : Prop_}
    {nArgs nRets stack1 stack2 : Nat}
    {pre1 pre2 : List AbiVal → Prop_}
    {post1 post2 : List AbiVal → List AbiVal → Prop_}
    (hstack : stack1 ≤ stack2)
    (hpre : ∀ args, A.logic.Entails (pre2 args)
      (A.logic.sepConj (pre1 args)
        (A.logic.sepForallT fun rets => A.logic.sepImp (post1 args rets) (post2 args rets))))
    (hok : A.logic.Entails ctx
      (A.FnSpecAt envCtx entry { sig := A.cSig nArgs nRets stack1, pre := pre1, post := post1 })) :
    A.logic.Entails ctx
      (A.FnSpecAt envCtx entry { sig := A.cSig nArgs nRets stack2, pre := pre2, post := post2 }) :=
  A.logic.entails_trans hok (A.fnSpecAt_cSig_conseq hstack hpre)

/-- Context-threaded resource framing on `FnSpecAt`. -/
theorem fnSpecAt_frame_ctx {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {entry : BitVec 64} {ctx : Prop_}
    (spec : GenericCallSpec A.CallSig Prop_) (R : Prop_)
    (hok : A.logic.Entails ctx (A.FnSpecAt envCtx entry spec)) :
    A.logic.Entails ctx (A.FnSpecAt envCtx entry (A.frame spec R)) :=
  A.logic.entails_trans hok (A.fnSpecAt_frame envCtx entry spec R)

/-! ### Typed GPR Specification Constructors (`fn0`..`fn8`, `fn0_void`..`fn8_void`, `fn0_pair`..`fn4_pair`) -/

/-- `() → u64` C/Rust specification. -/
@[expose, reducible] def fn0 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : Prop_) (post : BitVec 64 → Prop_) : GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 0 1 stackNeed
  pre  := fun _ => pre
  post := fun _ rets => post (a64 rets 0)

/-- `() → ()` void C/Rust specification. -/
@[expose, reducible] def fn0_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : Prop_) (post : Prop_) : GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 0 0 stackNeed
  pre  := fun _ => pre
  post := fun _ _ => post

/-- `() → (u64, u64)` pair-return C/Rust specification. -/
@[expose, reducible] def fn0_pair {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : Prop_) (post : BitVec 64 → BitVec 64 → Prop_) : GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 0 2 stackNeed
  pre  := fun _ => pre
  post := fun _ rets => post (a64 rets 0) (a64 rets 1)

/-- `(a0) → u64` specification. -/
@[expose, reducible] def fn1 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → Prop_) (post : BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 1 1 stackNeed
  pre  := fun args => pre (a64 args 0)
  post := fun args rets => post (a64 args 0) (a64 rets 0)

/-- `(a0) → ()` void specification. -/
@[expose, reducible] def fn1_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → Prop_) (post : BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 1 0 stackNeed
  pre  := fun args => pre (a64 args 0)
  post := fun args _ => post (a64 args 0)

/-- `(a0) → (u64, u64)` pair-return specification. -/
@[expose, reducible] def fn1_pair {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → Prop_) (post : BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 1 2 stackNeed
  pre  := fun args => pre (a64 args 0)
  post := fun args rets => post (a64 args 0) (a64 rets 0) (a64 rets 1)

/-- `(a0, a1) → u64` specification. -/
@[expose, reducible] def fn2 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 2 1 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1)
  post := fun args rets => post (a64 args 0) (a64 args 1) (a64 rets 0)

/-- `(a0, a1) → ()` void specification. -/
@[expose, reducible] def fn2_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 2 0 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1)
  post := fun args _ => post (a64 args 0) (a64 args 1)

/-- `(a0, a1) → (u64, u64)` pair-return specification. -/
@[expose, reducible] def fn2_pair {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 2 2 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1)
  post := fun args rets => post (a64 args 0) (a64 args 1) (a64 rets 0) (a64 rets 1)

/-- `(a0, a1, a2) → u64` specification. -/
@[expose, reducible] def fn3 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 3 1 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2)
  post := fun args rets => post (a64 args 0) (a64 args 1) (a64 args 2) (a64 rets 0)

/-- `(a0, a1, a2) → ()` void specification. -/
@[expose, reducible] def fn3_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 3 0 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2)

/-- `(a0, a1, a2) → (u64, u64)` pair-return specification. -/
@[expose, reducible] def fn3_pair {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 3 2 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 rets 0) (a64 rets 1)

/-- `(a0..a3) → u64` specification. -/
@[expose, reducible] def fn4 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 4 1 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 rets 0)

/-- `(a0..a3) → ()` void specification. -/
@[expose, reducible] def fn4_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 4 0 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)

/-- `(a0..a3) → (u64, u64)` pair-return specification. -/
@[expose, reducible] def fn4_pair {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 4 2 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 rets 0) (a64 rets 1)

/-- `(a0..a4) → u64` specification. -/
@[expose, reducible] def fn5 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 5 1 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 rets 0)

/-- `(a0..a4) → ()` void specification. -/
@[expose, reducible] def fn5_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 5 0 stackNeed
  pre  := fun args => pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4)
  post := fun args _ => post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4)

/-- `(a0..a5) → u64` specification. -/
@[expose, reducible] def fn6 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 6 1 stackNeed
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 rets 0)

/-- `(a0..a5) → ()` void specification. -/
@[expose, reducible] def fn6_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 6 0 stackNeed
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5)
  post := fun args _ =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5)

/-- `(a0..a6) → u64` specification. -/
@[expose, reducible] def fn7 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 7 1 stackNeed
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6) (a64 rets 0)

/-- `(a0..a6) → ()` void specification. -/
@[expose, reducible] def fn7_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 7 0 stackNeed
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)
  post := fun args _ =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6)

/-- `(a0..a7) → u64` specification. -/
@[expose, reducible] def fn8 {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 8 1 stackNeed
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6) (a64 args 7)
  post := fun args rets =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6) (a64 args 7) (a64 rets 0)

/-- `(a0..a7) → ()` void specification. -/
@[expose, reducible] def fn8_void {Prop_ : Type} (A : CAbiArch Prop_) (stackNeed : Nat := 0)
    (pre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop_) :
    GenericCallSpec A.CallSig Prop_ where
  sig  := A.cSig 8 0 stackNeed
  pre  := fun args =>
    pre (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6) (a64 args 7)
  post := fun args _ =>
    post (a64 args 0) (a64 args 1) (a64 args 2) (a64 args 3) (a64 args 4) (a64 args 5) (a64 args 6) (a64 args 7)

end CAbiArch

end AtomSep.ABI.V2

