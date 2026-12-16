/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Provenance-Indexed Honest-Spine Invariant

Instantiates `TraceOkGen` with trivial peer-key and event predicates to prove `TraceOkR`
preservation (`traceOkR_move_next`, `traceOkR_runTrace`, `spStateRk_runTrace`,
`spineRk_send_runTrace`, `spineRk_recvSeed_runTrace`) and `seed_eq_of_shape_eq_peel`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg kdfCk)
open CryptoProofLib.Refinement (ExternInterpretation)

private abbrev TraceOkRGen (T tr : ExecTrace) : Prop :=
  TraceOkGen T (fun _ => True) (LoggedIkmRk T) (fun _ => True) tr

private theorem ikmHolesK_of_loggedIkmRk {T : ExecTrace} {c : Bool} {m : DY.Bytes}
    (h : LoggedIkmRk T c m) : IkmHolesK (fun _ => True) m := by
  obtain ⟨a, b, e, d, ss, rfl, hr, _⟩ := loggedIkmRk_roleHoles h
  cases c <;>
    exact ⟨a, b, e, d, ss, rfl,
      let ⟨p, t, h, _⟩ := hr.1; ⟨p, t, h, trivial⟩,
      let ⟨p, t, h, _⟩ := hr.2.1; ⟨p, t, h, trivial⟩,
      let ⟨p, t, h, _⟩ := hr.2.2.1; ⟨p, t, h, trivial⟩,
      fun v hv => let ⟨p, t, h, _⟩ := hr.2.2.2 v hv; ⟨p, t, h, trivial⟩⟩

private theorem toGenR {T tr : ExecTrace} (h : TraceOkR T tr) : TraceOkRGen T tr :=
  fun j hj =>
    ⟨fun e he =>
      let st := (h j hj).1 e he
      ⟨st.rk.toSpineRkK_true fun _ _ => ikmHolesK_of_loggedIkmRk,
       st.cks.toSpineRkK_true fun _ _ => ikmHolesK_of_loggedIkmRk,
       fun c hc => (st.recv c hc).toSpineRkK_true fun _ _ => ikmHolesK_of_loggedIkmRk, st.dhs⟩,
     (h j hj).2, fun _ _ => trivial⟩

private theorem ofGenR {T tr : ExecTrace} (h : TraceOkRGen T tr) : TraceOkR T tr :=
  fun j hj => ⟨fun e he => ((h j hj).1 e he).toSpStateRk, (h j hj).2.1⟩

private theorem tracefulF_of_gen {T : ExecTrace} {k : Nat} {α : Type} {x : Traceful α}
    (hx : TracefulFloor TraceOkRGen T k (fun _ _ => True) x) :
    TracefulF T k (fun _ _ => True) x :=
  fun n hn tr hlen hT htr => ⟨ofGenR (hx n hn tr hlen hT (toGenR htr)).1, fun _ _ => trivial⟩

theorem tracefulF_registerIdentity {T : ExecTrace} {k : Nat} (p : Participant) :
    TracefulF T k (fun _ _ => True) (DY.Libsignal.PQXDH.registerIdentity p) :=
  tracefulF_of_gen (tracefulFloor_registerIdentity_gen (fun _ _ _ _ => trivial) p)

theorem tracefulF_genSignedPrekey {T : ExecTrace} {k : Nat} (b : Participant) (j : Nat) :
    TracefulF T k (fun _ _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  tracefulF_of_gen (tracefulFloor_genSignedPrekey_gen (fun _ _ => trivial) b j)

theorem tracefulF_genPQPrekey {T : ExecTrace} {k : Nat} (b : Participant) (j : Nat) :
    TracefulF T k (fun _ _ => True) (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  tracefulF_of_gen (tracefulFloor_genPQPrekey_gen (fun _ _ => trivial) b j)

theorem tracefulF_genOneTimePrekey {T : ExecTrace} {k : Nat} (b : Participant) :
    TracefulF T k (fun _ _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  tracefulF_of_gen (tracefulFloor_genOneTimePrekey_gen (fun _ _ => trivial) b)

theorem tracefulF_run_snd {T : ExecTrace} {α : Type} {Q : α → Nat → Prop} {x : Traceful α}
    (hx : TracefulF T 0 Q x) {tr : ExecTrace}
    (hT : ((x >>= fun _ => Pure.pure ()).run tr).2.val ≤ T) (htr : TraceOkR T tr) :
    TraceOkR T ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  TracefulFloor.run_snd hx hT htr

private theorem spHooksR (T : ExecTrace) :
    SpineRkGenHooks T (fun _ => True) (LoggedIkmRk T) (fun _ => True) where
  reg _ _ _ _ := trivial
  nonReg _ _ := trivial
  k_ak _ _ := trivial
  k_reg _ := trivial
  aliceB hlog hr _ := ⟨_, hlog, hr⟩
  bobB hlog hr _ := ⟨_, hlog, hr⟩

theorem traceOkR_move_next {T tr : ExecTrace} {m : Move} (hT : m.next tr ≤ T)
    (htr : TraceOkR T tr) : TraceOkR T (m.next tr) :=
  ofGenR (traceOkGen_move_next (spHooksR T) hT (toGenR htr))

theorem traceOkR_runTrace (r₀ : ProtocolSetup) (ms : List Move) :
    TraceOkR (runTraceMoves r₀ ms) (runTraceMoves r₀ ms) :=
  ofGenR (traceOkGen_runTrace (spHooksR (runTraceMoves r₀ ms)))

theorem spStateRk_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    SpStateRk (LoggedIkmRk (runTraceMoves r₀ ms)) (runTraceMoves r₀ ms).length st :=
  (traceOkGen_of_mem_availableStates (traceOkGen_runTrace (spHooksR _)) hst).toSpStateRk

theorem spineRk_send_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    SpineRk (LoggedIkmRk (runTraceMoves r₀ ms)) true (kdfCk st.cks).2 :=
  .ckStep2 (spStateRk_runTrace hst).cks

theorem spineRk_recvSeed_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    {msg : TRSignalMsg} {seed : DY.Bytes} (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hseed : recvSeed st msg = some seed) :
    SpineRk (LoggedIkmRk (runTraceMoves r₀ ms)) false seed :=
  spineRk_of_recvSeed (spStateRk_runTrace hst) hseed

open SpineIkm (Peel DhHole eq_of_shape_eq_of_spineR_peel) in
theorem seed_eq_of_shape_eq_peel (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) {st_s st₀ : TRState}
    (hst_s : st_s ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms)) {msg₀ : TRSignalMsg} {mkSeed : DY.Bytes}
    (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (hhole : ∀ d₁ d₂ : DY.Bytes, Peel (kdfCk st_s.cks).2 mkSeed d₁ d₂ → DhHole d₁ → DhHole d₂ →
      (gamma' interpretation S g d₁).shape = (gamma' interpretation S g d₂).shape → d₁ = d₂)
    (hbase : ∀ (c c' : Bool) (m₁ m₂ : DY.Bytes),
      SpineIkm.PeelKdf (kdfCk st_s.cks).2 mkSeed m₁ m₂ →
      LoggedIkmR (runTraceMoves r₀ ms) c m₁ → LoggedIkmR (runTraceMoves r₀ ms) c' m₂ →
      (c ^^ c') = true → (gamma' interpretation S g m₁).shape = (gamma' interpretation S g m₂).shape →
      m₁ = m₂)
    (hshape : (gamma' interpretation S g (kdfCk st_s.cks).2).shape =
      (gamma' interpretation S g mkSeed).shape) :
    (kdfCk st_s.cks).2 = mkSeed := by
  let T := runTraceMoves r₀ ms
  have H : SpineRkGenHooks T (fun _ => True) (LoggedIkmR T) (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial,
     fun hlog _ hc => ⟨_, hlog, hc⟩, fun hlog _ hc => ⟨_, hlog, hc⟩⟩
  have htr := traceOkGen_runTrace (r₀ := r₀) (ms := ms) H
  have hs := (traceOkGen_of_mem_availableStates htr hst_s).toSpStateRk
  have h0 := (traceOkGen_of_mem_availableStates htr hst₀).toSpStateRk
  exact eq_of_shape_eq_of_spineR_peel hhole hbase
    (SpineRk.toSpineR (fun _ _ h => h) (.ckStep2 hs.cks))
    (SpineRk.toSpineR (fun _ _ h => h) (spineRk_of_recvSeed h0 hseed)) .refl hshape rfl

end Symbolic.Swarm.CREF.TR.G1.Spine
