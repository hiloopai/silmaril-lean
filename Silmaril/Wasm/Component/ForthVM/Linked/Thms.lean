module

public import Silmaril.Wasm.Component.ForthVM.Linked.Artifact
public import Silmaril.Wasm.Component.ForthVM.Linked.Emit
public import Silmaril.Wasm.Component.ForthVM.Linked.Model.Thms
public import Silmaril.Wasm.Component.Conformance.ToRef.Defs
public import Silmaril.Wasm.Component.Reference.Thms
public import Silmaril.Wasm.Execution.ForthLinked.Thms
import Silmaril.Proofs.Wasm.Component.ForthVM.Linked.Artifact
import Silmaril.Proofs.Wasm.Component.ForthVM.Linked.Execution

/-! # One component, many module-valued dictionaries -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Linked
open Component Component.Reference Component.Reference.DirectLift
open Institution.DirectLiftTerminal Execution Execution.Core SingleThreaded

theorem encode_eq : Component.Binary.encode ast = some artifact := Proofs.encoded

theorem bytes_eq : bytes = artifact := by rw [bytes, encode_eq]; rfl

theorem decode_eq : Conformance.decodeRef artifact = .ok component := Proofs.decoded

theorem validate_eq : check? Features.p2 component = .ok signature := Proofs.validated

theorem valid : Valid Features.p2 component signature := check?_sound validate_eq

variable (d : Dictionary) (P : Numerics.Profile) (prof : ProfileKind) (code input : ForthVM.Cell)
  (out : CallOutcome) (store : Store Nat)

/-- The imported component realizes a model of the direct-lift institution. -/
theorem model_iff : Reaches P prof d.module code input out store ↔
    (model d P prof code input).reaches out store :=
  Proofs.model_iff d P prof code input out store

/-- All finite observations, including the final shared Core store, agree
with the host-free Core invocation at the consumer's actual address. -/
theorem reaches_iff : Reaches P prof d.module code input out store ↔
    coreReaches P Wrapper.evalExport (invoke (d.state Nat) d.entry [.i32 code, .i32 input])
      out store :=
  Proofs.reaches_iff d P prof code input out store

theorem reports_value (v : BitVec 64) :
    Reports Wrapper.evalExport out (.values [.i64 v]) ↔
      out = .resolved (some [.int .s64 v.toInt]) :=
  Proofs.reports_value out v

theorem reports_abrupt {r : Result} (fault : r = .trap ∨ ∃ tag, r = .throw tag) :
    Reports Wrapper.evalExport out r ↔ out = .trap := by
  rcases fault with rfl | ⟨_, rfl⟩ <;> cases out <;> simp [Reports]

variable {P code input out store} {t : Store Nat} {r : Result} {o : GrowOracle}

/-- Includes a provider's trap or throw and all effects up to that point. -/
theorem reaches_of_runs (h : ForthLinked.Runs P Det.noHost d.word (d.state Nat) code (.one input) t r)
    (report : Reports Wrapper.evalExport out r) :
    Reaches P prof d.module code input out t :=
  Proofs.reaches_of_runs d prof h report

/-- At a deterministic profile, one finite guest execution determines
all terminal observations, even if the provider changes the store. -/
theorem reaches_iff_of_runs
    (h : ForthLinked.Runs (profile o) Det.noHost d.word (d.state Nat) code (.one input) t r) :
    Reaches (profile o) prof d.module code input out store ↔
      Reports Wrapper.evalExport out r ∧ store = t :=
  Proofs.reaches_iff_of_runs d prof h

/-- A local termination contract for the supplied word suffices for
soundness and completeness on every program. Successful word invocations
must restore the invariant. Traps and throws need not do so. -/
theorem adequate {I : Store Nat → Prop}
    (word : ForthLinked.WordFinishesOn (profile o) Det.noHost d.word I) (init : I (d.state Nat)) :
    Reaches (profile o) prof d.module code input out store ↔
      ∃ r, ForthLinked.Runs (profile o) Det.noHost d.word (d.state Nat) code (.one input) store r ∧
        Reports Wrapper.evalExport out r :=
  Proofs.adequate d prof word init

/-- Interpret any terminal sentence of the direct-lift institution using
the guest machine, including predicates on mutable dictionary state. -/
theorem satisfies_iff {I : Store Nat → Prop}
    (word : ForthLinked.WordFinishesOn (profile o) Det.noHost d.word I) (init : I (d.state Nat))
    (test : Sentence) :
    (componentRoom (profile o) Wrapper.evalExport).Sat
      (CategoryTheory.Discrete.mk (model d (profile o) prof code input)) test ↔
    ∃ obs t r, ForthLinked.Runs (profile o) Det.noHost d.word (d.state Nat) code (.one input) t r ∧
      Reports Wrapper.evalExport obs r ∧ test obs t := by
  change (∃ obs t, (model d (profile o) prof code input).reaches obs t ∧ test obs t) ↔ _
  simp only [← model_iff, adequate d prof word init, ← and_assoc, exists_and_right]

/-- If the closed interpreter never reaches the reserved word, replacing
the dictionary has no effect. Unreachable occurrences are harmless. -/
theorem closed_iff (ok : ForthVM.spec code input ≠ -1) :
    Reaches (profile o) prof d.module code input out store ↔
      out = .resolved (some [.int .s64 (ForthVM.spec code input).toInt]) ∧ store = d.state Nat := by
  rw [reaches_iff_of_runs d prof (ForthLinked.closed_runs code input ok), reports_value]

/-- A proof about just the supplied word suffices for every Forth program. -/
theorem pure_iff {word : ForthVM.Cell → ForthVM.Cell}
    (realizes : ∀ x, Steps (profile o) Det.noHost (invoke (d.state Nat) d.word [.i32 x])
      ⟨d.state Nat, {}, vals [.i32 (word x)]⟩) :
    Reaches (profile o) prof d.module code input out store ↔
      out = .resolved (some [.int .s64 (ForthLinked.pureSpec word code input).toInt]) ∧
        store = d.state Nat := by
  rw [reaches_iff_of_runs d prof (ForthLinked.pure_runs realizes code input), reports_value]

/-- Both provider files implement their respective Forth variants for every
pair of u32 inputs. Neither variant changes the shared store. -/
theorem example_iff (e : ForthLinked.Example) :
    Reaches (profile o) prof e.module code input out store ↔
      out = .resolved (some [.int .s64 (ForthLinked.pureSpec e.apply code input).toInt]) ∧
        store = ForthLinked.linked (e.store Nat) 0 :=
  (reaches_iff_of_runs (dictionary e) prof (ForthLinked.example_runs (profile o) Det.noHost e code input)).trans
    (and_congr_left fun _ => reports_value out _)

end Silmaril.Wasm.ForthVMComponent.Linked
