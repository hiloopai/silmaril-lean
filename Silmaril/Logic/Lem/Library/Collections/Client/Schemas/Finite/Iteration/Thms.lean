module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Sound

/-! # Fuel, finite traces and divergence for the retained Set symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
open Core Elaboration Sets.Iteration
open Recursion.Iteration (Kind Loop)
open Standard.VerifiedTargets.Emitted.Comparison (match?)

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (h : Carriers b.world.types)

/-- Match the qualified subset alias, both open terms, the dictionary
and the order of the two operands at the installed symbols. -/
def check? (k : Kind) : Option (Checked k h) := do
  let z ← Recursion.Iteration.retainedFor? k (Recursion.Iteration.Sets.key k) .bool Pred b.files.extension
  let s ← symbol? b.world .subset
  let i ← match? ["Set","subset"] (subsetBody s)
  let u ← symbol? b.world .union
  let m := kernel i u
  let ⟨eq⟩ ← Directives.Linker.compareBodiesWith b.world.symbolEq (closes z.kernel.stop) (closes m.stop)
  let ⟨step⟩ ← Directives.Linker.compareBodiesWith b.world.symbolEq (closes z.kernel.next) (closes m.next)
  if hits : b.files.jobs.any (installs .subset) ∧ b.files.jobs.any (installs .union) then
    let stop := Laws.subset_import b imports hits.1
    have next := Binary.realized b imports .union hits.2
    return ⟨z, fun δ d f x => by exact Proofs.stop h p.carriers i u z δ d f x stop (eq _ _),
      fun δ d f x => by exact Proofs.next h p.carriers i u z δ d f x next (step _ _)⟩
  else none

namespace Checked
variable {w : World} {h : Carriers w.types} {k : Kind}
  (a : Checked .bounded h) (c : Checked k h) (u : Checked .unbounded h)
  (δ : TyEnv 1) (d : Bool) (f : State w δ → State w δ) (x y : State w δ)

theorem bounded_eq (n : Nat) :
    h.elts δ Var (w.runtime _ a.program.sym δ d n f x) = bounded (decoded h δ f) n (h.elts δ Var x) := by
  erw [show w.runtime _ a.program.sym δ = _ from a.program.equation δ]
  exact Proofs.loop_bounded h δ d f x a n

theorem trace_iff :
    (loop c.program δ d f).Trace x y ↔ h.elts δ Var y ∈ unbounded (decoded h δ f) (h.elts δ Var x) :=
  Proofs.trace h δ d f x y c

theorem domain_iff :
    (loop c.program δ d f).Domain x ↔ (unbounded (decoded h δ f) (h.elts δ Var x)).Dom := by
  rw [Loop.Domain, Part.dom_iff_mem]; simp only [trace_iff]
  exact (carrier h δ).surjective.exists.symm

theorem on_domain {s : Set (δ 0).carrier} (ok : s ∈ unbounded (decoded h δ f) (h.elts δ Var x)) :
    h.elts δ Var (w.runtime _ u.program.sym δ d f x) = s := by
  have tr := (u.trace_iff δ d f x (h.encode δ Var s)).mpr (by erw [h.elts_encode]; exact ok)
  erw [(u.program.equation δ d f).1 x _ tr, h.elts_encode]

/-- Bound the new elements. Neither the seed nor the carrier has to be finite. -/
theorem finite_growth (s : Set (δ 0).carrier) (fin : s.Finite)
    (inc : ∀ j, bounded (decoded h δ f) j (h.elts δ Var x) \ h.elts δ Var x ⊆ s) :
    h.elts δ Var (w.runtime _ u.program.sym δ d f x) =
      bounded (decoded h δ f) s.ncard (h.elts δ Var x) :=
  u.on_domain δ d f x (Sets.Iteration.finite_growth _ _ s fin inc)

theorem outside (neg : ¬ (unbounded (decoded h δ f) (h.elts δ Var x)).Dom) :
    w.runtime _ u.program.sym δ d f x = (@Ty.denote _ w.types δ Pred).point :=
  (u.program.equation δ d f).2 x (mt (u.domain_iff δ d f x).mp neg)

/-- Isabelle's native replacement returns the seed. On the source
domain this agrees exactly when the seed passes the initial test. -/
theorem returns_seed_iff (dom : (loop u.program δ d f).Domain x) :
    w.runtime _ u.program.sym δ d f x = x ↔ h.elts δ Var (f x) ⊆ h.elts δ Var x := by
  erw [Loop.returns_seed_iff _ (u.program.equation δ d f).1 dom, u.stop, h.subset_iff]

end Checked
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
