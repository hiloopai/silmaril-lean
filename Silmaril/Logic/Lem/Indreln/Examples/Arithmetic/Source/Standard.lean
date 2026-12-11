module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Thms

/-! # Certify the actual two-job suffix using the prepared Standard hooks -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Chain

open Core Source Source.Comparison
open Elaboration (World Scope Publication compileWith)
variable {D : TypeModel} {Q : Adapter.Full D} {t : Surface.Target} {w : World}
  {s u : Scope} {d e : Surface.Decl} {p q : Publication} (c : Chain Q t w s d p u e q)
  (config : Standard.Prepared t) (ext : Prefix (w := w) config) (fuel : Nat)

def Compiles : Prop :=
  ∃ code, compileWith fuel w (config.hooks.forward ext) [.install s d p, .install u e q] =
    .ok ⟨c.world, code⟩

/-- Only the dispatch checks run. In particular, this check never
applies a generated predicate to an argument. -/
def certify? : Option (PLift (c.Compiles config ext fuel)) :=
  let mid := c.first.advance config Q c.plainAdd ext
  if h : config.predicates?.isSome ∧ uncontested config ext fuel s d p ∧ uncontested config mid fuel u e q then
    some ⟨c.first.prepend Q c.plainAdd ext fuel h.1 h.2.1
      (c.second.prepend Q c.plainMul mid fuel h.1 h.2.2 ⟨.done _, rfl⟩)⟩
  else none

/-- The suffix compiler has no other output world. -/
theorem compiled_world (h : c.Compiles config ext fuel) {v code}
    (run : compileWith fuel w (config.hooks.forward ext) [.install s d p, .install u e q] =
      .ok ⟨v, code⟩) : v = c.world := by
  obtain ⟨_, ok⟩ := h
  exact congrArg Sigma.fst (Except.ok.inj (run.symm.trans ok))

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Chain
