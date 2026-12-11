module

public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect
public import Silmaril.Logic.Lem.Elaboration.World.Thms

/-! # Certifying a migration against an expression over the preceding imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Imports
open Core Elaboration

variable {u v : World} {s : Scheme}

/-- The proposed meaning cannot refer to the new export. All its symbols
belong to the preceding world, with their actual type arguments. -/
structure Equation (e : Extension u v) (k : Key) (rhs : Body u.frag s) where
  fresh : u.lookup k = none
  symbol : v.frag.Const s
  found : v.lookup k = some ⟨s, symbol⟩
  law : @Term.value _ v.types _ _ v.runtime (rhs.map e.hom) = v.runtime s symbol

/-- Use the same identity and agreement checks as for saved definitions.
An Isabelle inline may differ from the original stored body. -/
def preferred (w : World) : Inline.Rules w.frag :=
  Recursion.Ranked.savedRules {w with bodyAt := w.inlineAt}

theorem preferred_agrees (w : World) : @Inline.Rules.Agrees _ w.types (preferred w) w.runtime :=
  Recursion.Ranked.saved_agrees {w with bodyAt := w.inlineAt}

def compare (w : World) (expected stored : Body w.frag s) :
    letI := w.types
    Option (PLift (expected.value w.runtime = stored.value w.runtime)) :=
  letI := w.types
  do
    if let some ⟨eq⟩ := Linker.compareFunctionsWith w.symbolEq (s := s) expected stored then
      return ⟨eq _ _⟩
    let rep := preferred w
    let expanded := Inline.expand rep.templates expected
    let ⟨eq⟩ ← Linker.compareFunctionsWith w.symbolEq (s := s) expanded stored
    have sound : expanded.value w.runtime = expected.value w.runtime :=
      funext fun δ => Inline.eval_rules w.runtime δ rep (preferred_agrees w) expected _
    return ⟨sound.symm.trans (eq _ _)⟩

/-- Check the original definition of the output, even when a preferred
expansion exists for it. Failure to compare is inconclusive. -/
def equation? (e : Extension u v) (k : Key) (rhs : Body u.frag s) :
    Option (Equation (s := s) e k rhs) :=
  match h : u.lookup k with
  | some _ => none
  | none => (v.bodyAt k).bind fun ⟨a, c, found, term, eq⟩ =>
    if same : a = s then by
      subst a
      exact (compare v (s := s) (rhs.map e.hom) term).map fun hbody =>
        ⟨h, c, found, hbody.down.trans (funext eq).symm⟩
    else none

end Silmaril.Logic.Lem.Directives.Refactoring.Imports
