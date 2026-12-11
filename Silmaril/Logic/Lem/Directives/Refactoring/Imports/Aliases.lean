module

public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Thms
public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Check
public import Silmaril.Logic.Lem.Standard.Variant.Thms
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Refactoring.Imports.Aliases

/-! # Transferring native import equations to the migration exports -/

public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform
open Core Elaboration

variable {t reg w fs} {b : Build t reg w fs} {k q : Key} (h : Checked b)
include h

/-- Use any import law at the actual new public identity. -/
theorem Checked.alias (site : (k, .alias q) ∈ migrations)
    {s} {x : w.frag.Const s} (found : w.lookup q = some ⟨s, x⟩) :
    ∃ y : Shallow.Value b k s, y.key = k ∧ y.apply = w.runtime s x :=
  (h.meanings _ site).elim fun p => Proofs.alias p found

open Library.Lists.Inline

/-- These include the two append spellings and reverse-append. The
binary checker recovers the law from the imported recursion. -/
theorem Checked.binary {op : Literal.Op} (site : (k, .alias ["List", op.name]) ∈ migrations)
    (x : Library.Lists.Inline.Check.Binary w op) :
    ∃ y : Shallow.Value b k Literal.scheme, y.key = k ∧ ∀ δ, y.apply δ = Literal.expected op := by
  obtain ⟨y, key, law⟩ := h.alias site x.val.found
  exact ⟨y, key, fun δ => (congrFun law δ).trans (x.property δ)⟩

open Datatype.Adapter (Schema scheme anchor)

/-- For a constructor alias, including None and Some, the native
meaning is the allocated variant's constructor on the given fields. -/
theorem Checked.constructor {g : Schema} {i : g.header.Index} {c : g.group.Tag i} {name : String}
    (site : (k, .alias (g.header.modulePath ++ [name])) ∈ migrations) (E : Standard.Variant.Exported w g)
    (size : g.header.lengths = 0) (tag : (g.group.body i).constructorName c = some name)
    {x : w.frag.Const (scheme g.group i c)} (found : w.lookup (g.header.modulePath ++ [name]) = some ⟨_, x⟩) :
    letI := w.types
    ∃ y : Shallow.Value b k (scheme g.group i c), y.key = k ∧
      ∀ δ xs, Curried.uncurry δ _ _ (y.apply δ) xs = E.layout.make anchor δ i c xs := by
  obtain ⟨y, key, law⟩ := h.alias site found
  exact ⟨y, key, law.symm ▸ E.atSymbol size tag found⟩

end Silmaril.Logic.Lem.Directives.Refactoring.Imports.Transform
