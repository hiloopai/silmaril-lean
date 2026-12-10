module

public import Silmaril.Logic.Lem.Classes.Grouping.Source
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Choice

public section
namespace Silmaril.Logic.Lem.Classes.Grouping
open Core

variable {F : Fragment} {n : Nat}

/-- Substitution cannot turn a flat tuple head into one of another arity. -/
theorem matching_arity {m : Nat} {xs : List (Ty n)} {ys : List (Ty m)} {σ : Fin n → Ty m}
    (same : (tuple xs).subst σ = tuple ys) : xs.length = ys.length :=
  Proofs.matching_arity same

theorem Observed.unique {es : List Surface.Expr} {a b c : Ty n} (h : Observed es a b)
    (j : Observed es a c) : b = c :=
  Proofs.observed_unique h j

theorem Table.origins {rs : List (Entry F)} {keys} (h : Table rs keys) :
    keys.map (·.factory) = rs :=
  Proofs.table_origins h

theorem Restores.complete {a b : Goal n} {e : Evidence (origins F) a} {p : Evidence F b}
    (h : Restores e p) : restore e b = some ⟨p, h⟩ :=
  Proofs.restore_complete h

/-- Equality includes the original symbols and every recursive choice. -/
theorem Choice.unique {g : Goal n} {rs : List (Entry F)} {a} {p q : Evidence F g}
    (h : Choice rs a p) (j : Choice rs a q) : p = q :=
  Proofs.unique h j

end Silmaril.Logic.Lem.Classes.Grouping
