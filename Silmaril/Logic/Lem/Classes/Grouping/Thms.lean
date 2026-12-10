module

public import Silmaril.Logic.Lem.Classes.Grouping.Source
public import Silmaril.Logic.Lem.TupleShape.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Choice
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Carrier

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

theorem Marks.carrier {e : Surface.ExprNode} {a b : Ty n} (h : Marks e a b) :
    TupleShape.Valid b ∧ TupleShape.lower b = a :=
  Proofs.marks_carrier h

/-- Both sides of instance matching have certified type keys. -/
theorem Observed.carrier {es : List Surface.Expr} {a b : Ty n} (h : Observed es a b) :
    TupleShape.Valid b ∧ TupleShape.lower b = a :=
  Proofs.observed_carrier h

theorem index_carrier (r : Profile) (ok : TupleShape.Ordinary r.spec.plain.body) :
    TupleShape.Valid (index r).spec.plain.body ∧ TupleShape.lower (index r).spec.plain.body = r.spec.plain.body :=
  Proofs.index_carrier r ok

theorem Table.origins {rs : List (Entry F)} {keys} (h : Table rs keys) :
    keys.map (·.factory) = rs :=
  Proofs.table_origins h

theorem Restores.complete {a b : Goal n} {e : Evidence (origins F) a} {p : Evidence F b}
    (h : Restores e p) : restore e b = some ⟨p, h⟩ :=
  Proofs.restore_complete h

/-- Every selected search tree has a well-typed interpretation at
the lowered goal using precisely its original factory tree. -/
theorem Table.restorable {rs : List (Entry F)} {keys} (h : Table rs keys) {g : Goal n}
    {e : Evidence (Grouping.origins F) g} (s : Selected keys e) :
    ∃ q : Evidence F (carrier g), Restores e q :=
  Proofs.restorable h s

theorem Table.restore_isSome {rs : List (Entry F)} {keys} (h : Table rs keys) {g : Goal n}
    {e : Evidence (Grouping.origins F) g} (s : Selected keys e) : (restore e (carrier g)).isSome := by
  obtain ⟨_, ok⟩ := h.restorable s
  rw [ok.complete]; rfl

/-- Equality includes the original symbols and every recursive choice. -/
theorem Choice.unique {g : Goal n} {rs : List (Entry F)} {a} {p q : Evidence F g}
    (h : Choice rs a p) (j : Choice rs a q) : p = q :=
  Proofs.unique h j

end Silmaril.Logic.Lem.Classes.Grouping
