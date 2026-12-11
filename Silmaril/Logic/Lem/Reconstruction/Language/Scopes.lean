module

public import Silmaril.Logic.Lem.Reconstruction.Language.Scope
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Scopes

/-! # Reconstruction with lexical pattern guards at every depth -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression

variable {g : Store} {ns : Namespace} {ps ls : List String} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

/-- Keep the same extension, original expression, full context and result type. -/
theorem Store.judges_iff :
    Judges g ns ps X ls Γ e a ↔ Nonempty {t : Tree g.lookup ns ps X ls Γ e a // Scoped t} :=
  ⟨Proofs.makeScoped, fun ⟨t, h⟩ => Proofs.judges t h⟩

variable {c : Demand} {d : Surface.Decl} {p : Plan d} {s : Scope}

theorem Demand.judges_iff : c.Judges g ns e ↔ Nonempty (c.Term g ns e) := Store.judges_iff

theorem Demand.Judges.typed (h : c.Judges g ns e) : c.Typed g ns e := by
  obtain ⟨t⟩ := Demand.judges_iff.mp h
  exact Demand.typed_iff.mpr ⟨t.val⟩

/-- Recover all occurrences, including every permitted size assignment. -/
theorem Plan.judges_iff : p.Judges g s ↔ Nonempty (p.Terms g s) :=
  ⟨fun h => ⟨fun i ν => Classical.choice (Demand.judges_iff.mp (h i ν))⟩,
   fun ⟨ts⟩ i ν => Demand.judges_iff.mpr ⟨ts i ν⟩⟩

theorem Plan.Judges.typed (h : p.Judges g s) : p.Typed g s := fun i ν => (h i ν).typed

/-- A visible nullary constructor cannot introduce a fresh variable,
even with an alternative instantiation of its type parameters. -/
theorem Variable.nullary {x k n c ws ts} (free : x ∉ ls) (resolved : ns.constructorAt [x] = some k)
    (known : g.known k ⟨n, .named c ws ts⟩) : ¬ Variable g ns ls x :=
  Proofs.nullary free resolved known

end Silmaril.Logic.Lem.Reconstruction.Language
