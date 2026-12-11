module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Saved
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Thms

/-! # Isabelle satisfaction and reflection for paired ground clients -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground
open Core Datatype.Indexed.Ground.Client

/-- The source and specialized terms can have different signatures
and types. Each judgment uses its own expanded interpretation. -/
theorem client_iff {D J : TypeModel} {F G : Fragment} {M : @Model D F} {N : @Model J G}
    {d : Nat} {Γ : Context D J d} (p : Program M N Γ .bool) :
    (translate p.target).holds (expand ⟨J, N⟩) ↔ (translate p.source).holds (expand ⟨D, M⟩) := by
  rw [satisfaction, satisfaction, restrict_expand, restrict_expand, p.holds_iff]

/-- Compare even function-valued results without requiring an executable
equality test or a quantifier symbol in either fragment. -/
theorem client_equation_iff {D J : TypeModel} {F G : Fragment} {M : @Model D F} {N : @Model J G}
    {d : Nat} {Γ : Context D J d} {a : Types D J} (x y : Program M N Γ a) :
    family.holds ⟨J, N⟩ (comparison x.dst y.dst) ↔ family.holds ⟨D, M⟩ (comparison x.src y.src) := by
  rw [comparison_iff, comparison_iff]
  refine forall_congr' fun δ => ?_
  cases Subsingleton.elim δ Fin.elim0; exact Γ.env.forall_congr (x.equation y)

/-- The two saved bodies, read in the induced Isabelle interpretations,
denote corresponding values even when their result carriers differ. -/
theorem saved_value {w v : Elaboration.World} {k : Elaboration.Key} {a : Types w.types v.types}
    (c : Certificate w v k a) :
    a.back ((nativeEquiv v.types Fin.elim0 a.dst).symm (value (encodeTable v.runtime) c.dst.body Fin.elim0)) =
      (nativeEquiv w.types Fin.elim0 a.src).symm (value (encodeTable w.runtime) c.src.body Fin.elim0) := by
  simp only [value_eq, decodeTable_encodeTable, Equiv.symm_apply_apply]
  rw [← c.src.agrees, ← c.dst.agrees]; exact c.symbols

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground
