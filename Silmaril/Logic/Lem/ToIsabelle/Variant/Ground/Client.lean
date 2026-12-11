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

/-- Evaluate a linked assertion in the pinned runtime. -/
theorem claim_run_iff {w : Elaboration.World} (p : Elaboration.Claim w) :
    (translate (Development.assertion p)).holds (expand (Development.runtime w)) ↔ p.run = true := by
  rw [satisfaction, restrict_expand]; exact Development.assertion_iff _ _

/-- Compare the values of closed Core programs, including instantiated
definitions, in the two induced Isabelle tables. -/
theorem client_value {D J : TypeModel} {F G : Fragment} {M : @Model D F} {N : @Model J G}
    {a : Types D J} (p : Program M N .empty a) :
    a.back ((nativeEquiv J Fin.elim0 a.dst).symm (value (encodeTable N) p.dst Fin.elim0)) =
      (nativeEquiv D Fin.elim0 a.src).symm (value (encodeTable M) p.src Fin.elim0) := by
  erw [value_eq, value_eq, decodeTable_encodeTable, decodeTable_encodeTable, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (p.commutes (fun i => i.elim0)).trans (congrArg (run M p.src) (funext fun i => i.elim0))

/-- The two saved bodies, read in the induced Isabelle interpretations,
denote corresponding values even when their result carriers differ. -/
theorem saved_value {w v : Elaboration.World} {k : Elaboration.Key} {a : Types w.types v.types}
    (c : Certificate w v k a) :
    a.back ((nativeEquiv v.types Fin.elim0 a.dst).symm (value (encodeTable v.runtime) c.dst.body Fin.elim0)) =
      (nativeEquiv w.types Fin.elim0 a.src).symm (value (encodeTable w.runtime) c.src.body Fin.elim0) :=
  client_value c.program

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground
