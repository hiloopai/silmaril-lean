module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison

/-! # Discharging a recursive instance without assigning its value -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison

open Core Recursion.Spine.Ordered Classes.Examples

theorem unique {α : Type} (both : Bool → Bool → Bool) (f g : Comparator α)
    (hf : Clauses both f) (hg : Clauses both g) : f = g :=
  Proofs.unique both f g hf hg

theorem canonical {α : Type} : Clauses Bool.and (@listEqualBy α) :=
  fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

variable (isa : Bool) (a : Ty 0)

theorem source_and :
    letI := (world isa).types
    (andRef isa).eval (world isa).runtime Fin.elim0 = Bool.and := Proofs.source_and isa

theorem source_list :
    letI := (world isa).types
    (listRef isa a).eval (world isa).runtime Fin.elim0 = @listEqualBy (Val Fin.elim0 a) :=
  Proofs.source_list isa a

theorem solves :
    letI := (world isa).types
    Clauses ((andRef isa).eval (world isa).runtime Fin.elim0) ((listRef isa a).eval (world isa).runtime Fin.elim0) := by
  rw [source_and, source_list]; exact canonical

/-- A dictionary method supplied to the recursive operation may implement
a custom relation. Replacing that application by kernel equality is
exactly as strong as structural equality of the selected method. -/
theorem selected_iff (cmp : @Val _ (world isa).types Fin.elim0 (Library.Basic.cmpTy a)) :
    letI := (world isa).types
    Library.Lists.Equality.Structural ((listRef isa a).eval (world isa).runtime Fin.elim0 cmp) ↔
      Library.Lists.Equality.Structural cmp := by
  rw [source_list]
  let δ : TyEnv 1 := fun _ => @Ty.denote _ (world isa).types Fin.elim0 a
  exact (Compare.linked isa δ) ▸ Compare.structural_iff isa δ cmp

variable (K : @Model (world true).types (world true).frag)

def andStep : Equation (slotAgrees (world true) K) :=
  Equation.slotLaw K (andRef true) (.bool true) (fun _ f => f = Bool.and)
    (source_and true) (fun _ _ h g => h.trans g.symm)

def listStep : Equation (slotAgrees (world true) K) :=
  Equation.slotLaw K (listRef true a) (.global (andRef true)) Clauses (solves true a) (unique _)

section HOL4
open HOL4.FromLem
variable {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O} {p : Mapping.Plan}
  (u : Mapping.Visible p (world false) B S ⟨1, Compare.ty⟩)
  (key : u.route.source = (Compare.value false).key) {N : HOL4.Model S}
  (std : @HOL4.FromLem.Standard _ (world false).types B N.families)

/-- In HOL4 the four equations can use built-in conjunction directly. -/
noncomputable def hol4Step : Equation (F := Basic.Lowering.fragment p (world false) B S) (Basic.Lowering.Required N Fin.elim0) :=
  Equation.namedLaw std (Ref.mk _ u (fun _ => a)) ⟨.bool true, rfl⟩ (fun _ => Clauses Bool.and) (by
    have sym := eq_of_heq (Sigma.mk.inj (Option.some.inj (u.resolved.symm.trans (key ▸ (Compare.value false).found)))).2
    change Clauses Bool.and (@Ref.eval _ (world false).types _ (world false).runtime Fin.elim0 ⟨_, u.sym, fun _ => a⟩)
    rw [sym]; exact (source_and false) ▸ solves false a) (unique _)

end HOL4
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison
