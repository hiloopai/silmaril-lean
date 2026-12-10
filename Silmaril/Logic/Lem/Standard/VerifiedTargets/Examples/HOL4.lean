module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Thms

/-! # The HOL selection and the Boolean instance of list$CONS -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples

open HOL4.FromLem
attribute [local irreducible] project

def route : Mapping.Route := ⟨["List", "::"], ⟨"list", "CONS"⟩, .imported⟩
def plan : Mapping.Plan := ⟨[route], by decide⟩

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) {S : HOL4.Signature O}

def consScheme : HOL4.Scheme O :=
  scheme B Recursion.Spine.Cons.scheme (by intro i; cases Fin.eq_zero i; exact .head _)

variable (decl : S.lookup route.target = some (consScheme B))

def visible : Mapping.Visible plan (world false) B S Recursion.Spine.Cons.scheme where
  sym := (cons false).symbol
  route := route
  listed := .head _
  resolved := (congrArg (world false).lookup (canonical false)).symm.trans (cons false).found
  covers := (consScheme B).covers
  declared := decl

/-- The selected source term is exactly the one checked by the annotation. -/
def annotated : Mapping.Annotated plan B S (selectedTerm (project false).development (body false)) :=
  ⟨.global (F := Mapping.fragment plan (world false) B S)
    ⟨Recursion.Spine.Cons.scheme, visible B decl, fun _ => .bool⟩, (retained false).symm⟩

variable (N : HOL4.Model S)

/-- The only imported fact needed about the library is the value of its
Boolean list constructor. Unused instances can vary. -/
theorem compatible_iff :
    Mapping.Compatible (world false).runtime N Fin.elim0 (annotated B decl) ↔
      HEq (N.value _ _ decl (fun _ => .bool)) (@List.cons Bool) := by
  change HEq (N.value _ _ decl (fun _ => .bool))
    ((world false).runtime _ (cons false).symbol (fun _ => ⟨Bool, false⟩)) ↔ _
  rw [cons_value]; rfl

theorem hol4_prepend (std : @HOL4.FromLem.Standard _ (world false).types B N.families)
    (op : HEq (N.value _ _ decl (fun _ => .bool)) (@List.cons Bool)) :
    letI := (world false).types
    HEq (((HOL4.FromLem.closed (Mapping.link plan (world false) B S) (annotated B decl).val).subst Fin.elim0).closed N)
      ((body false).value (world false).runtime (params N.families Fin.elim0)) :=
  hol4_value _ _ (Development.adaptedModel (project false).development).property std Fin.elim0
    (body false) (annotated B decl) ((compatible_iff B decl N).mpr op)

theorem cons_expansion (sep : B.Separated) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (world false).types B N.families ∧
      HEq (N.value _ _ decl (fun _ => .bool)) (@List.cons Bool) := by
  obtain ⟨_, std⟩ := realize_types sep (world false).types
  obtain ⟨N, rfl, ok⟩ := Mapping.realizable (world false).runtime std (annotated B decl)
  exact ⟨N, std, (compatible_iff B decl N).mp (ok Fin.elim0)⟩

/-- The other anonymous collection primitives have canonical generated
slots. This observation is separate from the named import above. -/
theorem hol4_outcome (yes : Bool) (V : Family.Supply) :
    let q := claim false yes
    Family.family.holds (Development.runtime (world false))
      (Family.sentence V (selectedTerm (project false).development q.claim.term).close) ↔ yes = true := by
  intro q
  exact (Family.sat_iff V _ _).trans ((selected_holds_iff (project false).development q.claim.term).trans
    ((Development.assertion_iff q.claim (Development.runtime _)).trans (iff_of_eq (congrArg (· = true) (outcome false yes)))))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples
