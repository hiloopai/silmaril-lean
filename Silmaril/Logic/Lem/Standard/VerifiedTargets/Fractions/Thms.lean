module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.HOL4
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Fractions

/-! # Rational slots with independent source and target inverses of zero -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions

open Library.Numbers
open Rational (holCons)
open Rational.Examples (fraction ref imported)
variable (q r : Int → Int) (s t : Rat)

/-- Compare a parsed source using inverse `s` with the signed pair
constructor using inverse `t`. They need not be the same. -/
theorem call_iff (n d : Int) :
    fraction (.hol q r) s n d = holCons t n d ↔ d ≠ 0 ∨ (n : Rat) * s = t :=
  Proofs.call_iff q r s t n d

/-- A first-class function can be used at every numerator and denominator. -/
theorem function_iff : fraction (.hol q r) s = holCons t ↔ s = 0 ∧ t = 0 :=
  Proofs.function_iff q r s t

/-- At the profile and choice in `Prepared.numbers`, numerator one does
not suffice if the target chooses a different reciprocal. -/
theorem pinned_iff (n d : Int) :
    fraction holNumbers (0 : Rat) n d = holCons t n d ↔ d ≠ 0 ∨ t = 0 := by
  simpa only [holNumbers, mul_zero, eq_comm (a := (0 : Rat))] using call_iff (fun _ => 0) id 0 t n d

theorem isabelle_function : fraction .isabelle () = Rat.divInt :=
  funext fun n => funext fun d => Rational.Examples.isabelle_printer n d

open HOL4.FromLem
attribute [local irreducible] imported

def route : Mapping.Route := ⟨key, ⟨"rat", "rat_cons"⟩, .imported⟩
def plan : Mapping.Plan := ⟨[route], by decide⟩

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) {S : HOL4.Signature O}

def consScheme : HOL4.Scheme O := HOL4.FromLem.scheme B Rational.Examples.scheme (fun i => i.elim0)

variable (decl : S.lookup route.target = some (consScheme B))

def visible : Mapping.Visible plan (world (.hol q r) s) B S Rational.Examples.scheme where
  sym := (ref (.hol q r) s).symbol
  route := route
  listed := .head _
  resolved := (congrArg _ (canonical (.hol q r) s)).symm.trans (ref (.hol q r) s).found
  covers := (consScheme B).covers
  declared := decl

def annotated :
    Mapping.Annotated plan B S
      (unfoldTerm (history (.hol q r) s) (retainSites (sites (.hol q r) s)) (term (.hol q r) s)) :=
  ⟨.global (F := Mapping.fragment plan (world (.hol q r) s) B S)
    ⟨Rational.Examples.scheme, visible q r s B decl, Fin.elim0⟩, (retained (.hol q r) s).symm⟩

variable (N : HOL4.Model S)

private theorem noArgs (τ : Fin 0 → HOL4.Ty O 0) (δ : Core.TyEnv 0) :
    HEq (N.value _ _ decl τ) ((ref (.hol q r) s).apply δ) ↔
      HEq (N.value _ _ decl Fin.elim0) (fraction (.hol q r) s) := by
  have a : τ = Fin.elim0 := funext fun i => i.elim0
  have b : δ = Fin.elim0 := funext fun i => i.elim0
  subst τ; subst δ; rfl

/-- Exactly the operational check required at this qualified import. -/
theorem slot_value :
    Mapping.Compatible (world (.hol q r) s).runtime N Fin.elim0 (annotated q r s B decl) ↔
      HEq (N.value _ _ decl Fin.elim0) (fraction (.hol q r) s) := by
  have h := hol4_import_iff (ref (.hol q r) s) (visible q r s B decl)
    (canonical _ _).symm Fin.elim0 N (n := 0) Fin.elim0
  exact h.trans (noArgs q r s B decl N _ _)

theorem compatible_iff (op : HEq (N.value _ _ decl Fin.elim0) (holCons t)) :
    Mapping.Compatible (world (.hol q r) s).runtime N Fin.elim0 (annotated q r s B decl) ↔ s = 0 ∧ t = 0 :=
  (slot_value q r s B decl N).trans
    (Iff.trans ⟨fun h => eq_of_heq (h.symm.trans op), fun eq => op.trans (heq_of_eq eq.symm)⟩
      (function_iff q r s t))

/-- Compare the checked HOL4 term with the original linked term in
any standard model where the signed-pair constructor has zero inverse. -/
theorem hol4_fraction (std : @HOL4.FromLem.Standard _ (world (.hol q r) 0).types B N.families)
    (op : HEq (N.value _ _ decl Fin.elim0) (holCons 0)) :
    letI := (world (.hol q r) 0).types
    HEq (((HOL4.FromLem.closed (Mapping.link plan (world (.hol q r) 0) B S)
      (annotated q r 0 B decl).val).subst Fin.elim0).closed N)
      ((term (.hol q r) 0).value (world (.hol q r) 0).runtime (params N.families Fin.elim0)) :=
  hol4_value (history (.hol q r) 0) (retainSites (sites (.hol q r) 0))
    (Development.adaptedModel (imported (.hol q r) 0).development).property std Fin.elim0
    (term (.hol q r) 0) (annotated q r 0 B decl) ((compatible_iff q r 0 0 B decl N op).mpr ⟨rfl, rfl⟩)

private theorem model {w : Elaboration.World} {a : Core.Ty 0} {u : Core.Term w.frag Fin.elim0 a}
    (x : Mapping.Annotated plan B S u) (sep : B.Separated) :
    ∃ M : HOL4.Model S, @HOL4.FromLem.Standard _ w.types B M.families ∧
      Mapping.Compatible w.runtime M Fin.elim0 x := by
  obtain ⟨_, std⟩ := realize_types sep w.types
  obtain ⟨M, rfl, ok⟩ := Mapping.realizable w.runtime std x
  exact ⟨M, std, ok Fin.elim0⟩

/-- Separated carriers admit a model satisfying the operational condition
at zero. No extra statements of the imported theory are required. -/
theorem zero_model (sep : B.Separated) :
    ∃ M : HOL4.Model S, @HOL4.FromLem.Standard _ (world (.hol q r) 0).types B M.families ∧
      HEq (M.value _ _ decl Fin.elim0) (holCons 0) :=
  (model B (annotated q r 0 B decl) sep).imp fun M h =>
    ⟨h.1, ((slot_value q r 0 B decl M).mp h.2).trans (heq_of_eq ((function_iff q r 0 0).mpr ⟨rfl, rfl⟩))⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions
