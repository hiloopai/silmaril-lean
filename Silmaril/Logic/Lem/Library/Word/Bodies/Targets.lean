module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence
public import Silmaril.Logic.Lem.Library.Word.Bodies.Operation
public import Silmaril.Logic.Lem.Library.Word.Bodies.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms

import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Targets
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Recurrence

/-! # Characterizing HOL4 and Isabelle/HOL definitions relative to the imported model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Site
open Core Elaboration
open HOL4.FromLem.Family (Vocabulary)

variable {base} {s : Representation.Shapes (Scalar.types base)} {t}
  (w : Site s t) {a : Ty 0} (u : Body w.world.frag ⟨0,a⟩) (stem : String)
  (V : Vocabulary 0) (f : Den base a)
local notation "H" => HOL4.FromLem.Family.define V u stem
local notation "M" => HOL4.FromLem.Family.parent V u w.runtime empty

/-- Install an arbitrary candidate for a monomorphic Word binding. -/
noncomputable def groundModel : HOL4.Model (H).target :=
  (H).name.assign (H).scheme M fun σ =>
    cast ((congrArg (HOL4.Value (V.model (Scalar.types base) empty))
      (HOL4.Fam.subst_ground (V.ground a) σ)).trans (V.val empty a)).symm f

theorem ground_reduct : (w.groundModel u stem V f).reduct (H).inclusion = M :=
  HOL4.FreshName.reduct_assign _ _ _ _

theorem slot_agrees : HEq (((H).ref Fin.elim0).closed (w.groundModel u stem V f)) f := by
  change HEq ((w.groundModel u stem V f).value (H).key (H).scheme (H).declared Fin.elim0) f
  erw [groundModel, HOL4.FreshName.value_assign]
  exact cast_heq _ f

def candidate : @Model (Scalar.types base) (w.world.frag.sum (single ⟨0,a⟩)) :=
  @Model.sum (Scalar.types base) _ _ w.runtime (constantModel f)

theorem hol4_iff (X : HOL4.Model (H).target) (red : X.reduct (H).inclusion = M) :
    ((H).equation Fin.elim0).closed X = true ↔ HEq (((H).ref Fin.elim0).closed X) (w.eval u) :=
  Proofs.hol4_iff w u stem V X red

theorem isabelle_iff (N : ToIsabelle.Table (Scalar.types base) (w.world.frag.sum (single ⟨0,a⟩)))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable w.runtime) :
    (ToIsabelle.Declaration.equation (define u) _ .fresh).valid N ↔
      N _ (.inr .fresh) empty = ToIsabelle.nativeEquiv (Scalar.types base) empty a (w.eval u) :=
  Proofs.isabelle_iff w u N red

theorem ground_iff : ((H).equation Fin.elim0).closed (w.groundModel u stem V f) = true ↔ f = w.eval u := by
  rw [hol4_iff w u stem V _ (ground_reduct w u stem V f)]
  have e := slot_agrees w u stem V f
  exact ⟨fun h => eq_of_heq (e.symm.trans h), fun h => e.trans (heq_of_eq h)⟩

theorem isabelle_candidate :
    (ToIsabelle.Declaration.equation (define u) _ .fresh).valid (ToIsabelle.encodeTable (w.candidate f)) ↔
      f = w.eval u := by
  rw [isabelle_iff w u _ rfl]
  exact (ToIsabelle.nativeEquiv (Scalar.types base) empty a).injective.eq_iff

end Silmaril.Logic.Lem.Library.Word.Bodies.Site

namespace Silmaril.Logic.Lem.Library.Word.Bodies.Operation
open Core Elaboration

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) (d : Operation)

theorem meaning : (d.parent s t).eval (d.term s t) = d.reference s :=
  Proofs.meaning s t d

variable (V : HOL4.FromLem.Family.Vocabulary 0)
local notation "H" => HOL4.FromLem.Family.define V (d.term s t) d.name

theorem hol4_iff (X : HOL4.Model (H).target)
    (red : X.reduct (H).inclusion = HOL4.FromLem.Family.parent V (d.term s t) (d.parent s t).runtime empty) :
    ((H).equation Fin.elim0).closed X = true ↔ HEq (((H).ref Fin.elim0).closed X) (d.reference s) := by
  rw [Site.hol4_iff (d.parent s t) _ _ V X red, meaning]

theorem isabelle_iff (N : ToIsabelle.Table (Scalar.types base) ((d.parent s t).world.frag.sum (single ⟨0,d.ty⟩)))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable (d.parent s t).runtime) :
    (ToIsabelle.Declaration.equation (define (d.term s t)) _ .fresh).valid N ↔
      N _ (.inr .fresh) empty = ToIsabelle.nativeEquiv (Scalar.types base) empty d.ty (d.reference s) := by
  rw [Site.isabelle_iff (d.parent s t) _ N red, meaning]

def isabelle := ToIsabelle.Declaration.equation (define (d.term s t)) _ .fresh

def candidate (f : Den base d.ty) : @Model (Scalar.types base) ((d.parent s t).world.frag.sum (single ⟨0,d.ty⟩)) :=
  (d.parent s t).candidate f

theorem isabelle_candidate (f : Den base d.ty) :
    (d.isabelle s t).valid (ToIsabelle.encodeTable (d.candidate s t f)) ↔ f = d.reference s := by
  rw [isabelle, candidate, Site.isabelle_candidate, meaning]

open HOL4.FromLem.Family
variable (f : Den base d.ty)
local notation "M" => HOL4.FromLem.Family.parent V (d.term s t) (Site.runtime (d.parent s t)) empty

/-- The generated HOL4 definition imports only the slots in its right-hand side. -/
def ground : HOL4.Sentence (H).target := (H).equation Fin.elim0

noncomputable def groundModel : HOL4.Model (H).target :=
  (d.parent s t).groundModel (d.term s t) d.name V f

theorem ground_reduct : (d.groundModel s t V f).reduct (H).inclusion = M :=
  (d.parent s t).ground_reduct (d.term s t) d.name V f

theorem slot_agrees : HEq (((H).ref Fin.elim0).closed (d.groundModel s t V f)) f :=
  (d.parent s t).slot_agrees (d.term s t) d.name V f

theorem ground_iff : (d.ground s t V).closed (d.groundModel s t V f) = true ↔ f = d.reference s := by
  rw [ground, groundModel, Site.ground_iff, meaning]

/-- For every proposed implementation both institutions accept the same equation. -/
theorem targets_iff (u : Surface.Target) :
    (HOL4.kernelRoom V.ops).Sat (.mk (d.groundModel s t V f).toKernel) (d.ground s t V).lower ↔
      (d.isabelle s u).valid (ToIsabelle.encodeTable (d.candidate s u f)) := by
  erw [HOL4.sat_lower, HOL4.Model.restrict_toKernel]
  exact (ground_iff s t d V f).trans (isabelle_candidate s u d f).symm

/-- Compare the two source selections even when the allocations differ. -/
theorem cross_target {other} (a : Representation.Shapes (Scalar.types other)) (g : d.Native) :
    (HOL4.kernelRoom V.ops).Sat (.mk (d.groundModel s .hol V (d.view s g)).toKernel) (d.ground s .hol V).lower ↔
      (d.isabelle a .isabelle).valid (ToIsabelle.encodeTable (d.candidate a .isabelle (d.view a g))) := by
  erw [HOL4.sat_lower, HOL4.Model.restrict_toKernel, ground_iff, isabelle_candidate]
  rw [← view_algorithm s, ← view_algorithm a]
  exact (d.view s).injective.eq_iff.trans (d.view a).injective.eq_iff.symm

end Silmaril.Logic.Lem.Library.Word.Bodies.Operation

namespace Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence
open Core Elaboration
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) (r : Recurrence)

/-- The recursive symbol may have any interpretation. Agreement fixes only
the old table. Validity of the recursive equation pins down the new value. -/
theorem isabelle_iff (N : ToIsabelle.Table (Scalar.types base) (r.extended s t))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable (r.parent s t).runtime) :
    (r.isabelle s t).valid N ↔
      N _ (.inr .fresh) empty = ToIsabelle.nativeEquiv (Scalar.types base) empty r.ty (r.reference base) :=
  Proofs.isabelle_iff s t r N red

open HOL4.FromLem
theorem hol4_iff (M : @Model (Scalar.types base) (r.extended s t))
    (red : @Model.reduct (Scalar.types base) _ _ Hom.left M = (r.parent s t).runtime)
    {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (r.extended s t) H) (X : HOL4.Model H)
    (std : @Standard _ (Scalar.types base) B X.families) (agree : Agrees L M X) :
    (r.hol4 s t L).closed X = true ↔ M _ (.inr .fresh) empty = r.reference base :=
  Proofs.hol4_iff s t r M red L X std agree

theorem isabelle_candidate (f : Den base r.ty) :
    (r.isabelle s t).valid (ToIsabelle.encodeTable (r.candidate s t f)) ↔ f = r.reference base := by
  rw [isabelle_iff s t r _ rfl]
  exact (ToIsabelle.nativeEquiv (Scalar.types base) empty r.ty).injective.eq_iff

theorem isabelle_unique (N : ToIsabelle.Table (Scalar.types base) (r.extended s t))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable (r.parent s t).runtime) :
    (r.isabelle s t).valid N ↔ N = ToIsabelle.encodeTable (r.candidate s t (r.reference base)) :=
  Proofs.isabelle_unique s t r N red

variable {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (r.extended s t) H)

/-- An injective link to a separated type library extends every candidate,
including incorrect ones. No agreement or satisfaction is a hypothesis. -/
theorem hol4_candidate (sep : B.Separated) (inj : Function.Injective L.name) (f : Den base r.ty) :
    ∃ X : HOL4.Model H, @Standard _ (Scalar.types base) B X.families ∧ Agrees L (r.candidate s t f) X ∧
      ((r.hol4 s t L).closed X = true ↔ f = r.reference base) := by
  obtain ⟨F,h⟩ := realize_types sep (Scalar.types base)
  obtain ⟨X,rfl,agree⟩ := realize h inj (r.candidate s t f)
  exact ⟨X,h,agree,hol4_iff s t r (r.candidate s t f) rfl L X h agree⟩

open HOL4.FromLem.Family
variable (V : Vocabulary 0) (f : Den base r.ty)

theorem slot_agrees : HEq ((r.recursiveSlot s t V).closed (r.groundModel s t V f)) f :=
  Proofs.slot_agrees s t r V f

theorem ground_iff : (r.ground s t V).closed (r.groundModel s t V f) = true ↔ f = r.reference base :=
  Proofs.ground_iff s t r V f

/-- On the same candidate the two target equations have identical
truth values. Every candidate has both interpretations. -/
theorem targets_iff (u : Surface.Target) :
    (HOL4.kernelRoom V.ops).Sat (.mk (r.groundModel s t V f).toKernel) (r.ground s t V).lower ↔
      (r.isabelle s u).valid (ToIsabelle.encodeTable (r.candidate s u f)) := by
  erw [HOL4.sat_lower, HOL4.Model.restrict_toKernel]
  exact (ground_iff s t r V f).trans (isabelle_candidate s u r f).symm

/-- Compare the two source selections even when the allocations differ. -/
theorem cross_target {other} (a : Representation.Shapes (Scalar.types other)) (g : r.Native) :
    (HOL4.kernelRoom V.ops).Sat (.mk (r.groundModel s .hol V (r.view base g)).toKernel) (r.ground s .hol V).lower ↔
      (r.isabelle a .isabelle).valid (ToIsabelle.encodeTable (r.candidate a .isabelle (r.view other g))) := by
  erw [HOL4.sat_lower, HOL4.Model.restrict_toKernel, ground_iff, isabelle_candidate]
  exact (r.view base).injective.eq_iff.trans (r.view other).injective.eq_iff.symm

end Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence
