module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Thms

/-! # Using operation laws alongside ordinary readback rows -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core

variable {w : Elaboration.World} {a : Ty 0}

/-- Only the slots of this parameter expression must agree. -/
theorem slot_value (K : @Model w.types w.frag) (dep : Term w.frag Fin.elim0 a)
    (same : ∀ r ∈ Lem.ToHOL.refs dep, slotAgrees w K r) :
    letI := w.types
    dep.value K Fin.elim0 = dep.value w.runtime Fin.elim0 := by
  have h := eval_expansions (l := Term.global) (M := K) (r := Term.global) (N := w.runtime) dep same (fun i => i.elim0)
  exact (Directives.Linker.eval_beta K _ _ _).symm.trans (h.trans (Directives.Linker.eval_beta w.runtime _ _ _))

/-- The same predicate as `Checked.inlineStep`. The dependencies may
include higher-order arguments and applications to selected dictionaries. -/
def Equation.slotLaw (K : @Model w.types w.frag) (x : Ref w.frag 0) (dep : Term w.frag Fin.elim0 a)
    (law : @Val _ w.types Fin.elim0 a → @Val _ w.types Fin.elim0 x.type → Prop)
    (solves : letI := w.types; law (dep.value w.runtime Fin.elim0) (x.eval w.runtime Fin.elim0))
    (unique : letI := w.types; ∀ f g, law (dep.value w.runtime Fin.elim0) f → law (dep.value w.runtime Fin.elim0) g → f = g) :
    Equation (slotAgrees w K) where
  lhs := x
  uses := Lem.ToHOL.refs dep
  holds := letI := w.types; law (dep.value K Fin.elim0) (x.eval K Fin.elim0)
  local_iff same := by
    rw [slot_value K dep same]
    exact ⟨fun hf => unique _ _ hf solves, fun eq => eq.symm ▸ solves⟩

open HOL4.FromLem
open Basic.Lowering (Required)

variable {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
  {p : Mapping.Plan} {N : HOL4.Model S} (std : @HOL4.FromLem.Standard _ w.types B N.families)

/-- Interpret a closed kernel value in the standard source carrier. -/
noncomputable def groundValue (t : HOL4.Term S [] (ty B a)) : @Val _ w.types Fin.elim0 a :=
  cast (by
    have h := value_ty std Fin.elim0 a
    rw [HOL4.Fam.subst_ground, show params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0] at h
    exact h) (t.closed N)

theorem groundValue_eq_iff (t : HOL4.Term S [] (ty B a)) (y : @Val _ w.types Fin.elim0 a) :
    groundValue std t = y ↔ HEq (t.closed N) y :=
  ⟨fun h => (cast_heq _ _).symm.trans (heq_of_eq h), fun h => eq_of_heq ((cast_heq _ _).trans h)⟩

variable (x : Ref (Mapping.fragment p w B S) 0) {v : Term w.frag Fin.elim0 a}
  (dep : Basic.Lowering.Annotated p B S v)

theorem named_iff :
    letI := w.types
    groundValue std ((Mapping.link p w B S).globals [] x) =
      x.eval (w.runtime.reduct (Mapping.forget p w B S)) Fin.elim0 ↔
      Required N Fin.elim0 (Ref.mk (F := Basic.Lowering.fragment p w B S) x.scheme (.named x.sym) x.args) :=
  (groundValue_eq_iff std _ _).trans (named_global_iff (Mapping.link p w B S) _ N std x)

theorem groundValue_mixed (uses : ∀ r ∈ Lem.ToHOL.refs dep.val, Required N Fin.elim0 r) :
    letI := w.types
    groundValue std (Basic.Lowering.closed dep) = v.value w.runtime Fin.elim0 := by
  have h := Basic.Lowering.value std Fin.elim0 dep ((Mapping.onUses_iff _ _).mpr uses)
  rw [show params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0] at h
  exact (groundValue_eq_iff ..).mpr (((Basic.Lowering.closed dep).closed_subst_ground N Fin.elim0).symm.trans h)

/-- The conclusion is exactly the named instance required by the HOL4
mixed reader. The equation only inspects the declared function and its
explicit parameter expression in the same native model. -/
noncomputable def Equation.namedLaw
    (law : @Val _ w.types Fin.elim0 a → @Val _ w.types Fin.elim0 x.type → Prop)
    (solves : letI := w.types; law (v.value w.runtime Fin.elim0) (x.eval (w.runtime.reduct (Mapping.forget p w B S)) Fin.elim0))
    (unique : letI := w.types; ∀ f g, law (v.value w.runtime Fin.elim0) f → law (v.value w.runtime Fin.elim0) g → f = g) :
    Equation (F := Basic.Lowering.fragment p w B S) (Required N Fin.elim0) where
  lhs := ⟨x.scheme, .named x.sym, x.args⟩
  uses := Lem.ToHOL.refs dep.val
  holds := law (groundValue std (Basic.Lowering.closed dep)) (groundValue std ((Mapping.link p w B S).globals [] x))
  local_iff same := by
    rw [groundValue_mixed std dep same, ← named_iff std x]
    exact ⟨fun hf => unique _ _ hf solves, fun eq => eq.symm ▸ solves⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
