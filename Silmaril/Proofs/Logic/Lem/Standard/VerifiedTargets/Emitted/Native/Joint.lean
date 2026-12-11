module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Defs

/-! # Compatibility on shared slots and preservation of every covered expression -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core Lem.ToHOL

variable {D : TypeModel} {F G : Fragment} {I : ImportsTable F} {J : ImportsTable G}

theorem Proofs.slot_eq_iff (unique : Set.InjOn I.key {r | r ∈ I.instances})
    {r s} (hr : r ∈ I.instances) (hs : s ∈ I.instances) :
    I.slot r = I.slot s ↔ I.key r = I.key s := by
  constructor
  · intro h
    have x := I.name_slot [] hr
    rw [h, I.name_slot [] hs] at x
    exact Option.some.inj x.symm
  · exact fun h => congrArg I.slot (unique hr hs h)

theorem Proofs.value (p : I.Placement J) {M : @Model D F} {N : @Model D G} (ok : p.Agrees M N)
    {a} (v : Closed F a) (hr : refs v ⊆ I.instances) :
    (v.map p.map).value N Fin.elim0 = v.value M Fin.elim0 := by
  rw [Term.value, Term.eval_map]
  have h := eval_expansions (l := Term.global) (M := N.reduct p.map) (r := Term.global) (N := M)
    v (fun x hx => ok x (hr hx)) (fun i => i.elim0)
  exact (Directives.Linker.eval_beta _ _ _ _).symm.trans (h.trans (Directives.Linker.eval_beta M _ _ _))

namespace Ground
variable {α ι : Type} {A : α → Ty 0} (J : ImportsTable (fragment A))
  (r : ι → Ref (fragment A) 0) (v : ∀ i, @Val _ D Fin.elim0 (r i).type)

theorem Proofs.realizable_iff (unique : Set.InjOn J.key {t | t ∈ J.instances}) (hit : ∀ i, r i ∈ J.instances) :
    (∃ M : @Model D (fragment A), ∀ i, (r i).eval M Fin.elim0 = v i) ↔
      ∀ i j, J.key (r i) = J.key (r j) → HEq (v i) (v j) := by
  classical
  constructor
  · rintro ⟨M, ok⟩ i j eq; rw [← ok i, ← ok j]
    exact congr_arg_heq (fun t => t.eval M Fin.elim0) (unique (hit i) (hit j) eq)
  · intro ok
    let read : Instances D (fragment A) := fun t =>
      if h : ∃ i, r i = t then
        cast (congrArg (fun t => @Val _ D Fin.elim0 t.type) h.choose_spec) (v h.choose)
      else (t.type.denote Fin.elim0).point
    refine ⟨ofRead read, fun i => ?_⟩
    have h : ∃ j, r j = r i := ⟨i, rfl⟩
    rw [eval_ofRead]; unfold read; rw [dite_eq_left h]
    exact eq_of_heq ((cast_heq _ _).trans (ok _ _ (congrArg J.key h.choose_spec)))
end Ground
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
