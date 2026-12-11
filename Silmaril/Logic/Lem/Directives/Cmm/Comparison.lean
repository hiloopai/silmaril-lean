module

public import Silmaril.Logic.Lem.Directives.Cmm.Linked
import Mathlib.Logic.Equiv.List

/-! # Comparison on common element types and independently represented sets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Cmm
open Core Elaboration Sugar

variable {t : Surface.Target} {reg reg' : Registry} {w v : World} {fs gs : List Surface.File}
    {b : Build t reg w fs} {c : Build .isabelle reg' v gs} {o : Op}

abbrev Pred (δ : TyEnv 1) := (δ 0).carrier → Bool
abbrev Edges (δ : TyEnv 1) := (δ 0).carrier × (δ 0).carrier → Bool

def Equation.countable {rhs : Body b.world.frag Op.countable.scheme} (e : Equation b Op.countable.key .countable rhs)
    (h : Sets.Realizes b.world.types) (δ : TyEnv 1) (s : Pred δ) : Bool :=
  e.apply δ ((members h δ elt).symm s)

def Equation.minimal {rhs : Body b.world.frag Op.minimal.scheme} (e : Equation b Op.minimal.key .minimal rhs)
    (h : Sets.Realizes b.world.types) (δ : TyEnv 1) (s : Pred δ) (r : Edges δ) : Pred δ :=
  members h δ elt (e.apply δ ((members h δ elt).symm s) ((members h δ (elt.prod elt)).symm r))

variable (h : Sets.Realizes c.world.types) (δ : TyEnv 1) (s : Pred δ) (r : Edges δ)

theorem IsabelleSite.countable (i : IsabelleSite c .countable) : i.equation.countable h δ s = true := by
  unfold Equation.countable Equation.apply
  rw [← i.equation.eqn]
  rfl

theorem IsabelleSite.minimal (i : IsabelleSite c .minimal) : i.equation.minimal h δ s r = s := by
  unfold Equation.minimal Equation.apply
  rw [← i.equation.eqn]
  exact (members h δ elt).apply_symm_apply s

theorem HOLSite.countable (a : HOLSite b .countable) :
    a.equation.countable a.inputs.sets.realizes δ s = true ↔ CountableOn s := by
  have k := (a.law δ) ((members a.inputs.sets.realizes δ elt).symm s)
  exact k.trans (congrArg CountableOn ((members a.inputs.sets.realizes δ elt).apply_symm_apply s)).to_iff

theorem HOLSite.minimal (a : HOLSite b .minimal) (x : (δ 0).carrier) :
    a.equation.minimal a.inputs.sets.realizes δ s r x = true ↔ Minimal s r x := by
  have k := (a.law δ) ((members a.inputs.sets.realizes δ elt).symm s) ((members a.inputs.sets.realizes δ (elt.prod elt)).symm r) x
  exact k.trans (congrArg₂ (fun u v => Minimal u v x) ((members a.inputs.sets.realizes δ elt).apply_symm_apply s)
    ((members a.inputs.sets.realizes δ (elt.prod elt)).apply_symm_apply r)).to_iff

/-- These compare actual linked symbols, with no equality of the two type tables. -/
theorem countable_agrees_iff (a : HOLSite b .countable) (i : IsabelleSite c .countable) :
    a.equation.countable a.inputs.sets.realizes δ s = i.equation.countable h δ s ↔
      Set.Countable {x | s x = true} := by
  rw [i.countable, a.countable, countableOn_iff]

theorem minimal_agrees_iff (a : HOLSite b .minimal) (i : IsabelleSite c .minimal) :
    a.equation.minimal a.inputs.sets.realizes δ s r = i.equation.minimal h δ s r ↔ DiagonalOn s r := by
  rw [i.minimal]
  exact minimal_pred_eq_iff (a.minimal δ s r)

/-- The other conjunct in Cmm.well_formed_threads suffices whenever
the action identifiers form a countable type and inj_on is interpreted
as injection on the actions. -/
theorem agrees_of_identifiers {Id : Type} [Countable Id] (id : (δ 0).carrier → Id)
    (inj : Set.InjOn id {x | s x = true}) (a : HOLSite b .countable) (i : IsabelleSite c .countable) :
    a.equation.countable a.inputs.sets.realizes δ s = i.equation.countable h δ s :=
  (countable_agrees_iff h δ s a i).mpr (Set.MapsTo.countable_of_injOn (Set.mapsTo_univ _ _) inj Set.countable_univ)

/-- Cmm declares `aid = string`. Standard keeps finite byte strings
even in a carrier table extended by user datatypes. -/
theorem countable_aid {D : TypeModel} (hs : Library.Scalar.Realizes D) :
    Countable (@Val 0 D Fin.elim0 Library.Scalar.string) := by
  have : Countable UInt8 := Function.Injective.countable (f := UInt8.toNat) (fun _ _ => UInt8.toNat_inj.mp)
  rw [← hs.eq_types]
  exact inferInstanceAs (Countable (List UInt8))

abbrev subsets : TyEnv 1 := fun _ => ⟨Set Nat, ∅⟩
abbrev bits : TyEnv 1 := fun _ => ⟨Bool, false⟩

/-- A strict edge on a finite set already distinguishes the two
operations. Irreflexivity alone does not justify the unchanged set. -/
def edge : Edges bits := fun (p : Bool × Bool) => !p.1 && p.2

theorem minimal_differs (a : HOLSite b .minimal) (i : IsabelleSite c .minimal) :
    a.equation.minimal a.inputs.sets.realizes bits (fun _ => true) edge ≠
      i.equation.minimal h bits (fun _ => true) edge := by
  intro e
  exact Bool.noConfusion ((minimal_agrees_iff h _ _ _ a i).mp e true false rfl rfl rfl)

theorem countable_differs (a : HOLSite b .countable) (i : IsabelleSite c .countable) :
    a.equation.countable a.inputs.sets.realizes subsets (fun _ => true) ≠
      i.equation.countable h subsets (fun _ => true) := by
  intro e
  obtain ⟨f, inj⟩ := (a.countable subsets _).mp (e.trans (i.countable h subsets _))
  exact Function.cantor_injective f (fun _ _ => inj _ _ rfl rfl)

end Silmaril.Logic.Lem.Directives.Cmm
