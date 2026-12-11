module

public import Silmaril.Logic.Lem.CrossTarget.Coherence.Check
public import Silmaril.Logic.Lem.CrossTarget.Coherence.Uses

/-! # Checking agreement of a specialized use for every local dictionary -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence
open Core Classes Indreln.Binders
open Elaboration (World Key)

variable (w : World) (q : Qualified) (rs ts : List (Classes.Entry w.frag))
    (r : Ref (source w.frag) q.plain.arity)

/-- Run the regular ordered matcher twice, then compare the observations
under the *caller's* telescope. No declaration or client value is an input. -/
def reference? (hw : w.rules.isSome) (depth : Nat) (passes := 2) (keep : List Key := []) :
    Option (PLift (CommonValue w.runtime q rs ts r)) :=
  match l : (Backend.mk w.data rs depth).body q (.global r),
      t : (Backend.mk w.data ts depth).body q (.global r) with
  | some x, some y =>
    let dom := q.domains Ty.param
    (bodies? w hw (s := ⟨q.plain.arity, Ty.arrows dom r.type⟩)
      (abstractArgs dom x) (abstractArgs dom y) passes keep).map fun eq => ⟨common_of_bodies (w.dataLaw hw) l t eq.down⟩
  | _, _ => none

open Scheduled Elaboration
variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} (a : Origin d k)
    (ref : Ref (source d.world.frag) a.q.plain.arity)

/-- A certificate refers to the two tables of this precise installation. -/
def AtSite : Prop :=
  ∃ xs ys, Classes.Adapter.Installed a.site.before a.site.prior.context.factories xs ∧
    Classes.Adapter.Installed d.world d.finalInventory.context.factories ys ∧
    CommonValue (d.world.runtimeAt a.site.through.types_eq) a.q (xs.map (Classes.Entry.map a.site.through.hom)) ys ref

theorem runtimeAt_iff {D} (e : w.types = D) :
    CommonValue (w.runtimeAt e) q rs ts r ↔ CommonValue w.runtime q rs ts r := by cases e; rfl

/-- Inspect a *typed* reference in the final signature. The earlier
table and its renaming come from the scheduled site, never final exports. -/
def atSite? (depth := 64) (passes := 2) (keep : List Key := []) : Option (PLift (AtSite a ref)) := do
  let xs ← Classes.Adapter.load a.site.before a.site.prior.context.factories
  let ys ← Classes.Adapter.load d.world d.finalInventory.context.factories
  have hw : d.world.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  let ⟨h⟩ ← reference? d.world a.q (xs.val.map (Classes.Entry.map a.site.through.hom)) ys.val ref hw depth passes keep
  return ⟨xs.val, ys.val, xs.property, ys.property, (runtimeAt_iff _ _ _ _ _ _).mpr h⟩

variable {a ref}

theorem AtSite.common {xs ys} (h : AtSite a ref)
    (l : Classes.Adapter.Installed a.site.before a.site.prior.context.factories xs)
    (t : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys) :
    CommonValue (d.world.runtimeAt a.site.through.types_eq) a.q (xs.map (Classes.Entry.map a.site.through.hom)) ys ref := by
  obtain ⟨_, _, x, y, e⟩ := h
  rwa [l.unique x, t.unique y]

/-- Discharge the condition in `reselect` using only the specialized
references of the transported body. -/
theorem onUses {xs ys} (l : Classes.Adapter.Installed a.site.before a.site.prior.context.factories xs)
    (t : Classes.Adapter.Installed d.world d.finalInventory.context.factories ys)
    (u : Classes.Body (source d.world.frag) a.q.plain)
    (ok : ∀ r ∈ ToHOL.refs u, AtSite a r)
    (δ : TyEnv a.q.plain.arity) (ds : @Env _ _ a.site.before.types δ (a.q.domains Ty.param)) :
    OnUses (d.world.runtimeAt a.site.through.types_eq) δ (a.q.arguments ds)
      (xs.map (Classes.Entry.map a.site.through.hom)) ys u :=
  fun r hr => ((ok r hr).common l t).preserves δ ds

variable (a ref)

/-- For executable interpretations only. A negative certificate requires
two successful selections and a distinguishing evaluation. -/
def separates? (δ : TyEnv a.q.plain.arity) (ds : @Env _ _ d.world.types δ (a.q.domains Ty.param))
    (obs : @Val _ d.world.types δ ref.type → Bool) (depth := 64) : Option (PLift (¬ AtSite a ref)) := do
  let xs ← Classes.Adapter.load a.site.before a.site.prior.context.factories
  let ys ← Classes.Adapter.load d.world d.finalInventory.context.factories
  let w := d.world
  let _ := w.types
  let us := xs.val.map (Classes.Entry.map a.site.through.hom)
  match l : (Backend.mk w.data us depth).body a.q (.global ref),
      b : (Backend.mk w.data ys.val depth).body a.q (.global ref) with
  | some x, some y =>
    let ρ := extend (Γ := Fin.elim0) (fun j => j.elim0) ds
    if h : obs (x.eval w.runtime δ ρ) ≠ obs (y.eval w.runtime δ ρ) then
      have hw : w.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
      return ⟨fun e => not_common (w.dataLaw hw) l b δ ds obs h
        ((runtimeAt_iff _ _ _ _ _ _).mp (e.common xs.property ys.property))⟩
    else none
  | _, _ => none

end Silmaril.Logic.Lem.CrossTarget.Coherence
