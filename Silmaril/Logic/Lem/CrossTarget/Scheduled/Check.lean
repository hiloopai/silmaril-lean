module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Body
public import Silmaril.Logic.Lem.CrossTarget.Compound.Thms

/-! # Checking the stored body and the effect of later factories separately -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Core Elaboration
open Directives.Linker (sameSyntaxWith compareBodiesWith)

variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {a : Origin d k}

/-- Certify the exact expansion at the installation. No unfolding or
beta normalization can disguise a different dictionary here. -/
def Stored (w : World) (k : Key) {s : Scheme} (b : Body w.frag s) : Prop :=
  ∃ c, w.bodyAt k = some c ∧ c.expansion = ⟨s, b⟩

def checkStored (w : World) (k : Key) {s : Scheme} (b : Body w.frag s) : Option (PLift (Stored w k b)) :=
  match h : w.bodyAt k with
  | none => none
  | some ⟨u, c, hc, v, hv⟩ =>
    if eq : u = s then by
      subst u
      exact (sameSyntaxWith w.symbolEq v.erase b.erase).map fun ok =>
        ⟨_, h, congrArg (fun x => (⟨s, x⟩ : Expansion w.frag)) (Term.erase_injective ok.down)⟩
    else none

structure Original (a : Origin d k) where
  source : Input a
  fuel : Nat
  body : Reading source a.site.before a.site.rules a.site.types fuel
  stored : Stored a.site.after k (body.term.map a.site.install.extension.hom)

def Origin.check (a : Origin d k) (fuel := 512) : Check (Original a) := do
  let some x := a.input? | reject a.site.decl.span "not an ordinary qualified installation"
  let r ← x.read a.site.before a.site.rules a.site.types fuel
  let some ⟨h⟩ := checkStored a.site.after k (r.term.map a.site.install.extension.hom)
    | reject x.rhs.span "cannot identify the exact installed body"
  return ⟨x, fuel, r, h⟩

def Original.transported (o : Original a) : Body d.world.frag a.q.lower :=
  o.body.term.map a.site.through.hom

abbrev Original.Updated (o : Original a) :=
  Reading o.source a.site.updated a.site.rules a.site.types o.fuel

def Original.update (o : Original a) : Check o.Updated :=
  o.source.read a.site.updated a.site.rules a.site.types o.fuel

/-- Compare every symbol, argument and dictionary before any reduction. -/
def Original.identical? (o : Original a) (r : o.Updated) :
    Option (PLift (o.transported = (r.term : Body d.world.frag _))) :=
  (sameSyntaxWith d.world.symbolEq o.transported.erase r.term.erase).map fun h =>
    ⟨Term.erase_injective h.down⟩

/-- No value of a foreign primitive needs to run. An optional number
of certified expansions can establish agreement despite changed syntax. -/
def Original.compare? (o : Original a) (r : o.Updated) (passes := 0) (keep : List Key := []) :
    letI := d.world.types
    Option (PLift (o.transported.value d.world.runtime = (r.term : Body d.world.frag _).value d.world.runtime)) :=
  let w := d.world
  letI := w.types
  let u : Body w.frag a.q.lower := r.term
  if o.body.mixed != r.mixed then none
  else if passes == 0 then
    (o.identical? r).map fun h => ⟨congrArg (fun b : Body w.frag a.q.lower => b.value w.runtime) h.down⟩
  else
    let x := Compound.expand w o.transported passes keep
    let y := Compound.expand w u passes keep
    (compareBodiesWith w.symbolEq x y).map fun h =>
      ⟨(Compound.expand_value o.transported passes keep).symm.trans
        ((h.down _ w.runtime).trans (Compound.expand_value u passes keep))⟩

end Silmaril.Logic.Lem.CrossTarget.Scheduled
