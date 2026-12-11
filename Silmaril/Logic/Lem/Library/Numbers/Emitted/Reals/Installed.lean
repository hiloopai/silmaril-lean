module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Source
public import Silmaril.Logic.Lem.Recursion.Signed.Powers
public import Silmaril.Logic.Lem.Recursion.Signed.Check

/-! # Recover the actual pre-installation program for a signed power -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core Elaboration Recursion

abbrev powAt (base : Ty 0) := Signed.type base Z
abbrev powTy := powAt R

/-- A position in the actual extension tree. The site must expose the
typed equation of the implemented symbol before any later definitions. -/
inductive PositionAt (base : Ty 0) : {u v : World} → Extension u v → Type 1
  | here {w : World} {p : Primitives w} {on} (b : FixedBody w p.frag (powAt base))
      (ok : p.fixedBody? = some ⟨powAt base,b⟩) : PositionAt base (.install w p on)
  | earlier {u v w : World} {f : Extension u v} {g : Extension v w} : PositionAt base f → PositionAt base (.comp f g)
  | later {u v w : World} {f : Extension u v} {g : Extension v w} : PositionAt base g → PositionAt base (.comp f g)

def positionsAt (base : Ty 0) {u v : World} : (e : Extension u v) → List (PositionAt base e)
  | .comp f g => (positionsAt base f).map PositionAt.earlier ++ (positionsAt base g).map PositionAt.later
  | .install w p on =>
    match h : p.fixedBody? with
    | some ⟨a,b⟩ =>
      if e : a = powAt base then
        let b' := cast (congrArg (FixedBody w p.frag) e) b
        let seen : p.fixedBody? = some ⟨powAt base,b'⟩ := by cases e; exact h
        [PositionAt.here (on := on) b' seen]
      else []
    | none => []
  | _ => []

abbrev Position {u v : World} (e : Extension u v) := PositionAt R e
abbrev positions {u v : World} (e : Extension u v) := positionsAt R e

structure Site (w : World) (base : Ty 0 := R) where
  before : World
  batch : Primitives before
  on : before.rules.isSome
  fixed : FixedBody before batch.frag (powAt base)
  seen : batch.fixedBody? = some ⟨powAt base,fixed⟩
  after : Extension (before.install batch) w

def PositionAt.site {base} {v w : World} {e : Extension v w} : PositionAt base e → Site w base
  | .here (w := v) (p := p) (on := on) b h => ⟨v,p,on,b,h,.id _⟩
  | .earlier (g := g) x =>
    let s := x.site
    ⟨s.before,s.batch,s.on,s.fixed,s.seen,.comp s.after g⟩
  | .later x => x.site

abbrev Position.site {u v : World} {e : Extension u v} (p : Position e) := PositionAt.site p

namespace Site
variable {w : World} {base} (s : Site w base)

abbrev Checked := Signed.Checked s.before (a := base) (i := Z) s.fixed.body

def check := Signed.compile s.before s.on (a := base) (i := Z) s.fixed.body

def symbol := s.after.hom _ (.inr s.fixed.sym)
def term : Closed w.frag (powAt base) := Indreln.Binders.global s.symbol

def extension := (Extension.install s.before s.batch s.on).comp s.after

def program (q : s.Checked) : Signed.Program w.frag base :=
  ⟨q.program.initial.map s.extension.hom, q.program.mul.map s.extension.hom,
    q.program.div.map s.extension.hom⟩

end Site
end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
