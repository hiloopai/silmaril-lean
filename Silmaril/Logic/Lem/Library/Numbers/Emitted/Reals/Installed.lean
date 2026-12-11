module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Source
public import Silmaril.Logic.Lem.Recursion.Signed.Powers
public import Silmaril.Logic.Lem.Recursion.Signed.Check

/-! # Recover the actual pre-installation program for a real power -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core Elaboration Recursion

abbrev powTy := Signed.type R Z

/-- A position in the actual extension tree. The site must expose the
typed equation of the implemented symbol before any later definitions. -/
inductive Position : {u v : World} → Extension u v → Type 1
  | here {w : World} {p : Primitives w} {on} (b : FixedBody w p.frag powTy)
      (ok : p.fixedBody? = some ⟨powTy,b⟩) : Position (.install w p on)
  | earlier {u v w : World} {f : Extension u v} {g : Extension v w} : Position f → Position (.comp f g)
  | later {u v w : World} {f : Extension u v} {g : Extension v w} : Position g → Position (.comp f g)

def positions {u v : World} : (e : Extension u v) → List (Position e)
  | .comp f g => (positions f).map Position.earlier ++ (positions g).map Position.later
  | .install w p on =>
    match h : p.fixedBody? with
    | some ⟨a,b⟩ =>
      if e : a = powTy then
        let b' := cast (congrArg (FixedBody w p.frag) e) b
        let seen : p.fixedBody? = some ⟨powTy,b'⟩ := by cases e; exact h
        [Position.here (on := on) b' seen]
      else []
    | none => []
  | _ => []

structure Site (w : World) where
  before : World
  batch : Primitives before
  on : before.rules.isSome
  fixed : FixedBody before batch.frag powTy
  seen : batch.fixedBody? = some ⟨powTy,fixed⟩
  after : Extension (before.install batch) w

def Position.site {v w : World} {e : Extension v w} : Position e → Site w
  | .here (w := v) (p := p) (on := on) b h => ⟨v,p,on,b,h,.id _⟩
  | .earlier (g := g) x =>
    let s := x.site
    ⟨s.before,s.batch,s.on,s.fixed,s.seen,.comp s.after g⟩
  | .later x => x.site

namespace Site
variable {w : World} (s : Site w)

abbrev Checked := Signed.Checked s.before (a := R) (i := Z) s.fixed.body

def check := Signed.compile s.before s.on (a := R) (i := Z) s.fixed.body

def symbol := s.after.hom _ (.inr s.fixed.sym)
def term : Closed w.frag powTy := Indreln.Binders.global s.symbol

def extension := (Extension.install s.before s.batch s.on).comp s.after

def program (q : s.Checked) : Signed.Program w.frag R :=
  ⟨q.program.initial.map s.extension.hom, q.program.mul.map s.extension.hom,
    q.program.div.map s.extension.hom⟩

end Site
end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
