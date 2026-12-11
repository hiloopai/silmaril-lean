module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Thms

/-! # Natural number displays in linked collection claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Literals
open Core Elaboration

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} {fs : List Surface.File}
    (b : DevelopmentWith r p.types fs)

abbrev Codec (w : World) := @Sugar.Sets.Codec w.types _ w.runtime

/-- Use the same nominal box and equality test as the source sugar. -/
def kit (part : Component p.rules r p.types) : Sugar.Adapter.Kit b.world.frame p.sugar.views :=
  let syntaxPart := p.syntaxPart (p.expressionPart.trans part)
  let seedPart := (Component.right (a := p.viewRules.union (Pattern.Linker.rulesWith p.patterns t p.types) rfl)
    (b := Sugar.Adapter.standardRules t p.sets p.sugar) rfl).trans syntaxPart
  let hr := b.files.extension.rules_eq
  let hd := b.files.extension.types_eq
  let seed := includeThrough (seedPart.includes (w := b.world) hr hd) (Basis.onSelf (Sugar.Adapter.seedModel p.sets))
  Sugar.Adapter.worldKit (views := p.sugar.views) b.world hr hd p.sets seed

def codec (part : Component p.rules r p.types) : Codec b.world := (kit p b part).sets

abbrev Closed (w : World) := Term w.frag (Fin.elim0 : Ctx 0 0)

variable {w : World}

def ref {o : Op} (s : Symbol w o) (a : Ty 0) : Ref w.frag 0 :=
  ⟨_, s.sym, fun _ => a⟩

def test (m : Symbol w .member) (a : Ty 0) (dict : Closed w .bool) (x : Closed w a)
    (s : Closed w (set a)) : Closed w .bool :=
  lem_app% ((ref m a).term rfl) [dict, x, s]

def allSet (u : Symbol w .universal) (a : Ty 0) (dict : Closed w .bool) : Closed w (set a) :=
  .app ((ref u a).term rfl) dict

def pick (c : Symbol w .choose) (dict : Closed w .bool) (s : Closed w (set .nat)) : Closed w .nat :=
  lem_app% ((ref c .nat).term rfl) [dict, s]

def included (z : Symbol w .subset) (dict : Closed w .bool) (s t : Closed w (set .nat)) : Closed w .bool :=
  lem_app% ((ref z .nat).term rfl) [dict, s, t]

def characteristic (L : LogicLib w) (k : Codec w) : List (Closed w .nat) → Closed w (Sugar.setTy .nat)
  | [] => .lam (.bool false)
  | x :: xs => letI := w.types; L.setLiteral k.naturals (x :: xs)

def display (L : LogicLib w) (k : Codec w) (xs : List (Closed w .nat)) : Closed w (set .nat) :=
  letI := w.types
  .app k.write (characteristic L k xs)

def formula (s : Closed w .bool) : Sentence w.frag := ⟨0, 0, Fin.elim0, s⟩

abbrev Raw (w : World) := Core.Linked w.frag 0 0

/-- Candidate list spine only. The final comparison checks the cons
and nil symbols, nominal box, literal encoding and all element terms. -/
def itemsAt? {d} (Γ : Ctx 0 d) (a : Ty 0) : Core.Linked w.frag 0 d → Option (List (Term w.frag Γ a))
  | .global _ => some []
  | .app (.app _ x) xs => do
    return (← x.check Γ a) :: (← itemsAt? Γ a xs)
  | _ => none

def items? {d} (Γ : Ctx 0 d) : Core.Linked w.frag 0 d → Option (List (Term w.frag Γ .nat)) :=
  itemsAt? Γ .nat

/-- The empty display uses a constant-false predicate. A nonempty
display boxes the union of singletons over a list literal. -/
def displayAt? {d} (Γ : Ctx 0 d) (a : Ty 0) : Core.Linked w.frag 0 d → Option (List (Term w.frag Γ a))
  | .app _ (.lam t (.bool false)) => if a = t then some [] else none
  | .app _ (.app (.app _ (.app _ (.app _ xs))) _) => itemsAt? Γ a xs
  | _ => none

def display? : Raw w → Option (List (Closed w .nat)) :=
  displayAt? Fin.elim0 .nat

def body? : Sentence w.frag → Option (Raw w)
  | ⟨0, 0, _, x⟩ => some x.erase
  | _ => none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Literals
