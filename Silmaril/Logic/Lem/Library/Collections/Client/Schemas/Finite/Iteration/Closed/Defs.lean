module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Closed.Thms
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Thms

/-! # Finite images as operands and witnesses of Set iteration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
open Core Elaboration Literals Equations Comprehension

variable {w : World} {a : Ty 0} {h : Carriers w.types}
  {L : LogicLib w} {k : Codec w} {Q : Full w}

abbrev atType (w : World) (a : Ty 0) {n} : TyEnv n := fun _ => @Ty.denote _ w.types Fin.elim0 a

def mapped (m : Image L k Q) (z v : Closed w .bool) (f : Closed w (a.arr a)) : Closed w ((set a).arr (set a)) :=
  lem_app% (Term.global ⟨_, m.sym, fun _ => a⟩) [z,v,f]

def run (c : Checked .bounded h) (d : Closed w .bool) (n : Closed w .nat)
    (f : Closed w ((set a).arr (set a))) (x : Closed w (set a)) : Closed w (set a) :=
  lem_app% (Term.global ⟨_, c.program.sym, fun _ => a⟩) [d,n,f,x]

def saturate (c : Checked .unbounded h) (d : Closed w .bool)
    (f : Closed w ((set a).arr (set a))) (x : Closed w (set a)) : Closed w (set a) :=
  lem_app% (Term.global ⟨_, c.program.sym, fun _ => a⟩) [d,f,x]

def incl {s : Symbol w .subset} (i : Subset s) (d : Closed w .bool) (x y : Closed w (set a)) : Closed w .bool :=
  lem_app% (Term.global ⟨_, i.sym, fun _ => a⟩) [d,x,y]

/-- Repetitions and enumeration order are immaterial. Deduplicate
after each growth step to keep the witness small. -/
def grow {α} [DecidableEq α] (f : α → α) : Nat → List α → List α
  | 0, xs => xs
  | n+1, xs => let ys := grow f n xs; (ys.map f ++ ys).dedup

def Maps (h : Carriers w.types) (t : Closed w ((set a).arr (set a))) (F : Ground w a → Ground w a) : Prop :=
  Sets.Iteration.decoded h (atType w a) (value t) = (F '' ·)

variable {t} (p : Standard.Prepared t)

abbrev modulo : Numbers.Op (Numbers.Rational.types p.types) := ⟨"Num","natMod",binary,Nat.mod⟩

theorem lookup_modulo (ok : t = .hol ∨ t = .isabelle) :
    p.numbers.lookup (modulo p).key = some (modulo p) := by
  rcases ok with rfl | rfl <;> rfl

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
