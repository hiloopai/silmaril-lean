module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Lists

/-! # Curried numeric rows and dictionary-qualified iteration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding}
  {ps : List String} {a d : Ty ps.length}

def indexed (o : Signed.Plan w.frame s b) : Dispatch w [] o.ty :=
  single b o.rhs o.body

def tail (name : String) : {k : Iteration.Kind} → Iteration.Rows s b k →
    Iteration.Arms w.frag d a k → Dispatch w ps (.arr d (k.type a))
  | _, .unbounded rhs _, .unbounded u =>
    ⟨[row (ls := [name, Source.name b]) rhs u], fun δ v f dm => v (0 : Fin 1) (((emptyEnv δ).push (f dm)).push dm)⟩
  | _, .bounded p, .bounded z c =>
    ⟨[row (ls := [name, Source.name b]) (p.rhs (p.base ⟨0, by decide⟩)) z,
      row (ls := [name, Source.name b, p.pred]) (p.rhs p.step) c],
      fun δ v f dm (j : Nat) => match j with
        | 0 => v (0 : Fin 2) (((emptyEnv δ).push (f dm)).push dm) (0 : Nat)
        | j + 1 => v (1 : Fin 2) ((((emptyEnv δ).push (a := .nat) j).push (f dm)).push dm) (j+1)⟩

def iterate (o : Iteration.Plan w.frame s b) : Dispatch w o.ps o.slot.type :=
  tail o.slot.name o.rows o.arms

/-- Inverse of fixing the matched input. Other arguments remain
quantified, in their original positions. -/
def unpin {I : TypeModel} {δ : TyEnv 1} : (k : NatMatch.Kind) →
    (Nat → Val δ k.rest) → Val δ k.type
  | .repeat, g => g
  | .generate, g => fun f j => g j f
  | .square, g => fun m x y j => g j m x y

/-- Place the offset branch last. At a larger natural the pattern
binds the remainder, not the original matched parameter. -/
def numeric (x : String) : {k : NatMatch.Kind} → NatMatch.Split s b k →
    NatMatch.Arms w.frag k → Dispatch w [x] k.type
  | .repeat, p, e =>
    ⟨[row (ls := [Source.name b]) (p.rhs (p.base ⟨0, by decide⟩)) (e.base ⟨0, by decide⟩),
      row (ls := [Source.name b, p.pred]) (p.rhs p.step) e.step],
      fun δ v f => unpin .repeat fun
        | 0 => NatMatch.Kind.repeat.pin 0 (v (0 : Fin 2) ((emptyEnv δ).push f))
        | j+1 => NatMatch.Kind.repeat.pin (j+1) (v (1 : Fin 2) (((emptyEnv δ).push (a := .nat) j).push f))⟩
  | .generate, p, e =>
    ⟨[row (ls := [Source.name b]) (p.rhs (p.base ⟨0, by decide⟩)) (e.base ⟨0, by decide⟩),
      row (ls := [Source.name b, p.pred]) (p.rhs p.step) e.step],
      fun δ v f => unpin .generate fun
        | 0 => NatMatch.Kind.generate.pin 0 (v (0 : Fin 2) ((emptyEnv δ).push f))
        | j+1 => NatMatch.Kind.generate.pin (j+1) (v (1 : Fin 2) (((emptyEnv δ).push (a := .nat) j).push f))⟩
  | .square, p, e =>
    ⟨[row (ls := [Source.name b]) (p.rhs (p.base ⟨0, by decide⟩)) (e.base ⟨0, by decide⟩),
      row (ls := [Source.name b]) (p.rhs (p.base ⟨1, by decide⟩)) (e.base ⟨1, by decide⟩),
      row (ls := [Source.name b, p.pred]) (p.rhs p.step) e.step],
      fun δ v f => unpin .square fun
        | 0 => NatMatch.Kind.square.pin 0 (v (0 : Fin 3) ((emptyEnv δ).push f))
        | 1 => NatMatch.Kind.square.pin 1 (v (1 : Fin 3) ((emptyEnv δ).push f))
        | j+2 => NatMatch.Kind.square.pin (j+2) (v (2 : Fin 3) (((emptyEnv δ).push (a := .nat) j).push f))⟩

def natural (o : NatMatch.Plan w.frame s b) : Dispatch w [o.param] o.kind.type :=
  numeric o.param o.split o.arms

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
