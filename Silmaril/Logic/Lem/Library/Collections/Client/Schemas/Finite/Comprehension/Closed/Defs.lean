module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases.Thms

/-! # Finite operands of the saved comprehension functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
open Core Elaboration Literals Equations Enumeration
variable {w : World} {a : Ty 0} {d : Nat} {Γ : Ctx 0 d}

abbrev Ground (w : World) (a : Ty 0) := @Val 0 w.types Fin.elim0 a
abbrev Terms (w : World) (Γ : Ctx 0 d) (a : Ty 0) := List (Term w.frag Γ a)
abbrev unary := Ty.nat.arr (.nat : Ty 0)
abbrev binary := Ty.nat.arr unary
abbrev setFn := Ty.nat.arr (set (.nat : Ty 0))
abbrev inputs : Ctx 0 1 := Ctx.push Fin.elim0 .nat

def box (L : LogicLib w) (k : Codec w) (test : Test w a) (xs : Terms w Γ a) : Term w.frag Γ (set a) :=
  letI := w.types
  .app k.write (if xs.isEmpty then .lam (.bool false) else L.setLiteral test xs)

def Members (h : Carriers w.types) (s : Closed w (set a)) (xs : List (Ground w a)) : Prop :=
  h.elts Fin.elim0 a (value s) = {x | x ∈ xs}

def Fibers (h : Carriers w.types) (f : Closed w setFn) (F : Nat → List Nat) : Prop :=
  ∀ i : Nat, h.elts nums Var (value f i) = {y | y ∈ F i}

def Unions (h : Carriers w.types) (xs : List (SetTerm w)) (ys : List Nat) : Prop :=
  ∀ n : Nat, (∃ x ∈ xs, n ∈ h.elts nums Var (value x)) ↔ n ∈ ys

def sectionAt (op : Closed w binary) (x : Closed w .nat) (flip : Bool) : Closed w unary :=
  lem_app% (.lam (.lam (.lam (if flip then lem_app% (Term.var 2) [.var 1, .var 0]
    else lem_app% (Term.var 2) [.var 0, .var 1])))) [op, x]

def sectionValue (f : Nat → Nat → Nat) (x : Nat) (flip : Bool) : Nat → Nat :=
  if flip then f x else fun y => f y x

variable {L : LogicLib w} {k : Codec w} {Q : Full w}

def bigApp (u : Big L k Q) (z : Closed w .bool) (s : Closed w (set (set .nat))) : SetTerm w :=
  lem_app% (Term.global ⟨_, u.sym, fun _ => .nat⟩) [z,s]

def mapApp (u : Image L k Q) (z v : Closed w .bool) (f : Closed w unary) (s : SetTerm w) : SetTerm w :=
  lem_app% (Term.global ⟨_, u.sym, fun _ => .nat⟩) [z,v,f,s]

def bindApp {u : Big L k Q} {m : Image L k Q} {arg : Term w.frag bindCtx .bool}
    (r : Bind L k Q u m arg) (z v : Closed w .bool) (f : Closed w setFn) (s : SetTerm w) : SetTerm w :=
  lem_app% (Term.global ⟨_, r.sym, fun _ => .nat⟩) [z,v,f,s]

def sigmaApp (u : Sigma L k Q) (z v : Closed w .bool) (s : SetTerm w) (f : Closed w setFn) :
    Closed w (set (.prod .nat .nat)) :=
  lem_app% (Term.global ⟨_, u.sym, fun _ => .nat⟩) [z,v,s,f]

def crossApp (u : Cross L k Q) (z v : Closed w .bool) (s : SetTerm w) (y : Closed w (set a)) :
    Closed w (set (.prod .nat a)) :=
  lem_app% (Term.global ⟨_, u.sym, args₂ .nat a⟩) [z,v,s,y]

def outputs {α : Type} (xs : List Nat) (F : Nat → List α) : List (Nat × α) :=
  xs.flatMap fun x => (F x).map (x, ·)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
