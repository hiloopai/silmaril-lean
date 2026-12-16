module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Thms
public import Silmaril.SSA.MLIR.SCF.IfWhile.Thms
public import Silmaril.SSA.RVSDG.NestedTheta.ExplicitRuntime.Splice.Thms

/-!
# Capturing MLIR regions and ordered grouped code

Closure conversion for native `SCF.IfWhile.Program`. The generated blocks
are inputs to the existing compiler into Neel Krishnaswami's λ_iter.
See `NOTICES/KrishnaswamiSSA` for the pinned source.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures

open Silmaril.MLIR
open Silmaril.MLIR.Arith (Width Var)
open Silmaril.SSA.RVSDG (Dialect Port Origin)
open Silmaril.SSA.RVSDG.OrderedRuntime.Structured (newestIndex newestPort)
open Silmaril.SSA.RVSDG.NestedTheta.ExplicitRuntime.Splice (weaken)
open Silmaril.SSA.RVSDG.MLIR.Graph

/-- An unsigned word has exactly this many bit patterns. Only i1
is branched on. Converting it to a selector costs no primitive call. -/
def slot (w : Width) : Feedback.PortSort Empty := .control (2 ^ w.val)

def row (Γ : List Width) : Row Empty := Γ.map slot

/-- One request per native operation binding. Structural control and
copying captures do not introduce synthetic effects. -/
inductive Instr (O : Pure.OpSignature) : Dialect Empty PUnit where
  | call {Γ : List Width} {w : Width} (f : O Γ w) : Instr O (row Γ) (row [w])

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ Δ : List Width} {w : Width}

def pack : {Γ : List Width} → Arith.Env Γ → Data M (row Γ)
  | [], .nil => .nil
  | _ :: _, .cons x xs => .cons ⟨x.toFin⟩ (pack xs)

def decodeWords (value : Empty → Type) : (Γ : List Width) →
    Silmaril.SSA.RVSDG.Tuple (Silmaril.SSA.RVSDG.OrderedRuntime.Structured.Values value) (row Γ) → Arith.Env Γ
  | [], .nil => .nil
  | _ :: Γ, .cons x xs => .cons (BitVec.ofFin x.down) (decodeWords value Γ xs)

def unpack (Γ : List Width) (xs : Data M (row Γ)) : Arith.Env Γ := decodeWords M.value Γ xs

def input (xs : Arith.Env Γ) : Env M [row Γ] := (pack M xs, .unit)

/-- References from a newest-first source context into the grouped
scope, where new bindings are appended. -/
abbrev Layout (g : Scope Empty) (Γ : List Width) :=
  ∀ {w}, Var Γ w → Origin [] g (slot w)

namespace Layout

variable {g : Scope Empty}

def port : {Γ : List Width} → {w : Width} → Var Γ w → Port (row Γ) (slot w)
  | _, _, .here => .head
  | _, _, .there x => .tail (port x)

def first (Γ : List Width) : Layout [row Γ] Γ := fun x => .output 0 (port x)

def last (g : Scope Empty) (Γ : List Width) : Layout (g ++ [row Γ]) Γ :=
  fun x => .output (newestIndex (row Γ) g) (newestPort (port x) g)

def older (ρ : Layout g Γ) (Δ : List Width) : Layout (g ++ [row Δ]) Γ :=
  fun x => weaken (row Δ) (ρ x)

def push (ρ : Layout g Γ) (w : Width) : Layout (g ++ [row [w]]) (w :: Γ)
  | _, .here => last g [w] .here
  | _, .there x => older ρ [w] x

def pick (ρ : Layout g Γ) : {Δ : List Width} → Pure.Operands Γ Δ → Feedback.Operands g (row Δ)
  | _, .nil => .nil
  | _, .cons x xs => .cons (ρ x) (pick ρ xs)

def all {Γ : List Width} (ρ : Layout g Γ) : Feedback.Operands g (row Γ) :=
  match Γ with
  | [] => .nil
  | _ :: _ => .cons (ρ .here) (all (fun x => ρ (.there x)))

def append {Γ : List Width} (ρ : Layout g Γ) (σ : Layout g Δ) : Layout g (Γ ++ Δ) :=
  match Γ with
  | [] => σ
  | _ :: _ => fun
    | .here => ρ .here
    | .there x => append (fun y => ρ (.there y)) σ x

/-- Read the original suffix below an arbitrary prefix of binders. -/
def suffix (Γ : List Width) (ρ : Layout g (Γ ++ Δ)) : Layout g Δ :=
  match Γ with
  | [] => ρ
  | _ :: Γ => suffix Γ (fun x => ρ (.there x))

def front (Γ : List Width) (ρ : Layout g (Γ ++ Δ)) : Layout g Γ :=
  match Γ with
  | [] => fun x => nomatch x
  | _ :: Γ => fun
    | .here => ρ .here
    | .there x => front Γ (fun y => ρ (.there y)) x

def select {Δ : List Width} (ρ : Layout g Γ) (xs : Pure.Operands Γ Δ) : Layout g Δ :=
  match xs with
  | .nil => fun x => nomatch x
  | .cons x xs => fun
    | .here => ρ x
    | .there y => select ρ xs y

end Layout
end Silmaril.MLIRSSA.Ordered.Loops.Captures
