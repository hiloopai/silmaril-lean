module

public import Silmaril.SSA.NativeEquations.Exits
public import Silmaril.SSA.NativeEquations.Continuous.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Basic.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sound.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Strict sequences of unit calls with optional divergence

Use Neel Krishnaswami's original action trees for both languages. The
opcode sum keeps the two declarations distinct even when P = E.
-/

@[expose] public section

namespace SSA.NativeEquations.Words

open Silmaril.Isotope.LetIter
open Silmaril.Isotope (BoundCtx)

variable (P E : Type)

/-- Both sets of instructions have endpoints 1 → 1. -/
abbrev sig : Sig where
  Base := Empty
  POp := P
  EOp := E
  psrc _ := .unit
  ptrg _ := .unit
  esrc _ := .unit
  etrg _ := .unit

/-- Native signatures use the disjoint union, with the same endpoints. -/
@[instance_reducible] def types : Silmaril.HasTy (P ⊕ E) (Silmaril.Ty Empty) :=
  ⟨fun _ => .unit, fun _ => .unit⟩

/-- Native test `false` selects exactly the left summand. -/
@[instance_reducible] def effects : Silmaril.HasEff (P ⊕ E) Bool := ⟨Sum.isRight⟩

attribute [local instance] types effects

abbrev U : Silmaril.Ty Empty := .unit

variable {P E}

/-- Erase pure calls, retaining order and multiplicity of requests. -/
def visible (fs : List (P ⊕ E)) : List (P ⊕ E) := fs.filter Sum.isRight

@[simp] theorem visible_left (p : P) (fs : List (P ⊕ E)) :
    visible (.inl p :: fs) = visible fs := rfl

@[simp] theorem visible_right (e : E) (fs : List (P ⊕ E)) :
    visible (.inr e :: fs) = .inr e :: visible fs := rfl

def call {Γ : Ctx (sig P E)} : P ⊕ E → Tm (sig P E) .imp Γ .unit
  | .inl p => .pop p .unit
  | .inr e => .eop e .unit

/-- Evaluate from head to tail, discarding each result. -/
def calls {Γ : Ctx (sig P E)} : List (P ⊕ E) → Tm (sig P E) .imp Γ .unit
  | [] => .unit
  | f :: fs => .let_ (call f) (calls fs)

/-- When `spin` is true, pass the final unit forever around a silent loop. -/
def source {Γ : Ctx (sig P E)} (fs : List (P ⊕ E)) (spin : Bool) : Tm (sig P E) .imp Γ .unit :=
  if spin then .iter (calls fs) (.inr (.var .z)) else calls fs

def nativeCalls {n : Nat} : List (P ⊕ E) → LocallyNameless.Tm Empty (P ⊕ E) n
  | [] => .unit
  | f :: fs => .let₁ (.op f .unit) (nativeCalls fs)

def native {n : Nat} (fs : List (P ⊕ E)) (spin : Bool) : LocallyNameless.Tm Empty (P ⊕ E) n :=
  if spin then .iter (nativeCalls fs) (.inr (.bv 0)) else nativeCalls fs

def callsTyped {n : Nat} (β : BoundCtx (Silmaril.Ty Empty) n) (fs : List (P ⊕ E)) :
    LocallyNameless.Derivation (P ⊕ E) .nil β (nativeCalls fs) U :=
  match fs with
  | [] => .unit
  | _ :: rest => .let₁ (.op .unit) (callsTyped (β.snoc U) rest)

def typed {n : Nat} (β : BoundCtx (Silmaril.Ty Empty) n) (fs : List (P ⊕ E)) (spin : Bool) :
    LocallyNameless.Derivation (P ⊕ E) .nil β (native fs spin) U :=
  match spin with
  | false => callsTyped β fs
  | true => .iter (callsTyped β fs) (.inr .bv)

/-- One possible reply per action. -/
abbrev Reply (F : Type) : F → Type := fun _ => Unit

/-- A finite path of actions ending in a return or silent divergence. -/
noncomputable def trace {F X : Type} (x : X) (spin : Bool) : List F → Tree (Reply F) X
  | [] => if spin then ⊥ else Tree.ret x
  | f :: fs => Tree.node f fun _ => trace x spin fs

variable (P E)

/-- Interpret pure calls by the unique function and effectful calls by
the corresponding node. Even a node with a divergent child is visible. -/
noncomputable def model : Interp (sig P E) (Tree.indexedElgotFreyd (Reply (P ⊕ E))) where
  base := Empty.elim
  pop _ := CategoryTheory.CategoryStruct.id _
  eop f := fun _ => Tree.node (.inr f) Tree.ret

abbrev D := Silmaril.Ty.denote (Empty.elim : Empty → Type)

noncomputable abbrev Computation (F : Type) := Continuous.Run (Tree.contMonad (Reply F))

/-- Native interpretation on the same trees. -/
noncomputable def instructions : Silmaril.Isotope.Semantics.InstructionModel D (P ⊕ E)
    (Computation (P ⊕ E)) where
  eval
    | .inl _, _ => Tree.ret ()
    | .inr e, _ => Tree.node (.inr e) Tree.ret

end SSA.NativeEquations.Words
