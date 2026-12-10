module

public import Silmaril.Logic.Lem.Numeric.Defs
public import Silmaril.Logic.Lem.Pattern.Vector.Defs

/-! # The initial Lem bit and vector types and their specialized Core operations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Numeric

abbrev vectorHead : Core.TypeCtor := ⟨[], "vector", 1, 1⟩
abbrev bitHead : Core.TypeCtor := ⟨[], "bit", 0, 0⟩

variable {k n : Nat}

abbrev Ty.vector (a : Ty n k) (w : Core.NumExpr k) : Ty n k :=
  .named vectorHead (fun _ => w) (fun _ => a)

abbrev Ty.bit : Ty n k := .named bitHead (fun _ => .lit 0) (fun _ => .bool)

def Ty.vector? : Ty n k → Option (Ty n k × Core.NumExpr k)
  | .named c ws as =>
      if h : vectorHead = c then some (as (h ▸ (0 : Fin 1)), ws (h ▸ (0 : Fin 1)))
      else none
  | _ => none

namespace Vector

open Core (TypeModel Fragment Model Term Hom)

abbrev vec (a : Core.Ty n) (w : Nat) : Core.Ty n :=
  .named vectorHead (fun _ => w) (fun _ => a)

abbrev bit : Core.Ty n := .named bitHead (fun _ => 0) (fun _ => .bool)

def meaning : vectorHead.Meaning := fun sizes args =>
  ⟨Fin (sizes 0) → (args 0).carrier, fun _ => (args 0).point⟩

/-- Extend a caller's interpretation at just the two built-in heads. -/
@[instance_reducible] def types (T : TypeModel) : TypeModel :=
  (T.bind bitHead (fun _ _ => ⟨Bool, false⟩)).bind vectorHead meaning

inductive Sym : Core.Scheme → Type where
  | bitLit (b : Bool) : Sym ⟨0, bit⟩
  | empty : Sym ⟨1, vec (.param 0) 0⟩
  | cons (w : Nat) : Sym ⟨1, .arr (.param 0) (.arr (vec (.param 0) w) (vec (.param 0) (w+1)))⟩
  | get (w : Nat) (i : Fin w) : Sym ⟨1, .arr (vec (.param 0) w) (.param 0)⟩
  | sub (w start count : Nat) (fits : start + count ≤ w) :
      Sym ⟨1, .arr (vec (.param 0) w) (vec (.param 0) count)⟩

def fragment : Fragment := ⟨Sym⟩

def model (T : TypeModel) : @Model (types T) fragment
  | _, .bitLit b, _ => b
  | _, .empty, _ => Fin.elim0
  | _, .cons _, _ => fun x xs => Fin.cases x xs
  | _, .get _ i, _ => fun xs => xs i
  | _, .sub _ start count fits, _ => fun xs i => xs (Pattern.sliceIndex start count fits i)

variable {d : Nat} {Γ : Core.Ctx n d} {F : Fragment}

def bitLit (b : Bool) : Term fragment Γ bit :=
  .global ⟨_, Sym.bitLit b, Fin.elim0⟩

def empty (a : Core.Ty n) : Term fragment Γ (vec a 0) :=
  .global ⟨_, Sym.empty, fun _ => a⟩

def cons (a : Core.Ty n) (w : Nat) :
    Term fragment Γ (.arr a (.arr (vec a w) (vec a (w+1)))) :=
  .global ⟨_, Sym.cons w, fun _ => a⟩

def get (a : Core.Ty n) (w : Nat) (i : Fin w) : Term fragment Γ (.arr (vec a w) a) :=
  .global ⟨_, Sym.get w i, fun _ => a⟩

def sub (a : Core.Ty n) (w start count : Nat) (fits : start + count ≤ w) :
    Term fragment Γ (.arr (vec a w) (vec a count)) :=
  .global ⟨_, Sym.sub w start count fits, fun _ => a⟩

/-- Construct literal elements in source order, including the unique empty vector. -/
def build (f : Hom fragment F) (a : Core.Ty n) :
    (w : Nat) → (Fin w → Term F Γ a) → Term F Γ (vec a w)
  | 0, _ => (empty a).map f
  | w+1, ts => .app (.app ((cons a w).map f) (ts 0)) (build f a w (fun i => ts i.succ))

end Vector
end Silmaril.Logic.Lem.Numeric
