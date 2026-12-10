module

public import Silmaril.Logic.Lem.Core.Defs

/-!
# Two independently usable fragments

These shallow models fix the intended behavior of their symbols. Other
models of the same schemes need not implement the datatype laws.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Core

variable {n d : Nat} {Γ : Ctx n d}

def args₂ (a b : Ty n) : Fin 2 → Ty n := Fin.cases a (fun _ => b)

namespace Data

inductive Sym : Scheme → Type where
  | numeral (k : Nat) : Sym ⟨0, .nat⟩
  | succ : Sym ⟨0, .arr .nat .nat⟩
  | cond : Sym ⟨1, .arr .bool (.arr (.param 0) (.arr (.param 0) (.param 0)))⟩
  | pair : Sym ⟨2, .arr (.param 0) (.arr (.param 1) (.prod (.param 0) (.param 1)))⟩
  | fst : Sym ⟨2, .arr (.prod (.param 0) (.param 1)) (.param 0)⟩
  | snd : Sym ⟨2, .arr (.prod (.param 0) (.param 1)) (.param 1)⟩

def fragment : Fragment := ⟨Sym⟩

def model [TypeModel] : Model fragment
  | _, .numeral k, _ => k
  | _, .succ, _ => Nat.succ
  | _, .cond, _ => fun (b : Bool) x y => if b then x else y
  | _, .pair, _ => Prod.mk
  | _, .fst, _ => Prod.fst
  | _, .snd, _ => Prod.snd

def numeral (k : Nat) : Term fragment Γ .nat := .global ⟨_, Sym.numeral k, Fin.elim0⟩

def succ : Term fragment Γ (.arr .nat .nat) := .global ⟨_, Sym.succ, Fin.elim0⟩

def cond (a : Ty n) : Term fragment Γ (.arr .bool (.arr a (.arr a a))) :=
  .global ⟨_, Sym.cond, fun _ => a⟩

def pair (a b : Ty n) : Term fragment Γ (.arr a (.arr b (.prod a b))) :=
  .global ⟨_, Sym.pair, args₂ a b⟩

def fst (a b : Ty n) : Term fragment Γ (.arr (.prod a b) a) :=
  .global ⟨_, Sym.fst, args₂ a b⟩

def snd (a b : Ty n) : Term fragment Γ (.arr (.prod a b) b) :=
  .global ⟨_, Sym.snd, args₂ a b⟩

end Data

namespace Lists

def foldTy (a b : Ty n) : Ty n := .arr (.arr a (.arr b b)) (.arr b (.arr (.list a) b))

inductive Sym : Scheme → Type where
  | nil : Sym ⟨1, .list (.param 0)⟩
  | cons : Sym ⟨1, .arr (.param 0) (.arr (.list (.param 0)) (.list (.param 0)))⟩
  | foldr : Sym ⟨2, foldTy (.param 0) (.param 1)⟩

def fragment : Fragment := ⟨Sym⟩

def model [TypeModel] : Model fragment
  | _, .nil, _ => []
  | _, .cons, _ => List.cons
  | _, .foldr, _ => List.foldr

def nil (a : Ty n) : Term fragment Γ (.list a) := .global ⟨_, Sym.nil, fun _ => a⟩

def cons (a : Ty n) : Term fragment Γ (.arr a (.arr (.list a) (.list a))) :=
  .global ⟨_, Sym.cons, fun _ => a⟩

def foldr (a b : Ty n) : Term fragment Γ (foldTy a b) :=
  .global ⟨_, Sym.foldr, args₂ a b⟩

end Lists

end Silmaril.Logic.Lem.Core
