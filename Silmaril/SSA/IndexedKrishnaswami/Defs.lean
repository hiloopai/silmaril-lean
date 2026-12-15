module

public import Silmaril.SSA.IndexedProducts.Shapes
public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Syntax.Thms

/-!
# Ordered arities for Neel Krishnaswami's calculi

New definitions over the binary syntax of *ssa-v2*. Types and judgments in
the term grammar are in binary normal form. Each indexed node retains its
ordered family of operand types, even when its result type is a singleton.
-/

@[expose] public section

namespace SSA.Indexed

/-- Shared binary, unary/binary, indexed, and mixed presentations. -/
abbrev Dialect := Silmaril.SSA.IndexedProducts.Profile
abbrev Form := Silmaril.SSA.IndexedProducts.Spelling

variable {α : Type} {n : Nat}

/-- The two ordered slots of a binary connective. -/
abbrev two (a b : α) : Fin 2 → α := Fin.cases a (fun _ => b)

/-- Children over the two ordered slots. -/
abbrev both {P : α → Type} {a b : α} (x : P a) (y : P b) :
    (i : Fin 2) → P (two a b i) := Fin.cases x (fun _ => y)

/-- A connective in a binary type grammar. -/
structure Connective (α : Type) where
  empty : α
  join : α → α → α

namespace Connective

variable (c : Connective α)

/-- Unpadded right association. No administrative connective at arities one or two. -/
abbrev fold (A : Fin n → α) : α := Silmaril.SSA.IndexedProducts.fold c.empty c.join A

/-- Assemble a tuple, or assemble the arms of a case expression. -/
def pack {P : α → Type} (nil : P c.empty)
    (pair : ∀ {a b}, P a → P b → P (c.join a b)) :
    {n : Nat} → (A : Fin n → α) → ((i : Fin n) → P (A i)) → P (c.fold A)
  | 0, _, _ => nil
  | 1, _, x => x 0
  | _ + 2, A, x => pair (x 0) (pack nil pair (fun i => A i.succ) (fun i => x i.succ))

/-- Take the indicated component, following right edges before the final projection. -/
def pick {P : α → Type} (fst : ∀ {a b}, P (c.join a b) → P a)
    (snd : ∀ {a b}, P (c.join a b) → P b) :
    {n : Nat} → (A : Fin n → α) → (i : Fin n) → P (c.fold A) → P (A i)
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.cases id (fun j => Fin.elim0 j) i
  | _ + 2, A, i => Fin.cases fst (fun j x => pick fst snd (fun k => A k.succ) j (snd x)) i

/-- Insert a payload at exactly the indicated tag. -/
def tag {P : α → Type} (inl : ∀ {a b}, P a → P (c.join a b))
    (inr : ∀ {a b}, P b → P (c.join a b)) :
    {n : Nat} → (A : Fin n → α) → (i : Fin n) → P (A i) → P (c.fold A)
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.cases id (fun j => Fin.elim0 j) i
  | _ + 2, A, i => Fin.cases inl (fun j x => inr (tag inl inr (fun k => A k.succ) j x)) i

/-- Compile a switch. Only nested splits require an intermediate binder.
The singleton handler must still consume the scrutinee. -/
def switch {P Q : α → Type} {R : Type}
    (abort : P c.empty → R) (letOne : ∀ {a}, P a → Q a → R)
    (split : ∀ {a b}, P (c.join a b) → Q a → Q b → R)
    (impossible : Q c.empty) (arms : ∀ {a b}, Q a → Q b → Q (c.join a b)) :
    {n : Nat} → (A : Fin n → α) → P (c.fold A) → ((i : Fin n) → Q (A i)) → R
  | 0, _, v, _ => abort v
  | 1, _, v, k => letOne v (k 0)
  | _ + 2, A, v, k =>
      split v (k 0) (c.pack impossible arms (fun i => A i.succ) (fun i => k i.succ))

end Connective

variable {B : Type}

abbrev product : Connective (Ty B) := ⟨.unit, .prod⟩
abbrev sum : Connective (Ty B) := ⟨.zero, .sum⟩
abbrev labels : Connective (LTy B) := ⟨.top, .prod⟩

namespace EEC

abbrev product : Connective (SSA.EEC.VTy B) := ⟨.unit, .prod⟩
abbrev sum : Connective (SSA.EEC.VTy B) := ⟨.zero, .sum⟩
abbrev withs : Connective (SSA.EEC.CTy B) := ⟨.top, .with_⟩
abbrev oplus : Connective (SSA.EEC.CTy B) := ⟨.empty, .oplus⟩
abbrev labels : Connective (SSA.EEC.LTy B) := ⟨.top, .with_⟩
abbrev returns : Connective (SSA.EEC.RTy B) := ⟨.empty, .oplus⟩

end EEC
end SSA.Indexed
