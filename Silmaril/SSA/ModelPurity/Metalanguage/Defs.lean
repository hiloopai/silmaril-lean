module

public import Silmaril.SSA.Krishnaswami.Cat.MonadFreyd.Thms

/-!
# The computational metalanguage with finite sums

In *SSA v2*, `notes/proofs.md` §§0.4, 1 and 10, Neel Krishnaswami uses
Moggi's do-notation in a distributive category. This is a new syntax and
interpretation for that equational reasoning. The categorical operations
come from Krishnaswami's pinned development. See the accompanying README.
-/

@[expose] public section

universe u v a b

namespace Silmaril.SSA.ModelPurity.Metalanguage

/-- First-order types. Computation types can occur anywhere, including inside other computations. -/
inductive Ty (Base : Type a) where
  | base : Base → Ty Base
  | unit
  | prod : Ty Base → Ty Base → Ty Base
  | zero
  | sum : Ty Base → Ty Base → Ty Base
  | comp : Ty Base → Ty Base

/-- A primitive may have any domain and codomain, including a computation type. -/
structure Sig where
  Base : Type a
  Op : Ty Base → Ty Base → Type b

/-- A term in context `Γ` with result type `A`. Contexts are products.
`seq u t` substitutes `u` for the whole context of `t`.
Only `bind` takes the result of a computation into the context. -/
inductive Tm (S : Sig.{a, b}) : Ty S.Base → Ty S.Base → Type (max a b) where
  | op {Γ A} : S.Op Γ A → Tm S Γ A
  | id {Γ} : Tm S Γ Γ
  | seq {Γ Δ A} : Tm S Γ Δ → Tm S Δ A → Tm S Γ A
  | unit {Γ} : Tm S Γ .unit
  | fst {Γ A} : Tm S (.prod Γ A) Γ
  | snd {Γ A} : Tm S (.prod Γ A) A
  | pair {Γ A B} : Tm S Γ A → Tm S Γ B → Tm S Γ (.prod A B)
  | abort {Γ C} : Tm S (.prod Γ .zero) C
  | inl {A B} : Tm S A (.sum A B)
  | inr {A B} : Tm S B (.sum A B)
  | branches {Γ A B C} : Tm S (.prod Γ A) C → Tm S (.prod Γ B) C → Tm S (.prod Γ (.sum A B)) C
  | ret {Γ A} : Tm S Γ A → Tm S Γ (.comp A)
  | bind {Γ A B} : Tm S Γ (.comp A) → Tm S (.prod Γ A) (.comp B) → Tm S Γ (.comp B)

variable {S : Sig}

namespace Tm

variable {Γ Δ A B C : Ty S.Base}

/-- Substitute below a binder, leaving its variable alone. -/
def keep (u : Tm S Γ Δ) (A : Ty S.Base) : Tm S (.prod Γ A) (.prod Δ A) :=
  .pair (.seq .fst u) .snd

/-- Act on the last variable in a context. -/
def mapLast (Γ : Ty S.Base) (v : Tm S A B) : Tm S (.prod Γ A) (.prod Γ B) :=
  .pair .fst (.seq .snd v)

/-- Case analysis with an arbitrary scrutinee in the current context. -/
def split (s : Tm S Γ (.sum A B)) (l : Tm S (.prod Γ A) C)
    (r : Tm S (.prod Γ B) C) : Tm S Γ C :=
  .seq (.pair .id s) (.branches l r)

/-- Sequence with a continuation that uses only the value just bound. -/
def kleisli (f : Tm S Γ (.comp A)) (g : Tm S A (.comp B)) : Tm S Γ (.comp B) :=
  .bind f (.seq .snd g)

/-- Apply a map to a computation's result. -/
def map (f : Tm S A B) : Tm S (.comp A) (.comp B) :=
  .kleisli .id (.ret f)

/-- Sequence the two layers of a nested computation. -/
def join (A : Ty S.Base) : Tm S (.comp (.comp A)) (.comp A) :=
  .kleisli .id .id

/-- Retain a parameter while running a computation on the second component. -/
def carry (Γ : Ty S.Base) (f : Tm S A (.comp B)) : Tm S (.prod Γ A) (.comp (.prod Γ B)) :=
  .bind (.seq .snd f) (.ret (.keep .fst B))

/-- Pair a parameter with the result of an input computation. -/
def strength (Γ A : Ty S.Base) : Tm S (.prod Γ (.comp A)) (.comp (.prod Γ A)) :=
  .carry Γ .id

end Tm

/-- Generating equations, for example equations on the primitives of a signature. -/
abbrev Equations (S : Sig) := ∀ {Γ A}, Tm S Γ A → Tm S Γ A → Prop

/-- The equational calculus. Sum and zero elimination are stable under an arbitrary
context. In associativity, the last continuation cannot see the intermediate variable. -/
inductive Derives (H : Equations S) : Equations S where
  | hyp {Γ A} {f g : Tm S Γ A} : H f g → Derives H f g
  | refl {Γ A} (f : Tm S Γ A) : Derives H f f
  | symm {Γ A} {f g : Tm S Γ A} : Derives H f g → Derives H g f
  | trans {Γ A} {f g h : Tm S Γ A} : Derives H f g → Derives H g h → Derives H f h
  | seq {Γ Δ A} {u u' : Tm S Γ Δ} {f f' : Tm S Δ A} :
      Derives H u u' → Derives H f f' → Derives H (.seq u f) (.seq u' f')
  | pair {Γ A B} {f f' : Tm S Γ A} {g g' : Tm S Γ B} :
      Derives H f f' → Derives H g g' → Derives H (.pair f g) (.pair f' g')
  | branches {Γ A B C} {f f' : Tm S (.prod Γ A) C} {g g' : Tm S (.prod Γ B) C} :
      Derives H f f' → Derives H g g' → Derives H (.branches f g) (.branches f' g')
  | ret {Γ A} {f f' : Tm S Γ A} : Derives H f f' → Derives H (.ret f) (.ret f')
  | bind {Γ A B} {f f' : Tm S Γ (.comp A)} {g g' : Tm S (.prod Γ A) (.comp B)} :
      Derives H f f' → Derives H g g' → Derives H (.bind f g) (.bind f' g')
  | id_seq {Γ A} (f : Tm S Γ A) : Derives H (.seq .id f) f
  | seq_id {Γ A} (f : Tm S Γ A) : Derives H (.seq f .id) f
  | seq_assoc {Γ Δ A B} (u : Tm S Γ Δ) (f : Tm S Δ A) (g : Tm S A B) :
      Derives H (.seq (.seq u f) g) (.seq u (.seq f g))
  | unit_eta {Γ} (f : Tm S Γ .unit) : Derives H f .unit
  | pair_fst {Γ A B} (f : Tm S Γ A) (g : Tm S Γ B) : Derives H (.seq (.pair f g) .fst) f
  | pair_snd {Γ A B} (f : Tm S Γ A) (g : Tm S Γ B) : Derives H (.seq (.pair f g) .snd) g
  | pair_eta {Γ A B} (f : Tm S Γ (.prod A B)) : Derives H (.pair (.seq f .fst) (.seq f .snd)) f
  | zero_eta {Γ C} (f : Tm S (.prod Γ .zero) C) : Derives H f .abort
  | inl_branches {Γ A B C} (l : Tm S (.prod Γ A) C) (r : Tm S (.prod Γ B) C) :
      Derives H (.seq (.mapLast Γ .inl) (.branches l r)) l
  | inr_branches {Γ A B C} (l : Tm S (.prod Γ A) C) (r : Tm S (.prod Γ B) C) :
      Derives H (.seq (.mapLast Γ .inr) (.branches l r)) r
  | sum_eta {Γ A B C} (f : Tm S (.prod Γ (.sum A B)) C) :
      Derives H (.branches (.seq (.mapLast Γ .inl) f) (.seq (.mapLast Γ .inr) f)) f
  | seq_ret {Γ Δ A} (u : Tm S Γ Δ) (f : Tm S Δ A) :
      Derives H (.seq u (.ret f)) (.ret (.seq u f))
  | seq_bind {Γ Δ A B} (u : Tm S Γ Δ) (f : Tm S Δ (.comp A)) (g : Tm S (.prod Δ A) (.comp B)) :
      Derives H (.seq u (.bind f g)) (.bind (.seq u f) (.seq (u.keep A) g))
  | ret_bind {Γ A B} (v : Tm S Γ A) (g : Tm S (.prod Γ A) (.comp B)) :
      Derives H (.bind (.ret v) g) (.seq (.pair .id v) g)
  | bind_ret {Γ A} (f : Tm S Γ (.comp A)) : Derives H (.bind f (.ret .snd)) f
  | bind_assoc {Γ A B C} (f : Tm S Γ (.comp A)) (g : Tm S (.prod Γ A) (.comp B))
      (h : Tm S (.prod Γ B) (.comp C)) :
      Derives H (.bind (.bind f g) h) (.bind f (.bind g (.seq (.keep .fst B) h)))

variable {Γ Δ A B C : Ty S.Base}

/-- Derivability without any extra equations. -/
abbrev Eqv (f g : Tm S Γ A) : Prop := Derives (fun _ _ => False) f g

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {T : StrongMonad V}

/-- The type interpretation, including the action of the monad on objects. -/
def Ty.obj {Base : Type a} (T : StrongMonad V) (b : Base → V) : Ty Base → V
  | .base X => b X
  | .unit => 𝟙_ V
  | .prod X Y => Ty.obj T b X ⊗ Ty.obj T b Y
  | .zero => 𝟘_ V
  | .sum X Y => Ty.obj T b X ⊕ₒ Ty.obj T b Y
  | .comp X => T.obj (Ty.obj T b X)

/-- An interpretation chooses only the objects for the base types and the maps for
the primitive operations. -/
structure Interp (S : Sig) (T : StrongMonad V) where
  base : S.Base → V
  op {X Y : Ty S.Base} : S.Op X Y → (Ty.obj T base X ⟶ Ty.obj T base Y)

namespace Interp

variable (I : Interp S T)

/-- Interpret a type or context. -/
abbrev obj (A : Ty S.Base) : V := Ty.obj T I.base A

/-- Interpret a term as a base morphism. A term of type `comp A` lands in
`T.obj (I.obj A)`. Bind carries the old context using the given strength. -/
def eval : {Γ A : Ty S.Base} → Tm S Γ A → (I.obj Γ ⟶ I.obj A)
  | _, _, .op f => I.op f
  | _, _, .id => 𝟙 _
  | _, _, .seq u f => eval u ≫ eval f
  | _, _, .unit => toUnit _
  | _, _, .fst => fst _ _
  | _, _, .snd => snd _ _
  | _, _, .pair f g => lift (eval f) (eval g)
  | _, _, .abort => Distributive.abort
  | _, _, .inl => Distributive.inl _ _
  | _, _, .inr => Distributive.inr _ _
  | _, _, .branches l r => Distributive.case (eval l) (eval r)
  | _, _, .ret f => T.ret (eval f)
  | _, _, .bind f g => T.bind (eval f) (eval g)

/-- All generating equations hold in this interpretation. -/
def Validates (H : Equations S) : Prop :=
  ∀ {Γ A} {f g : Tm S Γ A}, H f g → I.eval f = I.eval g

end Interp

end Silmaril.SSA.ModelPurity.Metalanguage
