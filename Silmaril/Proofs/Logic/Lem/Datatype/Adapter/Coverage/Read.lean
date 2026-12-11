module

public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Read

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Proofs
open Core
open Pattern (Bits Path Observations)
variable {D : TypeModel} (O : @Observations D) {n m : Nat}

private abbrev Decorated := Σ a : HOL.Pointed, Code a

private def named (c : TypeCtor) (ν : Fin c.numArity → Nat)
    (a : Fin c.arity → Decorated) : Decorated :=
  ⟨_, O.named c ν (fun i => (a i).1) (fun i => (a i).2)⟩

private def list (a : Decorated) : Decorated := ⟨listCarrier a.1, Bits.list a.2⟩
private def prod (a b : Decorated) : Decorated :=
  ⟨prodCarrier a.1 b.1, fun x => .prod (a.2 x.1) (b.2 x.2)⟩
private def arr (a b : Decorated) : Decorated := ⟨arrCarrier a.1 b.1, fun _ => .zero⟩

private theorem specialize (δ : TyEnv n) (σ : Fin m → Ty n) (t : Ty m) :
    (⟨_, @Pattern.observe D O n δ (t.subst σ)⟩ : Decorated) =
      ⟨_, read O (fun i => (σ i).denote δ) (fun i => @Pattern.observe D O n δ (σ i)) t⟩ := by
  induction t with
  | param | nat | bool => rfl
  | list _ ih => exact congrArg list ih
  | prod _ _ l r => exact congrArg₂ prod l r
  | arr _ _ l r => exact congrArg₂ arr l r
  | named c ν _ ih =>
    rw [Ty.subst, mappedArgs_eq]
    exact congrArg (named O c ν) (funext ih)

theorem read_subst (δ : TyEnv n) (σ : Fin m → Ty n) (t : Ty m)
    (x : Val δ (t.subst σ)) (y : Val (fun i => (σ i).denote δ) t) (same : HEq x y) :
    @Pattern.observe D O n δ (t.subst σ) x =
      read O (fun i => (σ i).denote δ) (fun i => @Pattern.observe D O n δ (σ i)) t y := by
  have op := (Sigma.mk.inj (specialize O δ σ t)).2
  exact congr_heq op same

private theorem list_read {k : Nat} {α : Type} {a b : α → Bits}
    (h : Same k a b) : Same k (Bits.list a) (Bits.list b) := by
  intro xs p hp
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    match p with
    | [] => rfl
    | true :: _ | [false] => rfl
    | false :: false :: p => exact h x p (by simp at hp; omega)
    | false :: true :: p => exact ih p (by simp at hp; omega)

theorem agree_read {Q : @Observations D} {k : Nat} (h : Agree k O Q)
    (δ : TyEnv n) (x y : Codes δ) (args : ∀ j, Same k (x j) (y j)) (t : Ty n) :
    Same k (read O δ x t) (read Q δ y t) := by
  induction t with
  | param j => exact args j
  | bool | nat | arr => exact fun _ _ _ => rfl
  | list _ ih => exact list_read ih
  | named c ν _ ih => exact h c ν _ _ _ ih
  | prod _ _ l r =>
    intro v p hp
    match p with
    | [] => rfl
    | false :: p => exact l _ _ (by simp at hp; omega)
    | true :: p => exact r _ _ (by simp at hp; omega)

end Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Proofs
