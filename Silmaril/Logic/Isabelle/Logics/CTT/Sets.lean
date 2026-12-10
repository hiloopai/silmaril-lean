module

public import Silmaril.Logic.Isabelle.Logics.CTT.Defs
public import Silmaril.Logic.TypeTheory.ExtensionalMLTT.Finite.Thms

@[expose] public section

/-! # Set semantics of the domain-annotated comparison calculus -/

namespace Silmaril.Logic.Isabelle.Logics.CTT.Sets

open Silmaril.Logic.TypeTheory.ExtensionalMLTT

universe u
noncomputable section
open Classical

abbrev Env := ℕ → ZFSet.{u}

def push (ρ : Env.{u}) (x : ZFSet.{u}) : Env.{u}
  | 0 => x
  | i + 1 => ρ i

def left (x : ZFSet.{u}) := SetSem.pair ∅ x

def right (x : ZFSet.{u}) := SetSem.pair SetSem.tt x

def sum (A B : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun x : Sum A B => Sum.elim (fun a => left a.1) (fun b => right b.1) x

def branch (p : ZFSet.{u}) (f g : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  if SetSem.fst p = ∅ then f (SetSem.snd p) else g (SetSem.snd p)

/-- All type expressions denote sets. Identity requires membership as
well as equality because EqE has no endpoint typing premises. -/
def eval {w : Bool} {k : Kind} (ρ : Env.{u}) : Expr w k → ZFSet.{u}
  | .var n => ρ n
  | .zero | .tt | .eq | .contr _ => ∅
  | .succ a => insert (eval ρ a) (eval ρ a)
  | .recN p a b =>
    SetSem.natrec (eval ρ a) (fun x y => eval (push (push ρ x) y) b) (eval ρ p)
  | .inl a => left (eval ρ a)
  | .inr b => right (eval ρ b)
  | .casesSum p c d => branch (eval ρ p) (fun x => eval (push ρ x) c) (fun x => eval (push ρ x) d)
  | .pair a b => SetSem.pair (eval ρ a) (eval ρ b)
  | .split p c => eval (push (push ρ (SetSem.fst (eval ρ p))) (SetSem.snd (eval ρ p))) c
  | .lam _ => ∅ -- Unreachable from annotated judgments.
  | .abs A b => SetSem.lam (eval ρ A) fun x => eval (push ρ x) b
  | .app f a => SetSem.app (eval ρ f) (eval ρ a)
  | .nat => ZFSet.omega
  | .empty => ∅
  | .unit => SetSem.tt
  | .plus A B => sum (eval ρ A) (eval ρ B)
  | .pi A B => SetSem.pi (eval ρ A) fun x => eval (push ρ x) B
  | .sigma A B => SetSem.sigma (eval ρ A) fun x => eval (push ρ x) B
  | .id A a b => SetSem.truth (eval ρ a = eval ρ b ∧ eval ρ a ∈ eval ρ A)

/-- Later declarations are interpreted at the values of the older ones. -/
def allowed : List (Ty true) → Env.{u} → Prop
  | [], _ => True
  | A :: Γ, ρ => allowed Γ (ρ ∘ Nat.succ) ∧ ρ 0 ∈ eval (ρ ∘ Nat.succ) A

def valid (Γ : List (Ty true)) (P : Env.{u} → Prop) : Prop :=
  ∀ ρ, allowed Γ ρ → P ρ

def sat (_ : Unit) : Judgment true → Prop
  | .form Γ _ => valid.{u} Γ fun _ => True
  | .eqtype Γ A B => valid.{u} Γ fun ρ => eval ρ A = eval ρ B
  | .elem Γ a A => valid.{u} Γ fun ρ => eval ρ a ∈ eval ρ A
  | .eqelem Γ a b A => valid.{u} Γ fun ρ => eval ρ a = eval ρ b ∧ eval ρ a ∈ eval ρ A
  | .reduce Γ a b => valid.{u} Γ fun ρ => eval ρ a = eval ρ b

end
end Silmaril.Logic.Isabelle.Logics.CTT.Sets
