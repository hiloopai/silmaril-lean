module

public import Silmaril.Calculi.Forth.Effects.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Defs

/-! # From positional λSSA to Forth with structured dictionary names -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)

variable {α Φ W : Type}

/-- The frame contains only local bindings. Free slots beyond the frame
are supplied by a read-only input environment. -/
inductive Cell (α : Type) where
  | val (x : Value α)
  | jump (label : Nat) (arg : Value α)
  | frame (locals : List (Value α))
  | flag (b : Bool)
  deriving Repr, DecidableEq

def context (input : Env α) : List (Value α) → Env α
  | [] => input
  | x :: vs => extend (context input vs) x

/-- Structural stack operations. None can call a word or change the world. -/
inductive Stack where
  | read (i : Nat) | swap | pair | inl | inr | bind | bindPair | split | restore
  | tag (i : Nat) | probe | localExit (arity : Nat) | abort
  deriving Repr, DecidableEq

inductive Prim (Φ : Type) where
  | stack (op : Stack)
  | invoke (op : Φ)
  deriving Repr, DecidableEq

/-- Finite structured names contain target code only. Looking up a loop
name generates a back edge to the same name. -/
inductive Name (α Φ : Type) where
  | block (body : List (Word (Cell α) (Name α Φ) (Prim Φ)))
  | loop (arity : Nat) (router : List (Word (Cell α) (Name α Φ) (Prim Φ)))
  deriving Repr

abbrev Program (α Φ : Type) := Code (Cell α) (Name α Φ) (Prim Φ)
abbrev Store (α W : Type) := Effects.Store (Cell α) W
abbrev Spec (α Φ W : Type) := Effects.PrimSpec (Cell α) (Prim Φ) W
abbrev Instr (α Φ W : Type) := Φ → Value α → W → Value α → W → Prop
abbrev Op (α Φ W : Type) := Φ → Value α → W → Option (Value α × W)

def Stack.apply (input : Env α) : Stack → List (Cell α) → Option (List (Cell α))
  | .read i, .frame vs :: xs => some (.val (context input vs i) :: .frame vs :: xs)
  | .swap, x :: y :: xs => some (y :: x :: xs)
  | .pair, .val b :: .frame vs :: .val a :: xs => some (.val (.pair a b) :: .frame vs :: xs)
  | .inl, .val a :: xs => some (.val (.inl a) :: xs)
  | .inr, .val a :: xs => some (.val (.inr a) :: xs)
  | .bind, .val a :: .frame vs :: xs => some (.frame (a :: vs) :: .frame vs :: xs)
  | .bindPair, .val (.pair a b) :: .frame vs :: xs => some (.frame (b :: a :: vs) :: .frame vs :: xs)
  | .split, .val (.inl a) :: .frame vs :: xs => some (.flag true :: .frame (a :: vs) :: .frame vs :: xs)
  | .split, .val (.inr a) :: .frame vs :: xs => some (.flag false :: .frame (a :: vs) :: .frame vs :: xs)
  | .restore, x :: .frame _ :: xs => some (x :: xs)
  | .tag i, .val a :: xs => some (.jump i a :: xs)
  | .probe, .jump 0 a :: xs => some (.flag true :: .val a :: xs)
  | .probe, .jump (k + 1) a :: xs => some (.flag false :: .jump k a :: xs)
  | .localExit n, .jump k a :: xs =>
      if k < n then some (.flag true :: .jump k a :: xs)
      else some (.flag false :: .jump (k - n) a :: xs)
  | _, _ => none

def structural (input : Env α) (p : Stack) (st : Store α W) : Effects.Reply (Cell α) W :=
  match p.apply input st.stack with
  | some xs => .ok ⟨xs, st.world⟩
  | none => .error .invalidOperand st

/-- Undefined source calls have no replies in the relational model. -/
def spec (input : Env α) (instr : Instr α Φ W) : Spec α Φ W
  | .stack p, st, r => structural input p st = r
  | .invoke f, ⟨.val x :: xs, s⟩, r =>
      ∃ y t, instr f x s y t ∧ r = .ok ⟨.val y :: xs, t⟩
  | .invoke _, st, r => r = .error .invalidOperand st

/-- Executable interpretation. Undefined operations report a fault. -/
def handler (input : Env α) (op : Op α Φ W) : Effects.Handler (Cell α) (Prim Φ) W
  | .stack p, st => structural input p st
  | .invoke f, ⟨.val x :: xs, s⟩ =>
      match op f x s with
      | some (y, t) => .ok ⟨.val y :: xs, t⟩
      | none => .error .invalidOperand ⟨.val x :: xs, s⟩
  | .invoke _, st => .error .invalidOperand st

/-- Agreement on successful replies only. -/
def Exact (rel : Spec α Φ W) (input : Env α) (instr : Instr α Φ W) : Prop :=
  ∀ p st out, rel p st (.ok out) ↔ spec input instr p st (.ok out)

def op (p : Stack) : Program α Φ := [.prim (.stack p)]

def choose (a b : Program α Φ) : Program α Φ := [.branch (.block a) (.block b)]

def rules : Effects.Rules (Cell α) (Name α Φ) (Prim Φ) where
  dict
    | .block a => some a
    | .loop n route => some (op (.localExit n) ++ choose (route ++ [.call (.loop n route)]) [])
  test
    | .flag b => b
    | _ => false

def scope (p : Stack) (a : Program α Φ) : Program α Φ :=
  op p ++ a ++ op .restore

/-- Probe the incoming label from zero upwards. A local block runs
with the payload at variable zero and the caller's frame saved below. -/
def route : {n : Nat} → (Fin n → Program α Φ) → Program α Φ
  | 0, _ => op .abort
  | _ + 1, bs => op .probe ++ choose (scope .bind (bs 0)) (route (fun i => bs i.succ))

def term : Tm Φ → Program α Φ
  | .var i => op (.read i)
  | .unit => [.lit (.val .unit)]
  | .op f a => term a ++ [.prim (.invoke f)]
  | .pair a b => term a ++ op .swap ++ term b ++ op .pair
  | .inl a => term a ++ op .inl
  | .inr a => term a ++ op .inr
  | .let₁ a b => term a ++ scope .bind (term b)
  | .let₂ a b => term a ++ scope .bindPair (term b)
  | .case a l r => term a ++ scope .split (choose (term l) (term r))
  | .abort a => term a ++ op .abort

def region : Region Φ → Program α Φ
  | .br k a => term a ++ op (.tag k)
  | .let₁ a r => term a ++ scope .bind (region r)
  | .let₂ a r => term a ++ scope .bindPair (region r)
  | .case a l r => term a ++ scope .split (choose (region l) (region r))
  | .cfg e n bs => region e ++ [.call (.loop n (route (fun i => region (bs i))))]

/-- Run an open region or term with no initial local bindings. -/
def openCode (a : Program α Φ) : Program α Φ := [.lit (.frame [])] ++ a ++ op .restore

/-- Consume one untagged argument (for example a packed record). -/
def entry (r : Region Φ) : Program α Φ := openCode (op .swap ++ scope .bind (region r))

/-- Consume one tagged transfer and return another. -/
def compile {m : Nat} (a : Fin m → Region Φ) : Program α Φ :=
  openCode (op .swap ++ route (fun i => region (a i)))

end Silmaril.Calculi.Forth.Control
