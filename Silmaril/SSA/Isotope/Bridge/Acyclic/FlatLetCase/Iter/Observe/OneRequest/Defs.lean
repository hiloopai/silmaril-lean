module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs

/-! # The compiled loop of a flat graph, as LetCase code

The block code of a flat graph is loop-free. Its compiled LetIter loop body
uses only LetCase constructors, so it is the embedding of explicit LetCase
code with an exact LetCase derivation:

- `injL i a`: `a` at position `i` of a right-nested packed sum;
- `flatL f`: a flat block or entry. A jump to block `i` is `inr (injL i a)`,
  and a jump to exit `j` is `inl (injL j a)`, as in `flatTm`;
- `dispL Ls code k`: the case tree on the packed loop state, as in
  `dispatchG`;
- `graphBodyL g R`: the loop body. It dispatches on the packed block
  parameter and runs the selected block. `graphBodyD w` is its derivation
  from the graph's typing witness.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)

universe u

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ] {blocks exits : Nat}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ)

/-- Insert a value at position `i` of a right-nested packed sum. -/
def injL {m : Nat} : Nat → LTm m → LTm m
  | 0, a => .inl a
  | i + 1, a => .inr (injL i a)

/-- Route a jump argument to its packed local or outward summand. -/
def routeL {m : Nat} (i : Fin (blocks + exits)) (v : LTm m) : LTm m :=
  if i.val < blocks then .inr (injL i.val v) else .inl (injL (i.val - blocks) v)

/-- Flat code as LetCase code. -/
def flatL : {m : Nat} → Flat Φ (blocks + exits) m → LTm m
  | _, .br i a => routeL i a
  | _, .let₁ a b => .let₁ a (flatL b)
  | _, .let₂ a b => .let₂ a (flatL b)
  | _, .case e l r => .case e (flatL l) (flatL r)

/-- Insert `k` slots below the newest binder. -/
def underIterL {c : Nat} : (k : Nat) → LTm (c + 1) → LTm (c + k + 1)
  | 0, t => t
  | k + 1, t => LetCase.LocallyNameless.Tm.underBinder (underIterL k t)

/-- Case on the packed sum in the newest slot, `k` slots above the captures. -/
def dispL {c : Nat} : (Ls : List τ) → ((i : Nat) → i < Ls.length → (k : Nat) → LTm (c + k + 1)) →
    (k : Nat) → LTm (c + k + 1)
  | [], _, _ => .abort (.bv 0)
  | _ :: Ls, code, k =>
      .case (.bv 0) (code 0 (by simp) (k + 1)) (dispL Ls (fun i h => code (i + 1) (by simpa using h)) (k + 1))

variable {c : Nat}

/-- The compiled loop body of a flat graph, as LetCase code. -/
def graphBodyL (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) : LTm (c + 0 + 1) :=
  dispL (List.ofFn R) (fun i h k => underIterL k (flatL (g.block ⟨i, by simpa using h⟩))) 0

section Typing

/-- Transport a derivation along a type equality. -/
def castLD {m : Nat} {β : BoundCtx τ m} {t : LTm m} {A B : τ} (e : A = B) (d : LDer β t A) : LDer β t B :=
  e ▸ d

/-- Transport a derivation along an equality of the newest slot's type. -/
def castCtxLD {m : Nat} {β : BoundCtx τ m} {t : LTm (m + 1)} {A B T : τ} (e : A = B) (d : LDer (β.snoc A) t T) :
    LDer (β.snoc B) t T :=
  e ▸ d

/-- Transport a derivation along an equality of terms. -/
def castLTm {m : Nat} {β : BoundCtx τ m} {t t' : LTm m} {A : τ} (e : t = t') (d : LDer β t A) : LDer β t' A :=
  e ▸ d

def injLD {m : Nat} {β : BoundCtx τ m} {a : LTm m} :
    {L : List τ} → (i : Nat) → {A : τ} → At L i A → LDer β a A → LDer β (injL i a) (packedExitType L)
  | [], _, _, h, _ => absurd h (by simp [At])
  | _ :: _, 0, _, h, d => .inl (castLD (Option.some.inj h).symm d)
  | _ :: _, i + 1, _, h, d => .inr (injLD i h d)

variable {R : Fin blocks → τ} {D : Fin exits → τ}

/-- The exact LetCase typing of flat code. -/
def Body.letD : {m : Nat} → {γ : BoundCtx τ m} → {f : Flat Φ (blocks + exits) m} →
    Body Φ (append R D) γ f → LDer γ (flatL f) (flatTy R D)
  | _, _, _, .br i a =>
      if hb : i.val < blocks then
        castLTm (by simp [flatL, routeL, hb]) (.inr (injLD i.val (append_local i hb) a.2))
      else
        castLTm (by simp [flatL, routeL, hb]) (.inl (injLD (i.val - blocks) (append_exit i hb) a.2))
  | _, _, _, .let₁ a tail => .let₁ a.2 tail.letD
  | _, _, _, .let₂ a tail => .let₂ a.2 tail.letD
  | _, _, _, .case e left right => .case e.2 left.letD right.letD

def underIterLD {β : BoundCtx τ c} {S T : τ} {t : LTm (c + 1)} (d : LDer (β.snoc S) t T) :
    (xs : List τ) → LDer ((extendCtx β xs).snoc S) (underIterL xs.length t) T
  | [] => d
  | x :: xs => (underIterLD d xs).underBinder (X := x)

def dispLD {β : BoundCtx τ c} {T : τ} :
    (Ls : List τ) → (code : (i : Nat) → i < Ls.length → (k : Nat) → LTm (c + k + 1)) →
      (∀ (i : Nat) (h : i < Ls.length) (xs : List τ), LDer ((extendCtx β xs).snoc Ls[i]) (code i h xs.length) T) →
      (xs : List τ) → LDer ((extendCtx β xs).snoc (packedExitType Ls)) (dispL Ls code xs.length) T
  | [], _, _, _ => .abort .bv
  | B :: Ls, code, hc, xs =>
      .case (A := B) (B := packedExitType Ls) .bv (hc 0 (by simp) (packedExitType (B :: Ls) :: xs))
        (dispLD Ls (fun i h => code (i + 1) (by simpa using h))
          (fun i h xs' => hc (i + 1) (by simpa using h) xs') (packedExitType (B :: Ls) :: xs))

/-- The loop body's derivation from the graph's typing witness. -/
def graphBodyD {g : FiniteCFG Φ blocks exits c} {β : BoundCtx τ c} (w : Witness g β R D) :
    LDer (β.snoc (packedExitType (List.ofFn R))) (graphBodyL g R) (flatTy R D) :=
  dispLD (β := β) (List.ofFn R) _
    (fun i h xs => castCtxLD (getElem_ofFn_block R i h) (underIterLD (w.block ⟨i, by simpa using h⟩).letD xs)) []

end Typing

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
