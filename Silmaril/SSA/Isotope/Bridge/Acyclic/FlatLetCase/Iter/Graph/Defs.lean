module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Substitution.Defs

/-! # A cyclic flat graph as one LetIter loop

`graphTm g` compiles a finite flat graph `g` (entry and blocks, captured
variables included, cycles allowed) to

`case (entry code) (exit ↦ exit) (state ↦ iter state (dispatch))`,

where the loop state is the packed sum of the block parameter types and
`dispatchG` cases on it and runs the selected block's compiled code
(`flatTm`), weakened past the dispatch binders (`underIter`) so that
captured variables keep their meaning. `Witness.graphD` is the exact
LetIter typing at the packed outward exit type.

Bound contexts extended by extra slots are `extendCtx β xs`, newest slot
first.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Positional.Iter (bvD castCtxD)

universe u

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]

/-- Extend a bound context by slots listed newest first. -/
def extendCtx {c : Nat} (β : BoundCtx τ c) : (xs : List τ) → BoundCtx τ (c + xs.length)
  | [] => β
  | x :: xs => (extendCtx β xs).snoc x

/-- Insert `k` slots below the newest binder. -/
def underIter {c : Nat} : (k : Nat) → ITm Empty Φ (c + 1) → ITm Empty Φ (c + k + 1)
  | 0, t => t
  | k + 1, t => (underIter k t).underBinder

def underIterD {c : Nat} {β : BoundCtx τ c} {R T : τ} {t : ITm Empty Φ (c + 1)}
    (d : IDer Φ (Ctx.nil : Ctx Empty τ) (β.snoc R) t T) :
    (xs : List τ) → IDer Φ (Ctx.nil : Ctx Empty τ) ((extendCtx β xs).snoc R) (underIter xs.length t) T
  | [] => d
  | x :: xs => (underIterD d xs).rename (LetIter.LocallyNameless.TypedRenaming.underBinder (extendCtx β xs) x R)

/-- Case on a packed sum held in the newest bound value, `k` slots above the
captured context; summand `i` runs `code i` at the next depth. -/
def dispatchG {c : Nat} : (Ls : List τ) →
    ((i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c + k + 1)) →
    (k : Nat) → ITm Empty Φ (c + k + 1)
  | [], _, _ => .abort (.bv 0)
  | _ :: Ls, code, k =>
      .case (.bv 0) (code 0 (by simp) (k + 1)) (dispatchG Ls (fun i h => code (i + 1) (by simpa using h)) (k + 1))

def dispatchGD {c : Nat} {β : BoundCtx τ c} {T : τ} :
    (Ls : List τ) → (code : (i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c + k + 1)) →
      (∀ (i : Nat) (h : i < Ls.length) (xs : List τ),
        IDer Φ (Ctx.nil : Ctx Empty τ) ((extendCtx β xs).snoc Ls[i]) (code i h xs.length) T) →
      (xs : List τ) →
        IDer Φ (Ctx.nil : Ctx Empty τ) ((extendCtx β xs).snoc (packedExitType Ls)) (dispatchG Ls code xs.length) T
  | [], _, _, _ => .abort (bvD (A := Silmaril.empty))
  | B :: Ls, code, hc, xs =>
      .case (bvD (A := Silmaril.coprod B (packedExitType Ls))) (hc 0 (by simp) (packedExitType (B :: Ls) :: xs))
        (dispatchGD Ls (fun i h => code (i + 1) (by simpa using h))
          (fun i h xs' => hc (i + 1) (by simpa using h) xs') (packedExitType (B :: Ls) :: xs))

variable {blocks exits c : Nat}

/-- The compiled code of block `i`, weakened by `k` dispatch slots. -/
def graphCode (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) (i : Nat)
    (h : i < (List.ofFn R).length) (k : Nat) : ITm Empty Φ (c + k + 1) :=
  underIter k (flatTm (g.block ⟨i, by simpa using h⟩))

/-- The whole graph: the entry either exits or starts the loop. -/
def graphTm (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) : ITm Empty Φ c :=
  .case (flatTm g.entry) (.bv 0) (.iter (.bv 0) (dispatchG (List.ofFn R) (graphCode g R) 1))

omit [TypeFormers τ] in
theorem getElem_ofFn_block (R : Fin blocks → τ) (i : Nat) (h : i < (List.ofFn R).length) :
    R ⟨i, by simpa using h⟩ = (List.ofFn R)[i] := by
  simp

def Witness.graphD {g : FiniteCFG Φ blocks exits c} {β : BoundCtx τ c} {R : Fin blocks → τ}
    {D : Fin exits → τ} (w : Witness g β R D) :
    IDer Φ (Ctx.nil : Ctx Empty τ) β (graphTm g R) (packedExitType (List.ofFn D)) :=
  .case w.entry.iterD bvD
    (.iter bvD (dispatchGD (List.ofFn R) (graphCode g R)
      (fun i h xs => castCtxD (getElem_ofFn_block R i h)
        (underIterD (w.block ⟨i, by simpa using h⟩).iterD xs))
      [packedExitType (List.ofFn R)]))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
