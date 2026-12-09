module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Graph.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Dispatch

/-! # Proofs: the compiled graph loop is the embedding of its LetCase form -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

universe u

section Syntax

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ] {blocks exits : Nat}

omit [TypeFormers τ] [HasTy Φ τ] in
theorem embed_injL {m : Nat} (i : Nat) (a : LetCase.LocallyNameless.Tm Empty Φ m) :
    Morphism.CaseIter.embed (injL i a) = Positional.Iter.inj i (Morphism.CaseIter.embed a) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [injL, Positional.Iter.inj, Morphism.CaseIter.embed, ih]

omit [TypeFormers τ] [HasTy Φ τ] in
theorem embed_flatL {m : Nat} (f : Flat Φ (blocks + exits) m) :
    Morphism.CaseIter.embed (flatL f) = flatTm f := by
  induction f with
  | br i a =>
    simp only [flatL, flatTm, routeL, routeTm]
    split <;> simp [Morphism.CaseIter.embed, embed_injL]
  | let₁ a b ih => simp [flatL, flatTm, Morphism.CaseIter.embed, ih]
  | let₂ a b ih => simp [flatL, flatTm, Morphism.CaseIter.embed, ih]
  | case e l r ihl ihr => simp [flatL, flatTm, Morphism.CaseIter.embed, ihl, ihr]

omit [TypeFormers τ] [HasTy Φ τ] in
theorem embed_underIterL {c : Nat} (k : Nat) (t : LetCase.LocallyNameless.Tm Empty Φ (c + 1)) :
    Morphism.CaseIter.embed (underIterL k t) = underIter k (Morphism.CaseIter.embed t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [underIterL, underIter, ih]

omit [TypeFormers τ] [HasTy Φ τ] in
theorem embed_dispL {c : Nat} : ∀ (Ls : List τ)
    (codeL : (i : Nat) → i < Ls.length → (k : Nat) → LetCase.LocallyNameless.Tm Empty Φ (c + k + 1))
    (code : (i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c + k + 1)),
    (∀ i h k, Morphism.CaseIter.embed (codeL i h k) = code i h k) →
    ∀ k, Morphism.CaseIter.embed (dispL Ls codeL k) = dispatchG Ls code k
  | [], _, _, _, _ => rfl
  | _ :: Ls, codeL, code, hc, k => by
    simp only [dispL, dispatchG, Morphism.CaseIter.embed]
    rw [hc, embed_dispL Ls _ _ (fun i h k => hc (i + 1) _ k)]

variable {c : Nat}

omit [TypeFormers τ] [HasTy Φ τ] in
theorem embed_graphBodyL (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) :
    Morphism.CaseIter.embed (graphBodyL g R) = dispatchG (List.ofFn R) (graphCode g R) 0 :=
  embed_dispL _ _ _ (fun i h k => by rw [embed_underIterL, embed_flatL]; rfl) 0

end Syntax

section Loop

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {blocks exits c : Nat}
  {β : BoundCtx (Ty α) c}

/-- **The compiled graph is its LetCase loop**, natively, when the entry
jumps to a block. -/
theorem graphTm_equiv_loop {g : FiniteCFG Φ blocks exits c} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}
    (w : Witness g β R D) {i : Fin (blocks + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c}
    (hentry : g.entry = .br i a) (hi : i.val < blocks)
    {A : Ty α} (hA : At (List.ofFn R) i.val A)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R)
      (.iter (Morphism.CaseIter.embed (injL i.val a)) (Morphism.CaseIter.embed (graphBodyL g R)))
      (packedExitType (List.ofFn D)) := by
  rw [embed_injL]
  refine graphTm_equiv_iter hentry hi ?_ ?_ ?_
  · rw [embed_graphBodyL]
    exact dispatchG_graph_succ g R
  · rw [← embed_injL]
    exact Morphism.CaseIter.embed_hasType (injLD i.val hA da).toHasType
  · exact Morphism.CaseIter.embed_hasType (graphBodyD w).toHasType

end Loop

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
