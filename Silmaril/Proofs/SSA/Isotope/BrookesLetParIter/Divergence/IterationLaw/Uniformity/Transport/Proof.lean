module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter
open Silmaril.Semantics.Brookes.Divergence

private theorem package {D : Type} {p q : Lowered D} (h : p.MutuallySimulates q) :
    Nonempty (Bilateral p q) := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := h
  exact ⟨⟨f, g, hf, hg⟩⟩

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {h b b' : LetParIter.Tm ν Instr (n + 1)}
  {A A' B : SCType}

private theorem rightSquare
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) (x : value A) (y : value A') {steps : Nat}
    (hMap : (lower dh γ (ρ, x)).SilentReturn y steps) :
    (lower (Typing.uniformityRight db' dh) γ (ρ, x)).MutuallySimulates
      (lower db' γ (ρ, y)) := by
  let σ : Fin (n + 2) → LetParIter.Tm ν Instr (n + 1) := Fin.cases h .bv
  let images : Subst (Γ := Γ) (.snoc (.snoc β A) A') (.snoc β A) σ :=
    Fin.cases dh (fun _ => .bv)
  let ξ : BoundDen (.snoc (.snoc β A) A') := ((ρ, x), y)
  have certificates (i : Fin (n + 2)) :
      ∃ k, (lower (images i) γ (ρ, x)).SilentReturn (BoundDen.get ξ i) k := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨steps, hMap⟩
    · simp only [images, BoundDen.get_succ]
      exact ⟨0, .done rfl⟩
  exact (lower_bsubst_mutuallySimulates (Typing.underBinder (X := A) db') images
    γ (ρ, x) ξ certificates).trans (.of_eq (lower_underBinder db' γ ρ x y))

theorem iterUniformity_mutuallySimulates
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (hp : Parallel.Pure (⊥ : Bool) h)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (square : ∀ x : value A,
      (lower (Typing.uniformityLeft db dh) γ (ρ, x)).MutuallySimulates
        (lower (Typing.uniformityRight db' dh) γ (ρ, x))) :
    (lower (.iter (h := rfl) da db) γ ρ).MutuallySimulates
      (lower (.iter (h := rfl) (.let₁ da dh) db') γ ρ) := by
  choose f steps hf using fun x : value A => lower_pure dh hp γ (ρ, x)
  have pureMap : PureMap dh γ ρ f :=
    fun x => Classical.choice (package ((hf x).mutuallySimulates_returning))
  have subst : Substitution dh db' γ ρ f :=
    fun x => Classical.choice (package (rightSquare dh db' γ ρ x (f x) (hf x)))
  obtain ⟨normalize⟩ := normalization_of_pureMap da dh db db' γ ρ f pureMap
    (fun prior current => lower_underBinder dh γ ρ prior current) subst
  obtain ⟨cmp⟩ := iterUniformity_simulation_of da dh db db' γ ρ f (fun x => package (square x)) normalize
  exact ⟨⟨cmp.forward, cmp.forwardEntry⟩, ⟨cmp.backward, cmp.backwardEntry⟩⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
