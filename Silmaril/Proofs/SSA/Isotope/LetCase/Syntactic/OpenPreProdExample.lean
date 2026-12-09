module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Example.Thms

/-! # Proofs: a pure pair result over a free atom

Closing `x` to the bound atom of `Δx` sends `oprog l o` to the closed
`PreProdExample.prog l o`, whose comparison is `PreProdExample.prog_iff`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreProdExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement HasType AbortSequence Tm)
open Structural.Finite.Stop.PureAtom.PreProd (PrSig)
open Structural.Finite.Stop.PureAtom.PreProdExample (PG Sig Ord)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lv N Δx)
open OpenPreProd (openProdTheory)

set_option backward.isDefEq.respectTransparency false

local notation "Qo" => openProdTheory (G := PG) (gsrc := PG.src) (gtrg := PG.trg)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => Ty.product N N) (trg := fun _ => Ty.unit)
  (ν := String)

theorem nameResolved_Γx : NameResolved Γx := ⟨rfl, trivial⟩

/-- Close the free atom `x` to the bound atom of `Δx`. -/
theorem closeSubst :
    PureEnvSubst false Γx (Ctx.nil : Ctx Empty (Ty Unit)) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      Δx (fun _ => (.bv 0 : Tm Empty Sig 1)) Fin.elim0 where
  free_typed {x B} h := by
    by_cases hx : x = "x"
    · subst hx
      simp [Ctx.lookup] at h
      subst h
      exact .bv
    · simp [Ctx.lookup, hx] at h
  free_pure _ := .bv
  bound_typed i := i.elim0
  bound_pure i := i.elim0

theorem oprog_tag {l l' : Lv} {o o' : Ord}
    (h : Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B) .nil
      (oprog l o) (oprog l' o') Ty.unit) :
    l ≤ l' ∧ o = o' := by
  have hc := OpenPreProd.refinement_substAll h closeSubst
  cases o <;> cases o' <;> exact (Structural.Finite.Stop.PureAtom.PreProdExample.prog_iff _ _ _ _).1 hc

theorem oprog_mono_proof {l l' : Lv} (hl : l ≤ l') (o : Ord) :
    Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B) .nil
      (oprog l o) (oprog l' o) Ty.unit :=
  .let₂ (Refinement.refl (HasType.op (f := (PrSig.gen .split : Sig)) (.fv (A := N) rfl)))
    (.primitive (Or.inl ⟨(), l, l', argTm o, hl, rfl, rfl⟩)
      (HasType.op (f := (PrSig.prim () l : Sig)) (dArg o).toHasType)
      (HasType.op (f := (PrSig.prim () l' : Sig)) (dArg o).toHasType))

end Silmaril.Isotope.LetCase.Syntactic.OpenPreProdExample
