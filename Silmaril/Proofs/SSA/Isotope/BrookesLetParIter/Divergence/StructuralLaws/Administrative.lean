module

public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C : SCType}

private theorem returning {R : Type} (a : R) :
    let p := Lowered.returning a
    p.machine.SilentReturn p.entry 0 a :=
  Machine.SilentReturn.returning a

private theorem bind_return {R S : Type} {p : Lowered R} {next : R → Lowered S}
    {a : R} {b : S} {n m : Nat}
    (hp : p.machine.SilentReturn p.entry n a)
    (hq : (next a).machine.SilentReturn (next a).entry m b) :
    let bound := p.bind next
    bound.machine.SilentReturn bound.entry (m + 1 + n) b :=
  hp.bind hq

theorem swap_tail (γ : CtxDen Γ) (ρ : BoundDen β) (ab : value A × value B) :
    let tail := lower (β := .snoc (.snoc β A) B)
      (.pair (.bv (i := 0)) (.bv (i := 1))) γ ((ρ, ab.1), ab.2)
    tail.machine.SilentReturn tail.entry 2 ab.swap := by
  simp only [lower]
  refine bind_return (returning ab.2) ?_
  exact bind_return (returning ab.1) (returning ab.swap)

theorem assoc_tail (γ : CtxDen Γ) (ρ : BoundDen β) (abc : (value A × value B) × value C) :
    let tail := lower (β := .snoc (.snoc β (product A B)) C)
      (.let₂ (.bv (i := 1)) (.pair (.bv (i := 1)) (.pair (.bv (i := 0)) (.bv (i := 2)))))
      γ ((ρ, abc.1), abc.2)
    tail.machine.SilentReturn tail.entry 5 (abc.1.1, abc.1.2, abc.2) := by
  simp only [lower]
  refine bind_return (returning abc.1) ?_
  refine bind_return (returning abc.1.1) ?_
  refine bind_return (a := (abc.1.2, abc.2)) (n := 2) (m := 0) ?_ ?_
  · refine bind_return (returning abc.1.2) ?_
    exact bind_return (returning abc.2) (returning (abc.1.2, abc.2))
  · exact returning (abc.1.1, abc.1.2, abc.2)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws
