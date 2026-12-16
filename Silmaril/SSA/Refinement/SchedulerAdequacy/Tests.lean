module

import Silmaril.SSA.Refinement.SchedulerAdequacy.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.Krishnaswami9BA.Conc.ChildStops.Thms

/-! Public clients for Neel Krishnaswami's SC scheduler. -/

open SSA SSA.Nom SSA.Pool SSA.Refinement
open scoped SSA.ProdAlg

section
variable {A W F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {t : A} {k g : Part A W F}
  {D : Finset A} {w : W} {τ : Tok A F} {Q : Finset A → Set (X × Part A W F)}
  {c : Tree (thrSigF A F S).R X}

-- The indexed post is unchanged. Neither no-invention nor W1 is needed for divergence.
example (hv : Pool.ValidRuns M sem Q (fun _ => ∅) D c k) (eqv : M.Equivariant)
    (start : Start (Pool.Env.still X g) D Tbl.nil t k none .unit)
    (fit : FitsAt sem (Cfg.closed t c k) g (w, τ)) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivAt M sem (Pool.Env.still X g) D (Cfg.closed t c k) .unit .unit :=
  ClosedOutcomes.Related.divergence eqv
    (SchedulerAdequacy.of_validRuns hv (Finset.Subset.refl D) start fit)
end

open SSA.Ref SSA.SepAlg

-- Only the upper tree has to be the denotation of a region.
example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig} {I : ModelD16 A S W}
    {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ)
    {s : Finset A} {c : T.Tr (I.lab l)} {h g w : W}
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (le : NoFault.LeS I.Mt T.sem (fun _ => ∅) s c (r.den γ) (h, emp)) (hj : Join h g w) :
    ClosedOutcomes.observed I.Mt c w ⊆ ClosedOutcomes.observed I.Mt (r.den γ) w :=
  (SchedulerAdequacy.inclusion_of_childStops he hi h0 le (r.den_childStops γ) hj).2.2
