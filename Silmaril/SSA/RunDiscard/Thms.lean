module

public import Silmaril.SSA.RunDiscard.Defs
public import Silmaril.SSA.RunDiscard.Criterion.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Historical.Discard.Defs
public import Silmaril.SSA.RunCong.Closed.Thms
import Silmaril.Proofs.SSA.RunDiscard.Counterexample

/-! Neel Krishnaswami's lock counterexample to the discard field of
`lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at `3e4adae77e3afa317270ccc6437a6a327a5cf402`.
See *ssa-v2*, refinement §4.15. Independent Silmaril formalization, 17 December 2026. -/

public section

namespace SSA.RunDiscard

open Nom SepAlg Pool Designated Designated.Ref
open scoped Pointwise ProdAlg

variable {A W F : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}

/-- Under the lock introduction premises, the prefix is equivalent to bottom on runs. -/
theorem lockThenBot_equiv (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ q, q ∈ sem φ → π • q ∈ sem (π • φ))
    {R : F} (suppR : Supports (↑D : Set A) R) (prec : Precise sem R)
    {q z : Part A W F} (mem : q ∈ sem R) (join : Join q z p) :
    EquivRet M sem D (lockThenBot R) ⊥ p :=
  RunDiscard.Proofs.lockThenBot_equiv hw hm he hi hs suppR prec mem join

/-- The first cut returns the pending thread node before either lock operation runs. -/
theorem cut_not_divergent (R : F) (w : W) :
    ¬ M.Diverges (Tree.cut (lockThenBot (A := A) (S := S) R)) w :=
  RunDiscard.Proofs.cut_not_divergent R w

omit [DecidableEq A] [Infinite A] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- A continuation returning unit is the identity on trees with unit results. -/
theorem bind_unit (t : Tree (thrSigF A F S).R PUnit) :
    Tree.bind t (fun _ => Tree.ret PUnit.unit) = t :=
  RunDiscard.Proofs.bind_unit t

/-- The continuation that returns unit is valid at the empty stop post. -/
theorem ret_valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret PUnit.unit) p :=
  RunDiscard.Proofs.ret_valid

section Model
variable {Ξ : Sig} {B : Ξ.BaseDes} {N : Ξ.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {R : T.Fml} {u v z : Part A W T.Fml}

/-- A fitting start and an inhabited precise lock invariant refute the original record. -/
theorem not_historical (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (hp : supp u ⊆ D) (sup : Supports (↑D : Set A) R) (prec : Precise T.sem R)
    (mem : v ∈ T.sem R) (join : Join v z u) (start : HasStart I.sig PUnit T.sem D u) :
    ¬ SSA.V3e4adae.Ref.PoolRoLawsTrees T :=
  RunDiscard.Proofs.not_historical he hi hw hl hp sup prec mem join start

end Model

namespace Standard
open Designated.SC.Std
variable (A : Type) [DecidableEq A] [Infinite A]

/-- The invariant needs no names. -/
theorem supports_invariant : Supports (↑(∅ : Finset A) : Set A) (emptyInvariant A) :=
  RunDiscard.Proofs.Standard.supports_invariant A

/-- The empty part admits a fitting start with the empty reservation. -/
theorem start : HasStart (model A).sig PUnit (thr A).sem ∅ emp :=
  RunDiscard.Proofs.Standard.start A

/-- The historical record fails on the standard SC heap for every infinite name type. -/
theorem not_historical : ¬ SSA.V3e4adae.Ref.PoolRoLawsTrees (thr A) :=
  RunDiscard.Proofs.Standard.not_historical A

/-- Even with no names reserved, the prefix is read-only by the bottom alternative. -/
theorem tree_equiv_bot : EquivRet (model A).Mt (thr A).sem ∅ (tree A) ⊥ emp :=
  RunDiscard.Proofs.Standard.tree_equiv_bot A

/-- The unit continuation distinguishes the two trees in the historical discard field. -/
theorem not_discard :
    ¬ EquivRet (model A).Mt (thr A).sem ∅
      (Tree.bind (tree A) fun _ => Tree.ret PUnit.unit) (Tree.ret PUnit.unit) emp :=
  RunDiscard.Proofs.Standard.not_discard A

/-- Keeping the prefix gives only divergence. Omitting it gives only the unchanged heap and unit. -/
theorem outcomes (w : Heap A) :
    (model A).Mt.withSched.out (run (St.init (Tree.bind (tree A) fun _ => Tree.ret PUnit.unit).forget)) w =
      some {none} ∧
    (model A).Mt.withSched.out (run (St.init (Tree.ret PUnit.unit : (thr A).Tr PUnit).forget)) w =
      some {some (Res.mk ∅ (PUnit.unit, w))} :=
  RunDiscard.Proofs.Standard.outcomes A w

/-- The difference persists when the scheduler also reports blocking. -/
theorem outPlus_ne (w : Heap A) :
    (model A).Mt.withSched.outPlus (run (St.init (Tree.bind (tree A) fun _ => Tree.ret PUnit.unit).forget)) w ≠
    (model A).Mt.withSched.outPlus (run (St.init (Tree.ret PUnit.unit : (thr A).Tr PUnit).forget)) w :=
  RunDiscard.Proofs.Standard.outPlus_ne A w

end Standard
end SSA.RunDiscard
