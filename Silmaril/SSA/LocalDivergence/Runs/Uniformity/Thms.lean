module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Defs
public import Silmaril.SSA.LocalDivergence.Runs.Tree.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Extract

/-!
# Tests for the law of feedback on valid runs

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
  {Q : Set (Y × Part 𝔸 W T.Fml)} {J : Set (X × Part 𝔸 W T.Fml)}
  {J' : Set (Z × Part 𝔸 W T.Fml)} {sc D : Finset 𝔸}
  {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z}
  {x : X} {p : Part 𝔸 W T.Fml}

open Pool.UniformSwap.Contact

include he hi hw hl in
/-- One named resumption context separates all unprojected batches,
including length zero. Only the left loop must be valid. -/
theorem MarkTest.batches {y : X} (body : FunSupports (↑sc : Set 𝔸) c) (bound : sc ∪ supp x ⊆ D)
    (valid : ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c x) p)
    (test : MarkTest T D (Tree.dagger c x) (Tree.dagger c y) p) : BatchTest T D c x y p :=
  Proofs.batch_test he hi hw hl body bound valid test

/-- Even unprojected batches of different lengths fail the forward order. -/
theorem BatchTest.not_le {y : X} (test : BatchTest T D c x y p) (n m : ℕ) :
    ¬ LeRet I.Mt T.sem D (Tree.rounds c n x) (Tree.rounds c m y) p :=
  Proofs.batch_not_le test n m

/-- Literal equality at any two lengths rules out this observer. -/
theorem BatchTest.ne {y : X} (test : BatchTest T D c x y p) (n m : ℕ) :
    Tree.rounds c n x ≠ Tree.rounds c m y :=
  Proofs.unequal test n m

/-- It suffices to compare some unprojected batches in the forward
order, with lengths chosen separately for each swap and reservation. -/
theorem not_sourceTest_of_batches
    (cmp : ∀ D x p i j, sc ∪ supp x ⊆ D → j ∈ D → (x, p) ∈ Machine.namesPost J D →
      PrivateSwap sc τ x p i j → (FinPerm.swap i j • x, p) ∈ Machine.namesPost J D →
      τ (FinPerm.swap i j • x) = τ x → ∃ n m,
        LeRet I.Mt T.sem D (Tree.rounds c n x) (Tree.rounds c m (FinPerm.swap i j • x)) p) :
    ¬ SourceTest T J sc c τ := by
  rintro ⟨D, x, p, i, j, w⟩
  obtain ⟨n, m, le⟩ := cmp D x p i j w.bound w.reserved w.entry w.swap w.other w.image
  exact w.unprojected.not_le n m le

/-- Use the original return post. The first marked comparison is
at this very entry. The source-only witnesses may use other entries. -/
theorem alternative (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
    (h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
    (base : sc ⊆ D) (arg : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (mem : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∨
    MarkTest T D (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∧
      SourceTest T J sc c τ ∧ Recurs I.Mt T.sem J sc c τ :=
  Proofs.alternative he hi hw hl hf h base arg mem

/-- A failure of the unrestricted law yields a separating marked
observer, a one-atom test of the source and recurring live-child contact. -/
theorem obstruction (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
    (bad : ¬ (EqSemRuns.pool T he hi hw hl).Unif) : MarkedObstruction (EqSemRuns.pool T he hi hw hl) :=
  Proofs.obstruction he hi hw hl hf bad

end SSA.Designated.Ref.RunLimit
