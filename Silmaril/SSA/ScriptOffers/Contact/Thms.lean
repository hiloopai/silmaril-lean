module

public import Silmaril.SSA.ScriptOffers.Batch.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Contact

/-! Tracking the real returned input and the unique id of a collection. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
variable {v : Site E X} {n i : ℕ} {t : A} {x : X} {p : Owned A} {o : Option (thr A).Fml}
  (r : Batch v c n)

/-- A feedback collection identifies the original root and the *actual*
source input paired with its part in the invariant. -/
theorem Batch.contact (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v)
    (h : (r.word.line i).label = .cont t (.inr x) p o) : t = v.root ∧ (x, p) ∈ J :=
  Proofs.Batch.contact r sq e h

/-- After collection that id is reserved but absent from both maps of
the open pool. Surviving threads cannot use it for a fresh fork. -/
theorem Batch.unique (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v)
    {j : ℕ} (h : r.feedback i) (k : r.feedback j) : i = j :=
  Proofs.Batch.unique r sq e h k

end SSA.Designated.SC.Std.ScriptOffers
