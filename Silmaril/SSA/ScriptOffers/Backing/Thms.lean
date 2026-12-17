module

public import Silmaril.SSA.ScriptOffers.Batch.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Backing

/-! Replay of the side of a projected source trace. -/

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

variable {v : Site E X} {n i : ℕ} {t : A} {x : X} {p : Owned A} {o : Option (thr A).Fml}
  (r : Batch v c n)

omit [Nominal A X] [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
/-- Exit collections, sibling steps and outside events replay in the
target resumption context. No comparison of the bodies is needed. -/
theorem Batch.next (h : ¬ r.feedback i) :
    let l := ((r.script τ).line i)
    (observer E d).move (r.side i) l.made l.learnt l.label (l.outside.getD false) (r.side (i+1)) :=
  Proofs.Batch.next r h

omit [Nominal A X] [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
/-- A collection reinstalls the source tree with the token. It
cannot itself discharge an outside mark. -/
theorem Batch.return_side (h : (r.word.line i).label = .cont t (.inr x) p o) :
    (r.word.line i).outside ≠ some true ∧
    (r.side (i+1)).1 = ((r.side i).1.setThr t (Tree.dagger c x) p).putTok t o ∧
    (r.side (i+1)).2.2 = (r.side i).2.2 ∧
    BigJoin ((r.side (i+1)).1.part (E.part (r.side (i+1)).2.2)) (r.side (i+1)).1.slots (r.side (i+1)).2.1 :=
  Proofs.Batch.return_side r h

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- The entire projected script is an offer, including its infinite suffix. -/
theorem Batch.offered (vis : PoolScripts.Visible (r.script τ) v.names) :
    (r.query vis).offered c τ :=
  Proofs.Batch.offered r vis

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- The side of the source is a reading on all non-feedback letters. -/
theorem Batch.reading (vis : PoolScripts.Visible (r.script τ) v.names) {live : ℕ → Prop}
    (h : ∀ i, live i → ¬ r.feedback i) : Reading (r.query vis) d live r.side :=
  Proofs.Batch.reading r vis h

end SSA.Designated.SC.Std.ScriptOffers
