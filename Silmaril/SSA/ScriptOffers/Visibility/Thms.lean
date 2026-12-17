module

public import Silmaril.SSA.ScriptOffers.Backing.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Visibility

/-! Dynamic support, including the continuation after feedback. -/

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

variable {v : Site E X} {n i : ℕ} (r : Batch v c n)

omit [MulAction (FinPerm A) E.Q] in
/-- In particular, earlier disclosures or the projected return may
already account for all input names. -/
theorem Batch.exposed_of_input (hc : FunSupports (↑sc : Set A) c) (base : sc ⊆ v.names)
    (h : ∀ i t x p o, (r.word.line i).label = .cont t (.inr x) p o →
      supp x ⊆ (r.script τ).seen v.names (i+1)) : r.exposed τ :=
  Proofs.Batch.exposed_of_input r hc base h

/-- Every peer state, including the source loop reinstalled after
feedback, is supported by the projected cursor. -/
theorem Batch.supported (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) (publicTree : r.exposed τ) (i : ℕ) :
    Supports (↑((r.script τ).seen v.names i) : Set A) (r.side i) :=
  Proofs.Batch.supported r e hc hd publicTree i

/-- The test is visible even if some names of a raw input are
forgotten. Only the post-collection tree requires a support check. -/
theorem Batch.visible (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) (publicTree : r.exposed τ) :
    PoolScripts.Visible (r.script τ) v.names :=
  Proofs.Batch.visible r e hc hd publicTree

/-- Exact condition for carrying the entire original peer sequence
by cursor agreement. Visibility by itself only tests parts and labels. -/
theorem Batch.exposed_iff (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) :
    r.exposed τ ↔ ∀ i, Supports (↑((r.script τ).seen v.names i) : Set A) (r.side i) :=
  Proofs.Batch.exposed_iff r e hc hd

end SSA.Designated.SC.Std.ScriptOffers
