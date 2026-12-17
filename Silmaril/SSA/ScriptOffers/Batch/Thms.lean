module

public import Silmaril.SSA.ScriptOffers.Batch.Defs
import Silmaril.Proofs.SSA.ScriptOffers.Batch

/-! Cutting a sound marked loop at a batch of any depth. -/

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
variable {v : Site E X} {n : ℕ}

/-- A bound on the source batch comes from the body and the initial input. -/
theorem batch_support (hc : FunSupports (↑sc : Set A) c) {D : Finset A} (base : sc ⊆ D)
    {x : X} (hx : supp x ⊆ D) (n : ℕ) :
    Supports (↑D : Set A) (Tree.rounds c n x) :=
  Proofs.batch_support hc base hx n

omit [Nominal A Z] in
/-- Names of a test with an arbitrary supported continuation. -/
theorem observer_named {B : Type} [Nominal A B] {f : B → (thr A).Tr (Y ⊕ B)}
    (e : Entry sc J d τ v) (hf : FunSupports (↑sc : Set A) f) :
    (observer E f).Named v.names :=
  Proofs.observer_named e hf

omit [Nominal A Z] in
/-- The side pool and its entire combined frame begin with known names. -/
theorem observer_start (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c) {g : Owned A}
    (frame : BigJoin ((v.pool.sansD16 v.root).part (E.part v.state)) (v.pool.sansD16 v.root).slots g) :
    Start (observer E c) v.names v.pool.toTbl v.root v.part (v.pool.tok.val v.root)
      (v.pool.sansD16 v.root, g, v.state) :=
  Proofs.observer_start e hc frame

omit [Nominal A Z] in
/-- Split a sound, infinitely marked source loop at any batch length.
D4 bounds the scheduler's knowledge at every recorded boundary. -/
theorem extract (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (sound : Sound (model A).Mt (thr A).sem E (shadow c v))
    (inf : (sys (model A).Mt (thr A).sem E).Inf (shadow c v))
    (n : ℕ) {U : Set A} (hu : U.Infinite) :
    ∃ r : Batch v c n, ∀ i, (↑(r.xs i).1 : Set A) ⊆ ↑v.names ∪ U :=
  Proofs.extract e hc sound inf n hu

end SSA.Designated.SC.Std.ScriptOffers
