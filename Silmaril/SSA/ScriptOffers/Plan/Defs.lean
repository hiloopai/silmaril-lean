module

public import Silmaril.SSA.ScriptOffers.Batch.Defs

/-! Source-only hypotheses for the script plan. -/

@[expose] public section

namespace SSA.Designated.SC.Std.ScriptOffers

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

/-- At the sites considered for renewal the target pool is sound.
The same pool, with only the root switched back, has a marked run. -/
def Pending (c : X → (thr A).Tr (Y ⊕ X)) (v : Site E X) : Prop :=
  Sound (model A).Mt (thr A).sem E (v.names, v.pool, v.state) ∧
    (sys (model A).Mt (thr A).sem E).Inf (shadow c v)

/-- One suitable source run at each such site suffices. This
condition quantifies over neither offers nor target replies. -/
def Contacts (E : Pool.Env A (Heap A) (thr A).Fml Y) [MulAction (FinPerm A) E.Q]
    (sc : Finset A) (J : Set (X × Owned A)) (c : X → (thr A).Tr (Y ⊕ X))
    (d : Z → (thr A).Tr (Y ⊕ Z)) (τ : X → Z) : Prop :=
  ∀ v : Site E X, Entry sc J d τ v → Pending c v → ∃ n, ∃ r : Batch v c n, r.delayed ∧ r.exposed τ

end SSA.Designated.SC.Std.ScriptOffers
