module

public import Silmaril.SSA.ScriptOffers.Suffix.Thms
public import Silmaril.SSA.ScriptOffers.Landing.Thms
public import Silmaril.SSA.ScriptOffers.Contact.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Continue

/-! A compatible source suffix in every landing of a target reply. -/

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

open _root_.SSA.Std (localActD16 equivariantD16)
variable {v : Site E X} {n i : ℕ} {x : X} {p : Owned A} {o : Option (thr A).Fml}
  (r : Batch v c n) {vis : PoolScripts.Visible (r.script τ) v.names}
  (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v)

include sq e in
/-- Every answer to the full projected offer yields a cut. In its
actual landing, replacing just the head by the source continuation
still admits infinitely many outside marks. No child quiescence or
assumption about the target's returned table is needed. -/
theorem Batch.cut (pub : r.exposed τ) (a : Reply (r.query vis) d τ)
    (eq : (r.word.line i).label = .cont v.root (.inr x) p o) :
    ∃ k : Cut a, k.pos = i ∧ k.side = r.side ∧
      k.image = τ (a.perms (i+1) • x) ∧ k.part = a.perms (i+1) • p ∧ k.token = a.perms (i+1) • o ∧
      k.continues J (fun u => u.input = a.perms (i+1) • x ∧
        u.names = (a.cores (i+1)).1 ∪ supp u.input ∧
        (sys (model A).Mt (thr A).sem E).Inf (shadow c u)) :=
  Proofs.Batch.cut r sq e pub a eq

end SSA.Designated.SC.Std.ScriptOffers
