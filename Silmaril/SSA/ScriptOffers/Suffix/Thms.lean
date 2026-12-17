module

public import Silmaril.SSA.ScriptOffers.Visibility.Thms
public import Silmaril.SSA.NamedRunScripts.Names.Thms
public import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Suffix

/-! The matched open pool can replay the remainder of the source schedule. -/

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

open PoolScripts (pass_iff)
variable {v : Site E X} {n i : ℕ} (r : Batch v c n)
  {vis : PoolScripts.Visible (r.script τ) v.names} (a : Reply (r.query vis) d τ)

/-- The scheduler knows every name in the image of the cursor and
every outstanding child id. It may know strictly more. -/
theorem reply_names (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v) (i : ℕ) :
    v.names ⊆ (a.cores i).1 ∧
      ((r.script τ).seen v.names i).map (a.perms i).toEmbedding ⊆ (a.cores i).1 ∧
      (a.cores i).2.pool.dom ∪ (a.cores i).2.out.dom ⊆ (a.cores i).1 :=
  Proofs.reply_names r a sq e i

/-- Agreement at the cursor suffices for the source peers, even
after feedback has moved the root to their pool. -/
theorem synchronized (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) (pub : r.exposed τ) (i : ℕ) :
    a.perms i • r.side i = a.perms (i+1) • r.side i :=
  Proofs.synchronized r a e hc hd pub i

/-- In the mixed run the selected pool is from the target reply and
the peers are from the source trace. The changing permutations glue
on the peers. Only actual outside marks count. -/
theorem suffix (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) (pub : r.exposed τ)
    (past : ∀ j, i ≤ j → ¬ r.feedback j) :
    (sys (model A).Mt (thr A).sem (observer E d)).Inf
      ((a.cores i).withEnv (a.perms i • r.side i)) :=
  Proofs.suffix r a e hc hd pub past

end SSA.Designated.SC.Std.ScriptOffers
