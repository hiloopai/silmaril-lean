module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Thms
public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms

/-!
# A detached child can decide whether the next test is possible

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.ScriptLimit.Example

open Nom SepAlg Pool
open LockBudget (Config Stage Phase observer names run share system table scheduled)
open LockBudget.Child (Live Input invariant source target erase entry)
open scoped Pointwise ProdAlg

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

noncomputable section

/-- Parent 2 remembers the detached ID 3 on the source side.
It owns nothing and the map erases the ID. -/
def site (D : Finset ℕ) (σ : Config) : Site observer (Input ℕ) :=
  ⟨D, σ, .wait, 2, .inr 3, emp⟩

/-- An endless backed offer, before any feedback result is collected. -/
def Service (n : ℕ) (v : Site observer (Input ℕ)) : Prop :=
  ∃ (w : Query v (Input Unit)) (side : ℕ → Peers observer),
    w.rounds = n ∧ w.offered source erase ∧ Reading w (fun _ => True) side ∧ w.word.marked

/-- The two states of a single standard-heap start differ by one
child tree. A fixed scheduled word has unbounded finite demand
on the counting branch. Only the service branch admits a plan. -/
structure Contrast (D : Finset ℕ) (good bad : Config) : Prop where
  serving : system.SReach (names, entry .extra, .wait) (D, good, .wait)
  counting : system.SReach (names, entry .extra, .wait) (D, bad, .wait)
  change : bad = good.setThr 3 (LockBudget.run (.count 0)) (share false)
  goodLive : Live good .serve
  badLive : Live bad (.count 0)
  goodEntry : Entry names (invariant ℕ) target erase (site D good)
  badEntry : Entry names (invariant ℕ) target erase (site D bad)
  test : ∀ n, Service n (site D good)
  many : Sys.MarkBudget.Many scheduled (D, bad, ⟨.wait, [], 0⟩)
  fails : ∀ U, ¬ system.Inf (U, bad, .wait)

/-- The common launch, before the child or its handle exists. -/
def launchSite : Site observer (Input ℕ) :=
  ⟨names, entry .extra, .wait, 2, .inl .extra, share false⟩

/-- A literal reply collecting the projected root at the first line.
The child is in the selected core. No side step precedes the cut. -/
def Lands (w : Query launchSite (Input Unit)) (D : Finset ℕ) (σ : Config) : Prop :=
  ∃ (a : Reply w target erase) (k : Cut a), (∀ i, a.perms i = 1) ∧ k.pos = 0 ∧
    k.image = .inr () ∧ k.part = emp ∧ k.token = none ∧ (a.cores 1).1 = names ∪ {3} ∧ (a.cores 1).1 ⊆ D ∧
    a.landing k.pos k.peers k.image k.part k.token σ

end
end SSA.Designated.SC.Std.ScriptLimit.Example
