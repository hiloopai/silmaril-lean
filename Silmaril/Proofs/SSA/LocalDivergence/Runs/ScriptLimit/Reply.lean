module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Image
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity

/-!
# Run a projected batch against a visible test

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit

open Nom Pool SepAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

namespace Proofs

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref.RunLimit.Proofs (hasStart_here batches)

variable {v : Site E X} (w : Query v Z)

theorem reply (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v)
    (offer : w.offered c τ) : Nonempty (Reply w d τ) := by
  have st := hasStart_here (X := X) e.head e.known e.fit
  obtain ⟨tid, _, part⟩ := Cfg.supports_thr e.known.pool e.head
  have cmp := (batches equivariantD16 noInventD16 Heap.w1 localActD16 sq e.base
    (Machine.supports_ret_of_supp e.input) ⟨⟨e.member, st⟩, part⟩ w.rounds).1
  have test := PoolScripts.test_order w.visible cmp subset_rfl tid (Cfg.supports_tbl e.known.pool) part
    (fun _ h => (Cfg.supports_tok e.known.pool h).2) (stopOk_empty _) (split_fitsD16 e.head e.fit w.frame _)
  obtain ⟨xs, first, letters⟩ := offer
  rcases w.length with ⟨n, len⟩ | endless
  · obtain ⟨ys, ps, _, init, play, last, _⟩ :=
      PoolScripts.match_word (out := .cover) test len first letters .refl trivial
    refine ⟨ys, ps, init, play, fun k endAt => ?_⟩
    have eq : k = n := by
      apply le_antisymm
      · exact le_of_not_gt fun h => Nat.lt_irrefl n ((len n).mp ((endAt n).mpr h))
      · exact le_of_not_gt fun h => Nat.lt_irrefl k ((endAt k).mp ((len k).mpr h))
    rwa [eq]
  obtain ⟨ys, ps, init, play⟩ := PoolScripts.match_stream test.le endless first (fun i => letters i (endless i))
  exact ⟨ys, ps, init, play, fun k endAt => (Nat.lt_irrefl k ((endAt k).mp (endless k))).elim⟩

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
