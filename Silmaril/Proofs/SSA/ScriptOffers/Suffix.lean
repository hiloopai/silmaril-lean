module

public import Silmaril.SSA.ScriptOffers.Visibility.Thms
public import Silmaril.SSA.NamedRunScripts.Names.Thms
public import Silmaril.SSA.PoolScripts.Runs.Thms

/-! The matched open pool can replay the remainder of the source schedule. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers.Proofs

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
      (a.cores i).2.pool.dom ∪ (a.cores i).2.out.dom ⊆ (a.cores i).1 := by
  let w := r.script τ
  obtain ⟨tid, _, part⟩ := Cfg.supports_thr e.known.pool e.head
  have st : Start (w.test v.names) v.names v.pool.toTbl v.root v.part (v.pool.tok.val v.root)
      (w.atPos v.names 0) :=
    ⟨vis.named, tid, Cfg.supports_tbl e.known.pool, part, fun _ h => (Cfg.supports_tok e.known.pool h).2,
      PoolScripts.supports_at (i := 0) vis.initial⟩
  have img : supp (τ v.input) ⊆ v.names := supports_iff_supp.mp (fun π fix => by
    rw [sq.map π (fun b hb => fix b (e.base hb)), (supports_iff_supp.mpr e.input) π fix])
  have path := a.play.reach (n := i) (fun j _ => r.run.live j)
  rw [a.initial] at path
  have kt := Known.reach Heap.w1 path (st.known (batch_support sq.right e.base img n))
  exact ⟨reach_names path, NamedRunScripts.cursor_names kt.state, Cfg.ids_of_supportsD16 kt.pool⟩

/-- Agreement at the cursor suffices for the source peers, even
after feedback has moved the root to their pool. -/
theorem synchronized (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) (pub : r.exposed τ) (i : ℕ) :
    a.perms i • r.side i = a.perms (i+1) • r.side i := by
  exact Supports.smul_eq_of_eqOn (r.supported e hc hd pub i) (PoolScripts.agrees (a.play.glue i (r.run.live i)))

/-- In the mixed run the selected pool is from the target reply and
the peers are from the source trace. The changing permutations glue
on the peers. Only actual outside marks count. -/
theorem suffix (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) (pub : r.exposed τ)
    (past : ∀ j, i ≤ j → ¬ r.feedback j) :
    (sys (model A).Mt (thr A).sem (observer E d)).Inf
      ((a.cores i).withEnv (a.perms i • r.side i)) := by
  let L := observer E d
  let T := sys (model A).Mt (thr A).sem L
  let z := fun j => (a.cores j).withEnv (a.perms j • r.side j)
  let m := fun j => (r.word.line j).outside.getD false
  have frames (j) : L.part (a.perms j • r.side j) = a.perms j • (r.query vis).word.frame j :=
    congrArg (a.perms j • ·) (r.run.frame j).symm
  have leg (j) (le : i ≤ j) : ∃ u, T.Reach (z j) u ∧ T.move u (m j) (z (j+1)) := by
    have valid := r.run.live j
    have mv := (observer_named e hd).move _ (a.play.allowed j valid) _ _ _ _ _ _
      (r.next (τ := τ) (d := d) (past j le))
    let l := ((r.script τ).line j).rename (a.perms (j+1))
    change L.move (a.perms (j+1) • r.side j : Peers E) l.made l.learnt l.label (m j)
      (a.perms (j+1) • r.side (j+1) : Peers E) at mv
    rw [← synchronized r a e hc hd pub j] at mv
    have pass := a.play.pass j valid
    rw [← frames, ← frames] at pass
    obtain ⟨u, walk, move⟩ := (pass_iff L.part (fun q B N l y => L.move q B N l (m j) y)
      (r.word.line j).outside).mpr ⟨_, _, _, mv, pass⟩
    change T.SReach (z j) u at walk
    exact ⟨u, walk.reach, move⟩
  have path (j k) (le : i ≤ j) (jk : j ≤ k) : T.Reach (z j) (z k) := by
    induction k, jk using Nat.le_induction with
    | base => exact .refl _
    | succ k jk ih =>
      obtain ⟨_, pre, mv⟩ := leg k (le.trans jk)
      exact ih.trans (pre.trans (Sys.Reach.move mv))
  refine ⟨fun u => ∃ j ≥ i, z j = u, ⟨i, le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨j, le, rfl⟩
  obtain ⟨k, jk, _, mark⟩ := r.run.marks j
  obtain ⟨u, pre, move⟩ := leg k (le.trans jk)
  have on : m k = true := by simp [m, mark]
  exact ⟨u, z (k+1), (path j k le jk).trans pre, on ▸ move, k+1, (le.trans jk).trans (Nat.le_succ k), rfl⟩

end SSA.Designated.SC.Std.ScriptOffers.Proofs
