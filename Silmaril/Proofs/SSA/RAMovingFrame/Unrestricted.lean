module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Temporary
import Silmaril.Proofs.SSA.RAMovingFrame.Enumeration
import Silmaril.Proofs.SSA.RAMovingFrame.Nominal

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {h k : WStore A V} {c d : Tree (raSig A V).R X} {B : Finset A}
  {τ y : A} {U : View A} {z z' : X}

private theorem joinInv (st : (raW A V).Step (joinThen τ y c) h B d k) :
    d = c ∧ ∃ U M, h.val.val τ = some (.view U) ∧ h.val.val y = some (.view M) ∧
      k.val = (h.val.put y none).put τ (some (.view (U ⊔ M))) := by
  obtain ⟨_, _, hs, hm, sub, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain ⟨_, _, _, _, _, a, b, ⟨U, M, rfl, rfl, rfl, rfl⟩, put⟩ := (relStep_mem hs hm sub).2
  exact ⟨eq, U, M, a, b, put⟩

private theorem joinSafe (a : h.val.val τ = some (.view U)) (b : h.val.val y = some (.view U))
    (ne : τ ≠ y) : ¬ (raW A V).Faults (joinThen τ y (Tree.ret z)) h := by
  intro f
  rcases faults_node f with bad | ⟨_, _, _, st, tail⟩
  · exact sub_step_ne_none.mpr (join_ne_none_iff.mpr ⟨ne, U, U, a, b⟩) bad
  rw [(joinInv st).1] at tail
  exact (raW A V).not_faults_ret tail

private theorem temporarySafe (key : h.val.val τ = some (.view U)) :
    ¬ (raW A V).Faults (temporary τ (Tree.ret z)) h := by
  intro f
  rcases faults_node f with bad | ⟨_, _, k, st, tail⟩
  · exact sub_step_ne_none.mpr (fork_ne_none_iff.mpr ⟨U, key⟩) bad
  obtain ⟨y, M, _, fresh, a, put, eq⟩ := temporary_inv st
  have ne : τ ≠ y := fun e => fresh (e ▸ Store.mem_supp_of_val a)
  rw [eq] at tail
  apply joinSafe (U := M) _ _ ne tail
  · rw [put, Store.put_val_ne _ _ ne, a]
  · rw [put, Store.put_val_self]

private theorem temporaryExit (e : (raW A V).Exits (temporary τ (Tree.ret z)) h B z' k) : k = h := by
  obtain ⟨_, _, _, _, st, tail, _⟩ := exits_node e
  obtain ⟨y, M, _, fresh, key, put, eq⟩ := temporary_inv st
  have ne : τ ≠ y := fun e => fresh (e ▸ Store.mem_supp_of_val key)
  rw [eq] at tail
  obtain ⟨_, _, _, _, join, last, _⟩ := exits_node tail
  obtain ⟨endAt, U, T, a, b, drop⟩ := joinInv join
  rw [endAt] at last
  rw [((raW A V).exits_ret_iff.mp last).2.2]
  rw [put, Store.put_val_ne _ _ ne, key] at a
  rw [put, Store.put_val_self] at b
  cases a
  cases b
  have keep : M ⊔ M = M := View.ext_ts (funext fun _ => max_self _)
  apply Subtype.ext
  rw [drop, put, keep]
  apply Store.ext_val
  funext t
  by_cases et : t = τ
  · subst t; rw [Store.put_val_self, key]
  by_cases ey : t = y
  · subst t
    rw [Store.put_val_ne _ _ et, Store.put_val_self]
    exact (not_ne_iff.mp fun e => fresh (Store.val_ne_none_mem_supp _ e)).symm
  simp [Store.put_val, et, ey]

private theorem unroll (first : Bool) :
    Tree.dagger (releaseBody first) false =
      if first then temporary 0 (joinThen 0 1 (Tree.ret ())) else joinThen 0 1 (Tree.ret ()) := by
  have last : Tree.dagger (releaseBody first) true = joinThen 0 1 (Tree.ret ()) := by
    rw [Tree.dagger_fix]
    simp [releaseBody, joinThen, Tree.bind_node, Tree.ret_bind]
  rw [Tree.dagger_fix]
  cases first <;> simp [releaseBody, temporary, joinThen, Tree.bind_node, Tree.ret_bind, last]

private theorem bothSupported : ∃ s : Finset ℕ, ∀ a, FunSupports (↑s : Set ℕ) (releaseBody a) := by
  have step : Tree.FinSupp ℕ (releaseBody false true) :=
    Tree.finSupp_node_const _ (Tree.finSupp_ret _)
  have ret : Tree.FinSupp ℕ (releaseBody false false) := Tree.finSupp_ret _
  obtain ⟨s, hs⟩ := step
  obtain ⟨t, ht⟩ := ret
  let u := insert 0 (s ∪ t)
  have hu := hs.mono (Finset.coe_subset.mpr (show s ⊆ u from
    Finset.subset_union_left.trans (Finset.subset_insert ..)))
  have hv := ht.mono (Finset.coe_subset.mpr (show t ⊆ u from
    Finset.subset_union_right.trans (Finset.subset_insert ..)))
  have hw := supportsTemporary (τ := 0) (s := u) (Finset.mem_insert_self ..) hv
  refine ⟨u, fun a π fix i => ?_⟩
  cases i
  · cases a
    · exact hv π fix
    · exact hw π fix
  · exact hu π fix

private theorem bothBack (a i : Bool) {B : Finset ℕ} {h k : WStore ℕ Unit} {next : Bool}
    (e : (raW ℕ Unit).Exits (releaseBody a i) h B (.inr next) k) : k = h := by
  cases i
  · cases a
    · exact ((raW ℕ Unit).exits_ret_iff.mp e).2.2
    · exact temporaryExit e
  · obtain ⟨_, _, _, _, st, tail, _⟩ := exits_node e
    rw [(joinInv st).1] at tail
    cases ((raW ℕ Unit).exits_ret_iff.mp tail).2.1

/-- Even supported, safe bodies that preserve the same back-edge
invariant and refine in every moving frame need not do so after iteration. -/
theorem unrestricted_loop_counterexample :
    ∃ (h : WStore ℕ Unit) (s : Finset ℕ),
      (∀ a, FunSupports (↑s : Set ℕ) (releaseBody a)) ∧
      (∀ a i, ¬ (raW ℕ Unit).Faults (releaseBody a i) h) ∧
      (∀ a i B z k, (raW ℕ Unit).Exits (releaseBody a i) h B (.inr z) k → k = h) ∧
      (∀ i, (raW ℕ Unit).RefAlong (releaseBody false i) (releaseBody true i) h) ∧
      ¬ (raW ℕ Unit).RefAlong (Tree.dagger (releaseBody false) false)
        (Tree.dagger (releaseBody true) false) h := by
  obtain ⟨h, a, b, env⟩ := enumeration_witness
  obtain ⟨s, supports⟩ := bothSupported
  refine ⟨h, s, supports, ?_, fun u i _ _ _ e => bothBack u i e, ?_, ?_⟩
  · intro u i
    cases i
    · cases u
      · exact (raW ℕ Unit).not_faults_ret
      · exact temporarySafe a
    · exact joinSafe a b (by decide)
  · intro i
    cases i
    · exact temporary_along a _
    · exact RefAlong.refl _ _
  · intro ref
    obtain ⟨D, E, q, _, fit, inf, no⟩ := env (s ∪ supp h)
    simp only [unroll, Bool.false_eq_true, ↓reduceIte] at ref
    exact no (ref.infs E D q fit inf)

/-- Even a common continuation can distinguish a name forgotten in
a prefix's nominal outcome when the environment is unrestricted. -/
theorem unrestricted_bind_counterexample :
    let c := (Tree.ret () : Tree (raSig ℕ Unit).R Unit)
    let d := temporary 0 c
    let f := fun _ : Unit => joinThen 0 1 c
    ∃ h : WStore ℕ Unit, (raW ℕ Unit).RefAlong c d h ∧
      ¬ (raW ℕ Unit).RefAlong (Tree.bind c f) (Tree.bind d f) h := by
  intro c d f
  obtain ⟨h, a, _, env⟩ := enumeration_witness
  refine ⟨h, temporary_along a (), fun ref => ?_⟩
  obtain ⟨D, E, q, _, fit, inf, no⟩ := env (supp h)
  simp only [d, c, f, temporary, joinThen, Tree.bind_node, Tree.ret_bind] at ref
  exact no (ref.infs E D q fit inf)

/-- The very same loops refine in Krishnaswami's named moving-frame order. -/
theorem release_separates_orders :
    let c := Tree.dagger (releaseBody false) false
    let d := Tree.dagger (releaseBody true) false
    ∃ (h : WStore ℕ Unit) (s : Finset ℕ),
      (raW ℕ Unit).RefNom s c d h ∧ ¬ (raW ℕ Unit).RefAlong c d h := by
  intro c d
  obtain ⟨h, s, hs, safe, back, ref, fail⟩ := unrestricted_loop_counterexample
  refine ⟨h, s ∪ supp false ∪ supp h, ?_, fail⟩
  apply nominal_dagger (hs false) (hs true) (fun _ k => k = h) _ _ _ rfl
  · rintro i _ rfl
    exact safe false i
  · rintro i _ B z k rfl e
    exact back false i B z k e
  · rintro i _ rfl
    have r := ref i
    exact ⟨fun E _ D q _ _ _ => r.exits E D q, fun E _ D q _ _ _ => r.covers E D q,
      fun E _ D q _ _ _ => r.divAt E D q, fun E _ D q _ _ _ => r.infs E D q⟩

end Silmaril.Proofs.SSA.RAMovingFrame
