module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Temporary

/-!
A non-equivariant environment tries each name outside a finite set
once, in numerical order. It waits for a view cell to become available.
-/

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

private abbrev W := WStore ℕ Unit
private abbrev T := Tree (raSig ℕ Unit).R Unit

private abbrev enumerate (s : Finset ℕ) (g : W) : Env ℕ W where
  Q := ℕ
  frame q := if q = 0 then emp else g
  move q N mark q' := q' = q + 1 ∧ N = {q} \ s ∧ mark = true

variable {s D B N : Finset ℕ} {h k g : WStore ℕ Unit} {c d : Tree (raSig ℕ Unit).R Unit} {q q' n : ℕ}

private theorem freeRun (fit : ∃ w, Join h g w) (bound : supp (𝔸 := ℕ) h ⊆ s) :
    (raW ℕ Unit).AInfs (enumerate s g) s c h 0 := by
  let I := fun (D : Finset ℕ) (_ : T) k (q : ℕ) => k = h ∧ ∀ a ∈ D, a ∈ s ∨ a < q
  refine AInfs.coind I ⟨rfl, fun _ ha => .inl ha⟩ ?_
  rintro D c k q ⟨eq, inv⟩
  subst k
  obtain ⟨w, j⟩ := fit
  refine ⟨∅, ∅, c, h, q, {q} \ s, q + 1, w, .refl .., ⟨rfl, rfl, rfl⟩, j, ?_, ?_, rfl, ?_⟩
  · simp only [Finset.union_empty]
    apply Finset.disjoint_left.mpr
    intro y hy hd
    obtain ⟨rfl, ns⟩ := Finset.mem_sdiff.mp hy |>.imp_left Finset.mem_singleton.mp
    exact (inv _ hd).elim ns (lt_irrefl _)
  · exact Finset.disjoint_left.mpr fun _ hy hd => (Finset.mem_sdiff.mp hy).2 (bound hd)
  · intro y hy
    simp only [Finset.union_empty, Finset.mem_union] at hy
    rcases hy with a | a
    · exact (inv y a).imp_right Nat.lt_succ_of_lt
    exact .inr (by rw [Finset.mem_singleton.mp (Finset.mem_sdiff.mp a).1]; exact Nat.lt_succ_self _)

private theorem blockedMove (mv : (enumerate s g).move q N true q')
    (dis : Disjoint N D) (hn : n ∉ s) (nd : n ∈ D) (le : q ≤ n) :
    q < q' ∧ q' ≤ n := by
  obtain ⟨rfl, rfl, _⟩ := mv
  have ne : q ≠ n := by
    rintro rfl
    exact Finset.disjoint_left.mp dis (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, hn⟩) nd
  omega

private theorem boundedRun {q q' : (enumerate s g).Q}
    (run : (raW ℕ Unit).ARuns (enumerate s g) D c h q B N d k q')
    (hn : n ∉ s) (nd : n ∈ D) (le : q ≤ n) : q ≤ q' ∧ q' ≤ n := by
  induction run with
  | refl => exact ⟨le_rfl, le⟩
  | step _ _ _ _ _ ih => exact ih (Finset.mem_union_left _ nd) le
  | move mv _ dis _ _ ih =>
    obtain rfl := mv.2.2
    obtain ⟨lt, le'⟩ := blockedMove mv dis hn nd le
    obtain ⟨a, b⟩ := ih (Finset.mem_union_left _ nd) le'
    exact ⟨lt.le.trans a, b⟩

private theorem blocked (hn : n ∉ s) (nd : n ∈ D) (le : q ≤ n)
    (inf : (raW ℕ Unit).AInfs (enumerate s g) D c h q) : False := by
  generalize eq : n - q = fuel
  induction fuel using Nat.strong_induction_on generalizing D c h q with
  | ind fuel ih =>
    obtain ⟨B, N, _, _, p, _, p', _, run, mv, _, dis, _, tail⟩ := inf.unfold
    obtain ⟨lo, hi⟩ := boundedRun run hn nd le
    have keep : n ∈ D ∪ B ∪ N := Finset.mem_union_left _ (Finset.mem_union_left _ nd)
    obtain ⟨lt, hi'⟩ := blockedMove mv dis hn keep hi
    have decrease : ∀ u v : ℕ, u < v → v ≤ n → n - v < n - u := by omega
    exact ih (n - p') (eq ▸ decrease q p' (lo.trans_lt lt) hi') (Finset.mem_union_left _ keep) hi' tail rfl

private theorem cannotStart (clash : ¬ ∃ w, Join h g w) :
    ¬ (raW ℕ Unit).AInfs (enumerate s g) s (temporary 0 c) h 0 := by
  intro inf
  obtain ⟨B, N, _, _, p, _, p', _, run, mv, j, dis, _, tail⟩ := inf.unfold
  cases run with
  | refl =>
    rw [mv.1] at j
    exact clash ⟨_, j⟩
  | move step join _ _ _ =>
    rw [step.1] at join
    exact clash ⟨_, join⟩
  | step _ fork _ fresh rest =>
    obtain ⟨n, _, rfl, _⟩ := temporary_inv fork
    have hn := Finset.disjoint_singleton_left.mp fresh
    have nd : n ∈ s ∪ {n} := Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hi := (boundedRun rest hn nd (Nat.zero_le n)).2
    have keep (B : Finset ℕ) : n ∈ s ∪ ({n} ∪ B) ∪ N := by simp
    obtain ⟨_, hi'⟩ := blockedMove mv dis hn (keep _) hi
    exact blocked hn (Finset.mem_union_left _ (keep _)) hi' tail

private def zeroViews (s : Finset ℕ) : W := by
  let w : Store ℕ Unit := ⟨fun i => if i ∈ s then some (.view View.zero) else none,
    ⟨s, fun _ eq => by by_contra ne; exact eq (ite_eq_right ne)⟩⟩
  refine ⟨w, ?_⟩
  intro _ _ _ _ _ i H key
  by_cases e : i ∈ s <;> simp [w, e] at key

private theorem zeroVal (s : Finset ℕ) (i : ℕ) :
    (zeroViews s).val.val i = if i ∈ s then some (.view View.zero) else none := rfl

/-- Unrestricted environments can detect an otherwise forgotten name.
This example works even if the initial bound must contain any given
finite set, including the supports of the code and store. -/
theorem enumeration_witness :
    ∃ h : WStore ℕ Unit, h.val.val 0 = some (.view View.zero) ∧ h.val.val 1 = some (.view View.zero) ∧
      ∀ s : Finset ℕ, ∃ (D : Finset ℕ) (E : Env ℕ (WStore ℕ Unit)) (q : E.Q),
        s ⊆ D ∧ E.Fits h q ∧
        (raW ℕ Unit).AInfs E D (joinThen 0 1 (Tree.ret ())) h q ∧
        ¬ (raW ℕ Unit).AInfs E D (temporary 0 (joinThen 0 1 (Tree.ret ()))) h q := by
  let h := zeroViews {0, 1}
  let k := zeroViews {0}
  let g := zeroViews {1}
  have a : h.val.val 0 = some (.view View.zero) := by simp [h, zeroVal]
  have b : h.val.val 1 = some (.view View.zero) := by simp [h, zeroVal]
  have drop : k.val = h.val.put 1 none := by
    apply Store.ext_val
    funext y
    by_cases e : y = 1 <;> simp [k, h, zeroVal, Store.put_val, e]
  have j : Join k g h := by
    change Join k.val g.val h.val
    refine ⟨?_, ?_⟩
    · intro y
      by_cases e : y = 0 <;> simp [k, g, zeroVal, e]
    apply Store.ext_val
    funext y
    by_cases e : y = 0 <;> simp [Store.union, h, k, g, zeroVal, e]
  have clash : ¬ ∃ w, Join h g w := by
    rintro ⟨_, e⟩
    have bad := Store.join_none (a := 1) e (by rw [b]; exact Option.some_ne_none _)
    simp [g, zeroVal] at bad
  refine ⟨h, a, b, fun s => ?_⟩
  let D := s ∪ supp k
  let E := enumerate D g
  refine ⟨D, E, 0, Finset.subset_union_left, ⟨_, join_emp h⟩, ?_, cannotStart clash⟩
  have step := joinCopies a b (by decide) drop (Tree.finSupp_ret ())
  have run : (raW ℕ Unit).ARuns E D (joinThen 0 1 (Tree.ret ())) h 0 ∅ ∅ (Tree.ret ()) k 0 := by
    simpa using ARuns.step (E := E) (q := 0) (join_emp h) step (join_emp k)
      (Finset.disjoint_empty_left D) (.refl ..)
  apply run.infs
  rw [Finset.union_empty, Finset.union_empty]
  exact freeRun ⟨_, j⟩ Finset.subset_union_right

end Silmaril.Proofs.SSA.RAMovingFrame
