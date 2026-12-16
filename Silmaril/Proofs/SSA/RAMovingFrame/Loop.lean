module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Overwrites
import Silmaril.Proofs.SSA.RAMovingFrame.Write
import Silmaril.Proofs.SSA.RAMovingFrame.Repeat
import Silmaril.Proofs.SSA.RAMovingFrame.Interrupted

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {Y : Type} [Nominal A Y] {f g : X → V} {next : X → Y ⊕ X} {s : Finset A}

omit [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y] in
private theorem short (z : X) :
    Tree.dagger (writeRound τ x f next) z =
      storeThen τ x (f z) (Sum.elim Tree.ret (Tree.dagger (writeRound τ x f next)) (next z)) := by
  rw [Tree.dagger_fix, writeRound, storeThen, Tree.bind_node, Tree.ret_bind]
  rfl

omit [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y] in
private theorem long (z : X) :
    Tree.dagger (overwriteRound τ x g f next) z =
      storeThen τ x (g z) (storeThen τ x (f z)
        (Sum.elim Tree.ret (Tree.dagger (overwriteRound τ x g f next)) (next z))) := by
  rw [Tree.dagger_fix, overwriteRound, writeRound, storeThen, Tree.bind_node]
  simp only [storeThen, Tree.bind_node, Tree.ret_bind]

/-- Unroll the actual least-fixed-point loops into the coinductive rewrite. -/
theorem overwrite_dagger (hs : FunSupports (↑s : Set A) (overwriteRound τ x g f next))
    (names : ∀ z, supp (𝔸 := A) (g z) ⊆ insert x (supp (f z))) (z : X) :
    Overwrites τ x (Tree.dagger (writeRound τ x f next) z)
      (Tree.dagger (overwriteRound τ x g f next) z) := by
  let c := Tree.dagger (writeRound τ x f next)
  let d := Tree.dagger (overwriteRound τ x g f next)
  let L := fun p q => p = q ∨ ∃ z, p = c z ∧ q = d z
  refine ⟨L, .inr ⟨z, rfl, rfl⟩, ?_⟩
  rintro p q (same | ⟨i, rfl, rfl⟩)
  · exact .inl same
  refine .inr ⟨f i, g i, _, _, names i, ⟨_, hs.resume.apply (next i)⟩, short i, long i, ?_⟩
  cases next i with
  | inl => exact .inl rfl
  | inr j => exact .inr ⟨j, rfl, rfl⟩

omit [Nominal A X] in
/-- The optimized loop cannot fault on its part. -/
theorem write_loop_safe (cur : AtLast h.val τ x) (z : X) :
    ¬ (raW A V).Faults (Tree.dagger (writeRound τ x f next) z) h := by
  let run := Tree.dagger (writeRound τ x f next)
  have inv {t t' : Tree (raSig A V).R Y} {h k : WStore A V}
      (r : (raW A V).Reaches t h t' k) :
      ∀ i, t = run i → AtLast h.val τ x →
        (∃ y, t' = Tree.ret y) ∨ (∃ j, t' = run j ∧ AtLast k.val τ x) := by
    induction r with
    | refl => exact fun i eq a => .inr ⟨i, eq, a⟩
    | step st r ih =>
      intro i eq a
      rw [eq, show run i = _ from short i] at st
      have cur' := (last_step a st).1
      have eq' := (write_inv st).2.1
      cases nxt : next i with
      | inr j => rw [nxt] at eq'; exact ih j eq' cur'
      | inl y =>
        rw [nxt] at eq'
        rw [eq'] at r
        exact .inl ⟨y, ((raW A V).reaches_eq_of_no_step (fun _ _ _ => (raW A V).not_step_ret) r).1⟩
  rintro ⟨_, _, a, κ, r, eq, fault⟩
  rcases inv r z rfl cur with ⟨y, endAt⟩ | ⟨j, endAt, U, H, hu, hh, _⟩
  · exact Tree.ret_ne_node _ _ _ (endAt.symm.trans eq)
  rw [endAt, show run j = _ from short j] at eq
  have id := Tree.node_act_inj eq
  subst a
  exact sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨U, H, hu, hh⟩) fault

/-- Rounds that always return a back edge really have an infinite execution. -/
theorem write_loop_diverges (hs : FunSupports (↑s : Set A) (writeRound τ x f next))
    (back : ∀ i, ∃ j, next i = .inr j) (cur : AtLast h.val τ x) (z : X) :
    (raW A V).Diverges (Tree.dagger (writeRound τ x f next) z) h := by
  let run := Tree.dagger (writeRound τ x f next)
  refine ⟨fun c h => ∃ i, c = run i ∧ AtLast h.val τ x, ⟨z, rfl, cur⟩, ?_⟩
  rintro c h ⟨i, rfl, cur⟩
  obtain ⟨j, eq⟩ := back i
  have unroll : run i = storeThen τ x (f i) (run j) := by
    rw [show run i = _ from short i, eq]
    rfl
  obtain ⟨U, H, a, k, _⟩ := cur
  obtain ⟨_, w, o⟩ := relStep_ne_none.mp (write_ne_none_iff.mpr ⟨U, H, a, k⟩ :
    (raMachine A V).step ⟨.write, (τ, x, f i)⟩ h.val ≠ none)
  let l : WStore A V := ⟨w, h.wf.write o⟩
  have st := write_step (k := l) ⟨_, hs.dagger.apply j⟩ o
  exact .inr ⟨∅, run j, l, unroll.symm ▸ st, j, rfl, (last_step ⟨U, H, a, k, by assumption⟩ st).1⟩

/-- Concrete constant-payload loops. Both have infinite executions and the
implementation also replays beside every environment fitting the initial part. -/
theorem spin_pair (cur : AtLast h.val τ x) (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    let next := fun _ : Unit => (Sum.inr () : Unit ⊕ Unit)
    let c := Tree.dagger (writeRound τ x (fun _ => v) next) ()
    let d := Tree.dagger (overwriteRound τ x (fun _ => b) (fun _ => v) next) ()
    (raW A V).Diverges c h ∧ (raW A V).Diverges d h ∧
      ∀ E, (∀ q, E.Fits h q) → AlongReplay E c h d h := by
  intro next c d
  have fs : Tree.FinSupp A (writeRound τ x (fun _ => v) next ()) :=
    Tree.finSupp_node_const _ (Tree.finSupp_ret _)
  have gs : Tree.FinSupp A (overwriteRound τ x (fun _ => b) (fun _ => v) next ()) :=
    Tree.finSupp_node_const _ fs
  obtain ⟨s, hs⟩ := fs
  obtain ⟨t, ht⟩ := gs
  have hf : FunSupports (↑s : Set A) (writeRound τ x (fun _ => v) next) :=
    fun π fix _ => hs π fix
  have hg : FunSupports (↑t : Set A) (overwriteRound τ x (fun _ => b) (fun _ => v) next) :=
    fun π fix _ => ht π fix
  have p := overwrite_dagger hg (fun _ => names) ()
  have div := write_loop_diverges hf (fun _ => ⟨(), rfl⟩) cur ()
  refine ⟨div, (overwrites_replay p cur.appends).diverges div, fun E fits => ?_⟩
  apply overwrites_along p cur.appends (write_loop_safe cur ())
  intro q
  obtain ⟨w, j⟩ := fits q
  exact join_seesOld cur j

end Silmaril.Proofs.SSA.RAMovingFrame
