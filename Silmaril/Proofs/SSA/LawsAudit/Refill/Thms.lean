module

public import Silmaril.SSA.LawsAudit.Refill.Defs
public import Silmaril.SSA.HeapInterference.Trees

/-!
# An available inhale can still take a vacated cell

New proof of Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§3.10, following Silmaril's `HeapInterference.interference` with the
disjunctive assertion from the note. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Refill.Proofs

open Nom Ref SSA.Std HeapInterference SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private noncomputable abbrev fam (l : 𝔸) : Fam 𝔸 𝔸 (Heap 𝔸) :=
  (eitherCell 𝔸).fam (PUnit.unit, l)

private theorem sat (l x : 𝔸) (p : Heap 𝔸) :
    p ∈ (fam l).sat x ↔ p = Heap.single l (.num 0) ∨ p = Heap.single x (.num 0) := by
  let γ : (model 𝔸).env (.base .loc :: ctx) := ((PUnit.unit, l), x)
  change p ∈ (pt (.var (.s .z)) (numT 0)).sat γ ∨ p ∈ (pt (.var .z) (numT 0)).sat γ ↔ _
  rw [mem_pt, mem_pt, Std.val_var_s, Std.val_var_z, Std.val_var_z, val_numT]

private theorem public_key (l : 𝔸) : l ∈ supp (𝔸 := 𝔸) (fam l) := by
  have h : supp (𝔸 := 𝔸) l ⊆ supp (𝔸 := 𝔸) (fam l) := by
    apply supp_subset
    intro π hπ
    obtain ⟨x, hx⟩ := exists_ne l
    have p := Fam.smul_mem hπ ((sat l x _).mpr (.inl rfl))
    rw [sat, Heap.smul_single] at p
    exact p.elim (fun e => (single_inj e).1) (fun e => (hx (π.injective (single_inj e).1.symm)).elim)
  exact h (by rw [supp_name]; simp)

/-- From every whole heap, a fresh key witnesses the second disjunct. -/
theorem available : (eitherCell 𝔸).Avail := by
  rintro ⟨⟨⟩, l⟩ w
  obtain ⟨x, hx⟩ := w.dom.exists_notMem
  exact ⟨x, _, (sat l x _).mpr (.inr rfl), _, Heap.join_single hx _⟩

/-- Total typing from emp. The exit retains the existential cell. -/
theorem typed : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot
    (.arr .unit (liftA (thr 𝔸) (eitherCell 𝔸).ex).wk Fx.one) (peer 𝔸) .emp
    (Fx.none.both Fx.one)) := by
  refine CDer.inhaleTotal (𝓔 := eff 𝔸) (ε := Fx.one) available ?_
  rw [wk_emp, star_emp]
  refine Std.CDer.exit .tot .unit (Fx.le_refl _) ?_
  rintro ⟨γ, x⟩ _ ⟨h, ht, ho⟩
  exact ⟨⟨x, h⟩, ht, ho⟩

theorem den_peer (l : 𝔸) : (peer 𝔸).den (PUnit.unit, l) = Tree.thrF (ready l).1 := by
  rw [peer, den_inhale]
  unfold ready
  dsimp only
  rw [Tree.thrF_bind]
  congr 1
  funext x
  rw [Tree.thrF_ret]
  rfl

private theorem take (l : 𝔸) : (opponent 𝔸).move (ready l) ∅ true (holding l) := by
  let p := Heap.single l (.num 0)
  have h : supp (𝔸 := 𝔸) (l, p) \ supp (fam l) = ∅ := by
    rw [supp_prod, supp_name, show p = Heap.single l (.num 0) from rfl, Heap.supp_single, Val.supp_num]
    simp [Finset.sdiff_eq_empty_iff_subset]
    exact public_key l
  have o : Res.mk ∅ (l, p) ∈ inhaleSet (fam l) emp :=
    ⟨l, p, p, (sat l l p).mpr (.inl rfl), join_comm (join_emp _), by rw [h]; simp, by rw [h]⟩
  have step : (model 𝔸).Mt.Step (Tree.op (inhaleA (.base .loc) (fam l))) emp ∅ (Tree.ret l) p :=
    Machine.step_op_iff.mpr ⟨_, l, Machine.withGhostT_step_inhale _ _, o,
      Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩
  exact ⟨step.op_bind (sd := {l}) (fun π hπ _ => done_support l π hπ) (Finset.disjoint_empty_left _),
    join_emp _, Finset.disjoint_empty_left _⟩

/-- The parent gives up its cell, the available peer takes it and returns,
and the parent's pending inhale blocks. No fresh name or external frame is needed. -/
theorem blocked (l : 𝔸) (v : Val 𝔸) (n : ℕ) :
    let k := takeBack l (some n) (Tree.ret .unit)
    (model 𝔸).Mt.ARuns (opponent 𝔸) (insert l (supp v)) (giveUp l none k) (Heap.single l v)
      (ready l) ∅ ∅ k emp (holding l) ∧
    (model 𝔸).Mt.Blocked k (Heap.single l (.num 0)) := by
  intro k
  refine ⟨?_, inhale_blocked _ _ _ _ (mem_dom_single ..)⟩
  have s : (model 𝔸).Mt.Step (Tree.op (exhaleA .unit (family l none))) (Heap.single l v) ∅
      (Tree.ret PUnit.unit) emp :=
    Machine.step_exhale_of Heap.w1 (determinate l none) (join_comm (join_emp _)) ⟨v, rfl⟩
  have h : (model 𝔸).Mt.Step (giveUp l none k) (Heap.single l v) ∅ k emp :=
    s.op_bind (sd := {l}) (fun π hπ _ => takeBack_support l _ (done_support l) π hπ)
      (Finset.disjoint_empty_left _)
  have m := Machine.ARuns.move (take l) (join_comm (join_emp (Heap.single l (.num 0))))
    (Finset.disjoint_empty_left ((insert l (supp v)) ∪ ∅)) (Finset.disjoint_empty_left _)
    (Machine.ARuns.refl (M := (model 𝔸).Mt) (E := opponent 𝔸) _ k emp (holding l))
  simpa only [Finset.union_empty] using
    Machine.ARuns.step (join_emp _) h (join_emp _) (Finset.disjoint_empty_left (insert l (supp v))) m

end SSA.LawsAudit.Refill.Proofs
