module

public import Silmaril.SSA.RAPrograms.Initialization.Defs
import Silmaril.SSA.RAPrograms.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Ren.Thms

public section

namespace SSA.RAF.Program.Proofs

open Nom Ref SSA.Std Initialization
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {T : sigD16.Ty}
local notation "ResultTy" => ModelD16.ty (modelD16 A) T
local notation "C" => Code Language.region A ResultTy
local notation "Sched" => thrSig A (Language.region.sig A)

private theorem init_support {p : C} {D : Finset A} (h : Supports (↑D : Set A) p) :
    supp (𝔸 := A) (St.init p) ⊆ D := by
  apply supp_subset
  intro π hp
  rw [St.init, St.smul_mk, Tree.smul_fs, h π hp, FMap.smul_empty, FMap.smul_empty]

private theorem folded_support (n : ℕ) (r : Initialization.Body A T) :
    Supports (↑(∅ : Finset A) : Set A) (region (folded n r)) := by
  have hs := Tree.forget_supports (CTmD16.supports_den (folded n r) PUnit.unit)
  erw [supp_punit] at hs
  exact hs

private theorem body_support (r : Initialization.Body A T) (x : A) :
    Supports (↑({x} : Finset A) : Set A) (atLoc r x) := by
  have hs := Tree.forget_supports (CTmD16.supports_den r (PUnit.unit, x))
  erw [supp_prod, supp_punit, supp_name, Finset.empty_union] at hs
  exact hs

private theorem folded_shape (n : ℕ) (r : Initialization.Body A T) :
    region (folded n r) = Tree.node ⟨.inl (.inl SEOpD16.alloc), Val.num n⟩ (atLoc r) := by
  unfold region folded
  simp only [CTmD16.den, ModelD16.act]
  erw [Tree.thrF_node, Tree.bind_node, Tree.forget_node, val_numTD16]
  congr 1
  funext x
  erw [Tree.thrF_ret, Tree.ret_bind]
  rfl

private theorem eager_shape (n : ℕ) (r : Initialization.Body A T) (x : A) :
    atLoc (eager n r) x =
      Tree.node ⟨.inl (.inl SEOpD16.write), (x, Val.num n)⟩ (fun _ => atLoc r x) := by
  unfold atLoc eager
  simp only [CTmD16.den, ModelD16.act]
  erw [Tree.thrF_node, Tree.bind_node, Tree.forget_node, val_pairD16, SSA.Std.val_var_zD16, val_numTD16]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.ret_bind, CTmD16.den_wk]

variable {x : A} {n a : ℕ} {r : Initialization.Body A T} {J K : Archive A}
  {D B : Finset A} {U : RAV.Views A} {f : Control .region A ((modelD16 A).ty T) × RAV.Views A}
  {k : (Language.region.sig A).Kind} {v : (Language.region.sig A).Arg k}
  {κ : (Language.region.sig A).Ret k → Code .region A ((modelD16 A).ty T)} {p : Code .region A ((modelD16 A).ty T)}

private theorem init_node {i : Thr A} {q : (Sched).Act} {t : (Sched).R q → C}
    (base : (St.init p).tree Thr.main = some (Tree.node ⟨.inl k, v⟩ κ))
    (node : (St.init p).tree i = some (Tree.node q t)) :
    i = Thr.main ∧ q.kind = .inl k ∧ Tree.node q t = Tree.node ⟨.inl k, v⟩ κ := by
  have hi : i = Thr.main := by simpa [St.threads_init] using St.mem_threads.mpr ⟨_, node⟩
  rw [hi, base] at node
  have he := Option.some.inj node.symm
  exact ⟨hi, Tree.node_kind_eq he, he⟩

private theorem init_step
    (base : (St.init p).tree Thr.main = some (Tree.node ⟨.inl k, v⟩ κ))
    (h : Step (l := .region) D (St.init p, U) J B f K) :
    ∃ b W, Language.region.act J U.main B K W k v b ∧ f = (St.init (κ b), U.setView Thr.main W) := by
  cases h with
  | base node act _ _ _ =>
    obtain ⟨rfl, hk, he⟩ := init_node base node
    cases Sum.inl.inj hk
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj he
    exact ⟨_, _, act, rfl⟩
  | control act _ =>
    cases act with
    | base _ act _ _ => obtain ⟨_, ho, hb, _⟩ := act; cases ho; exact hb.elim
    | fork node _ _ _ | newlock node _ _ _ => cases (init_node base node).2.1
    | join node _ | detach node _ | acquire node _ | release node _ | destroy node _ =>
      cases (init_node base node).2.1

private theorem eager_node :
    (St.init (atLoc (eager n r) x)).tree Thr.main =
      some (Tree.node ⟨.inl (.inl SEOpD16.write), (x, Val.num n)⟩ (fun _ => atLoc r x)) :=
  (St.tree_init_main ⟨_, body_support _ _⟩).trans (congrArg some (eager_shape ..))

private theorem folded_node :
    (St.init (region (folded n r))).tree Thr.main =
      some (Tree.node ⟨.inl (.inl SEOpD16.alloc), Val.num n⟩ (atLoc r)) :=
  (St.tree_init_main ⟨_, folded_support _ _⟩).trans (congrArg some (folded_shape ..))

private theorem eager_no_step (st : Step D (entry (atLoc (eager n r)) x a) (marked x a) B f K) :
    False := by
  obtain ⟨_, _, act, _⟩ := init_step eager_node st
  cases act.2 with
  | write hl _ =>
    obtain ⟨_, _, tip⟩ := hl
    simp [marked, push, Log.tip] at tip

theorem eager_no_early_read (n : ℕ) (r : Initialization.Body A T) :
    NoEarlyRead (atLoc (eager n r)) := by
  intro x a _ c J run i k node
  cases run with
  | refl => cases (init_node eager_node node).2.1
  | step st _ => exact eager_no_step st

private theorem eager_first (ha : 0 < a) :
    FirstWrite x (entry (atLoc (eager n r)) x a) (marked x a) f K ↔
      ∃ t, a < t ∧ f = entry (atLoc r) x t ∧ K = initAt (fun _ => .empty) .zero x a t (.num n) := by
  constructor
  · intro hw
    unfold entry at hw
    cases hw with
    | write node _ times =>
      obtain ⟨rfl, _, he⟩ := init_node eager_node node
      obtain ⟨hv, rfl⟩ := Tree.node_mk_inj he
      obtain ⟨_, rfl⟩ := Prod.mk.inj hv
      have ht := ((alloc_times (J := fun _ => .empty) (U := .zero) (x := x) rfl).mp
        ⟨⟨ha, Nat.zero_le _, by simp [Log.empty, RA.Hist.empty]⟩, times⟩).2
      refine ⟨_, ht, ?_, rfl⟩
      change (St.init (atLoc r x), RAV.Views.init ((RA.View.zero.set x a).set x _)) = _
      rw [RA.View.set_set]; rfl
  · rintro ⟨t, ht, rfl, rfl⟩
    have times := ((alloc_times (J := fun _ => .empty) (U := .zero) (x := x) rfl).mpr ⟨ha, ht⟩).2
    unfold entry
    rw [← RA.View.set_set .zero x a t]
    exact .write (i := Thr.main) (W := RA.View.zero.set x a) eager_node (by simp [marked, push, Log.tip]) times

private theorem folded_step :
    Step ∅ (start (region (folded n r))) (fun _ => .empty) B f K ↔
      ∃ x a t, B = {x} ∧ 0 < a ∧ a < t ∧ f = entry (atLoc r) x t ∧
        K = initAt (fun _ => .empty) .zero x a t (.num n) := by
  constructor
  · intro st
    obtain ⟨x, _, ⟨hb, act⟩, rfl⟩ := init_step folded_node st
    change A at x
    cases act with
    | alloc _ h₁ h₂ =>
      obtain ⟨ha, ht⟩ := (alloc_times (J := fun _ => .empty) (U := .zero) (x := x) rfl).mp ⟨h₁, h₂⟩
      refine ⟨x, _, _, hb, ha, ht, ?_, rfl⟩
      change (St.init (atLoc r x), RAV.Views.init ((RA.View.zero.set x _).set x _)) = _
      rw [RA.View.set_set]; rfl
  · rintro ⟨x, a, t, rfl, ha, ht, rfl, rfl⟩
    obtain ⟨h₁, h₂⟩ := (alloc_times (J := fun _ => .empty) (U := .zero) (x := x) rfl).mpr ⟨ha, ht⟩
    have hs := Finset.subset_empty.mp (init_support (folded_support n r))
    unfold entry
    rw [← RA.View.set_set .zero x a t]
    refine .base (l := .region) (A := A) (k := .inl SEOpD16.alloc) (i := Thr.main) (b := x)
      folded_node ⟨rfl, .alloc rfl h₁ h₂⟩
      (by simp) (by simp [hs]) ?_
    simp [RAV.Views.supp_eq, RAV.Views.init, RA.View.supp_zero, FMap.supp_empty]

private theorem eager_reserve (n : ℕ) (r : Initialization.Body A T) (x : A) (a : ℕ) :
    reserve {x} ∅ (entry (atLoc (eager n r)) x a).1 = {x} := by
  unfold entry reserve
  rw [Finset.union_empty, Finset.union_eq_left.mpr (init_support (body_support _ _))]

private theorem folded_reserve (n : ℕ) (r : Initialization.Body A T) (B : Finset A) :
    reserve ∅ B (start (region (folded n r))).1 = B := by
  simp [reserve, start, Finset.subset_empty.mp (init_support (folded_support n r))]

theorem eager_fold (n : ℕ) (r : Initialization.Body A T)
    (Q : Finset A → Control .region A ResultTy × RAV.Views A → Archive A → Prop) :
    SplitMay (eager n r) Q ↔
      ∃ B f K, Step ∅ (start (region (folded n r))) (fun _ => .empty) B f K ∧
        Q (reserve ∅ B (start (region (folded n r))).1) f K := by
  constructor
  · rintro ⟨x, a, ha, h⟩
    cases h with
    | step st _ => exact (eager_no_step st).elim
    | write hw hq =>
      obtain ⟨t, ht, hf, hK⟩ := (eager_first ha).mp hw
      rw [eager_reserve] at hq
      refine ⟨{x}, _, _, folded_step.mpr ⟨x, a, t, rfl, ha, ht, hf, hK⟩, ?_⟩
      rwa [folded_reserve]
  · rintro ⟨B, f, K, st, hq⟩
    obtain ⟨x, a, t, rfl, ha, ht, hf, hK⟩ := folded_step.mp st
    rw [folded_reserve] at hq
    refine ⟨x, a, ha, .write ((eager_first ha).mpr ⟨t, ht, hf, hK⟩) ?_⟩
    rwa [eager_reserve]

private theorem folded_no_fault : ¬Fault (start (region (folded n r))) (fun _ => .empty) := by
  intro h
  unfold start at h
  cases h with
  | base node bad =>
    cases Sum.inl.inj (init_node folded_node node).2.1
    exact bad
  | control act =>
    cases act with
    | base _ bad => cases bad
    | join node _ | detach node _ | acquire node _ | release node _ | destroy node _ =>
      cases (init_node folded_node node).2.1

theorem eager_archive_faults (n : ℕ) (r : Initialization.Body A T) :
    SplitMay (eager n r) Faults ↔ Faults ∅ (start (region (folded n r))) (fun _ => .empty) := by
  rw [eager_fold]
  constructor
  · rintro ⟨_, _, _, st, _, _, tail, fault⟩
    exact ⟨_, _, .step st tail, fault⟩
  · rintro ⟨_, _, run, fault⟩
    cases run with
    | refl => exact (folded_no_fault fault).elim
    | step st tail => exact ⟨_, _, _, st, _, _, tail, fault⟩

theorem eager_archive_returns (n : ℕ) (r : Initialization.Body A T) (P : ResultTy → Heap A → Prop) :
    SplitMay (eager n r) (fun D c J => MayReturn D c J P) ↔
      MayReturn ∅ (start (region (folded n r))) (fun _ => .empty) P := by
  rw [eager_fold]
  constructor
  · rintro ⟨_, _, _, st, _, _, y, w, tail, finish⟩
    exact ⟨_, _, y, w, .step st tail, finish⟩
  · rintro ⟨_, _, y, w, run, finish⟩
    cases run with
    | refl =>
      have he := Option.some.inj (folded_node (n := n) (r := r))
      exact (Tree.ret_ne_node _ _ _ (finish.1.1.symm.trans he)).elim
    | step st tail => exact ⟨_, _, _, st, _, _, y, w, tail, finish⟩

theorem eager_archive_diverges (n : ℕ) (r : Initialization.Body A T) :
    SplitMay (eager n r) Diverges ↔ Diverges ∅ (start (region (folded n r))) (fun _ => .empty) := by
  rw [eager_fold]
  constructor
  · rintro ⟨B, f, K, st, Q, hq, next⟩
    refine ⟨fun D c J => (D = ∅ ∧ c = start (region (folded n r)) ∧ J = fun _ => .empty) ∨ Q D c J,
      .inl ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro D c J (⟨rfl, rfl, rfl⟩ | h)
    · exact .inr ⟨B, f, K, st, .inr hq⟩
    · rcases next _ _ _ h with bot | ⟨_, _, _, st', h'⟩
      · exact .inl bot
      · exact .inr ⟨_, _, _, st', .inr h'⟩
  · rintro ⟨Q, h, next⟩
    rcases next _ _ _ h with ⟨i, hi⟩ | ⟨B, f, K, st, hf⟩
    · have hm : i = Thr.main := by simpa [start, St.threads_init] using St.mem_threads.mpr ⟨_, hi⟩
      rw [hm] at hi
      exact (Tree.bot_ne_node _ _ (Option.some.inj (hi.symm.trans folded_node))).elim
    · exact ⟨B, f, K, st, Q, hf, next⟩

theorem reserved_name (n : ℕ) (r : Initialization.Body A T) (x : A) :
    Related {x} (fun _ => .empty) .empty ∧
    (∃ c m, RAV.RPoolStep (RAV.overT A).MR (start (region (folded n r))) .empty {x} c m) ∧
    ¬∃ c J, Step {x} (start (region (folded n r))) (fun _ => .empty) {x} c J := by
  have h : Related ∅ (fun _ : A => .empty) .empty := initial
  refine ⟨⟨h.bound, h.cell, fun _ _ => rfl, h.names.trans (Finset.empty_subset _)⟩, ?_, ?_⟩
  · have st := (folded_step (B := {x}) (n := n) (r := r)).mpr
      ⟨x, 1, 2, rfl, by decide, by decide, rfl, rfl⟩
    obtain ⟨_, _, move, _⟩ := Program.compress_step h Program.paired_init st
    exact ⟨_, _, move⟩
  · rintro ⟨_, _, st⟩
    unfold start at st
    cases st with
    | base _ _ hd _ _ | control _ hd => simp at hd

end
end SSA.RAF.Program.Proofs
