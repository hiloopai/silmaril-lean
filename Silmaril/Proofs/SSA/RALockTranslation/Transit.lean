module

public import Silmaril.SSA.RALockTranslation.Move.Thms

/-! Executions of individual reserved transfers in Neel Krishnaswami's
named RA lock machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {g : Registry A L El} {i : L} {τ l n : A} {U T : View A} {F : Finset L} {B : Finset A}
  {w : WStore A (Val A)} {z : WStore A (Val A) × Free L}

/-- Split an exit after its first atomic operation, retaining both binder sets. -/
theorem named_op_first {X : Type} [Nominal A X] {a : (raLockSig A (Val A) El).Act}
    {k : (raLockSig A (Val A) El).R a → Tree (raLockSig A (Val A) El).R X} {x : X}
    {u : WStore A (Val A) × Free L}
    (e : (lockMachine g.locks).Exits ((Tree.op a).bind k) u B x z) :
    ∃ b y C D, (lockMachine g.locks).Step (Tree.op a) u C (Tree.ret b) y ∧
      (lockMachine g.locks).Exits (k b) y D x z ∧ B = C ∪ D := by
  erw [← Tree.node_eq_bind] at e
  rcases e.inv with ⟨h, _⟩ | ⟨C, _, y, D, st, ex, he⟩
  · exact (Tree.ret_ne_node _ _ _ h.symm).elim
  obtain ⟨O, b, ho, hm, hb, ⟨s, hs, hd⟩, hw, rfl⟩ := st.node_inv
  exact ⟨b, y, C, D, step_op_iff.mpr
    ⟨O, b, ho, hm, hb, hd.mono_right (supp_subset (Tree.supports_node_act hs)), hw, rfl⟩, ex, he⟩

private theorem one_step {a : (raLockSig A (Val A) El).Act} {b : (raLockSig A (Val A) El).R a}
    {u : WStore A (Val A) × Free L}
    (e : (lockMachine g.locks).Exits (Tree.op a) u B b z) :
    (lockMachine g.locks).Step (Tree.op a) u B (Tree.ret b) z := by
  obtain ⟨O, ho, hm, hb, ha, hw⟩ := exits_op_iff.mp e
  exact step_op_iff.mpr ⟨O, b, ho, hm, hb, ha, hw, rfl⟩

/-- A fork followed by join of its reply yields a copy between two existing views. -/
theorem copyJoin_steps {C : Finset A} {p q : WStore A (Val A)}
    (h : (raW A (Val A)).Step (Tree.op ⟨RKind.fork, τ⟩) w B (Tree.ret n) p)
    (k : (raW A (Val A)).Step (Tree.op ⟨RKind.join, (l, n)⟩) p C (Tree.ret ()) q) :
    ∃ U T, w.val.val τ = some (.view U) ∧ w.val.val l = some (.view T) ∧
      B = {n} ∧ C = ∅ ∧ CopyJoin τ l w n q := by
  obtain ⟨O, _, ho, _⟩ := (Step.of_sub h).node_inv
  obtain ⟨U, hu⟩ := fork_ne_none_iff.mp (ho ▸ Option.some_ne_none O)
  obtain ⟨P, _, hp, _⟩ := (Step.of_sub k).node_inv
  obtain ⟨hn, T, V, ht, hv⟩ := join_ne_none_iff.mp (hp ▸ Option.some_ne_none P)
  obtain ⟨rfl, _, he⟩ := fork_copy hu h
  obtain rfl := (join_views ht hv k).1
  rw [he, Store.put_val_ne _ _ hn] at ht
  exact ⟨U, T, hu, ht, rfl, rfl, p, h, k⟩

/-- Every exit of an actual acquisition removes the free bit and
merges the lock view into the caller. Both views were present. -/
theorem borrow_exit (e : (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) τ)
    (w, Free.some F) B () z) :
    i ∈ F ∧ z.2 = Free.some (F.erase i) ∧ ∃ U T n, w.val.val (g.key i) = some (.view U) ∧
      w.val.val τ = some (.view T) ∧ B = {n} ∧ CopyJoin (g.key i) τ w n z.1 := by
  obtain ⟨b, y, _, _, take, rest, rfl⟩ := named_op_first e
  obtain ⟨hi, _, rfl, rfl⟩ := (take_step g i b y).mp take
  obtain ⟨n, ⟨p, D⟩, _, _, fork, join, rfl⟩ := named_op_first rest
  obtain ⟨rfl, hf⟩ := (memory_step g _ _ _).mp fork
  obtain ⟨he, hj⟩ := (memory_step g _ _ _).mp (one_step join)
  obtain ⟨U, T, hu, ht, rfl, rfl, h⟩ := copyJoin_steps hf hj
  exact ⟨hi, he, U, T, n, hu, ht, by simp, h⟩

/-- Every release merges into the reserved view and sets the bit.
The global release does not check that the bit was absent. -/
theorem return_exit {b : El (g.sort i)}
    (e : (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ) (w, Free.some F) B b z) :
    b = g.index i ∧ z.2 = Free.some (insert i F) ∧ ∃ U T n, w.val.val τ = some (.view U) ∧
      w.val.val (g.key i) = some (.view T) ∧ B = {n} ∧ CopyJoin τ (g.key i) w n z.1 := by
  unfold returnLock transfer at e
  erw [Tree.bind_assoc] at e
  obtain ⟨n, ⟨p, D⟩, _, _, fork, rest, rfl⟩ := named_op_first e
  obtain ⟨rfl, hf⟩ := (memory_step g _ _ _).mp fork
  obtain ⟨_, ⟨q, G⟩, _, _, join, give, rfl⟩ := named_op_first rest
  obtain ⟨rfl, hj⟩ := (memory_step g _ _ _).mp join
  obtain ⟨hb, rfl, rfl⟩ := (give_step g i _ _).mp (one_step give)
  obtain ⟨U, T, hu, ht, rfl, rfl, h⟩ := copyJoin_steps hf hj
  exact ⟨hb, rfl, U, T, n, hu, ht, by simp, h⟩

private theorem step_one {X : Type} [Nominal A X] {a : Tree (raLockSig A (Val A) El).R X}
    {x : X} {u : WStore A (Val A) × Free L}
    (h : (lockMachine g.locks).Step a u B (Tree.ret x) z) :
    (lockMachine g.locks).Exits a u B x z := by
  simpa only [Finset.union_empty] using Exits.step h (.ret _ _)

private theorem copy_run {q : WStore A (Val A)} (h : CopyJoin τ l w n q) (hn : Disjoint {n} ({l} : Finset A)) :
    (lockMachine g.locks).Exits (transfer El τ l) (w, Free.some F) {n} () (q, Free.some F) := by
  obtain ⟨p, hf, hj⟩ := h
  let j : A → Tree (raLockSig A (Val A) El).R Unit := fun m => memOp El ⟨.join, (l, m)⟩
  have hs : FunSupports (↑({l} : Finset A) : Set A) j := by
    intro π hp m
    dsimp only [j, memOp]
    erw [Tree.smul_op (S := raLockSig A (Val A) El)]
    change memOp El (⟨.join, (π l, π m)⟩ : (raSig A (Val A)).Act) = _
    rw [hp l (by simp)]
    rfl
  have fork := (memory_step g (F := F) ⟨.fork, τ⟩ n (p, Free.some F)).mpr ⟨rfl, hf⟩
  have join := (memory_step g (F := F) ⟨.join, (l, n)⟩ () (q, Free.some F)).mpr ⟨rfl, hj⟩
  have ex := Exits.bind hs (step_one fork) hn (step_one join)
  rwa [Finset.union_empty] at ex

/-- A free bit and both views suffice. The temporary binder
can avoid any further finite set. -/
theorem borrow_exists (hi : i ∈ F)
    (hu : w.val.val (g.key i) = some (.view U)) (ht : w.val.val τ = some (.view T)) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) τ)
      (w, Free.some F) {n} () z := by
  obtain ⟨n, q, hd, h⟩ := copyJoin_exists hu ht (D ∪ {τ})
  have ht' := (take_step g (F := F) i (g.index i) (w, Free.some (F.erase i))).mpr ⟨hi, rfl, rfl, rfl⟩
  have run := copy_run (g := g) (F := F.erase i) h (hd.mono_right Finset.subset_union_right)
  have hs : FunSupports (↑({g.key i, τ} : Finset A) : Set A)
      (fun _ : El (g.sort i) => transfer El (g.key i) τ) := fun π hp _ => supports_transfer _ _ π hp
  have ex := Exits.bind hs (step_one ht') (Finset.disjoint_empty_left _) run
  rw [Finset.empty_union] at ex
  exact ⟨n, _, hd.mono_right Finset.subset_union_left, ex⟩

/-- Global release with any initial free bits, choosing a binder
apart from both the requested names and the exhale continuation. -/
theorem return_exists (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ)
      (w, Free.some F) {n} (g.index i) z := by
  let S := supp (𝔸 := A) (g.rel i)
  obtain ⟨n, q, hd, h⟩ := copyJoin_exists hu ht ((D ∪ S) ∪ {g.key i})
  have run := copy_run (g := g) (F := F) h (hd.mono_right Finset.subset_union_right)
  have hg := (give_step g (F := F) i (g.index i) (q, Free.some (insert i F))).mpr ⟨rfl, rfl, rfl⟩
  have hs : FunSupports (↑S : Set A) (fun _ : Unit => exhaleOp (g.family i)) :=
    fun π hp _ => Tree.supports_op (supp_supports (g.rel i)) π hp
  have hD := hd.mono_right Finset.subset_union_left
  have ex := Exits.bind hs run (hD.mono_right Finset.subset_union_right) (step_one hg)
  rw [Finset.union_empty] at ex
  exact ⟨n, _, hD.mono_right Finset.subset_union_left, ex⟩

end SSA.RALockTranslation.Proofs
