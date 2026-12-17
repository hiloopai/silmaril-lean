module

public import Silmaril.Proofs.SSA.OfferNI.Edit
import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

/-! Changes of outside part and label permitted in a finite test. -/

@[expose] public section

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w v : A} {T U : Table A} {K : Set (Slot A)} {i : Slot A} {Q : Std.Fml A}
  {r p p' q q' z g g' : Payload A}

structure Change (v : A) (p q : Payload A) : Prop where
  shape : SameLayout p q
  bound : supp (𝔸 := A) q ⊆ insert v (supp p)

theorem Change.self : Change v p p := ⟨⟨rfl, rfl⟩, Finset.subset_insert _ _⟩

theorem Change.join (a : Change v p p') (b : Change v q q') (j : Join p q z) :
    ∃ z', Join p' q' z' ∧ Change v z z' := by
  obtain ⟨z', j', shape⟩ := join_layout a.shape b.shape j
  refine ⟨z', j', shape, ?_⟩
  rw [part_W1 Heap.w1 _ _ _ j, part_W1 Heap.w1 _ _ _ j']
  simpa only [Finset.insert_union, Finset.union_insert, Finset.insert_idem] using
    Finset.union_subset_union a.bound b.bound

theorem cleaned (sat : r ∈ Q.sem) (fresh : v ∉ supp r) :
    Change v r (clean w v Q r) ∧ clean w v Q r ∈ Q.sem ∧ Safe w Q (clean w v Q r) := by
  obtain ⟨shape, ok, safe⟩ := clean_spec (w := w) sat fresh
  refine ⟨⟨shape, ?_⟩, ok, safe⟩
  unfold clean
  split
  · exact Finset.subset_insert _ _
  · exact replace_bound _ _ _

theorem marked (sat : r ∈ Q.sem) (fresh : v ∉ supp r) :
    Change v r (mark w v K i Q r) ∧ supp (𝔸 := A) r ⊆ insert w (supp (mark w v K i Q r)) := by
  classical
  rw [mark]
  split
  · exact ⟨.self, Finset.subset_insert _ _⟩
  refine ⟨(cleaned sat fresh).1, ?_⟩
  unfold clean replace
  split_ifs <;> try exact Finset.subset_insert _ _
  rw [← map_supp]
  intro a ha
  by_cases eq : a = w
  · simp [eq]
  exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
    ⟨a, ha, FinPerm.swap_apply_of_ne_of_ne eq (fun e => fresh (e ▸ ha))⟩)

structure Adapt (w v : A) (K : Set (Slot A)) (T : Table A)
    (g : Payload A) (l : MvLbl A (Heap A) (Std.Fml A) X) (g' h : Payload A)
    (m : MvLbl A (Heap A) (Std.Fml A) X) (h' : Payload A) : Prop where
  before : Change v g h
  after : Change v g' h'
  made : m.made = l.made
  names : m.names ⊆ insert v l.names
  given : l.given ⊆ insert w m.given
  send : Sends w h m
  detect : Output w K T l → ¬ Reads w h m

variable {l : MvLbl A (Heap A) (Std.Fml A) X}

theorem Adapt.same (send : Sends w g l) (signal : Output w K T l → ¬ Reads w g l) :
    Adapt w v K T g l g' g l g' :=
  ⟨.self, .self, rfl, Finset.subset_insert _ _, Finset.subset_insert _ _, send, signal⟩

omit [Infinite A] in
theorem names_union {s t u : Finset A} (h : u ⊆ insert v t) : s ∪ u ⊆ insert v (s ∪ t) := by
  rw [← Finset.union_insert]
  exact Finset.union_subset_union_right h

theorem signal {m : Lbl A (Heap A) (Std.Fml A)} (hit : Holds T i Q r) (slot : readSlot m = some i)
    (out : Output (X := X) w K T (.node m)) : mark w v K i Q r = r ∧ w ∉ supp Q := by
  obtain ⟨_, j, R, p, whereAt, mem, other, off⟩ := out
  rw [slot] at whereAt
  cases whereAt
  have eq : Q = R := by cases i <;> dsimp only [Holds] at hit other <;> simp_all
  exact ⟨kept (fun h => (h mem).elim), eq ▸ off⟩

theorem deny_lock {a : A} {cl : LCell (Std.Fml A)} (j : Join p (cell (Heap A) a cl) g)
    (off : w ∉ supp cl.fml) (has : w ∈ supp r) :
    ¬ (∀ c, g.2.2.1.val a = some c → Safe w c.fml r) := by
  obtain ⟨c, hit, _⟩ := cell_sub (Sub.of_join_right j)
  rw [← (cell_sub_fml (Sub.of_join_right j) hit).1] at off
  exact fun h => h c hit off has

end SSA.Pool.OfferNI.Proofs
