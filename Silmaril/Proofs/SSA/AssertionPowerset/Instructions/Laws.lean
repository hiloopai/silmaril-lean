module

public import Silmaril.SSA.AssertionPowerset.Instructions.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Heap.Proofs

open Silmaril.Relational.UB SSA.SepAlg

variable {L V X Y : Type} [DecidableEq L] {a b g w : Heap L V}

theorem union_cell {l : L} {v : V} :
    Union (cell l v) g w ↔ g.get l = none ∧ w = g.put l (some v) := by
  have jl (h : g.get l = none) : Union (cell l v) g (g.put l (some v)) :=
    union_put (join_comm (join_emp g)) h _
  constructor
  · intro j
    have e := j l
    simp [cell, get_put] at e
    exact ⟨e.1, join_func j (jl e.1)⟩
  · rintro ⟨h, rfl⟩
    exact jl h

theorem grows_iff : Grows a b ↔ ∀ i, b.get i = none → a.get i = none := by
  constructor
  · intro h i hi
    cases e : a.get i with
    | none => rfl
    | some v =>
      obtain ⟨w, jw⟩ := h (cell i v) ⟨_, join_comm (union_cell.mpr ⟨hi, rfl⟩)⟩
      have := (union_cell.mp (join_comm jw)).1
      simp [e] at this
  · intro h g j
    exact disjoint_iff.mpr (fun i => ((disjoint_iff.mp j) i).imp (h i) id)

omit [DecidableEq L] in
private theorem single {c : Beh (Heap L V) X} {x : X}
    (hc : ∀ g w, Union a g w → ∃ v, Union b g v ∧ c w = Catastrophic.pure (x, v)) :
    Exact {a} c ∧ ∀ y d, Out c a y d → y = x ∧ d = b := by
  obtain ⟨v, j, e⟩ := hc empty a (join_emp a)
  have eq : v = b := join_func j (join_emp b)
  subst v
  have o (y d) : Out c a y d ↔ y = x ∧ d = b := by
    simp [Out, e, Catastrophic.pure]
  refine ⟨?_, fun y d => (o y d).mp⟩
  rintro _ rfl g w h Q
  obtain ⟨u, ju, eu⟩ := hc g w h
  rw [eu, Catastrophic.wp_pure]
  constructor
  · intro q y d r t jt
    obtain ⟨rfl, rfl⟩ := (o y d).mp r
    rwa [join_func jt ju]
  · exact fun k => k _ _ ((o _ _).mpr ⟨rfl, rfl⟩) u ju

private theorem alloc_exact (v : V) : Exact {empty} (alloc (L := L) v) := by
  rintro _ rfl g w j Q
  have e : w = g := join_func j (join_comm (join_emp g))
  subst w
  rw [wp_alloc]
  constructor
  · intro q l a o t jt
    change _ ∧ a = cell l v at o
    rw [o.2] at jt
    obtain ⟨hl, rfl⟩ := union_cell.mp jt
    exact q l hl
  · intro q l hl
    exact q l (cell l v) ⟨rfl, rfl⟩ _ (union_cell.mpr ⟨hl, rfl⟩)

private theorem spec (f : Op L V X) (a : Heap L V) (ha : a ∈ f.pre) :
    Exact {a} f.run ∧ ∀ x b, Out f.run a x b → b ∈ f.post x := by
  cases f with
  | read l v =>
    change a = cell l v at ha
    subst a
    apply single
    intro g w j
    obtain ⟨_, rfl⟩ := union_cell.mp j
    exact ⟨_, j, by simp [Op.run, read, get_put]⟩
  | write l v =>
    obtain ⟨u, rfl⟩ := ha
    have h (g w : Heap L V) (j : Union (cell l u) g w) :
        ∃ t, Union (cell l v) g t ∧ write l v w = Catastrophic.pure ((), t) := by
      obtain ⟨hl, rfl⟩ := union_cell.mp j
      exact ⟨_, union_cell.mpr ⟨hl, rfl⟩, by simp [write, get_put, put_put]⟩
    exact ⟨(single h).1, fun x b o => ((single h).2 x b o).2⟩
  | free l =>
    obtain ⟨u, rfl⟩ := ha
    have h (g w : Heap L V) (j : Union (cell l u) g w) :
        ∃ t, Union empty g t ∧ free l w = Catastrophic.pure ((), t) := by
      obtain ⟨hl, rfl⟩ := union_cell.mp j
      refine ⟨g, join_comm (join_emp g), ?_⟩
      simp only [free, get_put, put_put]
      rw [← hl, put_get]
    exact ⟨(single h).1, fun x b o => ((single h).2 x b o).2⟩
  | alloc v =>
    change a = empty at ha
    subst a
    exact ⟨alloc_exact v, fun _ _ o => o.2⟩

theorem op_exact (f : Op L V X) : Exact f.pre f.run :=
  fun h hs => (spec f h hs).1 h rfl

theorem op_valid (f : Op L V X) : Triple f.pre f.run f.post :=
  exact_triple (op_exact f) (fun a ha => (spec f a ha).2)

private theorem cell_grows (l : L) (v u : V) : Grows (cell l v) (cell l u) := by
  apply grows_iff.mpr
  intro i
  by_cases e : i = l
  · simp [e, cell, get_put]
  · simp [cell, put, Function.update_of_ne e]

private theorem movement (f : Op L V X) (ha : a ∈ f.pre) {x : X} (hb : b ∈ f.post x) :
    (f.frees = false → Grows a b) ∧ (f.allocates = false → Grows b a) := by
  cases f with
  | read l v =>
    change a = cell l v at ha
    obtain ⟨_, rfl⟩ := hb
    subst a
    exact ⟨fun _ _ j => j, fun _ _ j => j⟩
  | write l v =>
    obtain ⟨u, rfl⟩ := ha
    change b = cell l v at hb
    subst b
    exact ⟨fun _ => cell_grows _ _ _, fun _ => cell_grows _ _ _⟩
  | alloc v =>
    change a = empty at ha
    subst a
    exact ⟨fun _ g _ => ⟨g, join_comm (join_emp g)⟩, fun h => Bool.noConfusion h⟩
  | free l =>
    change b = empty at hb
    subst b
    exact ⟨fun h => Bool.noConfusion h, fun _ g _ => ⟨g, join_comm (join_emp g)⟩⟩

theorem op_noFree (f : Op L V X) (hf : f.frees = false) : NoFree f.pre f.run :=
  fun _ ha _ _ o => (movement f ha (triple_out (op_valid f) ha o)).1 hf

theorem op_noAlloc (f : Op L V X) (hf : f.allocates = false) : NoAlloc f.pre f.run :=
  fun _ ha _ _ o => (movement f ha (triple_out (op_valid f) ha o)).2 hf

theorem op_commutes (f : Op L V X) (g : Op L V Y) (h : f.Independent g) :
    Commutes (star f.pre g.pre) f.run g.run :=
  exact_commutes (op_exact f) (op_exact g)
    (h.1.imp (op_noFree f) (op_noAlloc g)) (h.2.imp (op_noFree g) (op_noAlloc f))

theorem alloc_free_dependent (l : L) (v : V) :
    ¬ Commutes (star {empty} (Set.range (cell l))) (alloc v) (free l) := by
  intro comm
  have mem : cell l v ∈ star {empty} (Set.range (cell l)) :=
    ⟨empty, cell l v, rfl, ⟨v, rfl⟩, join_comm (join_emp _)⟩
  have e := comm L (fun i _ => ret i) (cell l v) mem empty (cell l v) (join_emp _)
  let Q : L × Heap L V → Prop := fun p => p.1 ≠ l
  have safe : Catastrophic.wp Q (seq (alloc v) (fun i => seq (free l) (fun _ => ret i)) (cell l v)) := by
    rw [seq, Catastrophic.wp_bind, wp_alloc]
    intro i hi
    have ne : i ≠ l := by rintro rfl; simp [cell, get_put] at hi
    have e' : ((cell l v).put i (some v)).get l = some v := by
      simp [put, cell, Function.update_of_ne ne.symm]
    simp [seq, free, e', ret, Q, ne]
  rw [e] at safe
  simp only [ret, seq, free, cell, get_put, put_put, Catastrophic.wp_bind,
    Catastrophic.wp_pure, wp_alloc] at safe
  exact safe l (get_put ..) rfl

theorem temporary_returns (v : V) (a : Heap L V) :
    temporary v a = Catastrophic.defined {p | a.get p.1 = none ∧ p.2 = a} := by
  apply wp_ext
  intro Q
  simp only [temporary, seq, Catastrophic.wp_bind, wp_alloc, free, get_put,
    Catastrophic.wp_pure, put_put, ret, Catastrophic.wp_defined, Set.mem_ofPred_eq]
  constructor
  · rintro h ⟨i, b⟩ ⟨hi, eq⟩
    change b = a at eq
    change a.get i = none at hi
    subst b
    simpa only [← hi, put_get] using h i hi
  · intro h i hi
    rw [← hi, put_get]
    exact h (i, a) ⟨hi, rfl⟩

theorem temporary_not_exact (l : L) (v : V) :
    ¬ Exact {empty} (temporary (L := L) v) := by
  intro h
  have e := (exact_iff ..).mp h empty rfl (cell l v) (cell l v) (join_comm (join_emp _))
  have o : Out (temporary v) empty l empty := by
    rw [Out, temporary_returns]; exact ⟨rfl, rfl⟩
  have o' : Out (temporary v) (cell l v) l (cell l v) := by
    rw [Out, e]; exact ⟨empty, o, join_comm (join_emp _)⟩
  rw [Out, temporary_returns] at o'
  have := o'.1
  simp [cell, get_put] at this

end Silmaril.SSA.AssertionPowerset.Heap.Proofs
