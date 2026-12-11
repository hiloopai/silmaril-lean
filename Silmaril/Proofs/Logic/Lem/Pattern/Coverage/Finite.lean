module

public import Silmaril.Logic.Lem.Pattern.Coverage.Finite.Defs
public import Silmaril.Logic.Lem.Pattern.Expression.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Cube.Proofs
variable {cs : List Cube}

theorem restrict_iff (key : Path) (v : Bool) (bits : Bits) (c : Cube) :
    (∃ d, c.restrict key v = some d ∧ d.accepts bits) ↔
      c.accepts (fun p => if p = key then v else bits p) := by
  unfold restrict
  split
  · rename_i bad
    constructor
    · rintro ⟨d, e, _⟩; cases e
    · intro h
      have := h (key, !v) bad
      simp at this
  · rename_i ok
    simp only [Option.some.injEq, exists_eq_left']
    constructor
    · intro h ⟨p,b⟩ ht
      by_cases eq : p = key
      · subst p
        cases b <;> cases v <;> simp_all
      · simpa [eq] using h (p,b) (List.mem_filter.mpr ⟨ht, by simp [eq]⟩)
    · intro h t ht
      obtain ⟨hc, neq⟩ := List.mem_filter.mp ht
      simpa [bne_iff_ne.mp neq] using h t hc

private theorem split_total (p : Path) (v : Bool) (h : Total cs) :
    Total (cs.filterMap (restrict p v)) := by
  intro bits
  obtain ⟨c,hc,hit⟩ := h (fun j => if j = p then v else bits j)
  obtain ⟨d,hd,yes⟩ := (restrict_iff p v bits c).mpr hit
  exact ⟨d, List.mem_filterMap.mpr ⟨c,hc,hd⟩, yes⟩

private theorem length_le (p : Path) (v : Bool) (rows : List Cube) :
    (rows.filterMap (restrict p v)).flatten.length ≤ rows.flatten.length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    simp only [List.flatten_cons, List.length_append, List.filterMap_cons]
    by_cases e : (p,!v) ∈ c <;> simp only [restrict, e, ↓reduceIte]
    · exact Nat.le_trans ih (Nat.le_add_left ..)
    · simp only [List.flatten_cons, List.length_append]
      exact Nat.add_le_add (List.length_filter_le ..) ih

private theorem length_lt (p : Path) (b v : Bool) (ts : Cube) (rows : List Cube) :
    ((((p,b) :: ts) :: rows).filterMap (restrict p v)).flatten.length <
      (((p,b) :: ts) :: rows).flatten.length := by
  have ih := length_le p v rows
  simp only [List.flatten_cons, List.length_append, List.length_cons, List.filterMap_cons]
  by_cases e : (p,!v) ∈ (p,b) :: ts <;> simp only [restrict, e, ↓reduceIte]
  · omega
  · simp only [List.flatten_cons, List.length_append, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hs := List.length_filter_le (fun t : Path × Bool => t.1 != p) ts
    omega

theorem complete {fuel : Nat} (ok : cs.flatten.length ≤ fuel) (h : Total cs) :
    covers fuel cs = true := by
  induction fuel generalizing cs with
  | zero =>
    rcases cs with _ | ⟨_ | ⟨_,_⟩, _⟩
    · obtain ⟨_, e, _⟩ := h Bits.zero; cases e
    · rfl
    · simp at ok
  | succ k ih =>
    rcases cs with _ | ⟨_ | ⟨⟨p,b⟩,ts⟩, rows⟩
    · obtain ⟨_, e, _⟩ := h Bits.zero; cases e
    · rfl
    · have each (v) := ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (length_lt p b v ts rows) ok)) (split_total p v h)
      simp only [covers, each, Bool.true_and, ite_self]

private theorem total_specialize (g : Cube) (h : Total cs) : Total (specialize g cs) := by
  induction g generalizing cs with
  | nil => exact h
  | cons t _ ih => exact ih (split_total t.1 t.2 h)

theorem specialize_iff {g : Cube} {bits : Bits} (h : g.accepts bits) :
    (∃ d ∈ specialize g cs, d.accepts bits) ↔ ∃ c ∈ cs, c.accepts bits := by
  induction g generalizing cs with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨p,v⟩ := t
    rw [specialize, ih (fun u hu => h u (.tail _ hu))]
    have eq : (fun j => if j = p then v else bits j) = bits := by
      funext j; split
      · subst j; exact (h _ (.head _)).symm
      · rfl
    constructor
    · rintro ⟨d,hd,yes⟩
      obtain ⟨c,hc,e⟩ := List.mem_filterMap.mp hd
      exact ⟨c,hc,eq ▸ (restrict_iff p v bits c).mp ⟨d,e,yes⟩⟩
    · rintro ⟨c,hc,yes⟩
      obtain ⟨d,hd,hb⟩ := (restrict_iff p v bits c).mpr (eq.symm ▸ yes)
      exact ⟨d,List.mem_filterMap.mpr ⟨c,hc,hd⟩,hb⟩

theorem total_branches {ι : Type} (gs : ι → Cube) (parts : ι → List Cube)
    (all : ∀ bits, ∃ i, (gs i).accepts bits) (each : ∀ i, Total (parts i))
    (rows : ∀ i d, d ∈ parts i → ∃ c ∈ cs, c ⊆ gs i ++ d) : Total cs := by
  intro bits
  obtain ⟨i, hi⟩ := all bits
  obtain ⟨d,hd,hb⟩ := each i bits
  obtain ⟨c,hc,sub⟩ := rows i d hd
  exact ⟨c,hc,fun t h => (List.mem_append.mp (sub h)).elim (hi t) (hb t)⟩

theorem total_cases {ι : Type} (gs : ι → Cube) (all : ∀ bits, ∃ i, (gs i).accepts bits) :
    Total cs ↔ ∀ i, Total (specialize (gs i) cs) := by
  refine ⟨fun h i => total_specialize (gs i) h, fun h bits => ?_⟩
  obtain ⟨i, hi⟩ := all bits
  exact (specialize_iff hi).mp (h i bits)

theorem under_iff (path : Path) (c : Cube) (bits : Bits) :
    (under path c).accepts bits ↔ c.accepts (fun p => bits (path ++ p)) := by
  constructor
  · exact fun h t ht => h _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · intro h _ he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact h t ht

private theorem last_step (k : Nat) :
    successors (k+1) = successors k ++ [(List.replicate k false, true)] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ([],true) :: under [false] (successors (k+1)) =
      (([],true) :: under [false] (successors k)) ++ [(List.replicate (k+1) false,true)]
    rw [ih]
    simp [under, List.replicate_succ]

private theorem snoc (bits : Bits) (c : Cube) (path : Path) (v : Bool)
    (h : c.accepts bits) (e : bits path = v) : (c ++ [(path,v)]).accepts bits := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht
  cases List.mem_singleton.mp ht
  exact e

/-- Any sequence of tag bits selects a declared alternative. The last
constructor consumes the remaining prefix without testing a terminal bit. -/
theorem prefix_total (n : Nat) (bits : Bits) :
    ∃ i : Fin (n+1), (if i.val+1 = n+1 then successors i.val else numeral i.val).accepts bits := by
  induction n with
  | zero => exact ⟨0, by simp [successors, accepts]⟩
  | succ k ih =>
    obtain ⟨⟨i,hi⟩,h⟩ := ih
    by_cases eq : i = k
    · subst i
      simp only [↓reduceIte] at h
      cases e : bits (List.replicate k false)
      · refine ⟨⟨k, by omega⟩, ?_⟩
        rw [ite_eq_right (by simp)]
        exact snoc bits _ _ _ h e
      · refine ⟨⟨k+1, by omega⟩, ?_⟩
        simp only [↓reduceIte, last_step]
        exact snoc bits _ _ _ h e
    · refine ⟨⟨i, by omega⟩, ?_⟩
      rw [ite_eq_right (show i+1 ≠ k+1 from by omega)] at h
      rw [ite_eq_right (show i+1 ≠ k+1+1 from by omega)]
      exact h

end Silmaril.Logic.Lem.Pattern.Cube.Proofs

namespace Silmaril.Logic.Lem.Pattern.Expression.Proofs
open Core

theorem admit_iff {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F}
    {n : Nat} (R : Resolver M n) (l : Locals n) (a r : Ty n)
    (body : Surface.Pattern → Resolver.Body F r) (rows : Rows) (span : Surface.Span) :
    (admitWith R l a r body rows span).isOk = true ↔
      TupleArity.Consistent rows.arities ∧ ∃ cs, R.armsWith l a r body rows = .ok cs ∧ covered cs = true := by
  unfold admitWith TupleArity.check
  simp only [← TupleArity.consistent_iff]
  split
  · rename_i h
    simp only [h, true_and, Except.bind]
    split
    · simp_all; rfl
    · split <;> simp_all [Elaboration.reject] <;> rfl
  · simp_all [Elaboration.reject]; rfl

end Silmaril.Logic.Lem.Pattern.Expression.Proofs
