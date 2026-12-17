module

public import Silmaril.SSA.LoopConversion.Simulation

/-! Finite sets of converted entries descend together if every member is accessible. -/

public section
universe u
namespace SSA.LoopConversion.Proofs

variable {α : Type u} {r : α → α → Prop}

/-- A nonempty finite family of successors, with a predecessor for every member. -/
private def BelowSet (r : α → α → Prop) (t s : Set α) : Prop :=
  t.Nonempty ∧ t.Finite ∧ ∀ y ∈ t, ∃ x ∈ s, r y x

private theorem acc_empty : Acc (BelowSet r) ∅ :=
  .intro _ fun _ ⟨⟨y, hy⟩, _, hs⟩ => by
    obtain ⟨_, bad, _⟩ := hs y hy
    exact bad.elim

private theorem acc_union {s t : Set α} (hs : Acc (BelowSet r) s) (ht : Acc (BelowSet r) t) :
    Acc (BelowSet r) (s ∪ t) := by
  induction hs generalizing t with
  | intro s _ ih =>
    refine .intro _ fun v ⟨hne, fin, h⟩ => ?_
    let a := {y ∈ v | ∃ x ∈ s, r y x}
    let b := {y ∈ v | ∃ x ∈ t, r y x}
    have eq : v = a ∪ b := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx | hx, rel⟩ := h y hy
        · exact .inl ⟨hy, x, hx, rel⟩
        · exact .inr ⟨hy, x, hx, rel⟩
      · exact fun h => h.elim And.left And.left
    have hb : Acc (BelowSet r) b := by
      by_cases hb : b.Nonempty
      · exact ht.inv ⟨hb, fin.subset (fun _ h => h.1), fun _ h => h.2⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hb]
        exact acc_empty
    rw [eq]
    by_cases ha : a.Nonempty
    · exact ih a ⟨ha, fin.subset (fun _ h => h.1), fun _ h => h.2⟩ hb
    · rwa [Set.not_nonempty_iff_eq_empty.mp ha, Set.empty_union]

private theorem acc_of_singletons {s : Set α} (fin : s.Finite)
    (hs : ∀ x ∈ s, Acc (BelowSet r) {x}) : Acc (BelowSet r) s := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact acc_empty
  | @insert x s _ _ ih =>
    exact acc_union (hs x (Set.mem_insert _ _)) (ih (fun y hy => hs y (Set.mem_insert_of_mem _ hy)))

private theorem acc_of_finite {s : Set α} (fin : s.Finite) (hs : ∀ x ∈ s, Acc r x) :
    Acc (BelowSet r) s := by
  apply acc_of_singletons fin
  intro x hx
  have h := hs x hx
  clear hs hx
  induction h with
  | intro x _ ih =>
    refine .intro _ fun t ⟨_, ht, step⟩ => acc_of_singletons ht fun y hy => ?_
    obtain ⟨_, rfl, h⟩ := step y hy
    exact ih y h

open Nom SepAlg Machine

variable {A W X Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {M : Machine A S W} {s : Finset A} {I : X → W → Prop} {J : Z → W → Prop}
  {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {x : X} {y : Y} {z : Z} {w v r : W}

variable {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}

theorem finite_exits (steps : ∀ a w O, M.step a w = some O → O.Finite)
    {e : Tree S.R X} (ends : ¬ M.Diverges e w) :
    {p : X × W | M.Exits e w ∅ p.1 p.2}.Finite := by
  let out e w := {p : X × W | M.Exits e w ∅ p.1 p.2}
  by_contra inf
  apply ends
  refine ⟨fun e w => ¬ (out e w).Finite, inf, ?_⟩
  intro t u many
  rcases Tree.cases t with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .inl rfl
  · apply False.elim
    apply many
    refine (Set.finite_singleton (y,u)).subset fun p ex => ?_
    obtain ⟨_, hy, hu⟩ := (exits_ret_iff M).mp ex
    exact Prod.ext hy hu
  let C := {p : S.R a × W | M.ActStep a u ∅ p.1 p.2 ∧ Avoids (∅ : Finset A) (Tree.node a κ)}
  have fin : C.Finite := by
    rcases C.eq_empty_or_nonempty with hz | ⟨_, ⟨O, st, _⟩, _⟩
    · rw [hz]; exact Set.finite_empty
    · have injective : Function.Injective (Res.mk (∅ : Finset A) : S.R a × W → _) :=
        fun _ _ eq => (Res.eq_of_mk_eq_mk_empty eq).1
      refine ((steps a u O st).preimage injective.injOn).subset ?_
      rintro p ⟨⟨_, st', h, _⟩, _⟩
      obtain rfl := Option.some.inj (st'.symm.trans st)
      exact h
  have next : ∃ p ∈ C, ¬ (out (κ p.1) p.2).Finite := by
    by_contra! small
    apply many
    refine (fin.biUnion small).subset ?_
    intro p ex
    obtain ⟨B, b, v, D, st, av, tail, eq⟩ := exits_node_iff.mp ex
    obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp eq.symm
    exact Set.mem_iUnion₂.mpr ⟨(b,v), ⟨st, av⟩, tail⟩
  obtain ⟨⟨b,v⟩, ⟨st,av⟩, tail⟩ := next
  exact .inr ⟨∅, κ b, v, step_node_iff.mpr ⟨b, st, av, rfl⟩, tail⟩

theorem backward_finite (L : Bridge M sem) (a : Body M s I c) (b : Body M s J d)
    (k : Conversion M s I J m)
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (c x) (hat m)) (Tree.bind (m x) d))
    (fin : ∀ x w, I x w → {p : Z × W | M.Exits (m x) w ∅ p.1 p.2}.Finite)
    (hi : I x w) :
    Below M sem s x w (Tree.dagger c x) (Tree.bind (m x) (Tree.dagger d)) := by
  apply (backward_iff_div L a b k sq hi).mpr
  intro div
  let R (t u : Z × W) := M.Exits (d u.1) u.2 ∅ (.inr t.1) t.2
  let fiber i u := {p : Z × W | M.Exits (m i) u ∅ p.1 p.2}
  have hsq i u (hx : I i u) :=
    (below_iff L (support_bind a.support (hat_support k)) (support_bind k.support b.support)
      (square_safe L.eqv a k hx) (prefix_safe L.eqv k hx b.actions b.safe)).mp (sq i u hx)
  have sd : FunSupports (↑s : Set A) (Sum.elim Tree.ret (Tree.dagger d)) :=
    fun π hp t => by cases t with
      | inl y => exact Tree.smul_ret π y
      | inr z => exact b.support.dagger π hp z
  -- An inaccessible converted entry already sustains infinitely many rounds.
  by_cases all : ∀ p ∈ fiber x w, Acc R p
  swap
  · push Not at all
    obtain ⟨⟨j,t⟩, cv, inf⟩ := all
    refine ⟨j, t, cv, LoopDiverges.diverges L.eqv b.support (Finset.Subset.refl s) ?_⟩
    refine ⟨fun j t => ¬ Acc R (j,t), inf, fun j t h => .inr ?_⟩
    have step : ∃ p, R p (j,t) ∧ ¬ Acc R p := by
      by_contra! no
      exact h (.intro _ no)
    obtain ⟨⟨j',t'⟩, ex, tail⟩ := step
    exact ⟨∅, j', t', ex, Finset.disjoint_empty_left _, tail⟩
  -- Otherwise the entire finite family is accessible. Each successor
  -- family strictly descends, so this path must diverge inside a round.
  have acc := acc_of_finite (fin x w hi) all
  suffices aux : ∀ U, Acc (BelowSet R) U → ∀ i u, fiber i u = U → I i u → M.LoopDiverges c s i u →
      ∃ j t, M.Exits (m i) u ∅ j t ∧ M.Diverges (Tree.dagger d j) t from
    aux _ acc x w rfl hi (div.rounds L.eqv a.support s)
  intro U ac
  induction ac with
  | intro U _ ih =>
    rintro i u rfl hx inf
    rcases inf.unfold with hd | ⟨_, i', u', ex, _, tail⟩
    · have out := (hsq i u hx).2 ((square_div L.eqv a k hx).mpr hd)
      rcases (bind_div L.eqv (k.support.apply i) b.support (k.actions i)).mp out with
        bad | ⟨j,t,cv,dv⟩
      · exact (k.ends i u hx bad).elim
      · refine ⟨j, t, cv, ?_⟩
        rw [Tree.dagger_fix]
        exact dv.bind_left L.eqv sd
    · have old := noNames (a.actions i) ex ▸ ex
      have hn := a.next hx old
      obtain ⟨j, t, cv⟩ := conversion_exit L k hn
      have step : BelowSet R (fiber i' u') (fiber i u) := by
        refine ⟨⟨(j,t), cv⟩, fin i' u' hn, ?_⟩
        rintro ⟨z, v⟩ next
        have out := (hsq i u hx).1 _ _ ((square_more L.eqv a k).mpr ⟨i', u', old, next⟩)
        obtain ⟨j, t, cv, e⟩ :=
          (bind_exit L.eqv (k.support.apply i) b.support (k.actions i) b.actions).mp out
        exact ⟨(j,t), cv, e⟩
      obtain ⟨z, v, hz, dv⟩ := ih _ step _ _ rfl hn tail
      obtain ⟨⟨j,t⟩, cv, e⟩ := step.2.2 (z,v) hz
      refine ⟨j, t, cv, ?_⟩
      rw [Tree.dagger_fix]
      exact Diverges.bind_right sd e (Finset.disjoint_empty_left _) dv

end SSA.LoopConversion.Proofs
