module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Watch.Defs

/-!
# Independent changes of names up to first contact

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

namespace Proofs

variable {G D : Finset A} {u v : State S E}

-- Ask for productivity only at the successor of a step or a move.
private def live {Z : Type u} (U : Sys Z) : Sys Z :=
  ⟨fun s t => U.step s t ∧ U.Inf t, fun s b t => U.move s b t ∧ U.Inf t, U.bot⟩

private theorem live_reach {Z : Type u} {U : Sys Z} {s t : Z}
    (r : U.Reach s t) (i : U.Inf t) : (live U).Reach s t := by
  induction r with
  | refl => exact .refl _
  | tail _ e ih =>
    apply Relation.ReflTransGen.tail (ih (i.of_reach (.single e)))
    rcases e with h | ⟨b, h⟩
    · exact .inl ⟨h, i⟩
    · exact .inr ⟨b, h, i⟩

private theorem live_inf {Z : Type u} {U : Sys Z} {s : Z} (i : U.Inf s) : (live U).Inf s := by
  refine ⟨U.Inf, i, ?_⟩
  intro v h
  obtain ⟨x, y, r, m, tail⟩ := h.unfold
  exact ⟨x, y, live_reach r (tail.of_move m), ⟨m, tail⟩, tail⟩

theorem supports_erase_iff {Z : Type u} [MulAction (FinPerm A) Z] {z : Z} {i : A}
    (h : Supports (↑D : Set A) z) :
    Supports (↑(D.erase i) : Set A) z ↔ ∃ U : Finset A, i ∉ U ∧ Supports (↑U : Set A) z := by
  refine ⟨fun ok => ⟨D.erase i, Finset.notMem_erase _ _, ok⟩, ?_⟩
  rintro ⟨U, hi, ok⟩
  exact (h.inter ok).mono (Finset.coe_subset.mpr fun _ m =>
    Finset.mem_erase.mpr ⟨fun eq => hi (eq ▸ (Finset.mem_inter.mp m).2), (Finset.mem_inter.mp m).1⟩)

private theorem watch_if_free :
    Sys.Sim (live (sys M sem E)) (watch M sem E)
      (fun u v => v.1 = u ∧ ∀ i ∈ v.2, ¬ Exposed M sem E i u) where
  bot := by rintro _ ⟨_, I⟩ ⟨rfl, _⟩ h; exact h
  step := by
    rintro _ ⟨_, I⟩ w ⟨rfl, free⟩ ⟨e, _⟩
    exact ⟨(w, _), ⟨e, rfl⟩, rfl, fun i hi c => free i hi.1 (.pre ⟨trivial, hi.2⟩ (.inl e) c)⟩
  move := by
    rintro _ ⟨_, I⟩ b w ⟨rfl, free⟩ ⟨e, tail⟩
    refine ⟨b, (w, _), ⟨?_, rfl⟩, id, rfl,
      fun i hi c => free i hi.1 (.pre ⟨trivial, hi.2⟩ (.inr ⟨b, e⟩) c)⟩
    cases e with
    | mk fit move mv fit' disj =>
      refine EMove.mk fit ⟨move, ?_⟩ mv fit' disj
      intro i hi
      by_contra fail
      apply free i hi.1 (.now ⟨trivial, hi.2⟩ (b := b) ?_ tail)
      exact EMove.mk fit ⟨move, fail⟩ mv fit' disj

theorem exposed_of_blocked {I : Set A} (yes : (sys M sem E).Inf u)
    (no : ¬ (watch M sem E).Inf (u, I)) : ∃ i ∈ I, Exposed M sem E i u := by
  by_contra! free
  exact no (watch_if_free.inf ⟨rfl, free⟩ (live_inf yes))

omit [DecidableEq A] [Infinite A] in
theorem product_fixes {Z : Type u} [MulAction (FinPerm A) Z] (ps : List (FinPerm A))
    (z : Z) (h : ∀ π ∈ ps, π • z = z) : ps.prod • z = z := by
  induction ps with
  | nil => simp
  | cons π l ih =>
    rw [List.prod_cons, mul_smul, ih (fun ρ hr => h ρ (.tail _ hr)), h π (.head _)]

omit [DecidableEq A] [Infinite A] in
theorem product_fixes_name (ps : List (FinPerm A)) (i : A) (h : ∀ π ∈ ps, π i = i) :
    ps.prod i = i := by
  induction ps with
  | nil => rfl
  | cons π l ih =>
    rw [List.prod_cons, FinPerm.mul_apply, ih (fun ρ hr => h ρ (.tail _ hr)), h π (.head _)]

omit [Infinite A] in
theorem map_reserved (π : FinPerm A) (fix : ∀ i ∉ D, π i = i) : D.map π.toEmbedding = D := by
  ext i
  rw [FinPerm.mem_map]
  by_cases h : i ∈ D
  · refine iff_of_true ?_ h
    by_contra hi
    have := fix _ hi
    have hi' : π (π⁻¹ i) = i := π.toPerm.apply_symm_apply i
    rw [hi'] at this
    exact hi (this ▸ h)
  · rw [FinPerm.inv_apply_of_fixes (fix i h)]

private abbrev peer (ps : List (FinPerm A)) (s : State S E) : State S E :=
  (s.1, s.2.1, ps.prod • s.2.2)

/-- The pool and the observer each distinguish the renaming. -/
@[expose] def Shared (π : FinPerm A) (s : State S E) : Prop :=
  π • s.2.1 ≠ s.2.1 ∧ π • s.2.2 ≠ s.2.2

/-- A second monitor, tracking active permutations in a padded copy
of the run. Only those that still act on both sides constrain a move. -/
@[expose] def masked (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Env A W F X) [MulAction (FinPerm A) E.Q] : Sys (State S E × Set (FinPerm A)) where
  bot u := (sys M sem E).bot u.1
  step u v := (sys M sem E).step u.1 v.1 ∧ v.2 = {π ∈ u.2 | Shared π u.1}
  move u b v := EMove sem E.part (fun q B N l q' => E.move q B N l b q' ∧
    ∀ π ∈ u.2, Shared π u.1 → π • l = l ∧ π • E.part q' = E.part q') u.1 v.1 ∧
    v.2 = {π ∈ u.2 | Shared π u.1}

variable {K : Set (FinPerm A)}

private structure Ready (K : Set (FinPerm A))
    (G : Finset A) (ps : List (FinPerm A)) (s : State S E) : Prop where
  commute : ∀ π ∈ ps, ∀ ρ ∈ ps, Commute π ρ
  fixed : ∀ π ∈ ps, ∀ a ∈ G, π a = a
  reserved : ∀ π ∈ ps, ∀ a ∉ s.1, π a = a
  part : ∀ π ∈ ps, π • E.part s.2.2 = E.part s.2.2
  mem : ∀ π ∈ ps, π ∈ K

-- A discharged renaming becomes either trivial or global.
private inductive Related (K : Set (FinPerm A))
    (G : Finset A) (s : State S E) : State S E → Prop
  | active (ps : List (FinPerm A)) : Ready K G ps s → (∀ π ∈ ps, Shared π s) →
      Related K G s (peer ps s)
  | global {t} (π : FinPerm A) : (∀ i ∈ G, π i = i) → Related K G s t →
      Related K G s (stSmul π t)

omit [Infinite A] in
private theorem normalize (ps : List (FinPerm A)) (h : Ready K G ps u) :
    Related K G u (peer ps u) := by
  by_cases active : ∀ π ∈ ps, Shared π u
  · exact .active ps h active
  push Not at active
  obtain ⟨π, hm, lost⟩ := active
  obtain ⟨l, r, hp⟩ := List.append_of_mem hm
  have sub : ∀ ρ ∈ l ++ r, ρ ∈ ps := by simp [hp]; tauto
  have hr : Ready K G (l ++ r) u :=
    ⟨fun a ha b hb => h.commute a (sub a ha) b (sub b hb), fun a ha => h.fixed a (sub a ha),
      fun a ha => h.reserved a (sub a ha), fun a ha => h.part a (sub a ha), fun a ha => h.mem a (sub a ha)⟩
  have small := normalize (l ++ r) hr
  have cl := Commute.list_prod_right l π fun ρ hr => h.commute π hm ρ (sub _ (List.mem_append_left _ hr))
  have cr := Commute.list_prod_right r π fun ρ hr => h.commute π hm ρ (sub _ (List.mem_append_right _ hr))
  by_cases pool : π • u.2.1 = u.2.1
  · have global := Related.global π (h.fixed π hm) small
    have eq : ps.prod = π * (l ++ r).prod := by
      rw [hp, List.prod_append, List.prod_cons, List.prod_append, ← mul_assoc, ← cl.eq, mul_assoc]
    simpa only [peer, stSmul, map_reserved π (h.reserved π hm), pool, eq, mul_smul] using global
  · have state : π • u.2.2 = u.2.2 := by by_contra h'; exact lost ⟨pool, h'⟩
    have eq : ps.prod = (l ++ r).prod * π := by
      rw [hp, List.prod_append, List.prod_cons, List.prod_append, cr.eq, mul_assoc]
    simpa only [peer, eq, mul_smul, state] using small
termination_by ps.length
decreasing_by simp [hp]

private theorem Ready.next {ps : List (FinPerm A)} (h : Ready K G ps u)
    (ha : ∀ π ∈ ps, Shared π u) (e : (sys M sem E).tr u v)
    (part : ∀ π ∈ ps, π • E.part v.2.2 = E.part v.2.2) : Ready {π ∈ K | Shared π u} G ps v := by
  have grows : u.1 ⊆ v.1 := by
    rcases e with h | ⟨b, h⟩ <;> cases h <;>
      exact Finset.subset_union_left.trans Finset.subset_union_left
  exact ⟨h.commute, h.fixed, fun a mem i hv => h.reserved a mem i fun hu => hv (grows hu),
    part, fun a mem => ⟨h.mem a mem, ha a mem⟩⟩

variable (en : E.Named G) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include en he hs in
private theorem forward : Sys.Sim (masked M sem E) (sys M sem E) (fun x => Related x.2 G x.1) where
  bot := by
    rintro ⟨u, K⟩ v h hb
    induction h with
    | active => exact hb
    | global π fix _ ih => exact (sys_smul he hs en fix).bot _ _ rfl ih
  step := by
    rintro ⟨u, K⟩ v ⟨w, K'⟩ h ⟨e, rfl⟩
    induction h with
    | global π fix _ ih =>
      obtain ⟨y, e, r⟩ := ih
      exact ⟨_, EStep.smul he hs π (en.part π fix) e, .global π fix r⟩
    | active ps r act =>
      have fix : ∀ i ∈ G, ps.prod i = i := fun i hi => product_fixes_name ps i fun π h => r.fixed π h i hi
      have eq := (en.part ps.prod fix u.2.2).trans (product_fixes ps _ r.part)
      refine ⟨peer ps w, ?_, normalize ps (r.next act (.inl e) ?_)⟩
      · cases e with
        | mk fit step disj =>
          dsimp only [Prod.snd] at eq
          exact EStep.mk (eq.symm ▸ fit) (eq.symm ▸ step) disj
      · cases e
        exact r.part
  move := by
    rintro ⟨u, K⟩ v b ⟨w, K'⟩ h ⟨e, rfl⟩
    induction h with
    | global π fix _ ih =>
      obtain ⟨bit, y, e, keep, r⟩ := ih
      obtain ⟨bit', _, e', keep', rfl⟩ := (sys_smul he hs en fix).move _ _ _ _ rfl e
      exact ⟨bit', _, e', keep' ∘ keep, .global π fix r⟩
    | active ps r act =>
      cases e with
      | @mk D σ σ' q q' B N l z fit m mv fit' disj =>
        obtain ⟨move, ok⟩ := m
        have raw : (sys M sem E).move (D, σ, q) b (D ∪ N ∪ supp z.1, σ', q') :=
          EMove.mk fit move mv fit' disj
        have advance := r.next act (.inr ⟨b, raw⟩)
        have intact : ∀ π ∈ ps, π • l = l ∧ π • E.part q' = E.part q' :=
          fun π hp => ok π (r.mem π hp) (act π hp)
        let π := ps.prod
        have fix : ∀ i ∈ G, π i = i := fun i hi => product_fixes_name ps i fun ρ h => r.fixed ρ h i hi
        have off : ∀ i ∉ D, π i = i := fun i hi => product_fixes_name ps i fun ρ h => r.reserved ρ h i hi
        have made := FinPerm.map_eq_of_fixes (B := B) fun i hi => off i (fun hd =>
          Finset.disjoint_left.mp disj hi (Finset.mem_union_left _ hd))
        have res := map_reserved (D := D ∪ N) π fun i hi => off i (fun hd => hi (Finset.mem_union_left _ hd))
        rw [Finset.map_union, map_reserved π off] at res
        have label := product_fixes ps l fun ρ hp => (intact ρ hp).1
        have left := (en.part π fix q).trans (product_fixes ps _ r.part)
        have right := (en.part π fix q').trans (product_fixes ps _ fun ρ hp => (intact ρ hp).2)
        have next := en.move π fix _ _ _ _ _ _ move
        rw [made, show π • l = l from label] at next
        refine ⟨b, _, ?_, id, normalize ps (advance (fun ρ hp => (intact ρ hp).2))⟩
        change (sys M sem E).move (D, σ, π • q) b (D ∪ N ∪ supp z.1, σ', π • q')
        rw [← res]
        exact EMove.mk (left.symm ▸ fit) next (by rwa [left, right]) (right.symm ▸ fit') disj

include en he hs in
theorem unmask {σ : Cfg A S W F X} {q : E.Q} (ps : List (FinPerm A))
    (comm : ∀ π ∈ ps, ∀ ρ ∈ ps, Commute π ρ) (fixed : ∀ π ∈ ps, ∀ i ∈ G, π i = i)
    (reserved : ∀ π ∈ ps, ∀ i ∉ D, π i = i)
    (part : ∀ π ∈ ps, π • E.part q = E.part q)
    (yes : (masked M sem E).Inf ((D, σ, q), {π | π ∈ ps})) :
    Infs M sem E D σ (ps.prod • q) :=
  (forward en he hs).inf (normalize ps (u := (D, σ, q)) ⟨comm, fixed, reserved, part, fun _ h => h⟩) yes

end Proofs
end SSA.Pool.UniformSwap.Contact
