module

public import Silmaril.SSA.RALockRegistry.Template.Defs

/-! The proposal to index view locks by all possible names, with
Neel Krishnaswami's original free-index action and nominal triples.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry.Proofs

open Nom RA Machine SepAlg RALockTranslation Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {I : HInv A (Val A)} {k : Heap A} {D : Finset A}

private theorem fresh_key (k : Heap A) (D : Finset A) : ∃ l : Keys k, l.val ∉ D := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (D ∪ k.dom)
  rw [Finset.mem_union, not_or] at ha
  exact ⟨⟨a, not_not.mp (mt (k.hdom a).mpr ha.2)⟩, ha.1⟩

/-- Neither the shared invariant nor all individual entries have
a common finite support, despite family_map. -/
theorem allKeys_unbounded (hk : k ∈ guard I) (D : Finset A) :
    ¬ Supports (↑D : Set A) (LockInv (allKeys hk).locks) ∧
      ¬ (∀ i, supp ((allKeys hk).family i) ⊆ D) := by
  obtain ⟨i, hi⟩ := fresh_key k D
  obtain ⟨w, hw⟩ := (scA_nonempty_iff i.val k).mpr i.property
  have hm : ((allKeys hk).locks.R i).Nonempty := ⟨w, rfl, k.val, hk, hw⟩
  exact ⟨fun hs => hi (invariant_bound hs hm (Or.inl rfl)),
    fun hs => hi (registration_bound hs hm (Or.inl rfl))⟩

/-- A single separated pair of admissible private outputs suffices.
The conclusion concerns the entire post, even if the actual run
restores an empty set of free locks. -/
theorem pairPost_unsupported (hk : k ∈ guard I) {τ ρ : A}
    {Q : Set (X × Heap A)} {T : Set (Y × Heap A)} {x : X} {y : Y} {p q : Heap A}
    (hp : (x, p) ∈ Q) (hq : (y, q) ∈ T) (ht : p.val τ = none) (hr : q.val ρ = none)
    (hpri : Disjoint (insert τ p.dom) (insert ρ q.dom))
    (hshared : Disjoint ({τ, ρ} ∪ (p.union q).dom) k.dom) (D : Finset A) :
    ¬ Supports (↑D : Set A) (pairPost hk τ ρ Q T) := by
  intro hs
  let g := allKeys hk
  obtain ⟨i, hi⟩ := fresh_key k (D ∪ ({τ, ρ} ∪ (p.union q).dom))
  rw [Finset.mem_union, not_or] at hi
  obtain ⟨w, u, v, ⟨⟨a, b, ha, hb, hab⟩, hu⟩, hv, huvw⟩ :=
    parallel_initial g i τ ρ (P := {p | (x, p) ∈ Q}) (T := {q | (y, q) ∈ T})
      hp hq hk ht hr i.property hpri (Finset.disjoint_insert_right.mpr ⟨hi.2, hshared⟩)
  have hm : ((x, y), w, Free.some {i}) ∈ pairPost hk τ ρ Q T := by
    refine ⟨u, v, ⟨⟨a, b, hab, ?_, ?_⟩, hu⟩, hv, huvw⟩
    · change a ∈ holding g τ {h | (x, h) ∈ Q} ∅
      rwa [holding_empty]
    · change b ∈ holding g ρ {h | (y, h) ∈ T} ∅
      rwa [holding_empty]
  exact hi.1 (post_bound (g := g) (fun _ hz => shared_post hz) hs hm
    (Finset.mem_singleton_self i) (Or.inl rfl))

/-- No program with an exit from its framed precondition can satisfy
this parallel post. This applies regardless of the implementation of
registration and destruction in the program. -/
theorem pairPost_no_exit (hk : k ∈ guard I) {τ ρ : A}
    {Q : Set (X × Heap A)} {T : Set (Y × Heap A)} {x : X} {y : Y} {t q : Heap A}
    (ht : (x, t) ∈ Q) (hq : (y, q) ∈ T) (hτ : t.val τ = none) (hρ : q.val ρ = none)
    (hpri : Disjoint (insert τ t.dom) (insert ρ q.dom))
    (hshared : Disjoint ({τ, ρ} ∪ (t.union q).dom) k.dom)
    {c : Tree (raLockSig A (Val A) One).R (X × Y)} {P : Set (WStore A (Val A) × Free (Keys k))}
    (tr : (lockMachine (allKeys hk).locks).Triple c P (pairPost hk τ ρ Q T))
    {p f w v : WStore A (Val A) × Free (Keys k)} (hp : p ∈ P) (hj : Join p f w)
    {B : Finset A} {z : X × Y} : ¬ (lockMachine (allKeys hk).locks).Exits c w B z v := by
  intro he
  obtain ⟨_, _, _, _, -, -, ⟨D, hs, -⟩, -⟩ := (tr p hp f w hj).2 _ _ _ he
  exact pairPost_unsupported hk ht hq hτ hρ hpri hshared D hs

/-- Even two return plans with the true source post refute replacing
the common bound by nominal indexing in the unchanged scheduler. -/
theorem returns_not_parallel (hk : k ∈ guard I) {τ ρ : A}
    (hτ : τ ∉ k.dom) (hρ : ρ ∉ k.dom) (hne : τ ≠ ρ) :
    let g := allKeys hk
    ¬ (lockMachine g.locks).Triple (g.sched.inter (Tree.ret ()) (Tree.ret ()))
      (star (up (Keys k) (star (carry g τ false Set.univ ∅) (carry g ρ false Set.univ ∅))) (LockInv g.locks))
      (pairPost hk τ ρ Set.univ Set.univ) := by
  intro g tr
  let p : Heap A := Heap.empty
  have hpri : Disjoint (insert τ p.dom) (insert ρ p.dom) := by
    change Disjoint {τ} ({ρ} : Finset A)
    simpa using hne
  have hshared : Disjoint ({τ, ρ} ∪ (p.union p).dom) k.dom := by
    change Disjoint ({τ, ρ} ∪ (∅ ∪ ∅)) k.dom
    simpa using And.intro hτ hρ
  obtain ⟨i, hi⟩ := fresh_key k ({τ, ρ} ∪ (p.union p).dom)
  obtain ⟨w, hw⟩ := parallel_initial g i τ ρ (P := Set.univ) (T := Set.univ) (p := p) (q := p)
    (Set.mem_univ _) (Set.mem_univ _) hk rfl rfl i.property hpri
    (Finset.disjoint_insert_right.mpr ⟨hi, hshared⟩)
  have hp : carry g τ false Set.univ ∅ = pre τ Set.univ := holding_empty g τ _
  have hq : carry g ρ false Set.univ ∅ = pre ρ Set.univ := holding_empty g ρ _
  rw [hp, hq, Sched.inter_ret_right, Tree.ret_bind] at tr
  exact pairPost_no_exit hk (x := ()) (y := ()) (t := p) (q := p)
    (Set.mem_univ _) (Set.mem_univ _) rfl rfl hpri hshared tr hw (join_emp _) (.ret _ _)

/-- Renaming an enabled take at a free lock changes its dispatch
index but leaves the free flags alone. -/
theorem allKeys_not_equivariant (hk : k ∈ guard I) :
    ¬ (lockMachine (allKeys hk).locks).Equivariant := by
  intro hM
  let g := allKeys hk
  obtain ⟨i, hi⟩ := fresh_key k I.s
  obtain ⟨j, hj⟩ := fresh_key k (insert i.val I.s)
  rw [Finset.mem_insert, not_or] at hj
  let π := FinPerm.swap i.val j.val
  have he : π • g.family i = g.family j := by
    change π • viewLock (El := One) I i.val () () = viewLock I j.val () ()
    have hπ : ∀ a ∈ I.s, π a = a := fun a ha => FinPerm.swap_apply_of_ne_of_ne
      (fun e => hi (e ▸ ha)) (fun e => hj.2 (e ▸ ha))
    exact (family_map I π hπ i.val).trans (congrArg (fun l => viewLock (El := One) I l () ())
      (FinPerm.swap_apply_left i.val j.val))
  have ht : π • takeOp (g.family i) = takeOp (g.family j) := by
    unfold takeOp
    erw [Tree.smul_op (S := raLockSig A (Val A) One)]
    change takeOp (π • g.family i) = takeOp (g.family j)
    rw [he]
  obtain ⟨w, _⟩ := (scA_nonempty_iff i.val k).mpr i.property
  have ha := (take_step g (w := w) (F := {i}) (B := ∅) i () _).mpr
    ⟨Finset.mem_singleton_self _, rfl, rfl, rfl⟩
  have hb := Step.smul hM ha π
  rw [ht, Tree.smul_ret] at hb
  have hm := ((take_step g (w := π • w) (F := {i}) j () _).mp hb).1
  exact hj.1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))

end SSA.RALockRegistry.Proofs
