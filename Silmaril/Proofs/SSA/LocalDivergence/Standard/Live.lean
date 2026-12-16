module

public import Silmaril.SSA.LocalDivergence.Standard.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Outcomes
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-!
# Localizing the finiteness test to the trees of the two programs

Environment moves can alter resources and make arbitrarily many choices.
They cannot insert an active tree in Neel Krishnaswami's pool.
See NOTICES/KrishnaswamiSSA.
-/

namespace SSA.LocalDivergence.Standard.Proofs
open Nom Pool Ref SSA.Std
variable {A : Type} [DecidableEq A] [Infinite A] {X : Type}

private def AllAct (σ : Cfg A (model A).sig (Heap A) (Fml A) X) : Prop :=
  ∀ t c p, σ.pool.val t = some (c, p) → Machine.Acts Allowed c

variable {σ σ' : Cfg A (model A).sig (Heap A) (Fml A) X} {t : A}
  {p g : Part A (Heap A) (Fml A)} {u : (thr A).Tr X}

private theorem AllAct.insert (h : AllAct σ) (hu : Machine.Acts Allowed u)
    (he : σ'.pool = σ.pool.insert t (u, p)) : AllAct σ' := by
  intro s c q hs
  rw [he] at hs
  by_cases eq : s = t
  · subst s
    rw [FMap.val_insert_self] at hs
    cases Option.some.inj hs
    exact hu
  · rw [FMap.val_insert_of_ne _ eq] at hs
    exact h _ _ _ hs

private theorem AllAct.erase (h : AllAct σ) (he : σ'.pool = σ.pool.erase t) : AllAct σ' := by
  intro s c q hs
  rw [he] at hs
  by_cases eq : s = t
  · subst s
    rw [FMap.val_erase_self] at hs
    cases hs
  · rw [FMap.val_erase_of_ne _ eq] at hs
    exact h _ _ _ hs

private theorem AllAct.step {B N : Finset A} (h : AllAct σ)
    (hs : Step (model A).Mt (thr A).sem σ g t B N σ') : AllAct σ' := by
  cases hs with
  | base ht | join ht | detach ht | newlock ht | acquire ht | release ht | destroy ht =>
    exact h.insert ((h _ _ _ ht).node.2 _) rfl
  | fork ht =>
    have hd := (h _ _ _ ht).node.2
    exact (h.insert (σ' := σ.setThr _ _ _) (hd (.inr PUnit.unit)) rfl).insert (hd (.inl _)) rfl
  | stop | stopRest | ret => exact h.erase rfl

variable {E : Pool.Env A (Heap A) (Fml A) X}

private theorem AllAct.reach {s s' : Finset A × Cfg A (model A).sig (Heap A) (Fml A) X × E.Q}
    (h : AllAct s.2.1) (hr : (sys (model A).Mt (thr A).sem E).Reach s s') : AllAct s'.2.1 := by
  induction hr with
  | refl => exact h
  | tail _ he ih =>
    rcases he with hs | ⟨_, hm⟩
    · cases hs with | mk _ hs _ => exact ih.step hs
    · cases hm with
      | mk _ _ hm _ _ =>
        intro t c p ht
        exact ih t c p (hm.pool_eq ▸ ht)

private theorem AllAct.finite (h : AllAct σ) : FiniteChoices (model A).Mt σ := by
  intro s k v κ p ht O hs
  exact (thread_finite_iff _ _ hs).mpr ((h _ _ _ ht).node.1 p.1)

variable [Nominal A X] [MulAction (FinPerm A) E.Q] {q q' : E.Q}
  {Y Z : Type} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A (Heap A) (Fml A))}
  {J' : Finset A → Set (Z × Part A (Heap A) (Fml A))}
  {sd D : Finset A} {c : Y → (thr A).Tr (X ⊕ Y)}
  {c' : Z → (thr A).Tr (X ⊕ Z)} {τ : Y → Z} {a : Y}
  {T : Tbl A (Heap A) (Fml A)} {o : Option (Fml A)}

public theorem transfer
    (H : UnifHyp (model A).Mt (thr A).sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D → Supports (↑D : Set A) (Tree.ret a : (thr A).Tr Y) →
      (a, p) ∈ J D → Le (model A).Mt (thr A).sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (hc : Machine.Acts Allowed (Tree.dagger c a))
    (hc' : ∀ b, Machine.Acts Allowed (Tree.dagger c' (τ b)))
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set A) (Tree.ret a : (thr A).Tr Y))
    (hj : (a, p) ∈ J D) (hs : Start E D T t p o q)
    (hf : Fits (thr A).sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hd : DivAt (model A).Mt (thr A).sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' := by
  by_contra hn
  obtain ⟨_, _, b, _, hpath, hsep⟩ := reachable_separation H hle hsd ha hj hs hf hd hn
  obtain ⟨_, _, _, hpath', hsc, hcrit⟩ := critical_of_separation H hle hsep
  have h0 : AllAct (Cfg.one T t (Tree.dagger c a) p o) := by
    intro v u r hv
    have : v = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hv)
    subst v
    rw [Cfg.one, FMap.val_single_self] at hv
    cases Option.some.inj hv
    exact hc
  exact critical_infinite H hsc hcrit
    (((h0.reach hpath).insert (hc' b) rfl).reach hpath'.reach).finite

end SSA.LocalDivergence.Standard.Proofs
