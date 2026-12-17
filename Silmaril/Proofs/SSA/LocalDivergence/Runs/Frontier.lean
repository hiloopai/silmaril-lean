module

public import Silmaril.SSA.LocalDivergence.Runs.Defs

/-!
# Normalize a finite pool of pending backedges without typing the threads

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

variable {ρ : Cfg 𝔸 S W Fml (Y ⊕ A)}

/-- The common trees in ρ are unbound. Each can be read with the
real continuation or with arbitrarily large bottom cutoffs. There
is no safety or return-post judgement on these trees. -/
structure Frontier (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (D : Finset 𝔸) (ρ : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml Y) (q : E.Q) : Prop where
  sup : Supports (↑D : Set 𝔸) ρ
  whole : PRel (Bnd (Tree.dagger c)) InlRel ρ σ
  cuts : ∀ n, ∃ v, PRel (CutGE c (fun _ => ⊥) n) InlRel ρ v ∧ (sys M sem E).Div (D, v, q)

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem split_budget (j n : ℕ) (a : A) :
    Tree.cutOff c (fun _ => ⊥) (j + n) a =
      Tree.cutOff c (Tree.cutOff c (fun _ => ⊥) n) j a := by
  induction j generalizing a with
  | zero => simp only [Nat.zero_add, Tree.cutOff, Tree.rounds, Tree.ret_bind, Sum.elim_inr]
  | succ j ih => rw [Nat.succ_add, Tree.cutOff_succ, Tree.cutOff_succ, funext ih]

omit [MulAction (FinPerm 𝔸) E.Q] in
private theorem unfold_one (body : FunSupports (↑D : Set 𝔸) c)
    (h : Frontier M sem E c D ρ σ q) (ht : ρ.pool.val t = some (Tree.ret (.inr a), p)) (j : ℕ) :
    Frontier M sem E c D (ρ.setThr t (Tree.rounds c j a) p) σ q := by
  obtain ⟨id, head, part⟩ := Cfg.supports_thr h.sup ht
  have arg := (Tree.supports_of_ret (Machine.supports_ret_inr.mp head))
  have sup := (funSupports_rounds body j).apply_of (Finset.Subset.refl D) arg
  obtain ⟨_, ht', e⟩ := h.whole.thr ht
  rw [show _ = Tree.bind _ _ from e, Tree.ret_bind, Sum.elim_inr] at ht'
  refine ⟨Cfg.supports_setThr h.sup id sup (supports_iff_supp.mpr part), ?_, ?_⟩
  · have he : Bnd (Tree.dagger c) (Tree.rounds c j a) (Tree.dagger c a) := Tree.dagger_rounds c j a
    simpa only [Cfg.setThr_self ht'] using h.whole.setThr t he p
  intro n
  obtain ⟨v, rel, div⟩ := h.cuts (j + n)
  obtain ⟨w, hw, m, hm, eq⟩ := rel.thr ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ m by omega)
  have he : CutGE c (fun _ => ⊥) n (Tree.rounds c j a) w := by
    refine ⟨k, by omega, ?_⟩
    rw [eq, Tree.ret_bind, Sum.elim_inr, split_budget]
    rfl
  have low : PRel (CutGE c (fun _ => ⊥) n) InlRel ρ v :=
    rel.mono (fun _ _ ⟨l, hl, eq⟩ => ⟨l, by omega, eq⟩) (fun _ _ h => h)
  exact ⟨_, by simpa only [Cfg.setThr_self hw] using low.setThr t he p, div⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Multiple threads may be at feedback. Clear the finite set of
possible heads, exposing a node or exit in each non-bottom tree. -/
theorem normalize (body : FunSupports (↑D : Set 𝔸) c) (nb : ¬ σ.AtBot)
    (h : Frontier M sem E c D ρ σ q) :
    ∃ v, Frontier M sem E c D v σ q ∧ ∀ s a p, v.pool.val s ≠ some (Tree.ret (.inr a), p) := by
  suffices clear : ∀ (R : Finset 𝔸) (v : Cfg 𝔸 S W Fml (Y ⊕ A)),
      Frontier M sem E c D v σ q →
      (∀ s a p, v.pool.val s = some (Tree.ret (.inr a), p) → s ∈ R) →
      ∃ w, Frontier M sem E c D w σ q ∧ ∀ s a p, w.pool.val s ≠ some (Tree.ret (.inr a), p) from
    clear ρ.pool.dom ρ h fun _ _ _ eq => FMap.mem_dom_of_eq_some eq
  intro R
  induction R using Finset.induction_on with
  | empty => exact fun v hv all => ⟨v, hv, fun s a p eq => Finset.notMem_empty _ (all s a p eq)⟩
  | @insert i R _ ih =>
    intro v hv all
    by_cases hi : ∃ a p, v.pool.val i = some (Tree.ret (.inr a), p)
    · obtain ⟨x, r, eq⟩ := hi
      obtain ⟨_, actual, e⟩ := hv.whole.thr eq
      rw [show _ = Tree.bind _ _ from e, Tree.ret_bind, Sum.elim_inr] at actual
      obtain ⟨j, done⟩ := Tree.rounds_ne_ret_inr (show Tree.dagger c x ≠ ⊥ from
        fun bot => nb ⟨i, r, bot ▸ actual⟩)
      apply ih _ (unfold_one body hv eq j)
      intro s a p hs
      change (v.pool.insert i _).val s = _ at hs
      by_cases si : s = i
      · subst s
        rw [FMap.val_insert_self] at hs
        exact (done j le_rfl a (Prod.mk.inj (Option.some.inj hs)).1).elim
      rw [FMap.val_insert_of_ne _ si] at hs
      exact (Finset.mem_insert.mp (all s a p hs)).resolve_left si
    apply ih _ hv
    intro s a p hs
    exact (Finset.mem_insert.mp (all s a p hs)).resolve_left fun eq => hi ⟨a, p, eq ▸ hs⟩

end Proofs
end SSA.Pool.RunLimit
