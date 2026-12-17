module

public import Silmaril.SSA.PoolTight.Defs
import Silmaril.Proofs.SSA.PoolTight.Projection
import Silmaril.SSA.KrishnaswamiRenameRun.Thread.PoolRenameRun.Thms

/-! Independent proof of Neel Krishnaswami’s proposed reverse simulation.
Uses his D4 permutation extension at each transition.
See `Silmaril/SSA/PoolTight/README.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

universe u
namespace SSA.Pool.Tight.Proofs
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u}

variable [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {E : Env A W F X} {G : Finset A} {sem : F → Set (Part A W F)} {M : Machine A S W}

omit [Infinite A] in
private theorem refresh {B d e n p : Finset A}
    (hb : B ⊆ n) (fresh : Disjoint B (d ∪ p))
    (avoid : ∀ a ∈ d ∪ n ∪ p, a ∈ e → a ∈ d) : Disjoint B (e ∪ p) := by
  refine Finset.disjoint_left.mpr fun a ha he => Finset.disjoint_left.mp fresh ha ?_
  rcases Finset.mem_union.mp he with old | part
  · exact Finset.mem_union_left _ (avoid a
      (Finset.mem_union_left _ (Finset.mem_union_right _ (hb ha))) old)
  · exact Finset.mem_union_right _ part

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] in
private theorem liftStep {u v u' : State S E} (h : Projects v u)
    (avoid : ∀ a ∈ u'.1, a ∈ v.1 → a ∈ u.1)
    (act : (sys M sem E.tightened).step u u') :
    ∃ v', (sys M sem E).step v v' ∧ Projects v' u' := by
  obtain ⟨d, p⟩ := v
  obtain ⟨hd, eq⟩ := h
  obtain ⟨fit, step, fresh⟩ := act
  dsimp only at eq hd
  subst p
  exact ⟨_, EStep.mk fit step (refresh step.made_subset fresh avoid),
    Finset.union_subset_union (Finset.union_subset_union hd subset_rfl) subset_rfl, rfl⟩

variable [MulAction (FinPerm A) E.Q]

omit [∀ k, Nominal A (S.Arg k)] in
private theorem liftMove (env : E.Named G) {u v u' : State S E} (h : Projects v u)
    (avoid : ∀ a ∈ u'.1, a ∈ v.1 → a ∈ u.1) {b : Bool}
    (act : (sys M sem E.tightened).move u b u') :
    ∃ v', (sys M sem E).move v b v' ∧ Projects v' u' := by
  obtain ⟨d, p⟩ := v
  obtain ⟨hd, eq⟩ := h
  obtain ⟨fit, ⟨rfl, L, mv⟩, step, fit', fresh⟩ := act
  dsimp only at eq hd
  subst p
  exact ⟨_, EMove.mk fit mv step fit' (refresh subset_rfl fresh avoid),
    Finset.union_subset_union (Finset.union_subset_union hd (env.known _ _ _ _ _ _ mv)) subset_rfl,
    rfl⟩

-- Keep the current renaming on u.1. Send newly known names outside the
-- original reservation v.1, which may have grown since the previous edge.
private theorem extend
    (ren : (sys M sem E.tightened).Renames stSmul Prod.fst
      (fun u => Known E.tightened u.1 u.2.1 u.2.2))
    {u v u' : State S E} (h : Related G u v) (edge : (sys M sem E.tightened).tr u u') :
    ∃ π : FinPerm A, (∀ a ∈ G, π a = a) ∧ Projects v (stSmul π u) ∧
      (∀ a ∈ (stSmul π u').1, a ∈ v.1 → a ∈ (stSmul π u).1) ∧
      ∀ v', Projects v' (stSmul π u') → Related G u' v' := by
  obtain ⟨hu, hg, ρ, fix, proj⟩ := h
  obtain ⟨π, agree, away⟩ := Sys.exists_perm_into ρ u.1 u'.1 v.1.finite_toSet.infinite_compl
  have fixed : ∀ a ∈ G, π a = a := fun a ha => (agree a (hg ha)).trans (fix a ha)
  have same : stSmul π u = stSmul ρ u := ren.act_congr hu agree
  obtain ⟨hu', sub⟩ := ren.keep u u' hu edge
  refine ⟨π, fixed, same.symm ▸ proj, ?_, fun _ p => ⟨hu', hg.trans sub, π, fixed, p⟩⟩
  intro a ha hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  by_cases old : x ∈ u.1
  · exact Finset.mem_map.mpr ⟨x, old, rfl⟩
  · exact (away x hx old hv).elim

theorem restore (env : E.Named G) (equiv : M.Equivariant)
    (sat : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (w1 : NomSepAlg.W1 A W) :
    Sys.Sim (sys M sem E.tightened) (sys M sem E) (Related (E := E) G) := by
  have ren := renames_sys (E := E.tightened) equiv sat w1
  refine ⟨?_, ?_, ?_⟩
  · intro u v u' h act
    obtain ⟨π, fix, proj, avoid, done⟩ := extend ren h (.inl act)
    have move := EStep.smul equiv sat π ((named env).part π fix) act
    obtain ⟨v', step, sub⟩ := liftStep proj avoid move
    exact ⟨v', step, done v' sub⟩
  · intro u v b u' h act
    obtain ⟨π, fix, proj, avoid, done⟩ := extend ren h (.inr ⟨b, act⟩)
    have move := EMove.smul sat π ((named env).part π fix)
      (fun q B N l q' => (named env).move π fix q B N l b q') act
    obtain ⟨v', step, sub⟩ := liftMove env proj avoid move
    exact ⟨b, v', step, id, done v' sub⟩
  · rintro u v ⟨_, _, π, fix, _, same⟩ hb
    change v.2.1.AtBot
    rw [← same]
    exact (sys_smul equiv sat (named env) fix).bot _ _ rfl hb

theorem infs_iff (equiv : M.Equivariant)
    (sat : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (w1 : NomSepAlg.W1 A W) {σ : Cfg A S W F X} {q : E.Q} (h : Known E G σ q) :
    Infs M sem E.tightened G σ q ↔ Infs M sem E G σ q := by
  have start : Related (E := E) G (G, σ, q) (G, σ, q) := by
    refine ⟨⟨named h.env, h.pool, h.state⟩, subset_rfl, 1, fun _ _ => rfl, ?_⟩
    rw [(renames_sys (E := E) equiv sat w1).fixes 1 (G, σ, q) h (fun _ _ => rfl)]
    exact ⟨subset_rfl, rfl⟩
  exact ⟨(restore h.env equiv sat w1).inf start,
    (project (M := M) (sem := sem) h.env.known).inf ⟨subset_rfl, rfl⟩⟩

end SSA.Pool.Tight.Proofs
