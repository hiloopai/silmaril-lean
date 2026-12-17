module

public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Union
public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Progress
public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Step
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside.Thms

/-! Enlarge the reservation and replace a prefix before the next step.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary.Proofs

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable {cl : Prop} {D U : Finset A} {σ τ : Cfg A S W F X} {i : A}
  {p g : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X} {rk : A → Ordinal.{u}}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) f, ∀ p ∈ sem f, π • p ∈ sem (π • f))
variable {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

theorem Ranked.valid (h : Ranked M sem lvl cl D σ rk) : ThreadwiseValid M sem D σ := by
  intro i c p ht
  obtain ⟨_, _, _, _, V, sub, ct, _, layer⟩ := h i c p ht
  exact ⟨V, _, _, sub, (totClO_iff.mp layer).1, ct.stop⟩

/-- The endpoint is deliberately existential. When enlarging the
reservation, the observer can end at a renamed state. -/
def Bad (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X) (cl : Prop)
    (D : Finset A) (σ : Cfg A S W F X) (q : E.Q) : Prop :=
  ∃ r, DivAt M sem E D σ q r ∨ cl ∧ StuckAt M sem E D σ q r

include hw he hs in
theorem Bad.grow (kn : Known E D σ q) (sub : D ⊆ U) (h : Bad M sem E cl D σ q) : Bad M sem E cl U σ q := by
  have sim := more_sim hw he hs kn.env U
  have first := moreRel_one kn sub
  obtain ⟨r, ⟨V, ρ, path, div⟩ | ⟨closed, V, ρ, path, live, dead⟩⟩ := h
  · obtain ⟨⟨G, ν, z⟩, trail, pair⟩ := sim.reach first path
    exact ⟨z, .inl ⟨G, ν, trail, sim.div pair div⟩⟩
  obtain ⟨_, trail, _, _, π, fix, rfl⟩ := sim.reach first path
  have stop := dead_smul he hs kn.env fix dead
  have still := dead_names hw he hs (Known.reach hw trail (kn.mono sub)) stop
  refine ⟨π • r, .inr ⟨closed, _, _, trail, ?_, still⟩⟩
  rw [Cfg.smul_pool, FMap.smul_dom]
  exact fun e => live (Finset.map_eq_empty.mp e)

include hw hp he hi hs in
theorem replace (kn : Known E D σ q) (fit : Fits sem σ (E.part q))
    (pool : Ranked M sem lvl cl D σ rk) (owners : cl → Owners σ)
    (ht : σ.pool.val i = some (c, p)) (no : ¬ Ready M sem lvl cl D (σ.tok.val i) (rk i) c p)
    (bad : Bad M sem E cl D σ q) :
    ∃ V τ, Known E V τ q ∧ Fits sem τ (E.part q) ∧ Smaller M sem lvl cl V σ τ rk ∧
      (cl → Owners τ) ∧ Bad M sem E cl V τ q := by
  obtain ⟨Q, Sp, m, O, U, sub, ct, inv, layer⟩ := pool i c p ht
  obtain ⟨valid, β, lt, exposed | ⟨Y, nom, a, b, k, G, rfl, names, supported, cmp, upper⟩⟩ :=
    totClO_iff.mp layer
  · exact (no ⟨Q, Sp, m, O, U, β, sub, lt, ct, inv, exposed⟩).elim
  let _ := nom
  let V := D ∪ G
  let τ := σ.setThr i (Tree.bind b k) p
  have left : D ⊆ V := Finset.subset_union_left
  have right : G ⊆ V := Finset.subset_union_right
  have valid' := (totClO_iff.mp upper).1
  have small : Smaller M sem lvl cl V σ τ rk :=
    (pool.mono left).change (FMap.mem_dom_of_eq_some ht) lt rfl rfl ⟨_, _, _, _, G, right, ct, inv, upper⟩
  have kn' : Known E V τ q := (kn.mono left).setThr ht (valid'.mono right).sup
  have fit' : Fits sem τ (E.part q) := by
    obtain ⟨z, full⟩ := fit
    exact ⟨z, (fitsAt_setThr_tree ht).mpr full⟩
  have snd := sound hw hp he hi hs (kn.mono left) fit (pool.mono left).valid
  have snd' := sound hw hp he hi hs kn' fit' small.choose_spec.1.valid
  have le := cmp.bind_left hw hp he hi hs supported subset_rfl
    ((valid.mono names).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
    (valid'.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
  have ord := le.poolLeR hw hp he hi hs right ht (kn.mono left) snd snd' ct.stop
  refine ⟨V, τ, kn', fit', small, fun h => (owners h).update (FMap.mem_dom_of_eq_some ht) (owners h).table, ?_⟩
  obtain ⟨r, div | ⟨h, stuck⟩⟩ := bad.grow hw he hs kn left
  · exact ⟨r, .inl (ord.le.divAt _ div)⟩
  exact ⟨r, .inr ⟨h, ord.stuck _ stuck⟩⟩

end SSA.TotalRuns.Hereditary.Proofs
