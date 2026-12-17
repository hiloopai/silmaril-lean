module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Orphans
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms

/-! Transfer of public run tokens between fitting wholes and preservation along pool steps.
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

public section

universe u

namespace SSA.GuardedLiberalJoin.Proofs

open Pool Nom SepAlg
open V6807f849.SC.Pool
open SC.Pool (stripTok LibSt)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable {A : Finset 𝔸} {Q : Fml}

omit [NomSepAlg 𝔸 W] in
theorem fresh_visible (names : TokNamed sem) (h : Fresh A Q) : Visible sem A Q := by
  intro p hp
  exact stripTok_eq_of_disjoint (h.mono_left ((tkn_subset_supp_snd p).trans (names Q p hp)))

theorem visible_reflectsEmpty (h : Visible sem A Q) : ReflectsEmpty sem A Q :=
  fun p hp e => (h p hp).symm.trans e

theorem visible_empty (empty : ∀ p ∈ sem Q, p = emp) : Visible sem A Q := by
  intro p hp
  rw [empty p hp]
  exact stripTok_eq_of_disjoint (by rw [tkn_emp]; exact Finset.disjoint_empty_left _)

variable {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}

theorem move_ids {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g') : slotIds σ' ⊆ slotIds σ := by
  cases h with
  | quiet | node => exact subset_rfl
  | cont =>
    simp only [slotIds, Cfg.dropOut, Cfg.dropTok, FMap.dom_erase]
    exact Finset.union_subset_union (Finset.union_subset_union subset_rfl (Finset.erase_subset _ _))
      (Finset.erase_subset _ _)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem step_ids {t : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g t B N σ') :
    slotIds σ' ⊆ slotIds σ ∪ B := by
  have ht : σ'.tok.dom ⊆ σ.tok.dom ∪ B := by
    cases h with
    | fork => simp [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.dom_insert]
    | stop | stopRest =>
      exact (Finset.erase_subset _ _).trans Finset.subset_union_left
    | _ => exact Finset.subset_union_left
  exact Finset.union_subset ((Step.doms h).1.trans (Finset.union_subset_union
    Finset.subset_union_left subset_rfl))
    (ht.trans (Finset.union_subset_union Finset.subset_union_right subset_rfl))

variable {G : Finset 𝔸} {π : FinPerm 𝔸}
  {v v' : Source S E} {u : Target S E} {m : Cfg 𝔸 S W Fml X}

theorem public_run (j : LibJoin M sem E G π v u m) {zm z : Part 𝔸 W Fml} {a : 𝔸}
    (merged : BigJoin (m.part (E.part v.2.2.env)) m.slots zm)
    (shown : BigJoin (v.2.1.part (stripTok v.2.2.priv v.2.2.prod)) v.2.1.slots z)
    (ha : a ∉ v.2.2.priv) : zm.2.2.2.val a = z.2.2.2.val a := by
  have both := (Spl.prod_iff (LibMg.spl j.mg j.old) j.libProd).mp merged
  obtain ⟨_, _, b, r, m₁⟩ := Cfg.bj_decomp both
  obtain ⟨_, _, b', r', m₂⟩ := Cfg.bj_decomp shown
  obtain rfl := b.func b'
  obtain rfl := join_func r r'
  have h₁ := m₁.2.2.2 a
  have h₂ := m₂.2.2.2 a
  rw [stripTok_run_of ha] at h₂
  exact OJoin.func h₁ h₂

variable {good : Fml → Prop}

theorem step (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G good π v u m)
    (empty : ∀ a Q, a ∉ v.2.2.priv → RunningEmpty sem v.2.1.toTbl a Q → good Q)
    {F : E.Q → Prop} (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).step v v') :
    ∃ π' u' m', (sys M sem E).step u u' ∧ Guarded M sem E G good π' v' u' m' := by
  obtain ⟨π', u', m', sim, rel⟩ := libJoinX_step hW hE hI hsem hN h.rel hs
  cases hs with
  | @mk D ρ ρ' o t B N z fit st fresh =>
    refine ⟨π', u', m', sim, rel, ?_, ?_⟩
    · have sub : slotIds o.pool ⊆ D := by
        obtain ⟨_, x, y, _, k⟩ := Cfg.supports_iff.mp (SC.Pool.LibSt.supports_iff.mp h.rel.base.knownS.state).1
        exact Finset.union_subset (Finset.union_subset (FMap.dom_subset_of_supports x)
          (FMap.dom_subset_of_supports y)) (FMap.dom_subset_of_supports k)
      exact (Finset.disjoint_union_left.mpr
        ⟨h.apart, fresh.mono_right (sub.trans Finset.subset_union_left)⟩).mono_left (step_ids st)
    · intro zm' a Q hm' hp ho
      obtain ⟨z', hf'⟩ := rel.base.fitS
      have r := public_run rel.base hm' hf'.prod hp
      rcases orphan_step st fit hf'.prod ⟨ho.1, r.symm.trans ho.2⟩ with old | del
      · obtain ⟨zm, hm⟩ := h.rel.base.fitM
        exact h.orphan hm.prod hp ⟨old.1, (public_run h.rel.base hm.prod fit.prod hp).trans old.2⟩
      · exact empty a Q hp del

end SSA.GuardedLiberalJoin.Proofs
