module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms

/-! Post-move fits for table actions, result collection and quiet changes of world.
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

variable {T' : Tbl 𝔸 W Fml} {σ m old : Cfg 𝔸 S W Fml X} {g g' Y Y' z : Part 𝔸 W Fml}
  {l : Pool.Lbl 𝔸 W Fml} {P : Finset 𝔸}

theorem fit_node (act : EAct sem σ.toTbl g l T' g') (hf : FitsAt sem σ g z)
    (fresh : Disjoint l.made z.2.2.2.dom) : Fits sem (σ.withTbl T') g' := by
  cases act with
  | node pl ha => exact ha.fitsAt_env pl hf
  | gone a Q p take he _ => exact fits_gone_tgt hf he take
  | stop a Q p take he act =>
    cases act with
    | stop _ R _ he' hp hj =>
      have e : Q = R := (Prod.mk.inj (Option.some.inj (he.symm.trans he'))).1
      subst R
      exact fits_stop_tgt hf he hp take hj
  | @fork _ _ g₁ _ a Q act take =>
    obtain ⟨w, prod, ag, runs, _⟩ := act.fitsAt hf (i := .env) Cfg.env_mem_slots
      (by simp) (by simp) rfl
    rw [← Cfg.part_env] at prod
    obtain ⟨r, hr, join⟩ := Cfg.take_env prod
    have new : a ∉ w.2.2.2.dom := by
      rw [runs]
      exact Finset.disjoint_left.mp fresh (Finset.mem_singleton_self _)
    obtain ⟨y, hy, hj⟩ := join_assoc (join_comm join) (join_runTok_of_not_mem Q new)
    rw [join_func hy take] at hj
    refine ⟨_, ?_, ag, act.good hf.good, hf.out⟩
    rw [Cfg.part_env _ g₁ g']
    exact BigJoin.replace Cfg.env_mem_slots hr (join_comm hj)

theorem fit_cont {t : 𝔸} {x : X} {p r : Part 𝔸 W Fml} (hf : FitsAt sem σ g z)
    (ho : σ.out.val t = some (x, p)) (hr : Join p (σ.tokPart t) r) (hj : Join g r g') :
    FitsAt sem ((σ.dropOut t).dropTok t) g' z :=
  ⟨Cfg.bigJoin_cont hf.prod ho hr hj, hf.agree, hf.good, hf.out.mono_right (Finset.erase_subset _ _)⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem fit_quiet (split : Spl m σ old) (hf : FitsAt sem m g z)
    (before : BigJoin (old.part g) old.slots Y) (after : BigJoin (old.part g') old.slots Y')
    (quiet : g'.2 = g.2) (shown : Fits sem σ (stripTok P Y')) : Fits sem m g' := by
  have same : Y'.2 = Y.2 := by
    obtain ⟨_, f, hj⟩ := Cfg.take_env before
    obtain ⟨_, f', hj'⟩ := Cfg.take_env after
    obtain rfl := f.func (Cfg.env_others f')
    exact join_func (quiet ▸ hj'.2) hj.2
  obtain ⟨w, hw⟩ := shown
  obtain ⟨_, r, hj⟩ := Cfg.take_env ((split.prod_iff before).mp hf.prod)
  obtain ⟨_, r', hj'⟩ := Cfg.take_env hw.prod
  obtain rfl := r.func (Cfg.env_others r')
  refine ⟨(w.1, z.2), (split.prod_iff after).mpr ?_,
    ⟨hf.agree.hdls, hf.agree.cells, hf.agree.runs, hf.agree.stopped⟩, hf.good, hf.out⟩
  rw [Cfg.part_env _ Y Y']
  exact BigJoin.replace Cfg.env_mem_slots r ⟨hj'.1, same.symm ▸ hj.2⟩

end SSA.GuardedLiberalJoin.Proofs
