module

public import Silmaril.SSA.StageLink.Apart.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolBeside.Thms

/-! Independent preservation proof for Neel Krishnaswami's stage proposal. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {G D sn : Finset 𝔸} {g : Part 𝔸 W Fml}
  {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y E.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G R F).Q}

namespace Proofs

theorem Apart.step (a : Apart σ o) (p : PreStart M sem E G R F D σ g o sn)
    (h : (sys M sem (Env.lazyOf M sem E G R F)).step (D, σ, .inl (LzSt.start S Y g o sn)) v) :
    Apart v.2.1 o := by
  obtain ⟨pool, -, -, -, priv⟩ := LibSt.supports_iff.mp p.seen.2.2.1
  have sub := (Finset.union_subset (Cfg.ids_subset pool) priv).trans p.seen.1
  cases h with
  | mk _ st hd =>
    exact (Finset.disjoint_union_left.mpr
      ⟨a, hd.mono_right (sub.trans Finset.subset_union_left)⟩).mono_left (Step.doms st).1

-- An old thread can allocate a public name or consume an unmade stand-in.
-- Both possibilities must be disjoint from the IDs of the round.
private theorem liberal_ids {o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Y} {acc : Bool} {P : Finset 𝔸}
    (h : (SSA.SC.Pool.Env.liberal M sem E F).move o B N l acc o')
    (old : Disjoint P (o.pool.pool.dom ∪ o.pool.out.dom ∪ o.priv))
    (free : Disjoint P o.free) (fresh : Disjoint P B) :
    Disjoint P (o'.pool.pool.dom ∪ o'.pool.out.dom ∪ o'.priv) := by
  have unhide : ∀ A V : Finset 𝔸, Disjoint P V → Disjoint P (A \ V) → Disjoint P A := by
    intro A V hv ha
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp ha hx (Finset.mem_sdiff.mpr ⟨hy, Finset.disjoint_left.mp hv hx⟩)
  obtain ⟨ids, priv⟩ := Finset.disjoint_union_right.mp old
  rcases h with ⟨h, _⟩ | ⟨h, _, hp⟩
  · cases h with
    | out hs _ _ _ =>
      exact Finset.disjoint_union_right.mpr
        ⟨(Finset.disjoint_union_right.mpr ⟨ids, unhide _ _ free fresh⟩).mono_right hs.ids_new, priv⟩
    | own hs _ _ _ =>
      have new := unhide _ _ free fresh
      exact Finset.disjoint_union_right.mpr
        ⟨(Finset.disjoint_union_right.mpr ⟨ids, new⟩).mono_right (Step.doms hs).1,
          Finset.disjoint_union_right.mpr ⟨priv, new⟩⟩
  · rw [hp]
    have sub : ∀ {x y : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {l},
        BsEnv sem E x B N l acc y → y.1.pool.dom ∪ y.1.out.dom ⊆ x.1.pool.dom ∪ x.1.out.dom := by
      intro x y l e
      cases e with
      | env => exact subset_rfl
      | take => exact Finset.union_subset_union_right (Finset.erase_subset _ _)
    exact Finset.disjoint_union_right.mpr ⟨ids.mono_right (sub h), priv⟩

omit [Nominal 𝔸 Z] in
private theorem resume_ids {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {acc : Bool}
    {x y : Finset 𝔸 × Cfg 𝔸 S W Fml Z ×
      ((SSA.SC.Pool.Env.liberal M sem E F).resume M sem d (fun q => F q.env)).Q}
    (h : (sys M sem ((SSA.SC.Pool.Env.liberal M sem E F).resume M sem d (fun q => F q.env))).move x acc y)
    (a : Apart x.2.1 x.2.2.2.2) (sub : x.2.1.pool.dom ∪ x.2.1.out.dom ⊆ x.1)
    (free : Disjoint (x.2.1.pool.dom ∪ x.2.1.out.dom) x.2.2.2.2.free) :
    Apart y.2.1 y.2.2.2.2 := by
  cases h with
  | @mk D σ σ' q q' B N l w _ act mv _ hd =>
    have new := hd.symm.mono_left (sub.trans Finset.subset_union_left)
    have ids : σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom := by
      rw [mv.ids.1]
      exact Finset.union_subset_union_right mv.ids.2
    apply Disjoint.mono_left ids
    rcases act with ⟨h, _⟩ | ⟨_, _, h⟩
    · cases h with
      | resume => exact a
      | thr _ st => cases st; exact a
    · cases h with
      | env e _ _ _ => exact liberal_ids e a free new
      | take e _ _ _ _ => exact liberal_ids e a free new

theorem Apart.move (a : Apart σ o) (p : PreStart M sem E G R F D σ g o sn) {acc : Bool}
    (h : (sys M sem (Env.lazyOf M sem E G R F)).move (D, σ, .inl (LzSt.start S Y g o sn)) acc v) :
    Apart v.2.1 (lzOf v.2.2).env := by
  rcases lazy_pre_move (fun _ => ⊥) h with ⟨g', o', sn', he, _, hr⟩ | ⟨x, _, _, _, _, _, _, he, hc⟩
  · rw [he]
    obtain ⟨s, hs, dis⟩ := p.conf
    exact resume_ids hr a (Cfg.ids_subset p.known.pool) (dis.mono_left (Cfg.ids_subset hs))
  · obtain ⟨-, _, _, _, env, _⟩ := LzThr.cont_start hc
    rw [he]
    change Apart v.2.1 x.env
    rw [env]
    cases h with
    | mk _ _ mv _ _ =>
      exact Disjoint.mono_left (Finset.union_subset_union (congrArg FMap.dom mv.ids.1).le mv.ids.2) a

end Proofs
end SSA.Pool.StageLink
