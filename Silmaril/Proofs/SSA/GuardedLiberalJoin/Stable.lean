module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Guard
import Silmaril.Proofs.SSA.GuardedLiberalJoin.Inherit
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms

/-! Specialization to a guard preserved even when detach exposes new orphans.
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

theorem reflectsEmpty_mono {P A : Finset 𝔸} {Q : Fml} (le : P ⊆ A) (h : ReflectsEmpty sem A Q) :
    ReflectsEmpty sem P Q := by
  intro p hp eq
  apply h p hp
  rw [← Finset.union_eq_right.mpr le, stripTok_union, eq]
  exact stripTok_eq_of_disjoint (by rw [tkn_emp]; exact Finset.disjoint_empty_left _)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {π : FinPerm 𝔸} {v v' : Source S E} {u : Target S E} {m : Cfg 𝔸 S W Fml X}
  {F : E.Q → Prop} {acc : Bool}

theorem step_masks (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).step v v') :
    v'.2.2 = v.2.2 := by cases hs; rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem inherited_masks (hs : Inherited sem E v acc v') :
    v'.2.2.free = v.2.2.free ∧ v'.2.2.priv = v.2.2.priv := by
  cases hs with | mk _ per _ _ _ => exact per.2

theorem move_cases (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).move v acc v') :
    Inherited sem E v acc v' ∨
      EMove sem (fun o => stripTok o.priv o.prod)
        (fun o B N l o' => SC.Pool.LbThr M sem E o B N l o' ∧ (acc = true → F o.env)) v v' := by
  cases hs with
  | mk fit per mv post fresh =>
    rcases per with thr | bs
    · exact .inr (.mk fit thr mv post fresh)
    · exact .inl (.mk fit bs mv post fresh)

theorem step_reflectsEmpty (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G (ReflectsEmpty sem v.2.2.priv) π v u m)
    (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).step v v') :
    ∃ π' u' m', (sys M sem E).step u u' ∧
      Guarded M sem E G (ReflectsEmpty sem v'.2.2.priv) π' v' u' m' := by
  rw [step_masks hs]
  exact step hW hE hI hsem hN h (fun _ _ _ d p hp _ => d.2 p hp) hs

theorem inherited_reflectsEmpty
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G (ReflectsEmpty sem v.2.2.priv) π v u m)
    (hs : Inherited sem E v acc v') :
    ∃ π' u' m', (sys M sem E).move u acc u' ∧
      Guarded M sem E G (ReflectsEmpty sem v'.2.2.priv) π' v' u' m' := by
  rw [(inherited_masks hs).2]
  exact inherited hsem hN h (fun _ e => e) (fun _ _ _ d p hp _ => d.2 p hp) hs

theorem of_fresh (names : TokNamed sem)
    (h : Guarded M sem E G (Fresh (v.2.2.priv ∪ v.2.2.free)) π v u m) :
    Guarded M sem E G (ReflectsEmpty sem v.2.2.priv) π v u m :=
  ⟨h.rel, h.apart, fun z hp ho => reflectsEmpty_mono Finset.subset_union_left
    (visible_reflectsEmpty (fresh_visible names (h.orphan z hp ho)))⟩

theorem freshOrEmpty_visible {A : Finset 𝔸} {Q : Fml} (names : TokNamed sem)
    (h : FreshOrEmpty sem A Q) : Visible sem A Q :=
  h.elim (fresh_visible names) visible_empty

theorem step_freshOrEmpty (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (h : Guarded M sem E G (FreshOrEmpty sem (v.2.2.priv ∪ v.2.2.free)) π v u m)
    (hs : (sys M sem (SC.Pool.Env.liberal M sem E F)).step v v') :
    ∃ π' u' m', (sys M sem E).step u u' ∧
      Guarded M sem E G (FreshOrEmpty sem (v'.2.2.priv ∪ v'.2.2.free)) π' v' u' m' := by
  rw [step_masks hs]
  exact step hW hE hI hsem hN h (fun _ _ _ d => .inr d.2) hs

theorem inherited_freshOrEmpty
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (names : TokNamed sem)
    (h : Guarded M sem E G (FreshOrEmpty sem (v.2.2.priv ∪ v.2.2.free)) π v u m)
    (hs : Inherited sem E v acc v') :
    ∃ π' u' m', (sys M sem E).move u acc u' ∧
      Guarded M sem E G (FreshOrEmpty sem (v'.2.2.priv ∪ v'.2.2.free)) π' v' u' m' := by
  rw [(inherited_masks hs).1, (inherited_masks hs).2]
  exact inherited hsem hN h (fun _ test => reflectsEmpty_mono Finset.subset_union_left
    (visible_reflectsEmpty (freshOrEmpty_visible names test))) (fun _ _ _ d => .inr d.2) hs

theorem apart_iff (j : LibJoin M sem E G π v u m) :
    Disjoint (slotIds v.2.1) (slotIds v.2.2.pool) ↔
      Disjoint (v.2.1.pool.dom ∪ v.2.1.out.dom) v.2.2.pool.tok.dom ∧
      Disjoint v.2.1.tok.dom (v.2.2.pool.pool.dom ∪ v.2.2.pool.out.dom) := by
  obtain ⟨_, hf⟩ := j.fitM
  have a := hf.out.mono j.mg.pool.dom_left j.mg.out.dom_right
  have b := hf.out.symm.mono j.mg.out.dom_left j.mg.pool.dom_right
  simp only [slotIds, Finset.disjoint_union_left, Finset.disjoint_union_right,
    j.mg.pool.disjoint, j.mg.out.disjoint, j.mg.tok.disjoint, a, b, true_and, and_true]
  tauto

end SSA.GuardedLiberalJoin.Proofs
