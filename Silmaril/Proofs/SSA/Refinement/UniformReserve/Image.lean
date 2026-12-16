module

public import Silmaril.SSA.Refinement.UniformReserve.Image.Defs

/-!
# Cancel a surjective map and compare feedback through a third body

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

namespace Proofs

theorem cancel {E : EqSem (thr A)} {u v : CTm (thr A) Γ ξ l (.lab m')}
    (onto : Onto h M M') (eq : CEqLab E L (h.ssubst u) (h.ssubst v) M) :
    CEqLab E L u v M' := by
  intro γ y q hq D hy hp
  obtain ⟨x, hx, hh⟩ := onto γ y q hq
  have hg : supp γ ⊆ D := Finset.subset_union_left.trans hy
  have he := eq γ x q hx (D ∪ supp x)
    (Finset.union_subset_union hg subset_rfl) (hp.trans Finset.subset_union_left)
  rw [Ref.CTm.den_ssubst_lab, Ref.CTm.den_ssubst_lab, hh, Tree.ret_bind, Tree.ret_bind] at he
  exact RelAt.forget E hg (supports_mono hy ((u.funSupports_den γ).apply y))
    (supports_mono hy ((v.funSupports_den γ).apply y)) hp he

theorem feedback_via {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
    (onto : Onto h M M') (pure : h.Pure) (exit : Fixed A (.lab .part L s K))
    (step : Fixed A (.lab .part (.prod K M) t M)) (mid : Fixed A (.lab .part (.prod K M') u M'))
    (map : Fixed A (.lab .part M' h M))
    (inner : Fixed A (.eqLab false (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst u) M))
    (outer : Fixed A (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M := by
  have hs := validLabel_of_der exit.toCDer
  have hh := validLabel_of_der map.toCDer
  have e := CEq.sound_std_teq (j := .lab _ _ _ _) inner
  have et := CEqLab.fixUnif equivariantD16 Heap.w1 unif_teqEq pure hs
    (validLabel_of_der step.toCDer) (validLabel_of_der mid.toCDer) hh e
  have eq := (pool_and_runs_of_teq e).1.symm.trans (sound_rules (j := .lab _ _ _ _) outer)
  have same : CEqLab (poolEq A) (.prod K M') u t' M' := cancel onto eq
  have rr := (CEqLab.refl equivariantD16 Heap.w1 hs).fix same
  have later := rr.slet (CEqLab.refl equivariantD16 Heap.w1 hh)
  refine (pool_and_runs_of_teq et).1.trans ?_
  intro γ x q hq D hg hp
  rw [Ref.CTm.den_ssubst_lab, Ref.CTm.den_ssubst_lab]
  exact later γ x q hq D hg hp

end Proofs

end SSA.Designated.SC.Std.UniformReserve
