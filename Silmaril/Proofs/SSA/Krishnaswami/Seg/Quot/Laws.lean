module

public import Silmaril.SSA.Krishnaswami.Seg.Quot.Lifts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Quot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u v w

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸]

variable (M : ElgotMonad.{a, u, v} 𝔸) (C : M.Congr) {X Y Z : Type u} [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M C}

theorem proof_qdagger_nat {f : X → M.QT C (Y ⊕ X)} {g : Y → M.QT C Z}
    {f' : X → M.T (Y ⊕ X)} {g' : Y → M.T Z} (x : X)
    (hf : M.QLift C f f') (hg : M.QLift C g g') :
    M.qbind C (M.qdagger C f x) g =
      M.qdagger C (fun x => M.qbind C (f x)
        (Sum.elim (fun y => M.qbind C (g y) fun z => M.qret C (Sum.inl z))
          fun x' => M.qret C (Sum.inr x'))) x := by
  refine ((congrArg (fun t => M.qbind C t _) (qdagger_mk hf x)).trans (qbind_mk _ hg)).trans ?_
  refine (congrArg (M.qmk C) (M.dagger_nat x hf.1 hg.1)).trans ?_
  exact (qdagger_mk (qlift_bind' hf (qlift_elim (qlift_bind' hg (qlift_comp qlift_ret FsFun.inl))
    (qlift_comp qlift_ret FsFun.inr))) x).symm

theorem proof_qdagger_codiag {f : X → M.QT C ((Y ⊕ X) ⊕ X)}
    {f' : X → M.T ((Y ⊕ X) ⊕ X)} (x : X) (hf : M.QLift C f f') :
    M.qdagger C (M.qdagger C f) x =
      M.qdagger C (fun x => M.qbind C (f x)
        (Sum.elim (M.qret C) fun x' => M.qret C (Sum.inr x'))) x := by
  refine (qdagger_mk (qlift_dagger hf) x).trans ?_
  refine (congrArg (M.qmk C) (M.dagger_codiag x hf.1)).trans ?_
  exact (qdagger_mk (qlift_bind' hf (qlift_elim qlift_ret (qlift_comp qlift_ret FsFun.inr)))
    x).symm

theorem proof_qdagger_unif {f : X → M.QT C (Y ⊕ X)} {g : Z → M.QT C (Y ⊕ Z)}
    {f' : X → M.T (Y ⊕ X)} {g' : Z → M.T (Y ⊕ Z)} {t : Z → X}
    (hf : M.QLift C f f') (hg : M.QLift C g g') (ht : FsFun 𝔸 t)
    (h : ∀ z, f (t z) = M.qbind C (g z)
      (Sum.elim (fun y => M.qret C (Sum.inl y)) fun z' => M.qret C (Sum.inr (t z'))))
    (z : Z) : M.qdagger C f (t z) = M.qdagger C g z := by
  refine (qdagger_mk hf (t z)).trans ((qmk_eq.2 (C.unif hf.1 hg.1 ht (fun z => qmk_eq.1 ?_) z)).trans
    (qdagger_mk hg z).symm)
  rw [hf.2 (t z), h z, ← hg.2 z]
  exact qbind_mk (g' z) (qlift_elim (qlift_comp qlift_ret FsFun.inl)
    (qlift_comp qlift_ret (FsFun.inr.comp ht)))

theorem proof_lift_apply {N : ElgotMonad.{a, u, w} 𝔸} (F : Hom M N)
    (hF : ∀ {X : Type u} [Nominal 𝔸 X] (m m' : M.T X), C.r m m' → F.app m = F.app m')
    {f : X → M.QT C Y} {g : X → M.T Y} (hg : M.QLift C f g) :
    (fun x => Quotient.lift (s := C.setoid M _) F.app (fun m m' h => hF m m' h) (f x)) =
      fun x => F.app (g x) :=
  funext fun x => by rw [← hg.2 x]; rfl

end ElgotMonad

end SSA
