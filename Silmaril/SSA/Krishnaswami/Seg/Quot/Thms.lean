module

public import Silmaril.SSA.Krishnaswami.Seg.Quot.Lifts.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Quot.Laws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Quot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u v w

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸]

variable (M : ElgotMonad.{a, u, v} 𝔸) (C : M.Congr) {X Y Z : Type u} [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The quotient of a complete Elgot monad by a uniform congruence. -/
noncomputable def quot : ElgotMonad.{a, u, v} 𝔸 where
  T X _ := M.QT C X
  ret x := M.qret C x
  bind q f := M.qbind C q f
  dagger f x := M.qdagger C f x
  Adm f := ∃ g, M.QLift C f g
  adm_ret := ⟨_, qlift_ret⟩
  adm_const q := by
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    exact ⟨fun _ => m, M.adm_const m, fun _ => rfl⟩
  adm_comp := fun ⟨_, hf⟩ ht => ⟨_, qlift_comp hf ht⟩
  adm_elim := fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, qlift_elim hf hg⟩
  adm_bind := fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, qlift_bind hf hg⟩
  adm_dagger := fun ⟨_, hf⟩ => ⟨_, qlift_dagger hf⟩
  ret_bind := fun x ⟨g, hg⟩ => by
    rw [← hg.2 x]
    exact (qbind_mk _ hg).trans (congrArg (M.qmk C) (M.ret_bind x hg.1))
  bind_ret q := by
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    exact (qbind_mk m qlift_ret).trans (congrArg (M.qmk C) (M.bind_ret m))
  bind_assoc := fun q _ _ ⟨f', hf⟩ ⟨g', hg⟩ => by
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    refine ((congrArg (fun t => M.qbind C t _) (qbind_mk m hf)).trans (qbind_mk _ hg)).trans ?_
    exact (congrArg (M.qmk C) (M.bind_assoc m hf.1 hg.1)).trans (qbind_mk m (qlift_bind' hf hg)).symm
  dagger_fix := fun x ⟨f', hf⟩ => by
    refine (qdagger_mk hf x).trans ((congrArg (M.qmk C) (M.dagger_fix x hf.1)).trans ?_)
    rw [← hf.2 x]
    exact (qbind_mk (f' x) (qlift_elim qlift_ret (qlift_dagger hf))).symm
  dagger_nat := fun x ⟨_, hf⟩ ⟨_, hg⟩ => by exact proof_qdagger_nat x hf hg
  dagger_codiag := fun x ⟨_, hf⟩ => by exact proof_qdagger_codiag x hf
  dagger_unif := fun ⟨_, hf⟩ ⟨_, hg⟩ ht h z => by exact proof_qdagger_unif hf hg ht h z

/-- The quotient map is a morphism. -/
noncomputable def Hom.mk' : Hom M (M.quot C) where
  app m := M.qmk C m
  adm hf := ⟨_, hf, fun _ => rfl⟩
  app_ret _ := rfl
  app_bind m _ hf := (qbind_mk m ⟨hf, fun _ => rfl⟩).symm
  app_dagger x hf := (qdagger_mk ⟨hf, fun _ => rfl⟩ x).symm

variable {M C}

/-- A morphism that identifies related computations factors through the quotient. -/
noncomputable def Hom.lift {N : ElgotMonad.{a, u, w} 𝔸} (F : Hom M N)
    (hF : ∀ {X : Type u} [Nominal 𝔸 X] (m m' : M.T X), C.r m m' → F.app m = F.app m') :
    Hom (M.quot C) N where
  app q := Quotient.lift (s := C.setoid M _) F.app (fun m m' h => hF m m' h) q
  adm := fun {_ _ _ _ f} ⟨g, hg⟩ => by
    rw [proof_lift_apply F hF hg]
    exact F.adm hg.1
  app_ret x := F.app_ret x
  app_bind := fun q f ⟨g, hg⟩ => by
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    rw [proof_lift_apply F hF hg]
    exact (congrArg _ (qbind_mk m hg)).trans (F.app_bind m hg.1)
  app_dagger := fun {_ _ _ _ f} x ⟨g, hg⟩ => by
    rw [proof_lift_apply F hF hg]
    exact (congrArg _ (qdagger_mk hg x)).trans (F.app_dagger x hg.1)

theorem Hom.lift_mk {N : ElgotMonad.{a, u, w} 𝔸} (F : Hom M N)
    (hF : ∀ {X : Type u} [Nominal 𝔸 X] (m m' : M.T X), C.r m m' → F.app m = F.app m')
    (m : M.T X) : (Hom.lift F hF).app ((Hom.mk' M C).app m) = F.app m :=
  rfl

end ElgotMonad

end SSA
