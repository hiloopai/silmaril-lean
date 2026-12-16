module

public import Silmaril.SSA.ModelPurity.Metalanguage.Defs

/-! Syntactic derivations of the case conversions used in *SSA v2* §1. -/

public section

namespace Silmaril.Proofs.SSA.ModelPurity.Metalanguage

open Silmaril.SSA.ModelPurity.Metalanguage
open Derives

variable {S : Sig} {Γ Δ A B C D : Ty S.Base} {H : Equations S}

/-! The product equations handle substitution through the contexts of branches. -/

theorem seq_pair (u : Tm S Γ Δ) (f : Tm S Δ A) (g : Tm S Δ B) :
    Derives H (.seq u (.pair f g)) (.pair (.seq u f) (.seq u g)) :=
  (pair_eta _).symm.trans (.pair
    ((seq_assoc _ _ _).trans (.seq (.refl u) (.pair_fst f g)))
    ((seq_assoc _ _ _).trans (.seq (.refl u) (.pair_snd f g))))

private theorem pair_mapLast (u : Tm S Γ Δ) (v : Tm S Γ A) (w : Tm S A B) :
    Derives H (.seq (.pair u v) (.mapLast Δ w)) (.pair u (.seq v w)) :=
  (seq_pair _ _ _).trans (.pair (.pair_fst _ _)
    ((seq_assoc _ _ _).symm.trans (.seq (.pair_snd _ _) (.refl w))))

private theorem pair_keep (u : Tm S Γ Δ) (v : Tm S Γ A) (w : Tm S Δ B) :
    Derives H (.seq (.pair u v) (w.keep A)) (.pair (.seq u w) v) :=
  (seq_pair _ _ _).trans (.pair
    ((seq_assoc _ _ _).symm.trans (.seq (.pair_fst _ _) (.refl w))) (.pair_snd _ _))

private theorem mapLast_keep (u : Tm S Γ Δ) (v : Tm S A B) :
    Derives H (.seq (.mapLast Γ v) (u.keep B)) (.seq (u.keep A) (.mapLast Δ v)) :=
  (pair_keep _ _ _).trans (pair_mapLast _ _ _).symm

/-! Case with an arbitrary scrutinee, including substitution below its two binders. -/

theorem split_inl (v : Tm S Γ A) (l : Tm S (.prod Γ A) C) (r : Tm S (.prod Γ B) C) :
    Derives H (.split (.seq v .inl) l r) (.seq (.pair .id v) l) :=
  (Derives.seq (pair_mapLast .id v .inl).symm (.refl _)).trans
    ((seq_assoc _ _ _).trans (.seq (.refl _) (.inl_branches l r)))

theorem split_inr (v : Tm S Γ B) (l : Tm S (.prod Γ A) C) (r : Tm S (.prod Γ B) C) :
    Derives H (.split (.seq v .inr) l r) (.seq (.pair .id v) r) :=
  (Derives.seq (pair_mapLast .id v .inr).symm (.refl _)).trans
    ((seq_assoc _ _ _).trans (.seq (.refl _) (.inr_branches l r)))

theorem keep_branches (u : Tm S Γ Δ) (l : Tm S (.prod Δ A) C) (r : Tm S (.prod Δ B) C) :
    Derives H (.seq (u.keep (.sum A B)) (.branches l r))
      (.branches (.seq (u.keep A) l) (.seq (u.keep B) r)) := by
  apply (sum_eta _).symm.trans
  apply Derives.branches
  · exact (seq_assoc _ _ _).symm.trans ((Derives.seq (mapLast_keep u .inl) (.refl _)).trans
      ((seq_assoc _ _ _).trans (.seq (.refl _) (.inl_branches l r))))
  · exact (seq_assoc _ _ _).symm.trans ((Derives.seq (mapLast_keep u .inr) (.refl _)).trans
      ((seq_assoc _ _ _).trans (.seq (.refl _) (.inr_branches l r))))

theorem seq_split (u : Tm S Γ Δ) (s : Tm S Δ (.sum A B))
    (l : Tm S (.prod Δ A) C) (r : Tm S (.prod Δ B) C) :
    Derives H (.seq u (.split s l r))
      (.split (.seq u s) (.seq (u.keep A) l) (.seq (u.keep B) r)) := by
  have h : Derives H (.seq u (.pair .id s)) (.seq (.pair .id (.seq u s)) (u.keep (.sum A B))) :=
    (seq_pair _ _ _).trans ((Derives.pair ((seq_id u).trans (id_seq u).symm) (.refl _)).trans
      (pair_keep _ _ _).symm)
  exact (seq_assoc _ _ _).symm.trans ((Derives.seq h (.refl _)).trans
    ((seq_assoc _ _ _).trans (.seq (.refl _) (keep_branches u l r))))

/-! Sequencing after a case, allowing the continuation to use the sum variable. -/

theorem branches_bind (l : Tm S (.prod Γ A) (.comp C)) (r : Tm S (.prod Γ B) (.comp C))
    (k : Tm S (.prod (.prod Γ (.sum A B)) C) (.comp D)) :
    Derives H (.bind (.branches l r) k)
      (.branches (.bind l (.seq (.keep (.mapLast Γ .inl) C) k))
        (.bind r (.seq (.keep (.mapLast Γ .inr) C) k))) :=
  (sum_eta _).symm.trans (.branches
    ((seq_bind _ _ k).trans (.bind (.inl_branches l r) (.refl _)))
    ((seq_bind _ _ k).trans (.bind (.inr_branches l r) (.refl _))))

private theorem keep_id (Γ A : Ty S.Base) :
    Derives H (.keep (.id (Γ := Γ)) A) .id :=
  (Derives.pair ((seq_id _).trans (id_seq _).symm) (id_seq _).symm).trans (pair_eta .id)

private theorem drop_after_keep (u : Tm S Γ Δ) (v : Tm S Γ A) (k : Tm S (.prod Δ C) D) :
    Derives H (.seq (.keep (.pair u v) C) (.seq (.keep .fst C) k)) (.seq (u.keep C) k) := by
  apply (seq_assoc _ _ _).symm.trans
  apply Derives.seq _ (.refl k)
  exact (pair_keep _ _ _).trans (.pair
    ((seq_assoc _ _ _).trans (.seq (.refl _) (.pair_fst _ _))) (.refl _))

theorem branches_bind_wk (l : Tm S (.prod Γ A) (.comp C)) (r : Tm S (.prod Γ B) (.comp C))
    (k : Tm S (.prod Γ C) (.comp D)) :
    Derives H (.bind (.branches l r) (.seq (.keep .fst C) k))
      (.branches (.bind l (.seq (.keep .fst C) k)) (.bind r (.seq (.keep .fst C) k))) :=
  (branches_bind l r _).trans (.branches
    (.bind (.refl l) (drop_after_keep _ _ k)) (.bind (.refl r) (drop_after_keep _ _ k)))

theorem split_bind (s : Tm S Γ (.sum A B)) (l : Tm S (.prod Γ A) (.comp C))
    (r : Tm S (.prod Γ B) (.comp C)) (k : Tm S (.prod Γ C) (.comp D)) :
    Derives H (.bind (.split s l r) k)
      (.split s (.bind l (.seq (.keep .fst C) k)) (.bind r (.seq (.keep .fst C) k))) := by
  let k' : Tm S (.prod (.prod Γ (.sum A B)) C) (.comp D) := .seq (.keep .fst C) k
  have hk : Derives H (.seq (.keep (.pair .id s) C) k') k :=
    (drop_after_keep .id s k).trans ((Derives.seq (keep_id Γ C) (.refl k)).trans (id_seq k))
  apply (Derives.bind (.refl _) hk.symm).trans
  apply (seq_bind (.pair .id s) (.branches l r) k').symm.trans
  exact Derives.seq (.refl _) (branches_bind_wk l r k)

/-! Substitution after a case, and arbitrary empty scrutinees. -/

theorem branches_seq (l : Tm S (.prod Γ A) C) (r : Tm S (.prod Γ B) C) (k : Tm S C D) :
    Derives H (.seq (.branches l r) k) (.branches (.seq l k) (.seq r k)) :=
  (sum_eta _).symm.trans (.branches
    ((seq_assoc _ _ _).symm.trans (.seq (.inl_branches l r) (.refl k)))
    ((seq_assoc _ _ _).symm.trans (.seq (.inr_branches l r) (.refl k))))

theorem zero_ext (z : Tm S Γ .zero) (f g : Tm S Γ A) : Derives H f g := by
  have eta (t : Tm S Γ A) : Derives H (.seq (.pair .id z) .abort) t :=
    (Derives.seq (.refl _) (zero_eta (.seq .fst t)).symm).trans
      ((seq_assoc _ _ _).symm.trans ((Derives.seq (.pair_fst _ _) (.refl t)).trans (id_seq t)))
  exact (eta f).symm.trans (eta g)

end Silmaril.Proofs.SSA.ModelPurity.Metalanguage
