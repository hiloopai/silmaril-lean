module

public import Silmaril.SSA.EffectResults.Defs
import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
import Silmaril.Proofs.SSA.EffectResults.Outcomes
import Silmaril.Proofs.SSA.EffectResults.Transfer

public section
universe u
namespace SSA.EffectResults.Proofs
open Nom SepAlg Machine Ref
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {w w' : W} {s s' : St A S X} {B D : Finset A}
variable {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}
  {t : Tree (thrSigF A F S).R X} {Q : Finset A → Set (X × Part A W F)} {k g : W}

private theorem matchPool (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a)
    {Ψ : M.SegPred} (hl : M.SegLaws Ψ) {π : Pred} (hp : π = .det ∨ π = .ro)
    (hs : M.PiSafe sem Ψ (thrGen π) Q (fun _ => ∅) D t (k, emp)) (hj : Join k g w) :
    Match M D t (St.init (Tree.forget t)) w := by
  have hw := hs.frame hl hW hP (thrGen_frame π)
    (show Join ((k, emp) : Part A W F) (g, emp) (w, emp) from ⟨hj, join_emp emp⟩)
  refine ⟨hs.supports, rfl, ?_⟩
  intro D' e h' he
  cases e with
  | inl x => exact ⟨x, rfl, Set.mem_univ _⟩
  | inr u =>
    obtain ⟨hg, hn⟩ := hw.unfold.node D' u h' he
    obtain ⟨l, v, κ, eq⟩ := he.thr_of_cut hs.supports
    have ht := hg _ _ eq
    have hstop : l = .stop := by
      rcases hp with rfl | rfl
      · exact thrGen_det ht
      · exact thrGen_ro ht
    subst l
    rw [eq] at hn
    obtain ⟨_, _, e⟩ := hn.stop κ rfl
    exact e.elim

private theorem ro_of_agree (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X}
    (hs : Supports (↑D : Set A) c) (he : M.psiRo X D c k) (hj : Join k g w) :
    M.RoOut c w := by
  obtain ⟨hf, hr⟩ := he g w hj
  refine ⟨hf, ?_⟩
  rcases hr with hb | ⟨x, hx⟩
  · refine .inl ⟨hb.symm.diverges hE hI (fun π _ => Tree.smul_bot π) M.diverges_bot, fun _ ho => ?_⟩
    obtain ⟨_, _, _, he, _⟩ := hb.exitsTo hE ho
    exact M.not_exits_bot he
  · refine .inr ⟨x, hx.symm.exitsTo hE ⟨_, _, _, .ret _ _, rfl⟩, fun hd => ?_, fun _ ho => ?_⟩
    · exact M.not_diverges_ret (hx.diverges hE hI (supports_mono Finset.subset_union_left hs) hd)
    · obtain ⟨_, _, _, he, rfl⟩ := hx.exitsTo hE ho
      obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.mp he
      rfl

theorem pool_det (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hP : ∀ a, M.PersAct a)
    (hs : M.PiSafe sem M.psiDet (thrGen .det) Q (fun _ => ∅) D t (k, emp)) (hj : Join k g w) :
    NoThreads M (St.init (Tree.forget t)) w ∧ M.withSched.OneOut (run (St.init (Tree.forget t))) w := by
  have hm := matchPool hW hP (segLaws_det hE hI hW hP) (.inl rfl) hs hj
  exact hm.one hE ((psiDet_iff.mp hs.unfold.seg) g w hj)

theorem pool_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hP : ∀ a, M.PersAct a)
    (hs : M.PiSafe sem M.psiRo (thrGen .ro) Q (fun _ => ∅) D t (k, emp)) (hj : Join k g w) :
    NoThreads M (St.init (Tree.forget t)) w ∧ M.withSched.RoOut (run (St.init (Tree.forget t))) w := by
  have hm := matchPool hW hP (segLaws_ro hE hI hW hP) (.inr rfl) hs hj
  exact hm.ro hE (ro_of_agree hE hI (Tree.supports_cut hs.supports) hs.unfold.seg hj)

end
end SSA.EffectResults.Proofs
