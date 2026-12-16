module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitOut.Thms
import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
import Silmaril.Proofs.SSA.EffectResults.Transfer
import Silmaril.Proofs.SSA.EffectResults.Outcomes

public section

universe u
namespace SSA.EffectResults.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X F : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {M : Machine A S W} {D : Finset A} {h g w : W}

theorem solo_one (hE : M.Equivariant) (hI : M.NoInvent)
    {b : Tree S.R X} (hs : Supports (↑D : Set A) b) (hd : M.OneOut b w) :
    M.withSched.OneOut (run (St.init (Tree.forget (Tree.thrF b : Tree (thrSigF A F S).R X)))) w := by
  let t : Tree (thrSigF A F S).R X := Tree.thrF b
  have hm : Match M D t (St.init (Tree.forget t)) w := by
    refine ⟨Tree.thrF_supports hs, rfl, ?_⟩
    intro D' e h' he
    rw [show t = Tree.thrF b from rfl, Tree.cut_thrF] at he
    obtain ⟨_, x, _, _, he⟩ := he.of_bind
    exact ⟨x, he.of_ret.1, Set.mem_univ _⟩
  have hc : M.OneOut (Tree.cut t) w := by
    rw [show t = Tree.thrF b from rfl, Tree.cut_thrF]
    obtain ⟨nf, ends⟩ := hd.bind hE hI hs (Tree.funSupports_ret_inl (Fml := F) (↑D : Set A))
      (Finset.Subset.refl D) (fun _ x v _ _ =>
        psiDet_iff.mp (psiDet_ret D (Sum.inl x) v) _ _ (join_emp v))
    refine ⟨nf, ?_⟩
    rcases ends with div | ⟨_, _, _, _, _, _, _, _, _, out, nd, unique⟩
    · exact .inl div
    · exact .inr ⟨_, out, nd, unique⟩
  exact (hm.one hE hc).2

theorem det_one [Nonempty F] {sem : F → Set (Part A W F)} {c : Tree (thrSigF A F S).R X}
    (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hd : Pool.DetU M sem (fun _ => ∅) D c ((h, emp) : Part A W F))
    (hh : supp h ⊆ D) (hg : supp g ⊆ D) (hj : Join h g w) :
    ∃ o, M.withSched.out (run (St.init (Tree.forget c))) w = some {o} := by
  obtain ⟨b, hs, hb, eq, _⟩ := hd.out_eq hE hI hW hh hg hj
  rw [eq]
  exact singleton_out (solo_one hE hI hs (psiDet_iff.mp hb g w hj))

end SSA.EffectResults.Proofs
