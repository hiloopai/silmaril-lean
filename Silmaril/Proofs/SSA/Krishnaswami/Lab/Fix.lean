module

public import Silmaril.SSA.Krishnaswami.Lab.Fix.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Fix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm

namespace LEqv

variable {Γ : Ctx S} {L L' M N : S.LTy}

theorem proof_fix_bekic (s : Lbl S Γ L L') (t : Lbl S Γ (.prod (.prod L' M) N) M)
    (u : Lbl S Γ (.prod (.prod L' M) N) N) :
    LEqv (fix s (pair (t.ssubst assocL) (u.ssubst assocL)))
      (pair (bekicM s t u) (fix (pair s (bekicM s t u)) u)) := by
  -- the diagonal
  let c : Lbl S Γ (.prod (.prod L' (.prod M N)) (.prod M N)) (.prod (.prod L' M) N) :=
    pair (pair (fst (fst stoup)) (fst (snd (fst stoup)))) (snd (snd stoup))
  let T : Lbl S Γ (.prod (.prod L' (.prod M N)) (.prod M N)) (.prod M N) :=
    pair (t.ssubst c) (u.ssubst c)
  let q : Lbl S Γ (.prod L' (.prod M N)) (.prod L' M) := pair (fst stoup) (fst (snd stoup))
  let n : Lbl S Γ (.prod L' M) N := bekicN u
  let m : Lbl S Γ L M := bekicM s t u
  let I : Lbl S Γ (.prod L' (.prod M N)) (.prod M N) := fix stoup T
  have hc : LEqv (c.ssubst (pair stoup (snd stoup))) assocL := by
    simp only [c, LTm.ssubst]; lab_beta
  have h1 : LEqv (fix s I) (fix s (pair (t.ssubst assocL) (u.ssubst assocL))) := by
    refine (LEqv.fix_diag s T).trans (LEqv.fix_congr (.refl _) ?_)
    simp only [T, LTm.ssubst, LTm.ssubst_ssubst]
    exact LEqv.pair_congr (ssubst_right t hc) (ssubst_right u hc)
  -- the inner fix: second component
  have hsnd : LEqv (snd I) (n.ssubst q) := by
    have hu := LEqv.fix_unif (stoup : Lbl S Γ (.prod L' (.prod M N)) _) (snd stoup)
      (u.ssubst (pair (q.ssubst (fst stoup)) (snd stoup))) T (.snd .stoup) (by
        simp only [T, q, LTm.ssubst, LTm.ssubst_ssubst]
        refine LEqv.trans (ssubst_right u ?_) (LEqv.snd_pair _ _).symm
        simp only [c]; lab_beta)
    have hn := LEqv.fix_nat (stoup : Lbl S Γ (.prod L' (.prod M N)) _) q u
    simp only [LTm.ssubst_stoup] at hn
    exact (hu.symm.trans hn.symm)
  -- the inner fix: first component
  have hcI : LEqv (c.ssubst (pair stoup I)) (pair q (n.ssubst q)) := by
    simp only [c, LTm.ssubst]
    refine LEqv.pair_congr (by lab_beta) ?_
    exact (LEqv.snd_congr (LEqv.snd_pair _ _)).trans hsnd
  have hfst : LEqv (fst I) (t.ssubst (pair q (n.ssubst q))) := by
    refine (LEqv.fst_congr (LEqv.fix_beta stoup T)).trans ?_
    simp only [T, LTm.ssubst, LTm.ssubst_ssubst]
    exact (LEqv.fst_pair _ _).trans (ssubst_right t hcI)
  -- (2)
  let I' : Lbl S Γ (.prod L' (.prod M N)) (.prod M N) :=
    pair (t.ssubst (pair q (n.ssubst q))) (n.ssubst q)
  have h2 : LEqv I I' := (LEqv.pair_eta I).symm.trans (LEqv.pair_congr hfst hsnd)
  let O : Lbl S Γ L (.prod M N) := fix s I'
  have hO : LEqv O (fix s I) := LEqv.fix_congr (.refl _) h2.symm
  -- the outer fix: first component
  have hOfst : LEqv (fst O) m := by
    refine (LEqv.fix_unif s (fst stoup) (t.ssubst (pair stoup n)) I' (.fst .stoup) ?_).symm
    simp only [I', q, LTm.ssubst, LTm.ssubst_ssubst]
    exact (LEqv.fst_pair _ _).symm
  -- the outer fix: second component
  have hOsnd : LEqv (snd O) (fix (pair s m) u) := by
    refine (LEqv.snd_congr (LEqv.fix_beta s I')).trans ?_
    simp only [I', n, q, LTm.ssubst, LTm.ssubst_ssubst]
    refine (LEqv.snd_pair _ _).trans (LEqv.fix_congr ?_ (.refl _))
    refine LEqv.pair_congr (LEqv.fst_pair _ _) ?_
    exact (LEqv.fst_congr (LEqv.snd_pair _ _)).trans hOfst
  exact h1.symm.trans (hO.symm.trans
    ((LEqv.pair_eta O).symm.trans (LEqv.pair_congr hOfst hOsnd)))

theorem proof_fix_dinat_aux (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' N) M)
    (u : Lbl S Γ (.prod L' M) N) :
    LEqv (fix s (pair (t.ssubst (pair (fst stoup) (snd (snd stoup))))
        (u.ssubst (pair (fst stoup) (fst (snd stoup))))))
      (pair (fix s (t.ssubst (pair (fst stoup) u)))
        (u.ssubst (pair s (fix s (t.ssubst (pair (fst stoup) u)))))) := by
  let t₀ : Lbl S Γ (.prod (.prod L' M) N) M := t.ssubst (pair (fst (fst stoup)) (snd stoup))
  let u₀ : Lbl S Γ (.prod (.prod L' M) N) N := u.ssubst (fst stoup)
  have hB := proof_fix_bekic s t₀ u₀
  have hn : LEqv (bekicN u₀) u := by
    refine (LEqv.fix_beta stoup u₀).trans ?_
    simp only [u₀, LTm.ssubst, LTm.ssubst_ssubst]
    exact (ssubst_right u (LEqv.fst_pair _ _)).trans (LEqv.of_eq (LTm.ssubst_stoup u))
  have hm : LEqv (bekicM s t₀ u₀) (fix s (t.ssubst (pair (fst stoup) u))) := by
    refine LEqv.fix_congr (.refl _) ?_
    simp only [t₀, LTm.ssubst, LTm.ssubst_ssubst]
    exact ssubst_right t (LEqv.pair_congr (by lab_beta) ((LEqv.snd_pair _ _).trans hn))
  have hn' : LEqv (fix (pair s (bekicM s t₀ u₀)) u₀)
      (u.ssubst (pair s (fix s (t.ssubst (pair (fst stoup) u))))) := by
    refine (LEqv.fix_beta _ u₀).trans ?_
    simp only [u₀, LTm.ssubst, LTm.ssubst_ssubst]
    exact ssubst_right u ((LEqv.fst_pair _ _).trans (LEqv.pair_congr (.refl _) hm))
  refine LEqv.trans (LEqv.fix_congr (.refl _) ?_) (hB.trans (LEqv.pair_congr hm hn'))
  simp only [t₀, u₀, LTm.ssubst, LTm.ssubst_ssubst]
  exact (LEqv.pair_congr (ssubst_right t (by lab_beta)) (ssubst_right u (by lab_beta))).symm

theorem proof_fix_dinat (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' N) M) (u : Lbl S Γ (.prod L' M) N) :
    LEqv (fix s (u.ssubst (pair (fst stoup) t)))
      (u.ssubst (pair s (fix s (t.ssubst (pair (fst stoup) u))))) := by
  have h3 := proof_fix_dinat_aux s t u
  have h4 := proof_fix_dinat_aux s u t
  have hu := LEqv.fix_unif s (pair (snd stoup) (fst stoup))
    (pair (t.ssubst (pair (fst stoup) (snd (snd stoup))))
      (u.ssubst (pair (fst stoup) (fst (snd stoup)))))
    (pair (u.ssubst (pair (fst stoup) (snd (snd stoup))))
      (t.ssubst (pair (fst stoup) (fst (snd stoup)))))
    (.pair (.snd .stoup) (.fst .stoup)) (by
      simp only [LTm.ssubst, LTm.ssubst_ssubst]
      exact LEqv.trans
        (LEqv.pair_congr (ssubst_right t (by lab_beta)) (ssubst_right u (by lab_beta)))
        (LEqv.pair_congr (LEqv.snd_pair _ _) (LEqv.fst_pair _ _)).symm)
  simp only [LTm.ssubst] at hu
  exact (LEqv.fst_of_pair h4).symm.trans
    ((LEqv.snd_of_pair hu).symm.trans (LEqv.snd_of_pair h3))

end LEqv

end SSA
