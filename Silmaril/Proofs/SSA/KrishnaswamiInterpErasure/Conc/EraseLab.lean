module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseLab.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLab.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable (T : ThrModel I 𝒩)

variable {T}

theorem _root_.SSA.Designated.ETm.proof_tree_toLab : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (e : ETm 𝒩 Γ l P) → LabTreeRel T Γ l P (T.labInterp.interpL e.toLab) (e.tree T)
  | _, _, _, .stoup => fun _ _ => Tree.ret_bind _ _
  | _, _, _, .fst t => fun γ x => ETm.proof_tree_toLab t γ (Sum.inl x)
  | _, _, _, .snd t => fun γ x => ETm.proof_tree_toLab t γ (Sum.inr x)
  | _, _, _, .pair t s => fun γ x =>
      match x with
      | .inl x => ETm.proof_tree_toLab t γ x
      | .inr x => ETm.proof_tree_toLab s γ x
  | _, _, _, .top => fun _ x => (x : PEmpty).elim
  | _, _, _, .lam r => fun γ x => ETm.proof_tree_toLab r (γ, x)
  | _, l, _, .fix (L' := L') (M := M) s t => fun γ x => by
      show toValueTree I l.erase (Tree.bind ((Tree.contMonad _).iter (T.labInterp.interpL t.toLab) (γ, x))
          fun y => T.labInterp.interpL s.toLab (γ, y)) =
        Tree.bind (Tree.dagger (ETm.tree T t (T.labInterp.envTo _ γ)) (tyTo I.base M.erase x))
          (ETm.tree T s (T.labInterp.envTo _ γ))
      refine (toValueTree_bind _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Tree.bind z (ETm.tree T s (T.labInterp.envTo _ γ)))
        (Tree.bind_iter_map (T.labInterp.interpL t.toLab) (ETm.tree T t (T.labInterp.envTo _ γ))
          (tyTo I.base M.erase) (tyTo I.base L'.erase) γ (fun x => ETm.proof_tree_toLab t γ x) x))
      refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
      refine congrArg (Tree.bind _) (funext fun y => ?_)
      exact (ETm.proof_tree_toLab s γ y).trans (Tree.ret_bind _ _).symm
  | _, _, _, .app t v => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      exact ETm.proof_tree_toLab t γ _
  | _, _, _, .let_ v r => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      exact ETm.proof_tree_toLab r (γ, _)
  | _, l, _, .op f v r => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      show toValueTree I l.erase (Tree.bind (Tree.bind (Tree.thr (𝔸 := 𝔸)
          (I.act f (tyTo I.base _ (T.labInterp.interpP v.lift γ)))) fun a => Tree.ret (tyOf I.base _ a))
          fun a => T.labInterp.interpL r.toLab (γ, a)) = _
      refine (congrArg (toValueTree I l.erase) (Tree.bind_assoc _ _ _)).trans ?_
      refine (toValueTree_bind _ _ _).trans ?_
      refine congrArg (Tree.bind _) (funext fun a => ?_)
      refine (congrArg (toValueTree I l.erase) (Tree.ret_bind _ _)).trans ?_
      refine (ETm.proof_tree_toLab r (γ, tyOf I.base _ a)).trans ?_
      exact congrArg (fun z => ETm.tree T r (T.labInterp.envTo _ γ, z)) (tyTo_tyOf I.base _ a)
  | _, _, _, .letpair v r => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      exact ETm.proof_tree_toLab r ((γ, _), _)
  | _, l, _, .case v r₁ r₂ => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      show toValueTree I l.erase (Sum.elim (fun a => T.labInterp.interpL r₁.toLab (γ, a))
        (fun b => T.labInterp.interpL r₂.toLab (γ, b)) (T.labInterp.interpP v.lift γ)) = _
      rcases T.labInterp.interpP v.lift γ with a | b
      · exact ETm.proof_tree_toLab r₁ (γ, a)
      · exact ETm.proof_tree_toLab r₂ (γ, b)
  | _, _, _, .abort v => fun γ => (T.labInterp.interpP v.lift γ : PEmpty).elim
  | _, l, .lab _, .slet t u => fun γ x => by
      show toValueTree I l.erase (Tree.bind (T.labInterp.interpL u.toLab (γ, x))
        fun y => T.labInterp.interpL t.toLab (γ, y)) =
        Tree.bind (ETm.tree T u (T.labInterp.envTo _ γ) (tyTo I.base _ x))
          (ETm.tree T t (T.labInterp.envTo _ γ))
      refine (toValueTree_bind _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Tree.bind z (ETm.tree T t (T.labInterp.envTo _ γ)))
        (ETm.proof_tree_toLab u γ x))
      refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
      refine congrArg (Tree.bind _) (funext fun y => ?_)
      exact (ETm.proof_tree_toLab t γ y).trans (Tree.ret_bind _ _).symm
  | _, l, .reg, .slet t u => fun γ => by
      show toValueTree I l.erase (Tree.bind (T.labInterp.interpL u.toLab γ)
        fun y => T.labInterp.interpL t.toLab (γ, y)) =
        Tree.bind (ETm.tree T u (T.labInterp.envTo _ γ)) (ETm.tree T t (T.labInterp.envTo _ γ))
      refine (toValueTree_bind _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Tree.bind z (ETm.tree T t (T.labInterp.envTo _ γ)))
        (ETm.proof_tree_toLab u γ))
      refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
      refine congrArg (Tree.bind _) (funext fun y => ?_)
      exact (ETm.proof_tree_toLab t γ y).trans (Tree.ret_bind _ _).symm
  | Γ, l, _, .fork c r => fun γ => by
      simp only [ETm.tree]
      show toValueTree I l.erase (Tree.bind (Tree.bind (Tree.thrOp₀ (S := I.sig) .fork PUnit.unit)
          fun b => Tree.ret (Sum.map T.tidN.of id b))
          fun b : I.base T.tid ⊕ PUnit => Sum.elim
            (fun a : I.base T.tid => T.labInterp.interpL
              (LTm.wk₁ (S := 𝒩.withThr) (C := .sum (.base T.tid) .unit) r.toLab)
              ((γ, b), a))
            (fun u : PUnit => Tree.bind (T.labInterp.interpL
                (LTm.wk (S := 𝒩.withThr) (B := .unit)
                  (LTm.wk (S := 𝒩.withThr) (B := .sum (.base T.tid) .unit) c.toLab))
                ((γ, b), u))
              fun y : PUnit => T.labInterp.interpL
                (ETm.stopLbl (Γ := .unit :: .sum (.base T.tid) .unit :: Γ) (L := l))
                (((γ, b), u), y))
            (T.labInterp.interpP (Γ := .sum (.base T.tid) .unit :: Γ)
              (Tm.var (S := 𝒩.withThr) Var.z) (γ, b))) = _
      refine (congrArg (toValueTree I l.erase) (Tree.bind_assoc _ _ _)).trans ?_
      refine toValueTree_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toValueTree I l.erase) (Tree.ret_bind _ _)).trans ?_
      refine (congrArg (fun z => toValueTree I l.erase (Sum.elim _ _ z))
        (Erasure.interpP_var_z T (Γ := Γ) (A := .sum (.base T.tid) .unit) (γ, _))).trans ?_
      rcases b with a | u
      · refine (congrArg (toValueTree I l.erase) (Erasure.interpL_wk₁ T r.toLab γ _ (T.tidN.of a))).trans ?_
        exact ETm.proof_tree_toLab r (γ, T.tidN.of a)
      · refine (toValueTree_bind _ _ _).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => Tree.bind z fun _ => Tree.stop₀)
          (ETm.proof_tree_toLab c γ))
        refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
        refine (congrArg (fun z => Tree.bind z _) (Erasure.interpL_wk_wk T (B := .sum (.base T.tid) .unit) (C := .unit) c.toLab γ _ u)).trans ?_
        refine congrArg (Tree.bind _) (funext fun y => ?_)
        refine Eq.trans ?_ (Tree.ret_bind _ _).symm
        refine (congrArg (toValueTree I l.erase) (Erasure.interpL_stopLbl T _ y)).trans ?_
        exact Erasure.stop₀_bind _
  | _, l, _, .join v r => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      show toValueTree I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .join
        (T.tidN.nm (T.labInterp.interpP v.lift γ)))
        fun b : PUnit => T.labInterp.interpL
          (LTm.wk (S := 𝒩.withThr) (B := .unit) r.toLab) (γ, b)) = _
      refine toValueTree_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toValueTree I l.erase) (Erasure.interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_tree_toLab r γ
  | _, l, _, .detach v r => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      show toValueTree I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .detach
        (T.tidN.nm (T.labInterp.interpP v.lift γ)))
        fun b : PUnit => T.labInterp.interpL
          (LTm.wk (S := 𝒩.withThr) (B := .unit) r.toLab) (γ, b)) = _
      refine toValueTree_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toValueTree I l.erase) (Erasure.interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_tree_toLab r γ
  | _, l, _, .newlock r => fun γ => by
      simp only [ETm.tree]
      show toValueTree I l.erase (Tree.bind (Tree.bind (Tree.thrOp₀ (S := I.sig) .newlock PUnit.unit)
          fun ℓ => Tree.ret (T.lckN.of ℓ)) fun a => T.labInterp.interpL r.toLab (γ, a)) = _
      refine (congrArg (toValueTree I l.erase) (Tree.bind_assoc _ _ _)).trans ?_
      refine toValueTree_thrOp₀ _ _ _ _ _ fun ℓ => ?_
      refine (congrArg (toValueTree I l.erase) (Tree.ret_bind _ _)).trans ?_
      exact ETm.proof_tree_toLab r (γ, T.lckN.of ℓ)
  | _, l, _, .acquire v r => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      show toValueTree I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .acquire
        (T.lckN.nm (T.labInterp.interpP v.lift γ)))
        fun b : PUnit => T.labInterp.interpL
          (LTm.wk (S := 𝒩.withThr) (B := .unit) r.toLab) (γ, b)) = _
      refine toValueTree_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toValueTree I l.erase) (Erasure.interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_tree_toLab r γ
  | _, l, _, .release v r => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      show toValueTree I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .release
        (T.lckN.nm (T.labInterp.interpP v.lift γ)))
        fun b : PUnit => T.labInterp.interpL
          (LTm.wk (S := 𝒩.withThr) (B := .unit) r.toLab) (γ, b)) = _
      refine toValueTree_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toValueTree I l.erase) (Erasure.interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_tree_toLab r γ
  | _, l, _, .destroy v r => fun γ => by
      simp only [ETm.tree]
      rw [← I.interpP_lift _ v γ]
      show toValueTree I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .destroy
        (T.lckN.nm (T.labInterp.interpP v.lift γ)))
        fun b : PUnit => T.labInterp.interpL
          (LTm.wk (S := 𝒩.withThr) (B := .unit) r.toLab) (γ, b)) = _
      refine toValueTree_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toValueTree I l.erase) (Erasure.interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_tree_toLab r γ

theorem _root_.SSA.Designated.SC.LabTreeRel.proof_unique {Γ : Ctx S} {l : S.LTy} : {P : S.CTy} →
    {f : T.labInterp.LSem (T.labInterp.ctx Γ) (T.labInterp.lty l) P} → {g g' : I.env Γ → ErasedSem I l P} →
    LabTreeRel T Γ l P f g → LabTreeRel T Γ l P f g' → g = g'
  | .lab m, _, g, g', h, h' => by
      funext γ x
      have e := (h (T.labInterp.envOf Γ γ) (tyOf I.base m.erase x)).symm.trans
        (h' (T.labInterp.envOf Γ γ) (tyOf I.base m.erase x))
      have e1 : T.labInterp.envTo Γ (T.labInterp.envOf Γ γ) = γ := T.labInterp.envTo_envOf Γ γ
      rw [e1, tyTo_tyOf] at e
      exact e
  | .reg, _, g, g', h, h' => by
      funext γ
      have e := (h (T.labInterp.envOf Γ γ)).symm.trans (h' (T.labInterp.envOf Γ γ))
      have e1 : T.labInterp.envTo Γ (T.labInterp.envOf Γ γ) = γ := T.labInterp.envTo_envOf Γ γ
      rw [e1] at e
      exact e

theorem _root_.SSA.Designated.ETm.proof_tree_eq_interpL {Γ : Ctx S} {l : S.LTy} (e : ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) :
    e.tree T γ = toValueTree I l.erase (T.labInterp.interpL e.toLab (T.labInterp.envOf Γ γ)) := by
  have h := ETm.proof_tree_toLab e (T.labInterp.envOf Γ γ)
  have e1 : T.labInterp.envTo Γ (T.labInterp.envOf Γ γ) = γ := T.labInterp.envTo_envOf Γ γ
  rw [e1] at h
  exact h.symm

end Ref

end SSA.Designated
