module

public import Silmaril.SSA.KrishnaswamiCAS.Conc.EraseLab.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseLab.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Tree

universe u

variable {Act : Type u} {R : Act → Type u} {Δ A B A' B' : Type u}

theorem proof_bind_iter_map (g : Δ × A → Tree R (B ⊕ A)) (f : A' → Tree R (B' ⊕ A')) (a : A → A')
    (b : B → B') (δ : Δ)
    (h : ∀ x, bind (g (δ, x)) (fun z => ret (Sum.map b a z)) = f (a x)) (x : A) :
    bind ((contMonad R).iter g (δ, x)) (fun y => ret (b y)) = dagger f (a x) := by
  rw [iter_eq_dagger, dagger_bind]
  refine (dagger_unif f _ a ?_ x).symm
  intro z
  rw [← h z, bind_assoc]
  congr 1
  funext w
  rcases w with y | x'
  · simp [ret_bind]
  · simp [ret_bind]

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable (T : ThrModelD16 I)

section Lemmas

local notation "S⁺" => Sig.withThr S (ThrModelD16.tid T) (ThrModelD16.lck T)

theorem proof_toM_bind {X : Type} (A : S.Ty) (t : Tree (thrSig 𝔸 I.sig).R X)
    (k : X → Tree (thrSig 𝔸 I.sig).R (A.interp I.base)) :
    toM I A (Tree.bind t k) = Tree.bind t fun y => toM I A (k y) :=
  Tree.bind_assoc _ _ _

theorem proof_stop₀_bind {X Y : Type} (k : X → Tree (thrSig 𝔸 I.sig).R Y) :
    Tree.bind (Tree.stop₀ : Tree (thrSig 𝔸 I.sig).R X) k = Tree.stop₀ :=
  (Tree.bind_assoc _ _ _).trans (congrArg (Tree.bind _) (funext fun e : PEmpty => e.elim))

theorem proof_interpL_wk {Γ : Ctx S⁺} {L : S⁺.LTy} {B : S⁺.Ty}
    (u : LTm S⁺ Γ L .reg) (γ : T.interp.ctx Γ) (b : B.interp I.base) :
    T.interp.interpL (u.wk (B := B)) (γ, b) = T.interp.interpL u γ := by
  have h := T.interp.interpL_ren (Ren.wk (S := S⁺) (Γ := Γ) (A := B)) u
  rw [Interp.ren_wk] at h
  exact congrFun h (γ, b)

theorem proof_interpL_wk_wk {Γ : Ctx S⁺} {L : S⁺.LTy} {B C : S⁺.Ty}
    (u : LTm S⁺ Γ L .reg) (γ : T.interp.ctx Γ) (b : B.interp I.base)
    (c : C.interp I.base) :
    T.interp.interpL (u.wk (B := B)).wk ((γ, b), c) = T.interp.interpL u γ :=
  (proof_interpL_wk T (B := C) (u.wk (B := B)) (γ, b) c).trans (proof_interpL_wk T u γ b)

theorem proof_interpL_wk₁ {Γ : Ctx S⁺} {L : S⁺.LTy} {A B : S⁺.Ty}
    (u : LTm S⁺ (A :: Γ) L .reg) (γ : T.interp.ctx Γ) (b : B.interp I.base)
    (a : A.interp I.base) :
    T.interp.interpL (u.wk₁ (C := B)) ((γ, b), a) = T.interp.interpL u (γ, a) := by
  have h := T.interp.interpL_ren ((Ren.wk (S := S⁺) (Γ := Γ) (A := B)).lift (A := A)) u
  rw [Interp.ren_lift, Interp.ren_wk] at h
  exact congrFun h ((γ, b), a)

theorem proof_interpP_var_z {Γ : Ctx S⁺} {A : S⁺.Ty} (p : T.interp.ctx (A :: Γ)) :
    T.interp.interpP (Tm.var (S := S⁺) (Var.z (Γ := Γ) (A := A))) p = p.2 := by
  simp only [Interp.interpP, Interp.var_z]
  rfl

theorem proof_interpL_stopLbl {Γ : Ctx S⁺} {L : S⁺.LTy} (γ : T.interp.ctx Γ) (x : PUnit) :
    T.interp.interpL (ETm.stopLbl (tid := T.tid) (lck := T.lck) (Γ := Γ) (L := L)) (γ, x) =
      Tree.stop₀ :=
  proof_stop₀_bind _

theorem proof_toM_thrOp₀ (A : S.Ty) (k : ThrKind.{0}) (v : ThrKind.Arg 𝔸 k)
    (f : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R (A.interp I.base))
    (g : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R (I.ty A)) (h : ∀ b, toM I A (f b) = g b) :
    toM I A (Tree.bind (Tree.thrOp₀ (S := I.sig) k v) f) =
      Tree.bind (Tree.thrOp₀ (S := I.sig) k v) g :=
  (proof_toM_bind A _ f).trans (congrArg (Tree.bind _) (funext h))

end Lemmas

variable {T}

theorem _root_.SSA.ETm.proof_den_toLab : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (e : ETm S T.tid T.lck Γ l P) → LabRel T Γ l P (T.interp.interpL e.toLab) (e.den T)
  | _, _, _, .stoup => fun _ _ => Tree.ret_bind _ _
  | _, _, _, .fst t => fun γ x => ETm.proof_den_toLab t γ (Sum.inl x)
  | _, _, _, .snd t => fun γ x => ETm.proof_den_toLab t γ (Sum.inr x)
  | _, _, _, .pair t s => fun γ x =>
      match x with
      | .inl x => ETm.proof_den_toLab t γ x
      | .inr x => ETm.proof_den_toLab s γ x
  | _, _, _, .top => fun _ x => (x : PEmpty).elim
  | _, _, _, .lam r => fun γ x => ETm.proof_den_toLab r (γ, x)
  | _, l, _, .fix (L' := L') (M := M) s t => fun γ x => by
      show toM I l.erase (Tree.bind ((Tree.contMonad _).iter (T.interp.interpL t.toLab) (γ, x))
          fun y => T.interp.interpL s.toLab (γ, y)) =
        Tree.bind (Tree.dagger (ETm.den T t (T.interp.envTo _ γ)) (tyTo I.base M.erase x))
          (ETm.den T s (T.interp.envTo _ γ))
      refine (proof_toM_bind _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Tree.bind z (ETm.den T s (T.interp.envTo _ γ)))
        (Tree.proof_bind_iter_map (T.interp.interpL t.toLab) (ETm.den T t (T.interp.envTo _ γ))
          (tyTo I.base M.erase) (tyTo I.base L'.erase) γ (fun x => ETm.proof_den_toLab t γ x) x))
      refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
      refine congrArg (Tree.bind _) (funext fun y => ?_)
      exact (ETm.proof_den_toLab s γ y).trans (Tree.ret_bind _ _).symm
  | _, _, _, .app t v => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      exact ETm.proof_den_toLab t γ _
  | _, _, _, .let_ v r => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      exact ETm.proof_den_toLab r (γ, _)
  | _, l, _, .op f v r => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      show toM I l.erase (Tree.bind (Tree.bind (Tree.thr (𝔸 := 𝔸)
          (I.act f (tyTo I.base _ (T.interp.interpP v.lift γ)))) fun a => Tree.ret (tyOf I.base _ a))
          fun a => T.interp.interpL r.toLab (γ, a)) = _
      refine (congrArg (toM I l.erase) (Tree.bind_assoc _ _ _)).trans ?_
      refine (proof_toM_bind _ _ _).trans ?_
      refine congrArg (Tree.bind _) (funext fun a => ?_)
      refine (congrArg (toM I l.erase) (Tree.ret_bind _ _)).trans ?_
      refine (ETm.proof_den_toLab r (γ, tyOf I.base _ a)).trans ?_
      exact congrArg (fun z => ETm.den T r (T.interp.envTo _ γ, z)) (tyTo_tyOf I.base _ a)
  | _, _, _, .letpair v r => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      exact ETm.proof_den_toLab r ((γ, _), _)
  | _, l, _, .case v r₁ r₂ => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      show toM I l.erase (Sum.elim (fun a => T.interp.interpL r₁.toLab (γ, a))
        (fun b => T.interp.interpL r₂.toLab (γ, b)) (T.interp.interpP v.lift γ)) = _
      rcases T.interp.interpP v.lift γ with a | b
      · exact ETm.proof_den_toLab r₁ (γ, a)
      · exact ETm.proof_den_toLab r₂ (γ, b)
  | _, _, _, .abort v => fun γ => (T.interp.interpP v.lift γ : PEmpty).elim
  | _, l, .lab _, .slet t u => fun γ x => by
      show toM I l.erase (Tree.bind (T.interp.interpL u.toLab (γ, x))
        fun y => T.interp.interpL t.toLab (γ, y)) =
        Tree.bind (ETm.den T u (T.interp.envTo _ γ) (tyTo I.base _ x))
          (ETm.den T t (T.interp.envTo _ γ))
      refine (proof_toM_bind _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Tree.bind z (ETm.den T t (T.interp.envTo _ γ)))
        (ETm.proof_den_toLab u γ x))
      refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
      refine congrArg (Tree.bind _) (funext fun y => ?_)
      exact (ETm.proof_den_toLab t γ y).trans (Tree.ret_bind _ _).symm
  | _, l, .reg, .slet t u => fun γ => by
      show toM I l.erase (Tree.bind (T.interp.interpL u.toLab γ)
        fun y => T.interp.interpL t.toLab (γ, y)) =
        Tree.bind (ETm.den T u (T.interp.envTo _ γ)) (ETm.den T t (T.interp.envTo _ γ))
      refine (proof_toM_bind _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Tree.bind z (ETm.den T t (T.interp.envTo _ γ)))
        (ETm.proof_den_toLab u γ))
      refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
      refine congrArg (Tree.bind _) (funext fun y => ?_)
      exact (ETm.proof_den_toLab t γ y).trans (Tree.ret_bind _ _).symm
  | Γ, l, _, .fork c r => fun γ => by
      simp only [ETm.den]
      show toM I l.erase (Tree.bind (Tree.bind (Tree.thrOp₀ (S := I.sig) .fork PUnit.unit)
          fun b => Tree.ret (Sum.map T.tidN.of id b))
          fun b : I.base T.tid ⊕ PUnit => Sum.elim
            (fun a : I.base T.tid => T.interp.interpL
              (LTm.wk₁ (S := S.withThr T.tid T.lck) (C := .sum (.base T.tid) .unit) r.toLab)
              ((γ, b), a))
            (fun u : PUnit => Tree.bind (T.interp.interpL
                (LTm.wk (S := S.withThr T.tid T.lck) (B := .unit)
                  (LTm.wk (S := S.withThr T.tid T.lck) (B := .sum (.base T.tid) .unit) c.toLab))
                ((γ, b), u))
              fun y : PUnit => T.interp.interpL
                (ETm.stopLbl (Γ := .unit :: .sum (.base T.tid) .unit :: Γ) (L := l))
                (((γ, b), u), y))
            (T.interp.interpP (Γ := .sum (.base T.tid) .unit :: Γ)
              (Tm.var (S := S.withThr T.tid T.lck) Var.z) (γ, b))) = _
      refine (congrArg (toM I l.erase) (Tree.bind_assoc _ _ _)).trans ?_
      refine proof_toM_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toM I l.erase) (Tree.ret_bind _ _)).trans ?_
      refine (congrArg (fun z => toM I l.erase (Sum.elim _ _ z))
        (proof_interpP_var_z T (Γ := Γ) (A := .sum (.base T.tid) .unit) (γ, _))).trans ?_
      rcases b with a | u
      · refine (congrArg (toM I l.erase) (proof_interpL_wk₁ T r.toLab γ _ (T.tidN.of a))).trans ?_
        exact ETm.proof_den_toLab r (γ, T.tidN.of a)
      · refine (proof_toM_bind _ _ _).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => Tree.bind z fun _ => Tree.stop₀)
          (ETm.proof_den_toLab c γ))
        refine Eq.trans ?_ (Tree.bind_assoc _ _ _).symm
        refine (congrArg (fun z => Tree.bind z _) (proof_interpL_wk_wk T (B := .sum (.base T.tid) .unit) (C := .unit) c.toLab γ _ u)).trans ?_
        refine congrArg (Tree.bind _) (funext fun y => ?_)
        refine Eq.trans ?_ (Tree.ret_bind _ _).symm
        refine (congrArg (toM I l.erase) (proof_interpL_stopLbl T _ y)).trans ?_
        exact proof_stop₀_bind _
  | _, l, _, .join v r => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      show toM I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .join
        (T.tidN.nm (T.interp.interpP v.lift γ)))
        fun b : PUnit => T.interp.interpL
          (LTm.wk (S := S.withThr T.tid T.lck) (B := .unit) r.toLab) (γ, b)) = _
      refine proof_toM_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toM I l.erase) (proof_interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_den_toLab r γ
  | _, l, _, .detach v r => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      show toM I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .detach
        (T.tidN.nm (T.interp.interpP v.lift γ)))
        fun b : PUnit => T.interp.interpL
          (LTm.wk (S := S.withThr T.tid T.lck) (B := .unit) r.toLab) (γ, b)) = _
      refine proof_toM_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toM I l.erase) (proof_interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_den_toLab r γ
  | _, l, _, .newlock r => fun γ => by
      simp only [ETm.den]
      show toM I l.erase (Tree.bind (Tree.bind (Tree.thrOp₀ (S := I.sig) .newlock PUnit.unit)
          fun ℓ => Tree.ret (T.lckN.of ℓ)) fun a => T.interp.interpL r.toLab (γ, a)) = _
      refine (congrArg (toM I l.erase) (Tree.bind_assoc _ _ _)).trans ?_
      refine proof_toM_thrOp₀ _ _ _ _ _ fun ℓ => ?_
      refine (congrArg (toM I l.erase) (Tree.ret_bind _ _)).trans ?_
      exact ETm.proof_den_toLab r (γ, T.lckN.of ℓ)
  | _, l, _, .acquire v r => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      show toM I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .acquire
        (T.lckN.nm (T.interp.interpP v.lift γ)))
        fun b : PUnit => T.interp.interpL
          (LTm.wk (S := S.withThr T.tid T.lck) (B := .unit) r.toLab) (γ, b)) = _
      refine proof_toM_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toM I l.erase) (proof_interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_den_toLab r γ
  | _, l, _, .release v r => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      show toM I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .release
        (T.lckN.nm (T.interp.interpP v.lift γ)))
        fun b : PUnit => T.interp.interpL
          (LTm.wk (S := S.withThr T.tid T.lck) (B := .unit) r.toLab) (γ, b)) = _
      refine proof_toM_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toM I l.erase) (proof_interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_den_toLab r γ
  | _, l, _, .destroy v r => fun γ => by
      simp only [ETm.den]
      rw [← I.interpP_lift _ v γ]
      show toM I l.erase (Tree.bind (Tree.thrOp₀ (S := I.sig) .destroy
        (T.lckN.nm (T.interp.interpP v.lift γ)))
        fun b : PUnit => T.interp.interpL
          (LTm.wk (S := S.withThr T.tid T.lck) (B := .unit) r.toLab) (γ, b)) = _
      refine proof_toM_thrOp₀ _ _ _ _ _ fun b => ?_
      refine (congrArg (toM I l.erase) (proof_interpL_wk T (B := .unit) r.toLab γ b)).trans ?_
      exact ETm.proof_den_toLab r γ

theorem LabRel.proof_unique {Γ : Ctx S} {l : S.LTy} : {P : S.CTy} →
    {f : T.interp.LSem (T.interp.ctx Γ) (T.interp.lty l) P} → {g g' : I.env Γ → ESem I l P} →
    LabRel T Γ l P f g → LabRel T Γ l P f g' → g = g'
  | .lab m, _, g, g', h, h' => by
      funext γ x
      have e := (h (T.interp.envOf Γ γ) (tyOf I.base m.erase x)).symm.trans
        (h' (T.interp.envOf Γ γ) (tyOf I.base m.erase x))
      have e1 : T.interp.envTo Γ (T.interp.envOf Γ γ) = γ := T.interp.envTo_envOf Γ γ
      rw [e1, tyTo_tyOf] at e
      exact e
  | .reg, _, g, g', h, h' => by
      funext γ
      have e := (h (T.interp.envOf Γ γ)).symm.trans (h' (T.interp.envOf Γ γ))
      have e1 : T.interp.envTo Γ (T.interp.envOf Γ γ) = γ := T.interp.envTo_envOf Γ γ
      rw [e1] at e
      exact e

theorem _root_.SSA.ETm.proof_den_eq_interpL {Γ : Ctx S} {l : S.LTy} (e : ETm S T.tid T.lck Γ l .reg)
    (γ : I.env Γ) :
    e.den T γ = toM I l.erase (T.interp.interpL e.toLab (T.interp.envOf Γ γ)) := by
  have h := ETm.proof_den_toLab e (T.interp.envOf Γ γ)
  have e1 : T.interp.envTo Γ (T.interp.envOf Γ γ) = γ := T.interp.envTo_envOf Γ γ
  rw [e1] at h
  exact h.symm

end Ref

end SSA
