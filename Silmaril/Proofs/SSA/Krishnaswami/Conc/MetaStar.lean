module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStar.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

namespace Assn

theorem proof_or_star_eq {P P' F : Assn I Γ} : (P.or P').star F = (P.star F).or (P'.star F) :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => hp.elim (fun h => .inl ⟨p, q, h, hq, hj⟩)
        fun h => .inr ⟨p, q, h, hq, hj⟩,
      fun h => h.elim (fun ⟨p, q, hp, hq, hj⟩ => ⟨p, q, .inl hp, hq, hj⟩)
        fun ⟨p, q, hp, hq, hj⟩ => ⟨p, q, .inr hp, hq, hj⟩⟩

end Assn

namespace LTyR

theorem proof_star_assoc (F G : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.star F).star G = L.star (F.star G)
  | _, .arr A P φ => congrArg (fun P => LTyR.arr A P φ) (Std.star_assoc P F.wk G.wk)
  | _, .prod L M =>
      show LTyR.prod ((L.star F).star G) ((M.star F).star G) =
          LTyR.prod (L.star (F.star G)) (M.star (F.star G)) from
        congr (congrArg LTyR.prod (proof_star_assoc F G L)) (proof_star_assoc F G M)
  | _, .top => rfl

theorem proof_wk_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.star F).wk (A := A) = L.wk.star F.wk
  | _, .arr _ _ _ => rfl
  | _, .prod L M =>
      show LTyR.prod ((L.star F).wk (A := A)) (M.star F).wk =
          LTyR.prod (L.wk.star F.wk) (M.wk.star F.wk) from
        congr (congrArg LTyR.prod (proof_wk_star F L)) (proof_wk_star F M)
  | _, .top => rfl

theorem proof_lower_star_wk {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (F : Assn I Γ) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → (M.lower ρ hρ).star F.wk = (M.star F.wk).lower ρ hρ
  | _, .arr B _ φ => congrArg (fun P => LTyR.arr B P φ) (Assn.ext fun _ => Set.ext fun _ =>
      ⟨fun ⟨p, q, ⟨m, hm, hp⟩, hq, hj⟩ => ⟨m, hm, p, q, hp, hq, hj⟩,
        fun ⟨m, hm, p, q, hp, hq, hj⟩ => ⟨p, q, ⟨m, hm, hp⟩, hq, hj⟩⟩)
  | _, .prod L M =>
      show LTyR.prod ((L.lower ρ hρ).star F.wk) ((M.lower ρ hρ).star F.wk) =
          LTyR.prod ((L.star F.wk).lower ρ hρ) ((M.star F.wk).lower ρ hρ) from
        congr (congrArg LTyR.prod (proof_lower_star_wk ρ hρ F L)) (proof_lower_star_wk ρ hρ F M)
  | _, .top => rfl

theorem proof_ex_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    L.ex.star F = (L.star F.wk).ex
  | _, .arr B _ φ => congrArg (fun P => LTyR.arr B P φ) (Assn.ext fun _ => Set.ext fun _ =>
      ⟨fun ⟨p, q, ⟨a, hp⟩, hq, hj⟩ => ⟨a, p, q, hp, hq, hj⟩,
        fun ⟨a, p, q, hp, hq, hj⟩ => ⟨p, q, ⟨a, hp⟩, hq, hj⟩⟩)
  | _, .prod L M =>
      show LTyR.prod (L.ex.star F) (M.ex.star F) =
          LTyR.prod (L.star F.wk).ex (M.star F.wk).ex from
        congr (congrArg LTyR.prod (proof_ex_star F L)) (proof_ex_star F M)
  | _, .top => rfl

theorem proof_meet_star (F : Assn I Γ) : {l : S.LTy} → (L M : LTyR I Γ l) →
    (L.meet M).star F = (L.star F).meet (M.star F)
  | _, .arr A _ _, .arr _ _ _ => congrArg (fun P => LTyR.arr A P _) Assn.proof_or_star_eq
  | _, .prod L M, .prod L' M' =>
      show LTyR.prod ((L.meet L').star F) ((M.meet M').star F) =
          LTyR.prod ((L.star F).meet (L'.star F)) ((M.star F).meet (M'.star F)) from
        congr (congrArg LTyR.prod (proof_meet_star F L L')) (proof_meet_star F M M')
  | _, .top, .top => rfl

theorem proof_seq_star (F : Assn I Γ) (φ : Fx) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.seq φ).star F = (L.star F).seq φ
  | _, .arr _ _ _ => rfl
  | _, .prod L M =>
      show LTyR.prod ((L.seq φ).star F) ((M.seq φ).star F) =
          LTyR.prod ((L.star F).seq φ) ((M.star F).seq φ) from
        congr (congrArg LTyR.prod (proof_seq_star F φ L)) (proof_seq_star F φ M)
  | _, .top => rfl

theorem proof_star_emp : {l : S.LTy} → (L : LTyR I Γ l) → L.star Assn.emp = L
  | _, .arr A P φ => congrArg (fun P => LTyR.arr A P φ) (Std.star_emp P)
  | _, .prod L M =>
      show LTyR.prod (L.star Assn.emp) (M.star Assn.emp) = LTyR.prod L M from
        congr (congrArg LTyR.prod (proof_star_emp L)) (proof_star_emp M)
  | _, .top => rfl

end LTyR

namespace SubD

theorem proof_ex_star {A : S.Ty} (F : Assn I Γ) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    SubD (L.star F.wk).ex (L.ex.star F)
  | _, .arr _ _ _ => .arr (fun _ _ ⟨p, q, ⟨a, hp⟩, hq, hj⟩ => ⟨a, p, q, hp, hq, hj⟩)
      (Fx.le_refl _)
  | _, .prod L M => .prod (proof_ex_star F L) (proof_ex_star F M)
  | _, .top => .top

end SubD

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

@[local simp] theorem LTyR.proof_star_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) (F : Assn I Γ) :
    (LTyR.prod L M).star F = .prod (L.star F) (M.star F) := rfl

theorem CDer.proof_toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDer Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDer Sg 𝓔 Ax (.reg μ' L r P ε) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetReg h

theorem CDer.proof_toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDer Sg 𝓔 Ax (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab h

end Ref

end SSA
