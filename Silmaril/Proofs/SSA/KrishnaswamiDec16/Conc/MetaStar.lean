module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStar.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

namespace AssnD16

theorem proof_or_star_eq {P P' F : AssnD16 I Γ} : (P.or P').star F = (P.star F).or (P'.star F) :=
  AssnD16.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => hp.elim (fun h => .inl ⟨p, q, h, hq, hj⟩)
        fun h => .inr ⟨p, q, h, hq, hj⟩,
      fun h => h.elim (fun ⟨p, q, hp, hq, hj⟩ => ⟨p, q, .inl hp, hq, hj⟩)
        fun ⟨p, q, hp, hq, hj⟩ => ⟨p, q, .inr hp, hq, hj⟩⟩

theorem proof_star_mono_left {P P' : AssnD16 I Γ} (h : P'.Entails P) (F : AssnD16 I Γ) :
    (P'.star F).Entails (P.star F) :=
  Std.star_monoD16 h (Std.entails_reflD16 F)

end AssnD16

namespace LTyRD16

theorem proof_star_assoc (F G : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.star F).star G = L.star (F.star G)
  | _, .arr A P φ => congrArg (fun P => LTyRD16.arr A P φ) (Std.star_assocD16 P F.wk G.wk)
  | _, .prod L M =>
      show LTyRD16.prod ((L.star F).star G) ((M.star F).star G) =
          LTyRD16.prod (L.star (F.star G)) (M.star (F.star G)) from
        congr (congrArg LTyRD16.prod (proof_star_assoc F G L)) (proof_star_assoc F G M)
  | _, .top => rfl

theorem proof_wk_star {A : S.Ty} (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.star F).wk (A := A) = L.wk.star F.wk
  | _, .arr _ _ _ => rfl
  | _, .prod L M =>
      show LTyRD16.prod ((L.star F).wk (A := A)) (M.star F).wk =
          LTyRD16.prod (L.wk.star F.wk) (M.wk.star F.wk) from
        congr (congrArg LTyRD16.prod (proof_wk_star F L)) (proof_wk_star F M)
  | _, .top => rfl

theorem proof_lower_star_wk {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (F : AssnD16 I Γ) : {k : S.LTy} →
    (M : LTyRD16 I (O :: Γ) k) → (M.lower ρ hρ).star F.wk = (M.star F.wk).lower ρ hρ
  | _, .arr B _ φ => congrArg (fun P => LTyRD16.arr B P φ) (AssnD16.ext fun _ => Set.ext fun _ =>
      ⟨fun ⟨p, q, ⟨m, hm, hp⟩, hq, hj⟩ => ⟨m, hm, p, q, hp, hq, hj⟩,
        fun ⟨m, hm, p, q, hp, hq, hj⟩ => ⟨p, q, ⟨m, hm, hp⟩, hq, hj⟩⟩)
  | _, .prod L M =>
      show LTyRD16.prod ((L.lower ρ hρ).star F.wk) ((M.lower ρ hρ).star F.wk) =
          LTyRD16.prod ((L.star F.wk).lower ρ hρ) ((M.star F.wk).lower ρ hρ) from
        congr (congrArg LTyRD16.prod (proof_lower_star_wk ρ hρ F L)) (proof_lower_star_wk ρ hρ F M)
  | _, .top => rfl

theorem proof_ex_star {A : S.Ty} (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I (A :: Γ) l) →
    L.ex.star F = (L.star F.wk).ex
  | _, .arr B _ φ => congrArg (fun P => LTyRD16.arr B P φ) (AssnD16.ext fun _ => Set.ext fun _ =>
      ⟨fun ⟨p, q, ⟨a, hp⟩, hq, hj⟩ => ⟨a, p, q, hp, hq, hj⟩,
        fun ⟨a, p, q, hp, hq, hj⟩ => ⟨p, q, ⟨a, hp⟩, hq, hj⟩⟩)
  | _, .prod L M =>
      show LTyRD16.prod (L.ex.star F) (M.ex.star F) =
          LTyRD16.prod (L.star F.wk).ex (M.star F.wk).ex from
        congr (congrArg LTyRD16.prod (proof_ex_star F L)) (proof_ex_star F M)
  | _, .top => rfl

theorem proof_meet_star (F : AssnD16 I Γ) : {l : S.LTy} → (L M : LTyRD16 I Γ l) →
    (L.meet M).star F = (L.star F).meet (M.star F)
  | _, .arr A _ _, .arr _ _ _ => congrArg (fun P => LTyRD16.arr A P _) AssnD16.proof_or_star_eq
  | _, .prod L M, .prod L' M' =>
      show LTyRD16.prod ((L.meet L').star F) ((M.meet M').star F) =
          LTyRD16.prod ((L.star F).meet (L'.star F)) ((M.star F).meet (M'.star F)) from
        congr (congrArg LTyRD16.prod (proof_meet_star F L L')) (proof_meet_star F M M')
  | _, .top, .top => rfl

theorem proof_seq_star (F : AssnD16 I Γ) (φ : Fx) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.seq φ).star F = (L.star F).seq φ
  | _, .arr _ _ _ => rfl
  | _, .prod L M =>
      show LTyRD16.prod ((L.seq φ).star F) ((M.seq φ).star F) =
          LTyRD16.prod ((L.star F).seq φ) ((M.star F).seq φ) from
        congr (congrArg LTyRD16.prod (proof_seq_star F φ L)) (proof_seq_star F φ M)
  | _, .top => rfl

theorem proof_star_emp : {l : S.LTy} → (L : LTyRD16 I Γ l) → L.star AssnD16.emp = L
  | _, .arr A P φ => congrArg (fun P => LTyRD16.arr A P φ) (Std.star_empD16 P)
  | _, .prod L M =>
      show LTyRD16.prod (L.star AssnD16.emp) (M.star AssnD16.emp) = LTyRD16.prod L M from
        congr (congrArg LTyRD16.prod (proof_star_emp L)) (proof_star_emp M)
  | _, .top => rfl

end LTyRD16

namespace SubDD16

theorem proof_star (F : AssnD16 I Γ) : {l : S.LTy} → {L M : LTyRD16 I Γ l} → SubDD16 L M →
    SubDD16 (L.star F) (M.star F)
  | _, _, _, .arr h hφ => .arr (AssnD16.proof_star_mono_left h F.wk) hφ
  | _, _, _, .bot h => .bot fun γ _ hw => by
      obtain ⟨_, _, hp, _, _⟩ := hw
      exact (h γ hp).elim
  | _, _, _, .prod h h' => .prod (SubDD16.proof_star F h) (SubDD16.proof_star F h')
  | _, _, _, .top => .top

theorem proof_ex_star {A : S.Ty} (F : AssnD16 I Γ) : {l : S.LTy} → (L : LTyRD16 I (A :: Γ) l) →
    SubDD16 (L.star F.wk).ex (L.ex.star F)
  | _, .arr _ _ _ => .arr (fun _ _ ⟨p, q, ⟨a, hp⟩, hq, hj⟩ => ⟨a, p, q, hp, hq, hj⟩)
      (Fx.le_refl _)
  | _, .prod L M => .prod (proof_ex_star F L) (proof_ex_star F M)
  | _, .top => .top

end SubDD16

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

@[local simp] theorem LTyRD16.proof_star_prod {l m : S.LTy} (L : LTyRD16 I Γ l) (M : LTyRD16 I Γ m) (F : AssnD16 I Γ) :
    (LTyRD16.prod L M).star F = .prod (L.star F) (M.star F) := rfl

theorem CDerD16.proof_toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerD16 Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerD16 Sg 𝓔 Ax (.reg μ' L r P ε) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetReg h

theorem CDerD16.proof_toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDerD16 Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDerD16 Sg 𝓔 Ax (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab h

theorem CDerOnD16.proof_toMode_reg {R : Bool → CRuleD16 → Prop} (hf : R false .forgetReg) {μ μ' : Mode}
    {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ' L r P ε) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetReg hf h

theorem CDerOnD16.proof_toMode_lab {R : Bool → CRuleD16 → Prop} (hf : R false .forgetLab) {μ μ' : Mode}
    {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab hf h

end Ref

end SSA
