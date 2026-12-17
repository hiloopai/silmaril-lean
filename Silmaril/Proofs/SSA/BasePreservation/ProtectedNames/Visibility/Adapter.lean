module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Visibility.Repair

/-! A total counterpart to the partial identity of ExitGuard. Observe
which side the actual footprint is on and repair only a rejected reply. -/

public section
namespace SSA.BasePreservation.Visibility.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape CallDomain

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {U V : Assn (model N) (A :: Γ)}

local notation "E" => HeapTypicality.effects N

private abbrev Tag : sig.Ty := .sum .unit .unit

private def mark (U V : Assn (model N) Γ) : Assn (model N) (Tag :: Γ) where
  sat δ := match δ.2 with
    | .inl _ => U.sat δ.1
    | .inr _ => V.sat δ.1 \ U.sat δ.1
  smul_mem := by
    rintro π ⟨γ, _ | _⟩ w hw
    · exact U.smul_mem π γ w hw
    · exact (except V U).smul_mem π γ w hw

private theorem functionalMark (h : ExitGuard.Separates U V) :
    ∀ γ, ((mark U V).fam γ).Functional := by
  rintro γ t f w g v (_ | _) (_ | _) i j hw hv
  · rfl
  · exact (hv.2 (h γ w v f g t hw hv.1 i j)).elim
  · exact (hw.2 (h γ v w g f t hv hw.1 j i)).elim
  · rfl

private theorem dispatch (sep : ExitGuard.Separates U V) (prec : PrecisePart V)
    (fit : Fits V (LTyR.arr A U .one).wk) :
    ∃ s, Proven (.lab .tot (.arr A U .one) s (.arr A V .none)) ∧
      Proven (.eqLab (.arr A U .one) s .stoup (.arr A U .one)) := by
  let L := LTyR.arr A U Fx.one
  let M := mark U V
  obtain ⟨r, hr⟩ := repair (P := (V.wk (A := Tag)).wk (A := .unit)) (fun δ => prec δ.1.1) ((fit.wk Tag).wk .unit)
  let body : RTm (model N) (Tag :: A :: Γ) (.arr A) .reg :=
    .case (.var .z) (.app .stoup (.var (.s (.s .z)))) r
  have route : Proven (.reg .tot L.wk.wk body M Fx.none) := by
    refine .subEffectReg (.case (𝓔 := E) (ε := Fx.one) (ε' := Fx.none) ?_ (.conseq hr ?_)) (Fx.le_none _)
    · refine .conseq (.app .stoup (.var (.s (.s .z))) (Fx.le_refl _)) ?_
      rintro ⟨⟨⟨γ, a⟩, b⟩, c⟩ w ⟨hw, hb⟩
      change (model N).val (Γ := Tag :: A :: Γ) (.var .z) ((γ, a), b) = Sum.inl c at hb
      rw [Model.val_var] at hb
      change b = Sum.inl c at hb
      subst b
      change w ∈ U.sat (γ, (model N).val (Γ := .unit :: Tag :: A :: Γ) (.var (.s (.s .z))) (((γ, a), .inl c), c))
      rw [Model.val_var]
      exact hw
    · rintro ⟨⟨δ, b⟩, c⟩ w ⟨hw, hb⟩
      change (model N).val (.var .z) (δ, b) = Sum.inr c at hb
      rw [Model.val_var] at hb
      change b = Sum.inr c at hb
      subst b
      exact hw.1
  let test := RTm.observe Tag M body
  have obs (e : Tm sig .pure (A :: Γ) Tag) : Proven (.reg .tot L.wk test (M.subst e) Fx.none) := by
    have k : (((M.subst e).star .emp).wk.and (Assn.eqTop e)).Entails M := by
      rw [Std.star_emp]
      rintro ⟨δ, b⟩ w ⟨hw, hb⟩
      change b = (model N).val e δ at hb
      subst b
      exact hw
    have d := Der.observe (𝓔 := E) (ε := Fx.none) e (functionalMark sep) (.conseq route k)
    rw [Std.star_emp] at d
    exact .subEffectReg d (Fx.le_none _)
  have yes : U.Entails (M.subst (.inl .unit)) := by
    intro γ w hw
    change w ∈ M.sat (γ, (model N).val (.inl .unit) γ)
    simp only [Model.val]
    exact hw
  have no : (except V U).Entails (M.subst (.inr .unit)) := by
    intro γ w hw
    change w ∈ M.sat (γ, (model N).val (.inr .unit) γ)
    simp only [Model.val]
    exact hw
  have d := Der.conseq (obs (.inl .unit)) yes
  have b := Der.conseq (obs (.inr .unit)) no
  refine ⟨.lam test, .lam (𝓔 := E) (ε := Fx.none) (.conseq (.or d b) ?_), ?_⟩
  · intro γ w hw
    by_cases h : w ∈ U.sat γ
    · exact .inl h
    · exact .inr ⟨hw, h⟩
  · have jump : Proven (.reg .part L.wk (.app .stoup (.var .z)) U Fx.one) := by
      refine .conseq (.app .stoup (.var .z) (Fx.le_refl _)) ?_
      rintro ⟨γ, a⟩ w hw
      change w ∈ U.sat (γ, (model N).val (.var .z) (γ, a))
      rw [Model.val_var]
      exact hw
    obtain ⟨u, cmp⟩ := Coarse.contract (v := .inl .unit) (functionalMark sep)
      (fun γ w a => ⟨w, emp, yes γ a, trivial, join_emp w⟩) (.forgetReg d)
    have ret : Proven (.eqReg L.wk (body.subst₁ (.inl .unit)) (.app .stoup (.var .z)) U) := by
      simp only [body, RTm.subst₁, RTm.subst, Tm.subst, Tm.up_pure, Subst.cons, Subst.id,
        Subst.lift, Tm.wk, Tm.ren, Ren.wk] at u ⊢
      have sj : (RTm.exit (I := model N) (.var (.s (.z : Var (A :: Γ) A)))).subst₁ .unit =
          RTm.app .stoup (.var .z) := by
        simp [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.id]
      rw [← sj] at jump ⊢
      exact .sumBetaL u jump
    exact .transLab (.congLam (.transReg cmp ret)) (.arrEta (t := .stoup) (.lam jump) .stoup)

variable (σ : Subst Γ Δ) {Q : Assn (model N) (A :: Addr :: Γ)} {R : Assn (model N) Δ}

theorem adapter (q : NoChoice Q)
    (ok : ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden Q ((model N).substEnv σ δ)) :
    let L := LTyR.arr A (freshExit (Q.substS σ.lift.lift)) .one
    ∃ s, Proven (.lab .tot L s (.arr A (((freshExit Q).substS σ.lift).and (enabled R).wk) .none)) ∧
      Proven (.eqLab L s .stoup L) := by
  refine dispatch ?_ ?_ ?_
  · rintro ⟨δ, a⟩ w v f g t hw ⟨hv, en⟩ i j
    exact (IsolatedCell.detects_iff σ δ q).mpr (.inr (ok δ en)) a w v f g t hw hv i j
  · rintro ⟨δ, a⟩ w v f g t ⟨hw, en⟩ ⟨hv, _⟩ i j
    change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) at hw
    change v ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) at hv
    rw [Model.substEnv_lift] at hw hv
    exact precise q (ok δ en) hw hv i j
  · rintro ⟨δ, a⟩ w z ⟨hw, _⟩ hz hu
    rw [supp_cons] at hz
    exact relocate σ δ hw (fun e => hz (Finset.mem_union_left _ e)) hu

end SSA.BasePreservation.Visibility.Proofs
