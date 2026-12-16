module

public import Silmaril.Proofs.SSA.RecordObstruction.Components

/-! Locate a conflict at a single input. The product step uses only
the projections and product η, as in BaseRuleRepair.Records. -/

@[expose] public noncomputable section
namespace SSA.RecordObstruction.Proofs
open Ref Nom BaseStructure BaseRuleRepair
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

theorem restrict {A : S.Ty} {P Q : Assn I (A :: Γ)} {φ : Fx} {v w : RTm I Γ l (.lab (.arr A))}
    (d : TypedEquation Sg E L v w (.arr A Q φ)) (h : P.Entails Q) :
    TypedEquation Sg E L v w (entry P) :=
  ⟨d.left.subLab (.arr h (Fx.le_refl _)), d.right.subLab (.arr h (Fx.le_refl _)),
    d.equation.subEq (.arr h (Fx.le_none _))⟩

private theorem erase_meet (M N : LTyR I Γ k) :
    ((M.set .none).meet (N.set .none)).set .none = (M.meet N).set .none := by
  induction M <;> cases N <;> simp_all [LTyR.meet, LTyR.set]

theorem separated (g : EffectSubst E) (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N)
    (h : ∀ γ x, ¬ Crosses (M.at γ x) (N.at γ x)) :
    Der Sg E (.eqLab L t u (M.meet N)) := by
  induction M with
  | top => cases N; exact d.equation
  | arr A P φ =>
    cases N with
    | arr _ Q ψ =>
      have j := paste g (functional P Q) (restrict d (fun _ _ a => a.1)) (restrict e (fun _ _ b => b.1))
      have c := cover P Q (fun δ => h δ.1 δ.2)
      exact (j.subEq (.arr c (Fx.le_refl _))).effEqLab rfl rfl
  | prod a b ih ik =>
    cases N with
    | prod x y =>
      have i := ih (N := x) ⟨d.left.fst, d.right.fst, d.equation.congFst⟩
        ⟨e.left.fst, e.right.fst, e.equation.congFst⟩ (fun γ z => h γ (.inl z))
      have j := ik (N := y) ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩
        ⟨e.left.snd, e.right.snd, e.equation.congSnd⟩ (fun γ z => h γ (.inr z))
      have dt := d.left.meet e.left
      have du := d.right.meet e.right
      have fixGrade := erase_meet (a.prod b) (x.prod y)
      have ht := (Der.andEta (.pair dt.fst dt.snd) dt).effEqLab rfl fixGrade
      have hu := (Der.andEta (.pair du.fst du.snd) du).effEqLab rfl fixGrade
      exact ht.symmLab.transLab ((Der.congPair i j).transLab hu)

end SSA.RecordObstruction.Proofs
