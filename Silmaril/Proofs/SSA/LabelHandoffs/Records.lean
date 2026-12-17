module

public import Silmaril.Proofs.SSA.LabelHandoffs.Travel
public import Silmaril.SSA.RecordDerivations.Thms

@[expose] public noncomputable section
namespace SSA.LabelHandoffs.Proofs
open Ref Nom SSA.Std BaseStructure BasePreservation.Escape SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
    {A : sig.Ty} {σ : Subst Γ Δ} {b : Bool}

open RecordDerivations

variable {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

private theorem cover :
    (Names.arg : Names N (A :: Γ)).Covers (Subst.ofRen Ren.wk) := by
  rintro ⟨γ, x⟩
  rw [supp_prod, Model.substEnv_ofRen, Model.renEnv_wk]
  exact le_rfl

theorem opened (d : Flow b (.eqLab L t u M)) (B : sig.Ty) :
    Proven (.eqLab (L.wk (A := B)) t.wk u.wk (Names.arg.inputs M.wk)) := by
  have f : Flow false (.eqLab L t u M) := by cases b; exact d; exact .done d
  have a := works f (Subst.ofRen (Ren.wk (A := B))) Names.arg cover
  rw [← wk_eq_subst, ← wk_eq_subst, LTyR.substS_ofRen, LTyR.substS_ofRen,
    ← LTyR.wk_eq_ren, ← LTyR.wk_eq_ren] at a
  exact a

theorem call {t u : RTm (model N) Γ l (.lab (.arr A))} {P : Assn (model N) (A :: Γ)} {φ : Fx}
    (d : Flow b (.eqLab L t u (.arr A P φ))) :
    Proven (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P) := by
  have a := opened d A
  exact (a.congApp (v := .var .z) (v' := .var .z) (fun _ => rfl)).conseqEq (by
    rintro ⟨γ, x⟩ w h
    change w ∈ P.sat (γ, (model N).val (.var .z) (γ,x)) ∧
      supp (𝔸 := N) x ⊆ supp ((model N).val (.var .z) (γ,x))
    rw [Model.val_var]
    exact ⟨h, le_rfl⟩)

private theorem at_grade {M : LTyR (model N) Γ k} (h : Outer RecordRule (.eqLab L t u (M.set .none))) :
    Outer RecordRule (.eqLab L t u M) :=
  Outer.step (.effEqLab h rfl (M.set_set ..)) trivial

private theorem via {a c : RTm (model N) Γ l (.lab k)}
    (p : Outer RecordRule (.eqLab L a t M)) (q : Outer RecordRule (.eqLab L a c M))
    (r : Outer RecordRule (.eqLab L c u M)) : Outer RecordRule (.eqLab L t u M) :=
  Outer.step (.transLab (Outer.step (.symmLab p) trivial) (Outer.step (.transLab q r) trivial)) trivial

/-- Collapse all exposed stoup lets, loop laws and cuts to η at each
entry and one original region comparison of the two jumps. -/
theorem normalize (d : Flow b (.eqLab L t u M)) : Outer RecordRule (.eqLab L t u M) := by
  obtain ⟨p,q⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) (derive d)
  induction M with
  | top =>
    exact Outer.step (.transLab (Outer.step (.topEta (.lab p) (.lab .top)) trivial)
      (Outer.step (.symmLab (Outer.step (.topEta (.lab q) (.lab .top)) trivial)) trivial)) trivial
  | arr A P φ =>
    have eq := call d
    obtain ⟨a,c⟩ := BasePreservation.Endpoints.region (fun _ _ _ _ h => h) eq
    refine via (at_grade (Outer.step (.arrEta (.lab (.lam a)) (.lab p)) trivial))
      (Outer.step (.congLam (.eqReg eq)) trivial) ?_
    exact at_grade (Outer.step (.arrEta (.lab (.lam c)) (.lab q)) trivial)
  | prod X Y i j =>
    have a := i (.eqLab (by simp [internal]) (.congFst d) (fun _ h => h)) p.fst q.fst
    have c := j (.eqLab (by simp [internal]) (.congSnd d) (fun _ h => h)) p.snd q.snd
    exact via (at_grade (Outer.step (.andEta (.lab (.pair p.fst p.snd)) (.lab p)) trivial))
      (Outer.step (.congPair a c) trivial)
      (at_grade (Outer.step (.andEta (.lab (.pair q.fst q.snd)) (.lab q)) trivial))

end SSA.LabelHandoffs.Proofs
