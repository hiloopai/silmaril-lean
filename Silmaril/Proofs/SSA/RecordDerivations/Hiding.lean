module

public import Silmaril.SSA.RecordDerivations.Hide.Defs
public import Silmaril.Proofs.SSA.RecordDerivations.Inputs

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

variable {Y A : sig.Ty} {X : LTyR (model N) (Y :: Γ) l}
    {B C : LTyR (model N) (Y :: Γ) k}

theorem set_ex (B : LTyR (model N) (Y :: Γ) k) (φ : Fx) :
    (B.set φ).ex = B.ex.set φ := by
  induction B <;> simp only [LTyR.set, LTyR.ex, *]

theorem ex_sub (X : LTyR (model N) (Y :: Γ) l) : SubD X.ex.wk X := by
  induction X with
  | top => exact .top
  | arr A P φ => exact .arr (fun γ _ h => ⟨γ.1.2, h⟩) (Fx.le_refl _)
  | prod _ _ a b => exact .prod a b

theorem hidden_type {μ : Mode} (d : Proven (.lab μ X t.wk B)) : Proven (.lab μ X.ex t B.ex) :=
  .exLab (d.narrowLab (ex_sub X))

theorem hidden_types (d : Holds X t.wk u.wk B) : Typed X.ex t B.ex ∧ Typed X.ex u B.ex := by
  obtain ⟨a, b⟩ := presuppose d
  unfold Typed
  rw [← set_ex]
  exact ⟨hidden_type a, hidden_type b⟩

theorem hidden_frame {F : Assn (model N) (Y :: Γ)}
    (d : Holds (X.star F) t.wk u.wk (B.star F)) (e : Holds X.ex t u B.ex) :
    Holds (X.star F).ex t u (B.star F).ex := by
  obtain ⟨a, b⟩ := hidden_types d
  apply of_framed a b e
  intro γ x w
  rw [LTyR.at_ex, close, LTyR.at_star, LTyR.at_ex]
  rintro ⟨y, h⟩
  rw [LTyR.at_star] at h
  obtain ⟨p, f, hp, _, j⟩ := h
  exact ⟨p, f, ⟨y, hp⟩, trivial, j⟩

theorem ex_mono (p : SubD B C) : SubD B.ex C.ex := by
  induction p with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr h le =>
    apply SubD.arr _ le
    rintro γ w ⟨y, hw⟩
    exact ⟨y, h _ hw⟩

theorem ex_grade (p : B.set .none = C.set .none) : B.ex.set .none = C.ex.set .none := by
  rw [← set_ex, ← set_ex, p]

theorem at_original (e : Holds (L.wk (A := Y)).ex t u B.ex) : Holds L t u B.ex := by
  apply wider _ e
  intro γ x w
  rw [LTyR.at_ex]
  rintro ⟨y, a⟩
  rwa [LTyR.at_wk] at a

theorem empty_witness (h : ¬ Nonempty ((model N).ty Y)) (e : Holds L.wk t.wk u.wk B) :
    Holds L t u B.ex :=
  BaseRuleRepair.ex_at_arguments e (fun A _ => by
    have g := der_subst (heapSubst N) e (Subst.ofRen (Ren.wk (A := A)))
      (fun γ => (h ⟨γ.1.2⟩).elim)
    simpa only [BaseStructure.subst, ctx, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
      ← wk_eq_subst, BaseStructure.wk] using g)

end SSA.RecordDerivations.Proofs
