module

public import Silmaril.SSA.LabelHandoffs.Example.Defs

@[expose] public noncomputable section
namespace SSA.LabelHandoffs.Example.Proofs
open Ref SSA.Std Nom SepAlg BasePreservation.Escape
open RecordBasis.Example (Loc)
open RecordObstruction (Bit)
open scoped ProdAlg
variable {Γ : Ctx sig} {B : sig.Ty}

private theorem finish (P : Assn I Γ) :
    Proven (.reg .part exits (.app .stoup .unit) P Fx.none) :=
  (Der.app (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none) (Der.stoup (L := exits))
    .unit (Fx.one_le _)).conseq (fun _ _ _ => trivial)

private theorem see (P : Assn I Γ) :
    Proven (.eqReg exits (look P) (.app .stoup .unit) (P.star .top)) := by
  have f : ∀ γ, ((P.wk (A := .unit)).fam γ).Functional := by
    intro γ w w₁ p₁ w₂ p₂ a b _ _ _ _
    exact Subsingleton.elim (α := PUnit) a b
  have source := Der.observe (Sg := specs ℕ) (𝓔 := HeapTypicality.effects ℕ)
    (L := exits) (F := .top) (ε := Fx.none) .unit f (finish _)
  exact .observeLaw (e := .unit) (.app .stoup .unit) f (fun _ _ w => w) source (finish _)

/-- Insert a variable just before the label argument. -/
def insert (P : Assn I (Loc :: Γ)) : Assn I (Loc :: B :: Γ) :=
  P.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)

private theorem inserted (P : Assn I (Loc :: Γ)) :
    (P.wk (A := .unit)).ren (Ren.wk (A := B)).lift.lift = (insert P).wk := by
  apply Assn.ext
  rintro ⟨⟨⟨γ,y⟩,x⟩,w⟩
  change P.sat (I.renEnv (Ren.wk (A := B)).lift.lift (((γ,y),x),w)).1 = P.sat (γ,x)
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]

private theorem moved (P : Assn I (Loc :: Γ)) :
    (RTm.lam (look P)).wk (A := B) = .lam (look (insert P)) := by
  simp only [RTm.wk, look, RTm.ren, inserted, Tm.ren]

variable (P : Assn I (Loc :: Γ))

abbrev post := (((specs ℕ).sp .alloc).postAt (numT 2) .unit).star P.wk
abbrev old : Tm sig .pure (Loc :: Loc :: Γ) Loc := .var (.s .z)

private theorem pre : P.Entails ((((specs ℕ).sp .alloc).preAt (numT 2) .unit).star P) :=
  fun _ w h => ⟨emp, w, rfl, h, join_comm (join_emp w)⟩

/-- Ownership of the cell used in the observation survives allocation.
The allocating instruction can pass the original argument unchanged. -/
theorem send_type :
    Proven (.reg .part (Names.arg.inputs (domain (P.star .top)).wk) (send Γ) P Fx.none) := by
  let K := Names.arg.inputs ((domain (P.star .top)).wk (A := Loc))
  have q : Proven (.reg .part K.wk (.app .stoup old) (post P) Fx.none) := by
    refine (Der.app (Sg := specs ℕ) (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none)
      (Der.stoup (L := K.wk)) old (Fx.le_refl _)).conseq ?_
    rintro ⟨⟨γ,x⟩,y⟩ w ⟨p,f,_,h,j⟩
    change w ∈ (P.star .top).sat (γ, I.val old ((γ,x),y)) ∧
      supp (𝔸 := ℕ) x ⊆ supp (I.val old ((γ,x),y))
    rw [Model.val_var]
    exact ⟨⟨f,p,h,trivial,join_comm j⟩, le_rfl⟩
  have a := Der.op (Sg := specs ℕ) (𝓔 := HeapTypicality.effects ℕ) (L := K)
    (f := .alloc) (ε := Fx.none) (numT 2) .unit q
  exact (a.conseq (pre P)).subEffectReg (Fx.le_none _)

private theorem discard :
    Proven (.eqReg exits ((send Γ).ssubst (RTm.lam (look P)).wk)
      (.op .alloc (numT 2) (.app .stoup .unit)) P) := by
  let Q := insert (B := Loc) (insert (B := Loc) P)
  have handler : Proven (.eqLab exits (.lam (look Q)) (.lam (.app .stoup .unit))
      (domain (Q.star .top))) := .congLam (see Q)
  have e : Proven (.eqReg exits (.app (.lam (look Q)) old) (.app (.lam (.app .stoup .unit)) old)
      (post P)) := (handler.congApp (v := old) (v' := old) (fun _ => rfl)).conseqEq (by
    rintro ⟨⟨γ,x⟩, y⟩ w ⟨p,f,_,h,j⟩
    change w ∈ (P.star .top).sat (γ, I.val old ((γ,x),y))
    rw [Model.val_var]
    exact ⟨f,p,h,trivial,join_comm j⟩)
  have a := (BasePreservation.Endpoints.region (fun _ _ _ _ h => h) e).2
  have done := e.transReg (.arrBeta a (finish _))
  change Proven (.eqReg exits (.op .alloc (numT 2) (.app (RTm.lam (look P)).wk.wk old))
    (.op .alloc (numT 2) (.app .stoup .unit)) P)
  rw [moved, moved]
  exact (Der.congOp (Sg := specs ℕ) (f := .alloc) (v := numT 2) (v' := numT 2)
    .unit (fun _ => rfl) done).conseqEq (pre P)

theorem compare {U : Assn I (Loc :: Γ)} (h : P.Entails U) :
    Flow false (.eqLab exits (checked U) (bare Γ) (domain P)) := by
  have h' : (P.star .top).Entails (U.star .top) := by
    rintro δ w ⟨a,f,e,_,j⟩; exact ⟨a,f,h δ e,trivial,j⟩
  have eq := ((see U).conseqEq h').transReg (see P).symmReg
  exact Flow.inlineVia eq (send_type P) (send_type P)
    (send_type P).reflReg (discard P)

theorem meet_test : Proven (.eqLab exits (checked either) (bare []) (domain either)) := by
  have a := compare (RecordBasis.Example.cell 0) (U := either) (fun _ _ h => .inl h)
  have b := compare (RecordBasis.Example.cell 1) (U := either) (fun _ _ h => .inr h)
  exact (LabelHandoffs.meet a b).effEqLab rfl rfl

theorem cut : Flow false (.eqLab exits.wk (checked either).wk (bare []).wk (domain selected)) := by
  have h : selected.Entails (insert either) := by
    rintro ⟨⟨γ,y⟩, x⟩ w (⟨a, _⟩ | ⟨a, _⟩)
    · exact .inl a
    · exact .inr a
  change Flow false (.eqLab exits (.slet (RTm.lam (look either)).wk (.lam (send [Bit])))
    (bare [Bit]) (domain selected))
  rw [moved]
  exact compare selected h

theorem domain_eq : (domain selected).ex = domain either := by
  apply congrArg (fun P => LTyR.arr Loc P Fx.none)
  apply Assn.ext
  rintro ⟨γ,x⟩
  ext w
  constructor
  · rintro ⟨_, (⟨a, _⟩ | ⟨a, _⟩)⟩
    · exact .inl a
    · exact .inr a
  · rintro (h|h)
    · exact ⟨.inl (), .inl ⟨h, by simp [Assn.wk, Assn.map, Assn.eqTop, Assn.pure, Model.val]⟩⟩
    · exact ⟨.inr (), .inr ⟨h, by simp [Assn.wk, Assn.map, Assn.eqTop, Assn.pure, Model.val]⟩⟩

end SSA.LabelHandoffs.Example.Proofs
