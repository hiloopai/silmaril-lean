module

public import Silmaril.Proofs.SSA.RecordEntailment.Sections
public import Silmaril.Proofs.SSA.RecordEntailment.Probe
public import Silmaril.SSA.BasePreservation.Abstraction.Thms

/-! Inlined clients may forget the entire input. Probe each premise at unit,
join the resulting regions and rebuild only where the weakened bodies type. -/

public section

namespace SSA.RecordEntailment.Proofs
open Ref SSA.Std BaseStructure BasePreservation Escape Abstraction RecordBasis RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A Y : sig.Ty}
  {L : LTyR (model N) Γ l} {P Q : Assn (model N) (A :: Γ)} {R : Assn (model N) (A :: Y :: Γ)}
  {r s : RTm (model N) Γ l .reg}

private theorem commute (r : RTm (model N) Γ l .reg) (A Y : sig.Ty) :
    (RTm.lam (A := A) r.wk).wk (A := Y) = .lam ((r.wk (A := Y)).wk) := by
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst]

private theorem domain (P : Assn (model N) (A :: Γ)) : P.Entails P.ex.wk :=
  fun ⟨_, x⟩ _ p => ⟨x, p⟩

-- Adapt Abstraction.inline to a client whose refinement can depend on
-- the ignored argument. There need not be a body typing at P.ex.wk.
private theorem delay_eq {φ : Fx} (a : Proven (.lab .part L (.lam r.wk) (.arr A P φ))) :
    EqAt L (delay A r) (.lam r.wk) P := by
  let f := RTm.lam (A := .unit) r.wk
  let g : RTm (model N) Γ (.arr .unit) (.lab (.arr A)) := .lam (.app .stoup .unit)
  have h := Abstraction.body a
  have base : Proven (.reg .part L r P.ex Fx.none) := Der.exReg (𝓔 := HeapTypicality.effects N) h
  have call : Proven (.reg .part L.wk (.app (.lam (A := .unit) r.wk.wk) .unit) P Fx.none) :=
    .app (.lam (weaken_nameFree (heapSubst N) h .unit (fun x => supp_punit x))) .unit (Fx.le_refl _)
  have exp : g.ssubst f = .lam (.app (.lam (A := .unit) r.wk.wk) .unit) := by
    change RTm.lam (.app (RTm.lam (A := .unit) r.wk).wk .unit) = _
    rw [commute]
  have typed : Proven (.lab .part L (g.ssubst f) (.arr A P .none)) := by rw [exp]; exact .lam call
  have e := Der.stoupBetaLab (t := f) (s := g) ((delayed A base).subLab (.arr (domain P) (Fx.le_refl _))) typed
  have id : ((r.wk (A := A)).wk (A := .unit)).subst₁ .unit = r.wk := by
    rw [RTm.subst₁, wk_eq_subst, subst_subst, Subst.wk_comp_cons, RuleCorrespondence.subst_identity]
  have eq := Der.arrBeta call (id.symm ▸ h)
  rw [id] at eq
  rw [exp] at e
  exact e.transLab (.congLam eq)

theorem reflect_constant (h : (View.forget N Γ A).Representatives P)
    (d : EqAt L (.lam r.wk) (.lam s.wk) P) : Proven (.eqReg L r s P.ex) := by
  obtain ⟨a, b⟩ := Endpoints.label (fun _ _ _ _ bad => bad) d
  have e := (delay_eq a).transLab (d.transLab (delay_eq b).symmLab)
  let v := View.forget N Γ A
  have c := section_pure v P .unit (fun _ _ _ => rfl) h
  have rgn := reflect c e
  apply (Endpoints.unit_iff Fx.none).mpr
  refine rgn.subEq (.arr ?_ (Fx.le_refl _))
  rintro ⟨γ, _⟩ w ⟨x, hw⟩
  exact ⟨x, hw, rfl⟩

private theorem rebuild {φ ψ : Fx}
    (a : Proven (.lab .part L (.lam r.wk) (.arr A P φ))) (b : Proven (.lab .part L (.lam s.wk) (.arr A P ψ)))
    (d : Proven (.eqReg L r s P.ex)) : EqAt L (.lam r.wk) (.lam s.wk) P :=
  (delay_eq a).symmLab.transLab
    (((delayed_eq (φ := Fx.none) A d).subEq (.arr (domain P) (Fx.le_refl _))).transLab (delay_eq b))

theorem meet_constant (h : (View.forget N Γ A).Representatives P) (g : (View.forget N Γ A).Representatives Q)
    (d : EqAt L (.lam r.wk) (.lam s.wk) P) (e : EqAt L (.lam r.wk) (.lam s.wk) Q) :
    EqAt L (.lam r.wk) (.lam s.wk) (P.or Q) := by
  obtain ⟨a, b⟩ := Endpoints.label (fun _ _ _ _ bad => bad) d
  obtain ⟨x, y⟩ := Endpoints.label (fun _ _ _ _ bad => bad) e
  apply rebuild (a.meet x) (b.meet y)
  apply Der.conseqEq ((reflect_constant h d).orEq (reflect_constant g e))
  rintro γ w ⟨z, hp | hq⟩
  · exact .inl ⟨z, hp⟩
  · exact .inr ⟨z, hq⟩

theorem ex_constant (h : (View.forget N (Y :: Γ) A).Representatives R)
    (d : EqAt L.wk (RTm.lam (A := A) r.wk).wk (RTm.lam (A := A) s.wk).wk R) :
    EqAt L (.lam r.wk) (.lam s.wk) (hidden R) := by
  obtain ⟨a, b⟩ := Endpoints.label (fun _ _ _ _ bad => bad) d
  apply rebuild (Der.exLab a) (Der.exLab b)
  rw [commute, commute] at d
  apply Der.conseqEq (Der.exEq (reflect_constant h d))
  rintro γ w ⟨x, y, p⟩
  exact ⟨y, x, p⟩

end SSA.RecordEntailment.Proofs
