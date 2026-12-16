module

public import Silmaril.Proofs.SSA.EntryExchange.Change

/-! Use finitely many exchanges and restore the original exits and grades. -/

public section

namespace SSA.EntryExchange.Proofs

open Ref SSA.Std RecordBasis RecordSaturation BaseRuleRepair BaseRecordEquality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {A B Y : sig.Ty} {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
    {V : LTyR (model N) (Y :: Γ) k}
    {v w : RTm (model N) Γ l (.lab k)} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P Q T : Assn (model N) (A :: Γ)} {R : Assn (model N) (A :: Y :: Γ)}

local notation "D" => Der (specs N) (HeapTypicality.effects N)
local notation "TE" => TypedEquation (specs N) (HeapTypicality.effects N)

theorem smaller (f : Staged T) (sub : P.Entails T) : Staged P := by
  induction f with
  | visible h => exact .visible (fun δ _ a => h δ (sub δ a))
  | recover h => exact .recover (fun γ _ _ _ _ _ _ _ j k a b => h γ j k (sub _ a) (sub _ b))
  | step e g _ ih =>
    refine .step e (fun γ x w a => g γ x w (sub _ a)) (ih ?_)
    rintro δ w ⟨x, u, h, m⟩
    exact ⟨x, u, sub _ h, m⟩

private theorem union (f : Staged T) (eq : P.or Q = T) (d : EqAt L t u P) (g : EqAt L t u Q) :
    EqAt L t u (P.or Q) := by
  induction f with
  | visible h => exact known_meet d g (eq.symm ▸ h)
  | recover h =>
    rw [← eq] at h
    have a := meet_recoverable (BaseStructure.heapSubst N) (ε := Fx.one) trivial
      (M := .arr _ P .none) (N := .arr _ Q .none) h (endpoints d) (endpoints g)
    exact a.equation.effEqLab rfl rfl
  | step e h _ ih =>
    rw [← eq] at h ih
    have a := (endpoints d).left.meet (endpoints g).left
    have b := (endpoints d).right.meet (endpoints g).right
    rw [set_none_meet] at a b
    apply cancel e h a b
    rw [image_or]
    exact ih (image_or e).symm (wrap e d) (wrap e g)

private theorem hide (f : Staged T) (eq : hidden R = T) (d : EqAt L.wk t.wk u.wk R) :
    EqAt L t u (hidden R) := by
  induction f with
  | visible h => exact known_ex d (eq.symm ▸ h)
  | recover h =>
    rw [← eq] at h
    exact (ex_recoverable (BaseStructure.heapSubst N) (ε := Fx.one) trivial
      (T := .arr _ R .none) h (endpoints d)).equation
  | step e h _ ih =>
    rw [← eq] at h ih
    apply cancel e h (.exLab (endpoints d).left) (.exLab (endpoints d).right)
    rw [image_hidden]
    exact ih (image_hidden e).symm (wrap_wk e d)

theorem meet_core (h : Staged (core P Q)) (d : EqAt L t u P) (g : EqAt L t u Q) :
    EqAt L t u (P.or Q) := by
  apply (meet_core_iff d g).2
  let C := core P Q
  have e : (P.and C).or (Q.and C) = C := by
    apply Assn.ext
    intro δ
    ext w
    constructor
    · exact fun a => a.elim And.right And.right
    · intro a
      exact (a.1.1.1.1).imp (fun p => ⟨p, a⟩) (fun q => ⟨q, a⟩)
  change EqAt L t u C
  rw [← e]
  exact union h e (d.subEq (.arr (fun _ _ z => z.1) (Fx.le_none _)))
    (g.subEq (.arr (fun _ _ z => z.1) (Fx.le_none _)))

theorem ex_basis (h : Staged (basis (hidden R))) (d : EqAt L.wk t.wk u.wk R) :
    EqAt L t u (hidden R) := by
  let J := basis (hidden R)
  let S := R.and (shift J Y)
  have e : hidden S = J := by
    apply Assn.ext
    rintro ⟨γ, x⟩
    ext w
    constructor
    · rintro ⟨_, _, a⟩; exact a
    · intro a
      obtain ⟨y, r⟩ := a.1
      exact ⟨y, r, a⟩
  have v : EqAt L.wk t.wk u.wk S := d.subEq (.arr (fun _ _ z => z.1) (Fx.le_none _))
  have i := hide h e v
  rw [e] at i
  exact of_framed (.exLab (endpoints d).left) (.exLab (endpoints d).right)
    i (fun γ x => basis_covers (hidden R) (γ, x))

theorem meet (h : MeetEntries M U) (d : D (.eqLab L v w M)) (g : D (.eqLab L v w U)) :
    D (.eqLab L v w (M.meet U)) := by
  induction M with
  | top => cases U; exact d
  | arr A P φ =>
    cases U with
    | arr _ Q ψ => exact (meet_core h (d.effEqLab rfl rfl) (g.effEqLab rfl rfl)).effEqLab rfl rfl
  | prod a b ih ik =>
    have x := (endpoints d).left.meet (endpoints g).left
    have y := (endpoints d).right.meet (endpoints g).right
    rw [set_none_meet] at x y
    cases U
    exact record_ext x y (ih h.1 d.congFst g.congFst) (ik h.2 d.congSnd g.congSnd)

private theorem ex_grade (U : LTyR (model N) (Y :: Γ) k) : (U.set .none).ex = U.ex.set .none := by
  induction U <;> simp_all [LTyR.set, LTyR.ex]

theorem ex (h : ExEntries V) (d : D (.eqLab L.wk v.wk w.wk V)) : D (.eqLab L v w V.ex) := by
  have x := Der.exLab (endpoints d).left
  have y := Der.exLab (endpoints d).right
  rw [ex_grade] at x y
  induction V with
  | top => exact (Der.topEta x .top).transLab (Der.topEta y .top).symmLab
  | arr A P φ => exact (ex_basis h (d.effEqLab rfl rfl)).effEqLab rfl rfl
  | prod a b ih ik =>
    exact record_ext x y (ih h.1 d.congFst x.fst y.fst) (ik h.2 d.congSnd x.snd y.snd)

end SSA.EntryExchange.Proofs
