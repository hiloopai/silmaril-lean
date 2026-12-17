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

private theorem call_at {t u : RTm (model N) Γ l (.lab (.arr A))} {P : Assn (model N) (A :: Γ)} {φ : Fx}
    (a : Proven (.eqLab (L.wk (A := A)) t.wk u.wk (Names.arg.inputs (LTyR.arr A P φ).wk))) :
    Proven (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P) := by
  exact (a.congApp (v := .var .z) (v' := .var .z) (fun _ => rfl)).conseqEq (by
    rintro ⟨γ, x⟩ w h
    change w ∈ P.sat (γ, (model N).val (.var .z) (γ,x)) ∧
      supp (𝔸 := N) x ⊆ supp ((model N).val (.var .z) (γ,x))
    rw [Model.val_var]
    exact ⟨h, le_rfl⟩)

theorem call {t u : RTm (model N) Γ l (.lab (.arr A))} {P : Assn (model N) (A :: Γ)} {φ : Fx}
    (d : Flow b (.eqLab L t u (.arr A P φ))) :
    Proven (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P) :=
  call_at (opened d A)

private theorem at_grade {M : LTyR (model N) Γ k} (h : Outer RecordRule (.eqLab L t u (M.set .none))) :
    Outer RecordRule (.eqLab L t u M) :=
  Outer.step (.effEqLab h rfl (M.set_set ..)) trivial

private theorem via {a c : RTm (model N) Γ l (.lab k)}
    (p : Outer RecordRule (.eqLab L a t M)) (q : Outer RecordRule (.eqLab L a c M))
    (r : Outer RecordRule (.eqLab L c u M)) : Outer RecordRule (.eqLab L t u M) :=
  Outer.step (.transLab (Outer.step (.symmLab p) trivial) (Outer.step (.transLab q r) trivial)) trivial

/-- Collapse all exposed stoup lets, loop laws and cuts to η at each
entry and one original region comparison of the two jumps. -/
private theorem record_of_opened (d : Proven (.eqLab L t u M))
    (e : ∀ C : sig.Ty, Proven (.eqLab (L.wk (A := C)) t.wk u.wk (Names.arg.inputs M.wk))) :
    Outer RecordRule (.eqLab L t u M) := by
  obtain ⟨p, q⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  induction M with
  | top =>
    exact Outer.step (.transLab (Outer.step (.topEta (.lab p) (.lab .top)) trivial)
      (Outer.step (.symmLab (Outer.step (.topEta (.lab q) (.lab .top)) trivial)) trivial)) trivial
  | arr A P φ =>
    have eq := call_at (e A)
    obtain ⟨a, c⟩ := BasePreservation.Endpoints.region (fun _ _ _ _ h => h) eq
    refine via (at_grade (Outer.step (.arrEta (.lab (.lam a)) (.lab p)) trivial))
      (Outer.step (.congLam (.eqReg eq)) trivial) ?_
    exact at_grade (Outer.step (.arrEta (.lab (.lam c)) (.lab q)) trivial)
  | prod X Y i j =>
    have a := i d.congFst (fun C => (e C).congFst) p.fst q.fst
    have c := j d.congSnd (fun C => (e C).congSnd) p.snd q.snd
    exact via (at_grade (Outer.step (.andEta (.lab (.pair p.fst p.snd)) (.lab p)) trivial))
      (Outer.step (.congPair a c) trivial)
      (at_grade (Outer.step (.andEta (.lab (.pair q.fst q.snd)) (.lab q)) trivial))

theorem normalize (d : Flow b (.eqLab L t u M)) : Outer RecordRule (.eqLab L t u M) :=
  record_of_opened (derive d) (opened d)

theorem normalization_iff :
    (∀ {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {t u : RTm (model N) Γ l (.lab k)}, Proven (.eqLab L t u M) → Outer RecordRule (.eqLab L t u M)) ↔
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) := by
  constructor
  · intro allRecords
    apply BasePreservation.Abstraction.weakening_iff.mpr
    intro Γ l L P r s d
    exact reflect_record (allRecords d)
  · intro weaken Γ l k L M t u d
    apply record_of_opened d
    intro C
    have a : Proven (.eqLab (L.wk (A := C)) t.wk u.wk M.wk) := weaken _ C d
    exact a.subEq (relax Names.arg M.wk)

end SSA.LabelHandoffs.Proofs
