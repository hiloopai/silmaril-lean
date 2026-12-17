module

public import Silmaril.Proofs.SSA.LabelCuts.Image
import Silmaril.SSA.BasePreservation.Endpoints.Thms
import Silmaril.SSA.RestrictiveExits.Sequential.Backward.Thms

/-! For nested domains, change the body and handler at different interfaces.
The intermediate composite after hiding uses only operands of the two endpoints. -/

public section
namespace SSA.LabelCuts.Proofs
open Ref SSA.Std BasePreservation.Escape RecordDerivations

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy} {Y : sig.Ty}
    {f : Form} {L : LTyR (model N) Γ l} {B : LTyR (model N) (Y :: Γ) j}
    {K J : LTyR (model N) (Y :: Γ) k} {r s : RTm (model N) Γ (f.target k j) (.lab j)}
    {t u : RTm (model N) Γ l (.lab k)}
    {v : RTm (model N) (Y :: Γ) l (.lab k)} {w : RTm (model N) (Y :: Γ) (f.target k j) (.lab j)}

private theorem ports_ex : (f.ports K B).ex = f.ports K.ex B.ex := by cases f <;> rfl

private theorem at_entry {X : LTyR (model N) Γ l} {P Q : LTyR (model N) Γ k}
    (d : Outer RecordRule (.eqLab X t u P)) (h : ∀ γ z, Q.at γ z ⊆ P.at γ z) :
    Outer RecordRule (.eqLab X t u Q) :=
  Outer.step (.effEqLab (Outer.step (.subEq d (restrict h)) trivial) rfl (LTyR.set_set ..)) trivial

private theorem at_ports {x y : RTm (model N) (Y :: Γ) (f.target k j) (.lab j)}
    (d : Outer RecordRule (.eqLab (f.ports J B) x y B))
    (h : ∀ γ z, J.at γ z ⊆ K.ex.at γ.1 z) :
    Outer RecordRule (.eqLab (f.ports K.ex B.ex).wk x y B) := by
  have ports : SubD (f.ports K.ex B.ex).wk ((f.ports J B).set .none) := restrict (by
    intro γ z a ha
    rw [LTyR.at_wk]
    cases f with
    | bind => exact h γ z ha
    | loop =>
      cases z with
      | inl z => exact h γ z ha
      | inr z =>
        change a ∈ B.ex.at γ.1 z
        rw [LTyR.at_ex]
        exact ⟨γ.2, ha⟩)
  exact Outer.step (.narrowEqLab (Outer.step (.effEqLab d (LTyR.set_set ..).symm rfl) trivial) ports) trivial

private theorem self {X : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    (dt : Proven (.lab .part X t (M.set .none))) : Outer RecordRule (.eqLab X t t M) :=
  Outer.step (.effEqLab (Outer.step (.reflLab (.lab dt)) trivial) rfl (LTyR.set_set ..)) trivial

theorem overlap (p : Outer RecordRule (.eqLab L.wk t.wk v K))
    (a : Outer RecordRule (.eqLab (f.ports K B) r.wk w B))
    (q : Outer RecordRule (.eqLab L.wk v u.wk J))
    (b : Outer RecordRule (.eqLab (f.ports J B) w s.wk B))
    (h : ∀ γ z a, a ∈ J.ex.at γ z → ∃ y, a ∈ K.at (γ, y) z ∧ a ∈ J.at (γ, y) z) :
    Proven (.eqLab L (f.apply t r) (f.apply u s) B.ex) := by
  obtain ⟨C, hc⟩ := Silmaril.SSA.RestrictiveExits.Sequential.label_of_family
    (I := model N) (k := k) (fun γ z => K.at γ z ∩ J.at γ z) (fun π γ z a ha =>
      ⟨K.at_smul_mem π γ z a ha.1, J.at_smul_mem π γ z a ha.2⟩)
  have pk := at_entry (Q := C) p (by intro γ z; rw [hc]; exact Set.inter_subset_left)
  have qj := at_entry (Q := C) q (by intro γ z; rw [hc]; exact Set.inter_subset_right)
  have both := ex_record (Outer.step (.transLab pk qj) trivial)
  have sub : SubD C.ex (J.ex.set .none) := restrict (by
    intro γ z a ha
    obtain ⟨y, hk, hj⟩ := h γ z a ha
    rw [LTyR.at_ex]
    exact ⟨y, by rw [hc]; exact ⟨hk, hj⟩⟩)
  have handlers : Proven (.eqLab L t u J.ex) := (both.subEq sub).effEqLab rfl (LTyR.set_set ..)
  have ak := at_ports (K := K) a (by intro γ z v hv; rw [LTyR.at_ex]; exact ⟨γ.2, hv⟩)
  have bk := at_ports (K := K) b (by
    intro γ z v hv
    obtain ⟨y, hk, _⟩ := h γ.1 z v (by rw [LTyR.at_ex]; exact ⟨γ.2, hv⟩)
    rw [LTyR.at_ex]
    exact ⟨y, hk⟩)
  have bodies := ex_record (Outer.step (.transLab ak bk) trivial)
  have tK := ex_record (self (BasePreservation.Endpoints.label (fun _ _ _ _ d => d) p.derive).1)
  have sJ := RecordDerivations.hide (.record (self (BasePreservation.Endpoints.label (fun _ _ _ _ d => d) b.derive).2))
  rw [ports_ex] at sJ
  exact (congruent tK bodies).transLab (congruent handlers sJ)

theorem included (h : ∀ γ z, J.at γ z ⊆ K.at γ z) :
    ∀ γ z a, a ∈ J.ex.at γ z → ∃ y, a ∈ K.at (γ, y) z ∧ a ∈ J.at (γ, y) z := by
  intro γ z a ha
  rw [LTyR.at_ex] at ha
  obtain ⟨y, hy⟩ := ha
  exact ⟨y, h _ _ hy, hy⟩

end SSA.LabelCuts.Proofs
