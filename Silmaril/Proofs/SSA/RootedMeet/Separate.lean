module

public import Silmaril.SSA.RootedMeet.Defs
import Silmaril.Proofs.SSA.RootedMeet.Prefix
import Silmaril.Proofs.SSA.RootedMeet.Rename
import Silmaril.SSA.RecordBasis.Thms
import Silmaril.SSA.RecordObstruction.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! No exclusive crossing when a root separates each pair of minimal heaps. -/

public noncomputable section
namespace SSA.RootedMeet.Proofs

open Nom Ref SepAlg SSA.Std RecordBasis RecordObstruction BasePreservation.Visibility
open Relation (ReflTransGen)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A : sig.Ty} {l : sig.LTy} {P Q : Assn (model N) (A :: Γ)}
    {δ : (model N).env (A :: Γ)} {w : Heap N} {L : LTyR (model N) Γ l}
    {t u : RTm (model N) Γ l (.lab (.arr A))}

omit [Infinite N] in
private theorem no_path {D X Y : Set (Heap N)} (sub : D ⊆ X ∪ Y)
    (sep : RootSeparates D X Y) : ¬ Crosses (D ∩ X) (D ∩ Y) := by
  have h : D ∩ X ∪ D ∩ Y = D := by rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr sub]
  rintro ⟨p, ⟨⟨hp, xp⟩, ny⟩, q, ⟨⟨hq, yq⟩, nx⟩, path⟩
  rw [h] at path
  obtain ⟨a, k⟩ := sep p hp ⟨xp, fun yp => ny ⟨hp, yp⟩⟩ q hq ⟨yq, fun xq => nx ⟨hq, xq⟩⟩
  exact k (common_prefix hp path a)

theorem separates_iff {x : N} (hx : supp (𝔸 := N) δ ⊆ {x}) {D : Assn (model N) (A :: Γ)}
    (sub : D.sat δ ⊆ P.sat δ ∪ Q.sat δ) :
    RootSeparates (D.sat δ) (P.sat δ) (Q.sat δ) ↔
      ¬ Crosses (D.sat δ ∩ P.sat δ) (D.sat δ ∩ Q.sat δ) := by
  refine ⟨no_path sub, ?_⟩
  intro n p hp h q hq k
  refine ⟨x, fun m => n ⟨p, ⟨⟨hp, h.1⟩, fun t => h.2 t.2⟩,
    q, ⟨⟨hq, k.1⟩, fun t => k.2 t.2⟩, ?_⟩⟩
  rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr sub]
  exact (path_iff_prefix hx hp hq).mpr m

private theorem typed (h : EqAt L t u P) :
    BaseRuleRepair.TypedEquation (specs N) (HeapTypicality.effects N) L t u (.arr A P .none) := by
  obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ e => e) h
  exact ⟨a, b, h⟩

/-- A different root can be chosen for each pair. No support bound and
no uniform choices of heaps, witnesses or derivations are needed. -/
theorem meet_of_separates (d : EqAt L t u P) (e : EqAt L t u Q)
    (sep : ∀ δ, RootSeparates ((unknown P Q).sat δ) (P.sat δ) (Q.sat δ)) :
    EqAt L t u (P.or Q) := by
  let R := unknown P Q
  have dp : EqAt L t u (R.and P) := d.subEq (.arr (fun _ _ h => h.2) (Fx.le_none _))
  have dq : EqAt L t u (R.and Q) := e.subEq (.arr (fun _ _ h => h.2) (Fx.le_none _))
  have no (δ : (model N).env (A :: Γ)) : ¬ Crosses ((R.and P).sat δ) ((R.and Q).sat δ) :=
    no_path (fun _ h => h.1.1) (sep δ)
  have eq := no_crossing (BaseStructure.heapSubst N) (typed dp) (typed dq) (fun γ a => no (γ, a))
  have joint : EqAt L t u ((R.and P).or (R.and Q)) := eq.effEqLab rfl rfl
  apply (meet_core_iff d e).mpr
  refine joint.subEq (.arr ?_ (Fx.le_none _))
  intro δ w h
  have m : w ∈ R.sat δ := h.1.1
  exact m.1.1.imp (fun a => ⟨m, a⟩) (fun a => ⟨m, a⟩)

end SSA.RootedMeet.Proofs
