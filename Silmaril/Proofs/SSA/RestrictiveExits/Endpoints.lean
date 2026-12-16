module

public import Silmaril.SSA.RestrictiveExits.Witness
public import Silmaril.Proofs.SSA.RestrictiveExits.Effects

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Witness.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg

open ConcurrentSyntax (BasicEq)

variable (T : ThrModel model)

local instance : SepAlg (LPart ℕ State T.Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ State T.Fml)).toSepAlg

theorem calculation : BasicEq direct bound := by
  refine .op_congr (by decide) _ (.refl _) (.symm (by decide) ?_)
  simpa only [LTm.ssubst_stoup] using
    (ConcurrentSyntax.LabOn.slet_beta (by decide) .stoup branch : BasicEq _ _)

abbrev On := CDerOn specs (effects T) (noAx T) CRule.NoEqEffect

private theorem case_typed (P : CAssn T [.sum .unit .unit]) :
    On T (.reg .part (wide T).wk (branch.emb T) P Fx.one) := by
  let L : LTyR T.parts [.unit, .sum .unit .unit] ret := (wide T).wk.wk
  have idL : On T (.lab .part L .stoup L) := .stoup (by decide) _
  have loop : On T (.lab .part L (.fix .stoup (.snd .stoup)) L) :=
    .fix (by decide) idL (.snd (by decide) _ (.stoup (by decide) _))
  have jump {u : CTm T [.unit, .sum .unit .unit] ret (.lab ret)}
      (ht : On T (.lab .part L u L)) (Q : CAssn T [.unit, .sum .unit .unit]) :
      On T (.reg .part L (.app u .unit) Q Fx.one) :=
    .conseq (by decide) _ (.app (by decide) _ ht .unit ⟨id, id, id⟩) (fun _ _ _ => trivial)
  have h : On T (.reg .part (wide T).wk (branch.emb T) P (Fx.one.both .one)) :=
    CDerOn.case (Sg := specs) (𝓔 := effects T) (L := (wide T).wk) (v := .var .z)
      (ε := Fx.one) (ε' := Fx.one) (by decide) _ (jump loop _) (jump idL _)
  exact .subEffectReg (by decide) _ h (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))

private def next : CAssn T [.sum .unit .unit] :=
  (liftA T ((specs.sp .read).postAt .unit .unit)).star (Assn.emp (Γ := [])).wk

private theorem wrapped :
    On T (.reg .part (wide T).wk ((LTm.slet .stoup branch).emb T) (next T) Fx.one) :=
  .sletReg (by decide) _ (.stoup (by decide) _) (case_typed T _)

private theorem loose_type {r : Reg sig [.sum .unit .unit] ret}
    (h : On T (.reg .part (wide T).wk (r.emb T) (next T) Fx.one)) :
    On T (.reg .part (wide T) ((LTm.op (S := sig) .read .unit r).emb T) (input T) Fx.one) := by
  have step : On T (.reg .part (wide T) ((LTm.op (S := sig) .read .unit r).emb T)
      ((input T).star .emp) (Fx.one.both .one)) :=
    CDerOn.op (Sg := specs) (𝓔 := effects T) (f := Action.read) (F := .emp)
      (ε := Fx.one) (by decide) _ .unit .unit h
  exact .subEffectReg (by decide) _ (.conseq (by decide) _ step
    (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))

private theorem retain {r : Reg sig [] ret} (h : On T (.reg .part (wide T) (r.emb T) (input T) Fx.one)) :
    On T (.reg .part (tight T) (r.emb T) (input T) Fx.one) := by
  have k := CDerOn.roInv (by decide) .part h trivial (input T) .emp (effects T).one
  refine .subEffectReg (by decide) _ (.narrowReg (by decide) _ (.conseq (by decide) _ k
    (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩)) ?_) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))
  refine .arr ?_ ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  rintro γ w ⟨u, e, ⟨_, hu⟩, rfl, hj⟩
  rwa [join_func hj (join_emp u)]

theorem both :
    On T (.reg .part (tight T) (direct.emb T) (input T) Fx.one) ∧
    On T (.reg .part (tight T) (bound.emb T) (input T) Fx.one) :=
  ⟨retain T (loose_type T (case_typed T _)), retain T (loose_type T (wrapped T))⟩

theorem wide_eq {b : Bool} :
    CDer specs (effects T) (noAx T) (.eqReg b (wide T) (direct.emb T) (bound.emb T) (input T)) := by
  have ax : LAx (.slet .stoup branch) branch := by
    simpa only [LTm.ssubst_stoup] using LAx.slet_beta .stoup branch
  have body := ax.cder_reg (b := b) (wrapped T).toCDer (case_typed T _).toCDer
  exact .eqConseq (CDer.congOp (Sg := specs) (𝓔 := effects T) (L := wide T)
    (f := Action.read) (F := .emp) .unit .unit (.symmReg body))
    (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)

end Silmaril.SSA.RestrictiveExits.Witness.Proofs
