module

public import Silmaril.SSA.RestrictiveExits.Total.Defs
public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Effects

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Total.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg

open Witness (sig Action)
open ConcurrentSyntax (BasicEq)

variable (T : ThrModel model)

local instance : SepAlg (LPart ℕ State T.Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ State T.Fml)).toSepAlg

theorem calculation : BasicEq direct bound := by
  refine .op_congr (by decide) _ (.refl _) (.symm (by decide) ?_)
  simpa only [LTm.ssubst_stoup] using
    (ConcurrentSyntax.LabOn.slet_beta (by decide) .stoup jump : BasicEq _ _)

abbrev On := CDerOn specs (effects T) (noAx T) CRule.NoEqEffect

private theorem jump_typed (P : CAssn T [.sum .unit .unit]) :
    On T (.reg .tot (wide T).wk (jump.emb T) P Fx.one) :=
  .conseq (by decide) _ (.app (by decide) _ (.stoup (by decide) _) (.var .z) ⟨id,id,id⟩)
    (fun _ _ _ => trivial)

private def next : CAssn T [.sum .unit .unit] :=
  (liftA T ((specs.sp .read).postAt .unit .unit)).star (Assn.emp (Γ := [])).wk

private theorem wrapped :
    On T (.reg .tot (wide T).wk ((LTm.slet .stoup jump).emb T) (next T) Fx.one) :=
  .sletReg (by decide) _ (.stoup (by decide) _) (jump_typed T _)

private theorem loose_type {r : Reg sig [.sum .unit .unit] ret}
    (h : On T (.reg .tot (wide T).wk (r.emb T) (next T) Fx.one)) :
    On T (.reg .tot (wide T) ((LTm.op (S := sig) .read .unit r).emb T) (input T) Fx.one) := by
  have step : On T (.reg .tot (wide T) ((LTm.op (S := sig) .read .unit r).emb T)
      ((input T).star .emp) (Fx.one.both .one)) :=
    CDerOn.op (Sg := specs) (𝓔 := effects T) (f := Action.read) (F := .emp)
      (ε := Fx.one) (by decide) _ .unit .unit h
  exact .subEffectReg (by decide) _ (.conseq (by decide) _ step
    (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))

private theorem retain {r : Reg sig [] ret} (h : On T (.reg .tot (wide T) (r.emb T) (input T) Fx.one)) :
    On T (.reg .tot (tight T) (r.emb T) (input T) Fx.one) := by
  have k := CDerOn.roInv (by decide) .tot h trivial (input T) .emp (effects T).one
  refine .subEffectReg (by decide) _ (.narrowReg (by decide) _ (.conseq (by decide) _ k
    (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩)) ?_) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))
  refine .arr ?_ ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  rintro γ w ⟨u, e, ⟨_, hu⟩, rfl, hj⟩
  rwa [join_func hj (join_emp u)]

theorem both :
    On T (.reg .tot (tight T) (direct.emb T) (input T) Fx.one) ∧
    On T (.reg .tot (tight T) (bound.emb T) (input T) Fx.one) :=
  ⟨retain T (loose_type T (jump_typed T _)), retain T (loose_type T (wrapped T))⟩

theorem wide_eq {b : Bool} :
    CDer specs (effects T) (noAx T) (.eqReg b (wide T) (direct.emb T) (bound.emb T) (input T)) := by
  have ax : LAx (.slet .stoup jump) jump := by
    simpa only [LTm.ssubst_stoup] using LAx.slet_beta .stoup jump
  have body := ax.cder_reg (b := b) (wrapped T).toCDer.forgetReg (jump_typed T _).toCDer.forgetReg
  exact .eqConseq (CDer.congOp (Sg := specs) (𝓔 := effects T) (L := wide T)
    (f := Action.read) (F := .emp) .unit .unit (.symmReg body))
    (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)

end Silmaril.SSA.RestrictiveExits.Total.Proofs
