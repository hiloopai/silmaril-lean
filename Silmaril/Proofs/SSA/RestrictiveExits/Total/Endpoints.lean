module

public import Silmaril.SSA.RestrictiveExits.Total.Defs
public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms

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

variable (E : CEffAlg T)

abbrev On := CDerOn specs E (noAx T) CRule.NoEqEffect

private theorem jump_typed (P : CAssn T [.sum .unit .unit]) :
    On T E (.reg .tot (wide T).wk (jump.emb T) P E.one) :=
  .conseq (by decide) _ (.app (by decide) _ (.stoup (by decide) _) (.var .z) (Fx.one_le _))
    (fun _ _ _ => trivial)

private def next : CAssn T [.sum .unit .unit] :=
  (liftA T ((specs.sp .read).postAt .unit .unit)).star (Assn.emp (Γ := [])).wk

private theorem wrapped :
    On T E (.reg .tot (wide T).wk ((LTm.slet .stoup jump).emb T) (next T) E.one) :=
  .sletReg (by decide) _ (.stoup (by decide) _) (jump_typed T E _)

private theorem loose_type {r : Reg sig [.sum .unit .unit] ret}
    (h : On T E (.reg .tot (wide T).wk (r.emb T) (next T) E.one)) :
    On T E (.reg .tot (wide T) ((LTm.op (S := sig) .read .unit r).emb T) (input T) (readGrade E)) := by
  have step : On T E (.reg .tot (wide T) ((LTm.op (S := sig) .read .unit r).emb T)
      ((input T).star .emp) (E.seq (readGrade E) E.one)) :=
    CDerOn.op (Sg := specs) (𝓔 := E) (f := Action.read) (F := .emp)
      (ε := E.one) (by decide) _ .unit .unit (by rw [E.wk_eq, E.subst_one]; exact h)
  exact .subEffectReg (by decide) _ (.conseq (by decide) _ step
    (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)) (E.seq_one _ _)

private theorem retain (ro : E.pred .ro (readGrade E)) {r : Reg sig [] ret} (h : On T E (.reg .tot (wide T) (r.emb T) (input T) (readGrade E))) :
    On T E (.reg .tot (tight T) (r.emb T) (input T) (readGrade E)) := by
  have k := CDerOn.roInv (by decide) .tot h ro (input T) .emp E.one
  refine .subEffectReg (by decide) _ (.narrowReg (by decide) _ (.conseq (by decide) _ k
    (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩)) ?_) (E.seq_one _ _)
  refine .arr ?_ (Fx.one_le _)
  rintro γ w ⟨u, e, ⟨_, hu⟩, rfl, hj⟩
  rwa [join_func hj (join_emp u)]

theorem both (ro : E.pred .ro (readGrade E)) :
    On T E (.reg .tot (tight T) (direct.emb T) (input T) (readGrade E)) ∧
    On T E (.reg .tot (tight T) (bound.emb T) (input T) (readGrade E)) :=
  ⟨retain T E ro (loose_type T E (jump_typed T E _)), retain T E ro (loose_type T E (wrapped T E))⟩

theorem wide_eq {b : Bool} :
    CDer specs E (noAx T) (.eqReg b (wide T) (direct.emb T) (bound.emb T) (input T)) := by
  have ax : LAx (.slet .stoup jump) jump := by
    simpa only [LTm.ssubst_stoup] using LAx.slet_beta .stoup jump
  have body := ax.cder_reg (b := b) (wrapped T E).toCDer.forgetReg (jump_typed T E _).toCDer.forgetReg
  exact .eqConseq (CDer.congOp (Sg := specs) (𝓔 := E) (L := wide T)
    (f := Action.read) (F := .emp) .unit .unit (.symmReg body))
    (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)

theorem block_eq : BasicEq (block direct) (block bound) := by
  refine .lam_congr (by decide) (.op_congr (by decide) _ (.refl _) (.symm (by decide) ?_))
  exact .slet_beta (by decide) .stoup _

theorem blocks (ro : E.pred .ro (readGrade E)) :
    CDer specs E (noAx T)
      (.lab .tot (tight T) ((block direct).emb T) (entry T (E.fx (readGrade E)))) ∧
    CDer specs E (noAx T)
      (.lab .tot (tight T) ((block bound).emb T) (entry T (E.fx (readGrade E)))) := by
  obtain ⟨d, b⟩ := both T E ro
  have u := CDer.lam .tot (CDer.wk' (Ax := noAx T) (fun _ h => h) d.toCDer .unit)
  have v := CDer.lam .tot (CDer.wk' (Ax := noAx T) (fun _ h => h) b.toCDer .unit)
  rw [E.fx_wk_eq] at u v
  exact ⟨u, v⟩

end Silmaril.SSA.RestrictiveExits.Total.Proofs
