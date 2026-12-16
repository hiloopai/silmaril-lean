module

public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Std.Eff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA.Std.Graded

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The standard table marks read as read-only and read, write, alloc and free as deterministic. -/
theorem eff_actValid : (eff 𝔸).ActValid :=
  proof_eff_actValid 𝔸

/-! ## Silmaril counterexample to automatic action validity -/

/-- Assign the unit effect to every base action. Only the effect algebra is changed. -/
noncomputable def unitActions : Ref.Graded.CEffAlg (thrD16 𝔸) :=
  let e := eff 𝔸
  { e with
    act := fun _ _ => e.one
    actAny := fun _ => e.one
    subst_act := fun σ _ _ => e.subst_one σ
    subst_actAny := fun σ _ => e.subst_one σ
    act_congr := fun P _ _ _ _ => e.le_refl P e.one
    act_le_any := fun P _ _ => e.le_refl P e.one
    nb_act := fun _ _ => e.pred_one .nb }

/-- The effect laws alone allow a deterministic grade for flip, which has two possible results. -/
theorem unitActions_not_actValid : ¬ (unitActions 𝔸).ActValid :=
  fun h => not_deterministic_flip (h.det_act (Γ := []) SEOpD16.flip .unit trivial)

end SSA.Std.Graded
