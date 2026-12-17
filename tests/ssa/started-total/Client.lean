module

import Silmaril.SSA.KrishnaswamiStartedTotal.Thms
import Silmaril.SSA.NoStartRO.Example.Thms

/-!
Independent strict comparison of Neel Krishnaswami's SC interpretations.
Use the same standard lock program, exit type and two tagged inputs as
`SSA.NoStartRO.Example`.
-/

namespace SSA.StartedTotal.Client

open NoStartRO.Example Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom Pool SepAlg
open scoped ProdAlg

private abbrev T := thr ℕ

/-- At the same name, both holdings are admitted. Only the right one fits. -/
theorem mixed (a : ℕ) (D : Finset ℕ) :
    before a ∈ inputs.sat (left a) ∧ ¬ HasStart (model ℕ).sig Unit T.sem D (before a).1 ∧
    after a ∈ inputs.sat (right a) ∧ HasStart (model ℕ).sig Unit T.sem D (after a).1 ∧
    program.den (right a) = Tree.ret () :=
  ⟨mem_inputs.mpr ((mem_left a).mpr rfl), no_start a D,
    mem_inputs.mpr ((mem_right a).mpr rfl), fits a D, den_right a⟩

/-- The original exit and precondition work with any invariant and frame. -/
theorem framed (J F : CAssn T Γ) (φ : Fx) :
    (V5f8fd950.Ref.scTotCl T).ValidReg (((out.and J).star F).seq φ) program ((pre.and J).star F) :=
  V99f14096.Ref.scTotCl_roInvAtR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 out_free (validReg_of_legacy hereditary) effect trivial φ

/-- Strict inclusion for region validity. In particular, no pointwise witness
works for this very contract, even with arbitrarily many extra names. -/
theorem strict :
    (V5f8fd950.Ref.scTotCl T).ValidReg strengthened program inputs ∧
    ¬ (SSA.Ref.scTotCl T).ValidReg strengthened program inputs ∧
    ¬ (SSA.Ref.scTotBelow T).ValidReg strengthened program inputs :=
  ⟨framed pre .emp Fx.one, invalid program,
    fun h => invalid program (fun γ => SSA.Ref.scTotBelow_validAt_cl (h γ))⟩

/-- With any reservation, a supported bottom tree needs no allowed return
at the impossible part. The original threadwise relation still rejects it. -/
theorem bottom (a : ℕ) (D : Finset ℕ) :
    V5f8fd950.SC.Pool.TotClO (model ℕ).Mt T.sem T.lvl 0 (fun _ _ => ∅) (fun _ _ => ∅)
      D (⊥ : T.Tr Unit) (before a).1 0 ∅ ∧
    ∀ lvl Q Sp m O, ¬ (model ℕ).Mt.SafeDTotRev True T.sem lvl Q Sp D
      (⊥ : T.Tr Unit) (before a).1 m O :=
  ⟨stage_zero_iff.mpr ⟨no_start a D, fun π _ => Tree.smul_bot π⟩,
    fun _ _ _ _ _ => Vf103e7f4.SC.Pool.not_safeDTot_bot⟩

end SSA.StartedTotal.Client
