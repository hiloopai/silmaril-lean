module

import Silmaril.SSA.RunJudgments.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
import Silmaril.SSA.Refinement.ExternalCuts.Thms
import Silmaril.SSA.RunEffects.SegmentBridge.Thms

/-! A two-entry feedback in Neel Krishnaswami's SC calculus.
One entry feeds back into the other, which exits. No predicate composition
hypothesis or termination rule is supplied by the client. -/

namespace SSA.RunEffects.Judgment.Client

open Designated Designated.Ref Designated.SC.Std Nom
open scoped ProdAlg

private abbrev key : SSA.Std.sigD16.LTy := .arr .unit

private def dest : LTyR (thr ℕ).parts [] key :=
  .arr .unit ⟨fun _ => Set.univ, fun _ _ _ _ => trivial⟩ Fx.one

private def body : CTm (thr ℕ) [] .nil (.prod key (.prod key key)) (.lab (.prod key key)) :=
  .pair (.fst .stoup) (.fst (.snd .stoup))

private theorem typedBody : Reserved.Lab .part (.prod dest (.prod dest dest)) body (.prod dest dest) := by
  have h := Reserved.Lab.stoup (ξ := .nil) (.prod dest (.prod dest dest))
  constructor
  · exact Designated.Ref.SafeRel.ValidLab.pair (Designated.Ref.SafeRel.ValidLab.fst h.1)
      (Designated.Ref.SafeRel.ValidLab.fst (Designated.Ref.SafeRel.ValidLab.snd h.1))
  · intro π γ e tag q a D hd hp
    have sup := (body.funSupports_den γ).apply e
    have bound := supports_mono hd sup
    cases e with
    | inl x =>
      exact ⟨.ret bound (fun _ _ => Fx.has_one π), Reserved.RoR.unit (Ro.ret bound) π⟩
    | inr x =>
      exact ⟨.ret bound (fun _ _ => Fx.has_one π), Reserved.RoR.unit (Ro.ret bound) π⟩

example : Reserved.Lab .part dest (.fix .stoup body) (.prod dest dest) :=
  fix_ro SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (Reserved.Lab.stoup dest) typedBody (by intro γ e _ π _; cases e <;> trivial)

-- At the second entry the first round takes the feedback branch.
example : body.den .unit (.inr ()) = Tree.ret (.inr (.inl ())) := rfl

example : (CTm.fix .stoup body).den .unit (.inr ()) = Tree.ret () := by
  change Tree.bind (Tree.dagger (body.den .unit) (.inr ())) Tree.ret = Tree.ret ()
  rw [Tree.bind_ret, Tree.dagger_of_silent_step (x₁ := Sum.inl ()) rfl, Tree.dagger_fix]
  exact Tree.ret_bind _ _

end SSA.RunEffects.Judgment.Client

namespace SSA.ExternalCuts.Client

open HalfLock Designated.Ref Designated.SC Designated.SC.Std RunEffects.Judgment

-- The same mixed choice that fails the external check really has a
-- run type promising nb, including the destination-tag check.
example : ∃ ε, RunEffects.Reserved.Reg .part n1Ty (mixed (𝔸 := ℕ)) n1Pre ε ∧
    ε.has .nb ∧ ¬ RegionCuts .nb (mixed (𝔸 := ℕ)) n1Pre := by
  obtain ⟨ε, ht, tag⟩ := quiet_typed (𝔸 := ℕ)
  obtain ⟨safe, eff⟩ := typed_sound ht
  refine ⟨ε, (reg_iff Heap.w1 (PoolRelRuns.Reg.of_poolR mixed_eq_quiet)).mpr ?_, tag, mixed_not_effect _⟩
  exact ⟨fun γ => scPart_validAt_runs (safe γ), RunEffects.Reserved.CEffReg.of_segments not_blocked eff⟩

end SSA.ExternalCuts.Client
