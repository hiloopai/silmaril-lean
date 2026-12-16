module

public import Silmaril.Calculi.MLIRSSA.Ordered.Exits.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Exits.Proofs

open Silmaril.SSA.RVSDG (Dialect)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {g : Scope V} {b : Row V}

private theorem dispatch {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{0})
    {Γ : SSA.Ctx S} {A B : S.Ty} (v : SSA.Tm S .pure Γ (.sum A B)) (d : I.ctx Γ) :
    I.interpL (SSA.Rgn.case v (.br (.s .z) (.var .z)) (.br .z (.var .z)) :
      SSA.Rgn S Γ [B, A]).tr d =
    Sum.elim (fun x => ({Sum.inl (Sum.inr x)} : Set ((PEmpty ⊕ I.ty A) ⊕ I.ty B)))
      (fun y => {Sum.inr y}) (I.interpP v d) := by
  rw [SSA.Rgn.tr, I.interpL_C, I.interp_pure, SSA.TypeModel.rel.pure_bind]
  simp only [SSA.Interp.interpL, I.interpL_ren, I.ren_lift, I.ren_wk, SSA.Rgn.tr,
    SSA.LTm.proj, SSA.Interp.interpP, I.var_z]
  rfl

theorem tree_value (c : Block D g b) (env : Env M g) (s : M.State) :
    (interpretation M).interpL (tree c).tr (.unit, (env, s)) =
      ({tag (run M c env s)} : Set ((PEmpty ⊕ M.Fault × M.State) ⊕ (Data M b × M.State))) := by
  erw [tree, dispatch]
  change Sum.elim (fun x => {Sum.inl (Sum.inr x)}) (fun y => {Sum.inr y})
    (eval M (lower c) env s) = ({_} : Set ((PEmpty ⊕ M.Fault × M.State) ⊕ (Data M b × M.State)))
  rw [eval_lower]
  cases run M c env s <;> rfl

private theorem tag_injective {ε σ α : Type} : Function.Injective (@tag ε σ α) := by
  intro x y h
  cases x <;> cases y <;> simp_all [tag]

theorem tree_eq (c d : Block D g b) :
    (interpretation M).interpL (tree c).tr = (interpretation M).interpL (tree d).tr ↔
      run M c = run M d := by
  constructor
  · intro h
    funext env s
    have e := (tree_value M c env s).symm.trans
      ((congrFun h (.unit, (env, s))).trans (tree_value M d env s))
    exact tag_injective (Set.singleton_injective e)
  · intro h
    funext x
    obtain ⟨⟨⟩, env, s⟩ := x
    erw [tree_value, tree_value, h]

end Silmaril.MLIRSSA.Ordered.Exits.Proofs
