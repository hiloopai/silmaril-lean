module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Boundary.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Thms

/-! # Proofs: whole raw trees are finer than validity -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Boundary

open LetCase.LocallyNameless (AbortEquiv Equiv HasType Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive RAtom)
open LambdaSSA.Semantics.Interaction (Event region term request)
open Silmaril.Elgot.ITree (Tree vis)

set_option backward.isDefEq.respectTransparency false

theorem k_eff : ¬ IsPure (false : Bool) UOp.k := fun h => by cases h

theorem pass_term_proof : (compileReachable wp rp).toLetCase.1 = .inl (.op UOp.k .unit) := by
  with_unfolding_all rfl

theorem lit_term_proof : (compileReachable wl rl).toLetCase.1 = .let₁ (.op UOp.k .unit) (.inl .unit) := by
  with_unfolding_all rfl

theorem valid_proof : (entryEndpoint wp rp).ValidAt (false : Bool) (entryEndpoint wl rl) := by
  refine entryEndpoint_validAt_of_abortEquiv wp rp wl rl ?_
  rw [pass_term_proof, lit_term_proof]
  have hk : HasType UOp Γ₀ nilC (.op UOp.k .unit) .unit := .op .unit
  have y_unit : Equiv (false : Bool) Γ₀ (nilC.snoc .unit) (.bv 0) .unit .unit :=
    (Equiv.unitEta (.bv : HasType UOp Γ₀ (nilC.snoc .unit) (.bv 0) .unit)).symm.trans
      (Equiv.letBeta (pureEff := (false : Bool)) .bv (.bv : HasType UOp Γ₀ (nilC.snoc .unit) (.bv 0) .unit)
        (.unit : HasType UOp Γ₀ ((nilC.snoc .unit).snoc .unit) .unit .unit))
  exact .equiv ((LetCase.Structural.Finite.Stop.PureAtom.EExpr.inl_seq (B := .empty) hk).trans
    (Equiv.let₁ (.refl hk) (Equiv.inl y_unit)))

abbrev RT := Tree (Event UOp (RAtom Unit UOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit UOp))

theorem pass_tree_proof (ch : Choice Unit UOp) (env : LambdaSSA.Semantics.Env (RAtom Unit UOp)) :
    (region (choicePrimitive (false : Bool) ch) env passT.erase >>= fun out =>
      pure (Region.packedExitValue out.1 out.2) : RT) =
    vis (Event.call UOp.k .unit) (fun y => pure (Region.packedExitValue 0 y)) := by
  simp only [passT, FiniteCFG.erase, Flat.erase, region, term, Morphism.CaseSSA.erase,
    LetCase.Structural.Finite.Stop.PureAtom.RawChoice.prim_request k_eff, request,
    Semantics.Interaction.splitTransfer, pure_bind, Silmaril.Elgot.ITree.vis_bind]
  congr 1
  funext r
  simp only [Fin.val_zero, Nat.lt_irrefl, ↓reduceDIte, Sum.elim_inl, Nat.sub_zero, pure_bind]

theorem lit_tree_proof (ch : Choice Unit UOp) (env : LambdaSSA.Semantics.Env (RAtom Unit UOp)) :
    (region (choicePrimitive (false : Bool) ch) env litT.erase >>= fun out =>
      pure (Region.packedExitValue out.1 out.2) : RT) =
    vis (Event.call UOp.k .unit) (fun _ => pure (Region.packedExitValue 0 .unit)) := by
  simp only [litT, FiniteCFG.erase, Flat.erase, region, term, Morphism.CaseSSA.erase,
    LetCase.Structural.Finite.Stop.PureAtom.RawChoice.prim_request k_eff, request,
    Semantics.Interaction.splitTransfer, pure_bind, Silmaril.Elgot.ITree.vis_bind]
  congr 1
  funext r
  simp only [Fin.val_zero, Nat.lt_irrefl, ↓reduceDIte, Sum.elim_inl, Nat.sub_zero, pure_bind]

/-- At the malformed reply `inl ()` the packed exits differ, so the raw trees
differ, under every choice. -/
theorem trees_ne_proof (ch : Choice Unit UOp) (env : LambdaSSA.Semantics.Env (RAtom Unit UOp)) :
    (region (choicePrimitive (false : Bool) ch) env passT.erase >>= fun out =>
      pure (Region.packedExitValue out.1 out.2) : RT) ≠
    (region (choicePrimitive (false : Bool) ch) env litT.erase >>= fun out =>
      pure (Region.packedExitValue out.1 out.2) : RT) := by
  rw [pass_tree_proof, lit_tree_proof]
  intro h
  have hk := congrFun ((Silmaril.Elgot.ITree.vis_inj _ _ _).mp h) (.inl .unit)
  have hv := Silmaril.Elgot.ITree.ret_inj.mp hk
  exact absurd hv (by decide)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Boundary
