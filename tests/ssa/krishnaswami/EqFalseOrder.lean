module

import Silmaril.SSA.KrishnaswamiEqFalseOrder.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqTEq.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/-! An inner label equation and its application on the standard heap.
The stoup and its pair-projection accept every part. -/

namespace SSA.EqFalseOrderClient

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private def L : LTyR T.parts [] k := .arr .unit .top Fx.one
private def input : CTm T [] .nil k (.lab k) := .stoup
private def projected : CTm T [] .nil k (.lab k) := .fst (.pair input input)

private abbrev Inner (b : Bool) (_ : SSA.Ref.CRuleD16) := b = false
private abbrev Der := RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) Inner

private theorem labels : Der (.eqLab false L projected input L) := by
  have t : Der (.lab .part L input L) := .stoup rfl .part
  exact .andBeta1 rfl (.fst rfl .part (.pair rfl .part t t)) t

private def lhs : CTm T [] .nil k .reg := .app projected .unit
private def rhs : CTm T [] .nil k .reg := .app input .unit

private theorem regions : Der (.eqReg false L lhs rhs (Assn.top.subst .unit)) :=
  .congApp rfl labels .unit

variable (q : LPart ℕ (Heap ℕ) T.Fml) (D : Finset ℕ) (known : supp q.1 ⊆ D)
include known

example : Pool.LeRet (model ℕ).Mt T.sem D (projected.den .unit ()) (input.den .unit ()) q.1 :=
  SSA.Ref.CDerOn.leRet_eqLab_false SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    not_blocked SSA.Std.localActD16 specs_valid (eff_actValid ℕ) (fun h h₁ h₂ => teqAt_ax h h₁ h₂)
    (fun e => by cases e) (fun e => by cases e) (fun e => by cases e) labels .unit () q trivial D
    (Finset.union_subset (supp_subset fun _ _ => rfl) (supp_subset fun _ _ => rfl)) known

example : Pool.LeRet (model ℕ).Mt T.sem D (lhs.den .unit) (rhs.den .unit) q.1 :=
  SSA.Ref.CDerOn.leRet_eqReg_false SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    not_blocked SSA.Std.localActD16 specs_valid (eff_actValid ℕ) (fun h h₁ h₂ => teqAt_ax h h₁ h₂)
    (fun e => by cases e) (fun e => by cases e) (fun e => by cases e) regions .unit q trivial D
    (supp_subset fun _ _ => rfl) known

end
end SSA.EqFalseOrderClient
