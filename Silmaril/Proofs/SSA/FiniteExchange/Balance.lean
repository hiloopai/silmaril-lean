module

public import Silmaril.SSA.FiniteExchange.Balance.Defs
import Silmaril.Proofs.SSA.FiniteExchange.Bounds

/-! Test the difference between declared generator sets and residual heads. -/

@[expose] public section
namespace SSA.FiniteExchange.Balance.Proofs

open Nom Ref SepAlg PrimitiveExchange
open scoped Pointwise
noncomputable section

private theorem pure_le (φ : Fx) : Fx.one.le φ := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

private theorem det {Γ : Ctx sig} (γ : model.env Γ) :
    ((token (Γ := .unit :: Γ)).fam γ).Determinate := by
  rintro w u p v q ⟨⟩ ⟨⟩ j k rfl rfl
  exact ⟨rfl, join_cancel j k⟩

theorem debit_typed : Der specs effects (.reg .tot exits debit .top (grade .tick)) := by
  let δ : Set Generator := {.exhale}
  refine Der.app (P := .top) (φ := effects.fx (Γ := [.unit]) (δ ∪ ∅ : Set Generator)) (.lam ?_) .unit ?_
  · apply Der.conseq (P := ((token (Γ := [.unit, .unit])).subst .unit).star .top)
    · refine Der.exhale (ε := effects.one) .unit det ?_
      exact .conseq (.app .stoup .unit (pure_le _)) (fun _ _ _ => Set.mem_univ _)
    · intro _ w _
      exact ⟨⟨1⟩, ⟨w.balance - 1⟩, rfl, Set.mem_univ _, by change 1 + (w.balance - 1) = w.balance; omega⟩
  · refine ⟨fun h => ?_, fun _ => ?_, fun _ => ?_⟩
    · have i := (h (.act (.cmd .tick)) rfl).1
      cases i
    all_goals rintro _ (rfl | i)
    all_goals trivial

private theorem cmd_typed (c : Cmd) :
    Der specs effects (.reg .tot exits (.op (Op.cmd c) .unit (.exit .unit)) .top (grade c)) := by
  refine Der.subEffectReg (ε := effects.seq (Γ := []) (grade c) effects.one) ?_ ?_
  · refine Der.conseq (Der.op (Sg := specs) (𝓔 := effects) (L := exits)
      (f := Op.cmd c) (F := .emp) (ε := effects.one) .unit .unit ?_) ?_
    · exact .conseq (.app .stoup .unit (pure_le _)) (fun _ _ _ => Set.mem_univ _)
    · exact fun _ w _ => ⟨w, emp, Set.mem_univ _, rfl, join_emp w⟩
  · exact Set.union_subset (Set.Subset.refl _) (Set.empty_subset _)

theorem once_typed : Der specs effects (.reg .tot exits once .top (grade .tick)) := cmd_typed .tick

theorem seal_typed : Der specs effects (.reg .tot exits commit .top (grade .seal)) := cmd_typed .seal

abbrev arg := PUnit.unit
abbrev tick : model.sig.Act := ⟨.inl (.cmd .tick), arg⟩
abbrev take : model.sig.Act := ⟨.inr (.exhale .unit), (token (Γ := [.unit, .unit])).fam (arg, arg)⟩

theorem debit_den : debit.den arg = Tree.op take := by
  change Tree.bind (Tree.op take) (fun _ => Tree.ret arg) = _
  exact Tree.bind_ret _

theorem once_den : once.den arg = Tree.bind (Tree.op tick) (fun _ => Tree.ret arg) := rfl

theorem take_step (w : State) :
    model.M.step take w = some {Res.mk ∅ (arg, State.mk (w.balance - 1))} := by
  change orFault (exhaleSet ((token (Γ := [.unit, .unit])).fam (arg, arg)) w) = _
  have j : Join (State.mk (w.balance - 1)) ⟨1⟩ w := by change w.balance - 1 + 1 = w.balance; omega
  rw [exhaleSet_eq (det (Γ := [.unit]) (arg, arg)) (e := arg) j rfl w1, orFault_singleton]
  rfl

theorem equiv : model.M.Equivariant := Machine.withGhost_equivariant equivariant
theorem invent : model.M.NoInvent := Machine.withGhost_noInvent noInvent w1

theorem forward_den (p q : Prefix) : (forward p q).den arg = (p.den arg).bind (fun _ => q.den arg) := by
  simp only [forward, RTm.den]
  congr 1
  funext x
  rw [RTm.den_wk]
  exact Tree.bind_ret _

theorem rev (p q : Prefix) : reverse p q = forward q p := rfl

end
end SSA.FiniteExchange.Balance.Proofs
