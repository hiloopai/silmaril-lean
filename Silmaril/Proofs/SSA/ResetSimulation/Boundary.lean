module

public import Silmaril.SSA.ResetSimulation.Boundary.Defs
import Silmaril.SSA.Krishnaswami.Run.Holds.Thms

public section

namespace SSA.ResetSimulation.Boundary.Proofs

open Nom SepAlg ExecutionComparison.Choice
open scoped Pointwise

theorem idempotent (x : State) : (reset x).bind reset = reset x := by
  cases x <;> simp only [reset, Tree.bind_assoc, Tree.ret_bind]

private theorem fixed (n : Count) : modified (.inr n) = step (.inr n) := by
  simp only [modified, step, Tree.bind_assoc]
  congr 1
  funext y
  cases y <;> simp [liftExit, Machine.hat, reset, Tree.ret_bind]

private theorem left :
    modified (.inl ()) = ((coin ()).bind (Machine.hat choose)).bind (liftExit .inr) := by
  simp only [modified, step, Tree.bind_assoc]
  congr 1
  funext y
  cases y <;> simp [liftExit, Machine.hat, reset, Tree.bind_assoc, Tree.ret_bind]

private theorem right :
    (reset (.inl ())).bind modified = ((choose ()).bind down).bind (liftExit .inr) := by
  simp only [reset, Tree.bind_assoc, Tree.ret_bind, fixed, step]

private theorem hyp :
    M.SimHyp coin down choose (emptyPart Unit) (emptyPart Unit) (emptyPart Count) emp ∅ :=
  simulation emp ∅ (by rw [NomSepAlg.supp_emp])

private theorem countLift : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (liftExit Sum.inr) := by
  rintro π _ (y | n) <;> exact Tree.smul_ret π _

theorem square (x : State) (w : W) :
    M.out (modified x) w = M.out ((reset x).bind modified) w := by
  rcases x with ⟨⟩ | n
  · rw [left, right]
    have c := (hyp.cs.bind hyp.hats)
    have d := (hyp.ms.bind hyp.ds)
    rw [Set.union_self] at c d
    have e := Machine.Agree.bind hyp.hE hyp.hI (d.apply ()) (c.apply ())
      countLift countLift hyp.QJ (hyp.triple_md ()) (hyp.sim ()).symm (fun _ _ _ _ _ _ => rfl)
    exact (e emp rfl w w (join_comm (join_emp w))).symm
  · rw [reset, Tree.ret_bind]

theorem lost_divergence (w : W) :
    M.out (Tree.dagger step (.inl ())) w ≠ M.out ((reset (.inl ())).bind (Tree.dagger step)) w := by
  have l := Tree.dagger_unif step coin .inl (fun _ => rfl)
  have r := Tree.dagger_unif step down .inr (fun _ => rfl)
  simp only [reset, Tree.bind_assoc, Tree.ret_bind, l, r]
  exact ExecutionComparison.Choice.lost_divergence w

private theorem ep (X : Type) [Nominal ℕ X] (D : Finset ℕ) :
    Supports (↑D : Set ℕ) (emptyPart X) := by
  intro π _
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change π⁻¹ • p.2 = emp ↔ p.2 = emp
  rw [inv_smul_eq_iff, NomSepAlg.smul_emp]

private theorem sum_empty (X : Type) :
    sumPost (emptyPart Unit) (emptyPart X) = emptyPart (Unit ⊕ X) := by
  ext ⟨(_ | _), _⟩ <;> rfl

private theorem ret {X : Type} [Nominal ℕ X] (x : X) :
    M.TripleTotal (Tree.ret x) {emp} (emptyPart X) :=
  (Machine.Holds.ret (M := M) .tot .none (supp x) (ep X ∅)
    (P := {emp}) (Finset.Subset.refl _) (fun _ h => h)).1

private theorem total_reset (x : State) : M.TripleTotal (reset x) {emp} (emptyPart State) := by
  rcases x with u | n
  · exact Machine.TripleTotal.bind hyp.hE (hyp.ms.apply u) hyp.Js (ep State ∅)
      (hyp.hm u) (fun y => ret (.inr y : State))
  · exact ret (.inr n : State)

private theorem typed (x : State) : M.Triple (step x) {emp} (emptyPart (Unit ⊕ State)) := by
  rcases x with u | n
  · refine Machine.Triple.bind hyp.hE (hyp.cs.apply u) hyp.QI (ep _ ∅) (hyp.hc u) ?_
    rintro (y | z) <;> exact (ret _).1
  · refine Machine.Triple.bind hyp.hE (hyp.ds.apply n) hyp.QJ (ep _ ∅) (hyp.hd n) ?_
    rintro (y | z) <;> exact (ret _).1

private theorem inert (x : State) : (reset x).bind modified = (reset x).bind step := by
  cases x <;> simp only [reset, Tree.bind_assoc, Tree.ret_bind, fixed]

theorem simHyp (g : W) (D : Finset ℕ) (hg : supp g ⊆ D) :
    M.SimHyp step modified reset (emptyPart Unit) (emptyPart State) (emptyPart State) g D := by
  have H := simulation g D hg
  have hs : FunSupports (↑D : Set ℕ) step := by
    rintro π hp (u | n)
    · change π • ((coin u).bind _) = (coin _).bind _
      rw [Tree.smul_bind, H.cs π hp]
      congr 1
      funext y
      cases y <;> exact Tree.smul_ret π _
    · change π • ((down n).bind _) = (down _).bind _
      rw [Tree.smul_bind, H.ds π hp]
      congr 1
      funext y
      cases y <;> exact Tree.smul_ret π _
  have hr : FunSupports (↑D : Set ℕ) reset := by
    rintro π hp (u | n)
    · change π • ((choose u).bind _) = (choose _).bind _
      rw [Tree.smul_bind, H.ms π hp]
      congr 1
      funext y
      exact Tree.smul_ret π _
    · exact Tree.smul_ret π _
  have hh : FunSupports (↑D : Set ℕ) (Machine.hat (Y := Unit) reset) := by
    rintro π hp (u | n)
    · exact Tree.smul_ret π _
    change π • ((reset n).bind _) = (reset _).bind _
    rw [Tree.smul_bind, hr π hp]
    congr 1
    funext y
    cases y <;> exact Tree.smul_ret π _
  have hd : FunSupports ((↑D : Set ℕ) ∪ ↑D) modified := hs.bind hh
  rw [Set.union_self] at hd
  refine ⟨H.hE, H.hI, hs, hd, hr, hg, ?_, ?_, ep State D, ep State D, ?_, ?_, total_reset, ?_⟩
  · rw [sum_empty]; exact ep _ D
  · rw [sum_empty]; exact ep _ D
  · rw [sum_empty]; exact typed
  · rw [sum_empty]
    intro x
    have t := Machine.Triple.bind H.hE (hr.apply x) (ep State D) (ep (Unit ⊕ State) D)
      (total_reset x).1 typed
    rw [← inert] at t
    exact t.of_agree (fun _ _ _ w _ => (square x w).symm)
  · exact fun x _ _ _ w _ => square x w

end SSA.ResetSimulation.Boundary.Proofs
