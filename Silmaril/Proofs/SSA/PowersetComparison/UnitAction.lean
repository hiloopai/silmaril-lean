module

public import Silmaril.SSA.PowersetComparison.UnitAction.Defs

/-! A new countermodel for the control rules of Neel Krishnaswami's
powerset calculus, §7.4 C3. -/

public section

namespace Silmaril.SSA.PowersetComparison.UnitAction.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset Silmaril.Relational.UB

variable {H : Type} [SepAlg H]

/-- A unit action preserving the empty part can only return unchanged
or have no returns, independently at each whole heap. -/
theorem repeat_eq (c : Beh H Unit) (h : Triple {emp} c (fun _ => {emp})) :
    seq c (fun _ => c) = c := by
  funext w
  obtain ⟨ok, same⟩ := (Catastrophic.wp_iff _).mp (h rfl w w (join_comm (join_emp w)))
  have state (p : Unit × H) (hp : p ∈ (c w).forget) : p.2 = w := by
    obtain ⟨_, rfl, j⟩ := same p hp
    exact join_func j (join_comm (join_emp w))
  apply wp_ext
  intro Q
  rw [seq, Catastrophic.wp_bind, Catastrophic.wp_iff]
  constructor
  · intro k
    refine (Catastrophic.wp_iff _).mpr ⟨ok, fun p hp => ?_⟩
    have t := k.2 p hp
    change Catastrophic.wp Q (c p.2) at t
    rw [state p hp] at t
    exact ((Catastrophic.wp_iff _).mp t).2 p hp
  · intro k
    refine ⟨ok, fun p hp => ?_⟩
    rwa [state p hp]

variable (c : Beh State Unit)

theorem valid_ret : (spec (ret ())).Valid := by
  exact fun _ _ _ => triple_ret (fun _ => {emp}) ()

private theorem call {Γ : Ctx sig} {r : Reg sig (.unit :: Γ) (.arr .unit)}
    (d : (spec c).Typed r (fun _ _ => {emp}) (fun _ _ => {emp})) :
    (spec c).Typed (.op () .unit r) (fun _ _ => {emp}) (fun _ _ => {emp}) := by
  rintro γ ⟨⟩
  have k : ∀ x, (spec c).Der true r (γ, x) .unit (star {emp} {emp}) (fun _ => {emp}) := by
    intro x
    rw [star_emp]
    exact d (γ, x) .unit
  have e : (spec c).Der true (.op () .unit r) γ .unit (star {emp} {emp}) (fun _ => {emp}) :=
    Spec.Der.op (C := spec c) (f := ()) (v := .unit) () {emp} k
  rwa [star_emp] at e

/-- Both typings are independent of the chosen implementation. -/
theorem typed :
    (spec c).Typed once (fun _ _ => {emp}) (fun _ _ => {emp}) ∧
    (spec c).Typed twice (fun _ _ => {emp}) (fun _ _ => {emp}) := by
  have h (Γ : Ctx sig) : (spec c).Typed (.app .stoup .unit : Reg sig Γ (.arr .unit))
      (fun _ _ => {emp}) (fun _ _ => {emp}) := by
    rintro _ ⟨⟩
    exact .app (.stoup (C := spec c) (Q := fun _ => {emp}))
  exact ⟨call c (h _), call c (call c (h _))⟩

private theorem run_once : (spec c).run once .unit .unit = c := by
  exact seq_ret c

private theorem run_twice : (spec c).run twice .unit .unit = seq c (fun _ => c) := by
  change seq c (fun _ => seq c ret) = _
  rw [seq_ret]

/-- The equation holds for every implementation of this specification. -/
theorem equivalent (ok : (spec c).Valid) :
    (spec c).Equivalent once twice (fun _ _ => {emp}) (fun _ _ => {emp}) := by
  rintro ⟨⟩ ⟨⟩
  have h : Triple {emp} c (fun _ => {emp}) := ok () () ()
  rw [run_once, run_twice, repeat_eq c h]
  exact ⟨h, h, fun _ _ _ _ _ => rfl⟩

private abbrev cell : State := Heap.cell 0 ()
private noncomputable abbrev add : Beh State Unit := Ghost.inhale {cell}

private theorem valid_add : ValidUp (spec add) := by
  intro _ _ _
  apply triple_mono (triple_frame (Ghost.inhale_valid {cell}) Set.univ) (fun _ h => h)
  intro _ u _
  exact ⟨emp, u, rfl, trivial, join_comm (join_emp u)⟩

private theorem distinct : add emp ≠ seq add (fun _ => add) emp := by
  intro e
  have no : Catastrophic.wp (fun _ => False) (seq add (fun _ => add) emp) := by
    rw [seq, Catastrophic.wp_bind]
    rintro ⟨_, w⟩ ⟨_, rfl, j⟩ ⟨_, u⟩ ⟨_, rfl, k⟩
    have h : w = cell := join_func j (join_emp _)
    have v := (Heap.union_cell.mp k).1
    change w.get 0 = none at v
    rw [h, cell, Heap.cell, Heap.get_put] at v
    cases v
  rw [← e] at no
  exact no ((), cell) ⟨cell, rfl, join_emp _⟩

/-- Both terms are typable. No derivation exists by the control rules,
even using simulation, arbitrary predicates, frames and intermediate fixes. -/
theorem not_proves :
    ¬ (spec c).Proves (spec c).noSchemas false once twice (fun _ _ => {emp}) (fun _ _ => {emp}) := by
  intro h
  let a : Actions (spec c) := fun _ _ => add
  have m : (replace (spec c) a).Models (transport a (spec c).noSchemas) := by
    rintro _ _ _ _ ⟨_, _, h, _⟩
    exact h.elim
  have e := equal_up (C := replace (spec c) a) valid_add m (change_model a (h .unit .unit))
  have k := e.2.2 emp ⟨emp, emp, rfl, trivial, join_emp _⟩ emp emp (join_emp _)
  change (spec add).run once .unit .unit emp = (spec add).run twice .unit .unit emp at k
  rw [run_once, run_twice] at k
  exact distinct k

end Silmaril.SSA.PowersetComparison.UnitAction.Proofs
