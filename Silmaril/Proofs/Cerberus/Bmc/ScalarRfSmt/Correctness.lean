module

public import Silmaril.Cerberus.Bmc.ScalarRfSmt.Defs
public import Silmaril.Cerberus.Bmc.CoreCopySmt.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.ScalarRfSmt

open Silmaril.Cerberus.Bmc
open CoreVariadic CoreCopySmt WitnessSmt ScalarRfSmt
open Silmaril.Logic.Smt

private theorem eval_integer (Γ : List (String × Ty)) (ρ : Model) (z : Int) :
    (integer z).eval Γ ρ = some (.int z) := by
  cases z <;> rfl

theorem selector_agrees {n : Nat} {Γ : List (String × Ty)} {ρ : Model} {w : Choices n}
    (hd : ∀ d ∈ declarations n, d ∈ Γ) (hw : Represents ρ w) (r : Fin n) :
    (rfTerm r).eval Γ ρ = some (.int (w.rf r).val) := by
  have hm : (name r.val, .int) ∈ declarations n :=
    List.mem_ofFn.mpr ⟨⟨r.val, by omega⟩, rfl⟩
  have ha : Γ.any (fun d => d.1 == name r.val) = true :=
    List.any_eq_true.mpr ⟨_, hd _ hm, by simp⟩
  simp [rfTerm, Term.eval, ha, hw.rf r]

private theorem eval_bound {n : Nat} {sites : Sites n} {terms : Inputs n} {Γ : List (String × Ty)} {ρ : Model}
    {r : Fin n} {v : Int} (h : (terms.readResult r).eval Γ ρ = some (.int v)) :
    (boundTerm sites terms r).eval Γ ρ = some (.bool (within sites r v)) := by
  cases hs : sites r <;>
    simp [boundTerm, within, hs, FiniteGuarded.and, bin, Term.eval, Args.eval, h, eval_integer,
      Op.apply, bools, intCmp, ints, chain]

private theorem eval_value {n : Nat} (sites : Sites n) {terms : Inputs n} {Γ : List (String × Ty)} {ρ : Model}
    {active : Fin n → Bool} {values : ScalarValues n} (h : terms.Agrees Γ ρ active values)
    (r s : Fin n) (hr : active r = true) :
    (FiniteGuarded.and (terms.active s) (FiniteGuarded.and (boundTerm sites terms r) (copyTerm terms r s))).eval Γ ρ =
      some (.bool (active s && pairValue sites values r s)) := by
  obtain ⟨p, v, _, hv, hrvalue⟩ := h.read r
  cases hs : active s <;> cases p <;> cases hw : values.storePayload s <;>
    simp [FiniteGuarded.and, Term.eval, Args.eval, Op.apply, bools, h.activeEval, eval_bound hv,
      eval_copy h, ScalarValues.checkCopy, hr, hs, hrvalue, hw, pairValue]

theorem eval_selected {n : Nat} (sites : Sites n) (x : Fixed n) {terms : Inputs n}
    {Γ : List (String × Ty)} {ρ : Model} {w : Choices n} {values : ScalarValues n}
    (hd : ∀ d ∈ declarations n, d ∈ Γ) (hw : Represents ρ w) (h : terms.Agrees Γ ρ x.active values)
    (r s : Fin n) : (selectedTerm sites x terms r s).eval Γ ρ =
      some (.bool (if (x.kind r).isRead && x.active r && (w.rf r == s) then
        eligible sites x r s && (x.active s && pairValue sites values r s) else true)) := by
  cases ha : ((x.kind r).isRead && x.active r)
  · simp [selectedTerm, ha, Term.eval]
  · have hr : x.active r = true := (by
      simp only [Bool.and_eq_true] at ha
      exact ha.2)
    have hv := eval_value sites h r s hr
    simp only [selectedTerm, ha, Bool.true_and, ite_true]
    generalize FiniteGuarded.and (terms.active s) (FiniteGuarded.and (boundTerm sites terms r) (copyTerm terms r s)) = t at hv ⊢
    have he : (Val.int (w.rf r).val == Val.int s.val) = decide (w.rf r = s) := by
      rw [Bool.eq_iff_iff]
      simp [Fin.ext_iff]
      omega
    simp [bin, Term.eval, Args.eval, selector_agrees hd hw, FiniteGuarded.and, hv,
      Op.apply, bools, sameSort, Val.sort, chain, he]

private theorem decoded_read {n : Nat} (sites : Sites n) (x : Fixed n) (w : Choices n) (values : ScalarValues n)
    (r : Fin n) : ((decodedFixed sites x values).witness w).checkRead x.active r =
      if (x.kind r).isRead && x.active r then
        eligible sites x r (w.rf r) && (x.active (w.rf r) && pairValue sites values r (w.rf r)) else true := by
  unfold BaseWitness.Witness.checkRead
  dsimp [decodedFixed, Fixed.witness, BaseWitness.ValueFacts.check, BaseWitness.ValueFacts.unspecified]
  change (if (x.kind r).isRead && x.active r then _ else true) = _
  cases he : eligible sites x r (w.rf r)
  · simp
  · have hh := he
    simp only [eligible, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨⟨⟨_, hs⟩, hl⟩, _⟩, _⟩ := hh
    simp [Fixed.kind] at hs ⊢
    simp [hs, hl, BaseWitness.Kind.isWrite, Bool.and_comm]

private theorem mem_vertices {n : Nat} (i : Fin n) : i ∈ Cat.vertices n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

theorem rf_holds_iff {n : Nat} (sites : Sites n) (x : Fixed n) {terms : Inputs n}
    {Γ : List (String × Ty)} {ρ : Model} {w : Choices n} {values : ScalarValues n}
    (hd : ∀ d ∈ declarations n, d ∈ Γ) (hw : Represents ρ w) (h : terms.Agrees Γ ρ x.active values) :
    Holds Γ ρ (rfAssertions sites x terms) ↔
      ∀ r, ((decodedFixed sites x values).witness w).checkRead x.active r = true := by
  constructor
  · intro hs r
    have hm : selectedTerm sites x terms r (w.rf r) ∈ rfAssertions sites x terms :=
      List.mem_flatMap.mpr ⟨r, mem_vertices r,
        List.mem_map.mpr ⟨w.rf r, mem_vertices (w.rf r), rfl⟩⟩
    have he := hs _ hm
    rw [eval_selected sites x hd hw h] at he
    simpa [decoded_read] using he
  · intro hr t ht
    obtain ⟨r, _, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    rw [eval_selected sites x hd hw h]
    by_cases he : w.rf r = s
    · subst s
      simpa [decoded_read] using hr r
    · simp [he]

private theorem gate_of_decoded_read {n : Nat} (sites : Sites n) (x : Fixed n) (w : Choices n)
    (values : ScalarValues n) (r : Fin n)
    (h : ((decodedFixed sites x values).witness w).checkRead x.active r = true) :
    ((gateFixed sites x).witness w).checkRead x.active r = true := by
  unfold BaseWitness.Witness.checkRead at h ⊢
  simp only [decodedFixed, gateFixed, Fixed.witness, BaseWitness.ValueFacts.check,
    BaseWitness.ValueFacts.unspecified, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ha : (x.kind r).isRead && x.active r
  · change (if (x.kind r).isRead && x.active r then _ else true) = true at h ⊢
    simp [ha] at h ⊢
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2.1⟩, h.2⟩
  · change (if (x.kind r).isRead && x.active r then _ else true) = true
    simp [ha]

private theorem passes_split {n : Nat} (sites : Sites n) (x : Fixed n) (w : Choices n)
    (values : ScalarValues n) : Passes (decodedFixed sites x values) w ↔
      Passes (gateFixed sites x) w ∧ ∀ r, ((decodedFixed sites x values).witness w).checkRead x.active r = true := by
  let d := decodedFixed sites x values
  let g := gateFixed sites x
  change Passes d w ↔ Passes g w ∧ ∀ r, (d.witness w).checkRead x.active r = true
  have henv : d.env w = g.env w := rfl
  have hp : (d.witness w).checkPair d.active = (g.witness w).checkPair g.active := rfl
  have hc : (d.witness w).checkClock d.initial = (g.witness w).checkClock g.initial := rfl
  unfold Passes
  rw [henv]
  simp only [BaseWitness.Witness.check, Bool.and_eq_true, hp, hc]
  constructor
  · rintro ⟨⟨⟨hr, hp⟩, hc⟩, hcat⟩
    have hread r := List.all_eq_true.mp hr r (mem_vertices r)
    exact ⟨⟨⟨⟨List.all_eq_true.mpr (fun r _ => gate_of_decoded_read sites x w values r (hread r)), hp⟩, hc⟩,
      hcat⟩, hread⟩
  · rintro ⟨⟨⟨⟨_, hp⟩, hc⟩, hcat⟩, hr⟩
    exact ⟨⟨⟨List.all_eq_true.mpr (fun r _ => hr r), hp⟩, hc⟩, hcat⟩

open Preexec PreexecCat in
theorem joint_holds_iff {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (v : σ) (sites : Sites (ids m.preexec).length) (x : Fixed (ids m.preexec).length)
    {terms : Inputs (ids m.preexec).length} {Γ : List (String × Ty)} {ρ : Model}
    {w : Choices (ids m.preexec).length} {values : ScalarValues (ids m.preexec).length}
    (hd : ∀ d ∈ declarations (ids m.preexec).length, d ∈ Γ)
    (ht : (Γ.all fun d => (ρ d.1).hasSort d.2) = true) (hw : Represents ρ w)
    (ha : x.active = fun i => activeB m.preexec v (actionId m.preexec i))
    (h : terms.Agrees Γ ρ x.active values) : JointHolds table sites x terms Γ ρ ↔
      Passes (decodedFixed sites x values) w ∧ values.Copies x.active table.pairs := by
  have hcopy := CoreCopySmt.assertions_holds_iff table v (ha ▸ h)
  rw [← ha] at hcopy
  have append : Holds Γ ρ (rfAssertions sites x terms ++ CoreCopySmt.assertions table terms) ↔
      Holds Γ ρ (rfAssertions sites x terms) ∧ Holds Γ ρ (CoreCopySmt.assertions table terms) := by
    simp [Holds, or_imp, forall_and]
  have hwTyped : WellTyped (ids m.preexec).length ρ :=
    List.all_eq_true.mpr (fun d hm => List.all_eq_true.mp ht d (hd d hm))
  simp only [JointHolds, ht, eq_self, true_and]
  rw [append, script_holds_iff _ hwTyped hw, rf_holds_iff sites x hd hw h, hcopy, passes_split]
  exact and_assoc.symm

end Silmaril.Proofs.Cerberus.Bmc.ScalarRfSmt
