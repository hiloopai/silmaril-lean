module

import Silmaril.Cerberus.Bmc.PreexecSmt.Staged.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
meta import Silmaril.Cerberus.Bmc.PreexecSmt.Staged.Defs

namespace Silmaril.Cerberus.Bmc.PreexecSmt.Staged.Tests

open Cat ConcreteRC11 Preexec PreexecCat

-- The two-action fixture of `PreexecSmt.Tests`: non-dense IDs 41 and 92 and a
-- valuation-dependent read guard.
private def p : Preexecution Bool :=
  { initialActions := []
    actions := [⟨41, .pos, fun _ => true, "write"⟩, ⟨92, .pos, id, "read"⟩]
    po := [], asw := [], addr := [], data := [], ctrl := [] }

private def m : Metadata p where
  event i := if i.val = 0 then ⟨.ordinary 6, .store .na⟩ else ⟨.ordinary 5, .load .na⟩
  sameLoc _ _ := true
  value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩

private def choices : WitnessSmt.Choices (ids p).length :=
  ⟨fun _ => ⟨0, by decide⟩, fun i => i.val + 1⟩

-- The default stage allocator does not collide with the selector/clock
-- names, so the theorems below are not vacuous for this fixture.
#guard (compile m true).toBool

example (c : Compiled m true) : (script c).Sat :=
  (sat_iff m true rfl false c).mpr ⟨choices, _, rfl, rfl⟩

-- Agreement on the selector/clock declarations represents the encoded choices.
private theorem represents_of_agrees {n : Nat} {w : WitnessSmt.Choices n} {τ : Silmaril.Logic.Smt.Model}
    (h : Silmaril.Logic.Smt.FiniteGuarded.Staged.Agrees (WitnessSmt.declarations n) (WitnessSmt.encode w) τ) :
    WitnessSmt.Represents τ w := by
  have mem (k : Nat) (hk : k < n + n) : (WitnessSmt.name k, Silmaril.Logic.Smt.Ty.int) ∈
      WitnessSmt.declarations n := List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩
  exact ⟨fun i => (h _ (mem i.val (by omega))).trans ((WitnessSmt.encode_represents w).rf i),
    fun i => (h _ (mem (n + i.val) (by omega))).trans ((WitnessSmt.encode_represents w).clock i)⟩

-- A model represents at most one choice of selectors and clocks.
private theorem represents_unique {n : Nat} {ρ : Silmaril.Logic.Smt.Model} {w w' : WitnessSmt.Choices n}
    (h : WitnessSmt.Represents ρ w) (h' : WitnessSmt.Represents ρ w') : w = w' := by
  obtain ⟨rf, clock⟩ := w
  obtain ⟨rf', clock'⟩ := w'
  have hrf : rf = rf' := funext fun i => Fin.ext (by
    have := (h.rf i).symm.trans (h'.rf i)
    simp only [Silmaril.Logic.Smt.Val.int.injEq] at this
    omega)
  have hclock : clock = clock' := funext fun i => by
    have := (h.clock i).symm.trans (h'.clock i)
    simpa only [Silmaril.Logic.Smt.Val.int.injEq] using this
  rw [hrf, hclock]

-- Extension then restriction recovers exactly the original choices, whose
-- report is consistent.
example (c : Compiled m true) : ∃ τ, (script c).Holds τ ∧ ∃ hr : @WitnessSmt.InRange (ids p).length τ,
    WitnessSmt.decode τ hr = choices ∧
    ∃ r, ConcreteRC11.run p true (m.candidate (WitnessSmt.decode τ hr)) false = .ok (.checked r) ∧
      r.consistent = true := by
  obtain ⟨τ, hτ, ha⟩ := extend_of_checked m true rfl false c choices ⟨_, rfl, rfl⟩
  obtain ⟨hr, hw, hc⟩ := checked_of_holds m true rfl false c hτ
  exact ⟨τ, hτ, hr, represents_unique hw (represents_of_agrees ha), hc⟩

-- An active read with no writer: no choices pass, so the staged script is
-- unsatisfiable, and the equisatisfiable expanded script is too.
private def q : Preexecution Bool :=
  { initialActions := []
    actions := [⟨17, .pos, id, "read"⟩]
    po := [], asw := [], addr := [], data := [], ctrl := [] }

private def readOnly : Metadata q :=
  ⟨fun _ => ⟨.ordinary 1, .load .relaxed⟩, fun _ _ => false,
    ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => false⟩⟩

private theorem noActive (w : WitnessSmt.Choices (ids q).length) :
    ¬ WitnessSmt.Passes (readOnly.fixed true) w := by
  intro hw
  let i : Vertex q := ⟨0, by decide⟩
  have h := hw.1
  rw [BaseWitness.Witness.check, Bool.and_eq_true, Bool.and_eq_true] at h
  have hread := List.all_eq_true.mp h.1.1 i (mem_vertices i)
  have hsrc := (BaseWitness.checkRead_iff ((readOnly.fixed true).witness w) (readOnly.fixed true).active i).mp
    hread ⟨rfl, rfl⟩
  exact Bool.noConfusion hsrc.1

example (d : Compiled readOnly true) : ¬ (script d).Sat := by
  intro hs
  obtain ⟨w, r, hr, hc⟩ := (sat_iff readOnly true rfl false d).mp hs
  exact noActive w ((passes_iff readOnly true rfl w false).mpr ⟨r, hr, hc⟩)

example (d : Compiled readOnly true) : ¬ (readOnly.script true).Sat := fun hs =>
  (WitnessSmt.Staged.script_sat_iff d).mp ((sat_iff_expanded readOnly true d).mpr hs) |>.elim noActive

-- The same read is inactive at the other valuation, where the guard-sensitive
-- staged script is satisfiable.
example (d : Compiled readOnly false) : (script d).Sat :=
  (sat_iff readOnly false rfl false d).mpr ⟨⟨id, fun _ => 1⟩,
    (passes_iff readOnly false rfl ⟨id, fun _ => 1⟩ false).mp ⟨rfl, [true, true, true, true, true], rfl, rfl⟩⟩

#guard (compile readOnly true).toBool
#guard (compile readOnly false).toBool

end Silmaril.Cerberus.Bmc.PreexecSmt.Staged.Tests
