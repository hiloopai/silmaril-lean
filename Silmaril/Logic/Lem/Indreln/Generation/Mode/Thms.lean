module

public import Silmaril.Logic.Lem.Indreln.Generation.Mode.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Mode

/-! # Output and witness correctness for generated modes -/

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Mode

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
  {δ : TyEnv n} {B : Block F σ} {i : Fin m} (mode : Mode (σ i).arity)
  (M : Model F) (eqs : EqualArgs T σ δ)

theorem fits_iff (ys : mode.Tuple T δ true) (xs : Args T σ δ i) :
    Fits (mode.inputs ys) xs ↔ mode.project true xs = ys :=
  Proofs.fits_iff mode ys xs

variable {fuel : Nat} {ys : mode.Tuple T δ true} {rows : List (mode.Payload T δ B)}

/-- Head-covered modes retain their original operational and declarative order. -/
theorem search_covered (h : mode.Covered B) :
    mode.search M eqs B fuel ys = run M eqs B fuel i (mode.inputs ys) :=
  ite_eq_left h

theorem forest_covered (h : mode.Covered B) :
    mode.forest M B fuel ys = derivations M B fuel i (mode.inputs ys) :=
  ite_eq_left h

theorem answers_iff (h : mode.answers M eqs B fuel ys = .ok rows) (a : mode.Payload T δ B) :
    a ∈ rows ↔ ∃ xs w, mode.project true xs = ys ∧ check M eqs w = some xs ∧ mode.pack xs w = a :=
  Proofs.answers_iff mode M eqs h a

/-- Project a custom plan with the same input, output and optional witness
positions. The plan determines the ordering. -/
theorem outputsWith_iff {plan : Schedule.Planner T δ B} (complete : Schedule.Complete M plan)
    {ws} (h : Schedule.runWith M eqs plan fuel i (mode.inputs ys) = .ok ws)
    (a : mode.Payload T δ B) :
    a ∈ mode.outputs M eqs ws ↔ ∃ xs w, mode.project true xs = ys ∧
      check M eqs w = some xs ∧ mode.pack xs w = a := by
  apply Proofs.mem_outputs mode M eqs _ a
  intro w
  simpa only [check_valid] using Schedule.runWith_iff M eqs complete h w

theorem answers_rowsAt (h : mode.answers M eqs B fuel ys = .ok rows) {d : Nat} (hd : fuel ≤ d) :
    mode.rowsAt M B d ys = rows :=
  Proofs.answers_rowsAt mode M eqs h hd

theorem outputs_iff (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    (h : mode.answers M eqs B fuel ys = .ok rows) (zs : mode.Tuple T δ false) :
    zs ∈ rows.map Prod.fst ↔
      ∃ xs ∈ B.denotes M δ i, mode.project true xs = ys ∧ mode.project false xs = zs :=
  Proofs.outputs_iff mode M eqs hc h zs

theorem execute_of_answers (h : mode.answers M eqs B fuel ys = .ok rows) :
    mode.execute M eqs B fuel ys =
      select (decide (B.rules.map (fun r => r.head.rel)).Nodup) rows mode.choice := by
  rw [execute, h]
  rfl

theorem answers_terminate (R : Ranking (δ := δ) M B) (hq : R.domain i (mode.inputs ys))
    (hf : R.rank i (mode.inputs ys) < fuel) : ∃ rows, mode.answers M eqs B fuel ys = .ok rows :=
  Proofs.answers_terminate mode M eqs R hq hf

theorem selection {α : Type} (b : Bool) (xs : List α) (c : Choice) {v : Result α c}
    (h : select b xs c = .ok v) :
    observe c v ⊆ xs ∧ (observe c v = [] ↔ xs = []) ∧ (c = .list → observe c v = xs) :=
  Proofs.selection b xs c h

theorem selected_rows {v : Result (mode.Payload T δ B) mode.choice}
    (h : mode.execute M eqs B fuel ys = .ok v) :
    ∃ rows, mode.answers M eqs B fuel ys = .ok rows ∧
      observe mode.choice v ⊆ rows ∧ (observe mode.choice v = [] ↔ rows = []) ∧
      (mode.choice = .list → observe mode.choice v = rows) :=
  Proofs.selected_rows mode M eqs h

theorem execute_sound {v : Result (mode.Payload T δ B) mode.choice}
    (h : mode.execute M eqs B fuel ys = .ok v) {a} (ha : a ∈ observe mode.choice v) :
    ∃ xs ∈ B.denotes M δ i, ∃ w,
      mode.project true xs = ys ∧ check M eqs w = some xs ∧ mode.pack xs w = a := by
  obtain ⟨_, hr, hs, _⟩ := mode.selected_rows M eqs h
  obtain ⟨xs, w, hi, hw, he⟩ := (mode.answers_iff M eqs hr a).mp (hs ha)
  exact ⟨xs, sound M eqs w hw, w, hi, hw, he⟩

theorem list_iff {v : Result (mode.Payload T δ B) mode.choice}
    (hc : ∀ r ∈ B.rules, conjunctive r.premise = true) (hl : mode.choice = .list)
    (h : mode.execute M eqs B fuel ys = .ok v) (zs : mode.Tuple T δ false) :
    zs ∈ (observe mode.choice v).map Prod.fst ↔
      ∃ xs ∈ B.denotes M δ i, mode.project true xs = ys ∧ mode.project false xs = zs := by
  obtain ⟨_, hr, _, _, he⟩ := mode.selected_rows M eqs h
  rw [he hl, mode.outputs_iff M eqs hc hr]

theorem execute_ordered (level : Fin m → Nat)
    (hc : ∀ r ∈ B.rules, conjunctive r.premise = true) (hb : mode.Covered B)
    (hd : ∀ r ∈ B.rules, ∀ j : Child r, level (child r j).rel < level r.head.rel)
    (hs : mode.choice = .list ∨ mode.choice = .option) (hf : level i < fuel)
    (xs : mode.Tuple T δ true) : ∃ v, mode.execute M eqs B fuel xs = .ok v :=
  Proofs.execute_ordered mode M eqs level hc hb hd hs hf xs

theorem execute_scheduled (hb : ¬mode.Covered B) (h : Schedule.bounded B fuel i mode.input = true)
    (hs : mode.choice = .list ∨ mode.choice = .option)
    (xs : mode.Tuple T δ true) : ∃ v, mode.execute M eqs B fuel xs = .ok v :=
  Proofs.execute_scheduled mode M eqs hb h hs xs

end Silmaril.Logic.Lem.Indreln.Generation.Mode
