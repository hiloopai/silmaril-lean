module

public import Silmaril.Calculi.Forth.Maps.Defs
public import Silmaril.Calculi.Forth.Thms

public section

namespace Silmaril.Calculi.Forth.Proofs

open CategoryTheory Alphabet

variable {X Y Z : Presentation} (f : Presentation.Hom X Y) (g : Presentation.Hom Y Z)

theorem dictComp (n : X.sig.Name) :
    Z.machine.dict ((f.map ≫ g.map).name n) =
      (X.machine.dict n).map (mapCode (f.map ≫ g.map)) := by
  change Z.machine.dict (g.map.name (f.map.name n)) = _
  rw [g.dict, f.dict]
  cases X.machine.dict n <;> simp

theorem primComp (p : X.sig.Op) (s : List X.sig.Atom) :
    Z.machine.applyPrim ((f.map ≫ g.map).opcode p) (s.map (f.map ≫ g.map).atom) =
      mapOutcome (f.map ≫ g.map) (X.machine.applyPrim p s) := by
  change Z.machine.applyPrim (g.map.opcode (f.map.opcode p)) (s.map (g.map.atom ∘ f.map.atom)) = _
  rw [← List.map_map, g.prim, f.prim]
  cases X.machine.applyPrim p s <;> simp only [mapOutcome, Except.map, List.map_map]
  rfl

variable (c : State X.sig.Atom X.sig.Name X.sig.Op)

theorem stepMap : Y.machine.step (mapState f.map c) = mapMove f.map (X.machine.step c) := by
  rcases c with ⟨ws, s, ks⟩
  cases ws with
  | nil => cases ks <;> rfl
  | cons w ws =>
    cases w with
    | lit a => rfl
    | call n =>
      cases h : X.machine.dict n <;>
        simp [mapState, mapCode, mapWord, Machine.step, f.dict, h, mapMove, mapOutcome, Except.map]
    | prim p =>
      cases h : X.machine.applyPrim p s <;>
        simp [mapState, mapCode, mapWord, Machine.step, f.prim, h, mapMove, mapOutcome, Except.map]
    | branch y n =>
      cases s with
      | nil => rfl
      | cons a s =>
        cases h : X.machine.test a <;>
          simp [mapState, mapCode, mapWord, Machine.step, f.test, h, mapMove]

theorem runMap (n : Nat) :
    Y.machine.run n (mapState f.map c) = (X.machine.run n c).map (mapOutcome f.map) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Machine.run, stepMap, Machine.run]
    cases X.machine.step c with
    | halt r => rfl
    | more d => exact ih d

theorem evalMap (t : Outcome Y.sig.Atom) :
    Eval Y.machine (mapState f.map c) t ↔
      ∃ r, Eval X.machine c r ∧ mapOutcome f.map r = t := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := eval_iff_run.mp h
    rw [runMap] at hn
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hn
    exact ⟨r, run_sound hr, he⟩
  · rintro ⟨r, h, rfl⟩
    obtain ⟨n, hn⟩ := eval_iff_run.mp h
    exact run_sound (n := n) (by rw [runMap, hn]; rfl)

end Silmaril.Calculi.Forth.Proofs
