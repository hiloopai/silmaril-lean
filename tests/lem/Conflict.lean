module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms
import all Silmaril.Logic.Lem.Shallow.Replay
import all Silmaril.Logic.Lem.Surface.Parser.Certificate.Tests

/-! # Rule 286 admits a file that the ordinary parser rejects -/
open Silmaril.Logic.Lem.Surface Parser.Certificate
open scoped Silmaril.Logic.Lem.Shallow
set_option maxRecDepth 7000

def text := Tests.conflict
def ts := lem_tokens% "" "declare hol target_rep function f = let x = true"
def errorPos : Position := ⟨"",48,1,49⟩
def err : Diagnostic := ⟨⟨errorPos,errorPos⟩, s!"expected {reprStr "in"}, found {"end of file"}"⟩
def witness := (decode Tests.reduceFirst).getD .nil

open Silmaril.Logic.Lem.Shallow in
theorem lexed : Lexer.tokenize "" text = .ok ts := by
  refine complete (fuel := 48) ?_ (by lem_rfl)
  apply (lastCheck _ _ _ _).property.mp
  intro acc; lem_rfl

theorem rejected : parseFileNamed "" text = .error err := by lem_parse
theorem accepted : (reconstruct ts witness).isSome = true := by lem_rfl
theorem separation :
    (∃ f : File, f.filename = "" ∧ f.source = text ∧ check witness f = true) ∧
    (∀ w, parse "" text w = none) := by
  obtain ⟨ds,h⟩ := Option.isSome_iff_exists.mp accepted
  refine ⟨⟨⟨"",text,ds⟩,rfl,rfl,check_iff.mpr ⟨ts, Lexer.tokenize_iff.mp lexed, reconstruct_iff.mp h⟩⟩,?_⟩
  intro w
  simp [parse,rejected]

run_elab do
  for ax in ← Lean.collectAxioms ``separation do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
