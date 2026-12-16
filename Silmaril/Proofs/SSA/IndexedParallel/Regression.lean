module

import Silmaril.SSA.IndexedParallel.Thms
import Silmaril.SSA.Isotope.LetParIter.Models.Thms
import Mathlib.Algebra.BigOperators.Fin

/-! # Heterogeneous forks with observable branch order -/

namespace Silmaril.SSA.IndexedParallel.Regression

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open LetParIter.Institution LetParIter.Models

abbrev sig : InstrSig Code ReadOnly.Effect := InstrSig.mk ReadOnly.Instr

noncomputable def model : Model sig where
  Carrier := ReadOnly.M
  pairing := ReadOnly.pairing
  instructions := inferInstance

def X : Fin 3 → Code := Fin.cons number (Fin.cons unit (fun _ => number))

def args : (i : Fin 3) → Term .indexed sig Closed .nil (X i) :=
  Fin.cons (Term.op (P := sig) ReadOnly.Instr.readLeft .unit)
    (Fin.cons .unit (fun _ => Term.op (P := sig) ReadOnly.Instr.readRight .unit))

/-- The middle slot holds unit. Returning slot zero instead of slot two is well-typed. -/
def pick (wrong : Bool) : Term .indexed sig Closed .nil number :=
  .bindPar (.indexed (.inl rfl)) X args (if wrong then .bv (0 : Fin 3) else .bv (2 : Fin 3))

def inputs : ReadOnly.Env := (Part.some 3, Part.some 9)

noncomputable def run (wrong : Bool) : ReadOnly.Env → Part Nat :=
  ((pick wrong).eval (Γ := Closed) model PUnit.unit PUnit.unit).run

theorem read_first : 3 ∈ run false inputs := by
  refine ⟨?_, rfl⟩
  repeat' constructor

theorem read_last : 9 ∈ run true inputs := by
  refine ⟨?_, rfl⟩
  repeat' constructor

/-- Ignoring the last result does not let the program skip an unavailable read. -/
theorem blocked (x : Nat) : x ∉ run false (Part.some 3, Part.none) := by
  rintro ⟨⟨⟨_, ht⟩, _⟩, _⟩
  obtain ⟨⟨_, ⟨⟨_, hf⟩, _⟩⟩, _⟩ := ht
  exact hf

theorem wrong_slot :
    ¬ ((institution Empty .indexed).obj sig).Sat model ((pick false).equate (pick true)) := by
  intro h
  have he := (sat_equate model _ _).1 h PUnit.unit PUnit.unit
  have hr : run false inputs = run true inputs := congrFun he inputs
  have bad : 3 = 9 := Part.mem_unique (hr ▸ read_first) read_last
  cases bad

theorem wrong_native :
    ¬ Related (⊥ : ReadOnly.Effect) (pick false).expand (pick true).expand :=
  fun h => wrong_slot (satisfaction_of_equiv model _ h)

theorem canonical :
    ((institution Empty .indexed).obj sig).Sat model
      ((pick false).equate (Term.quote .indexed (pick false).expand)) := by
  rw [sat_equate]
  simp only [Term.eval_expand, Term.expand_quote, implies_true]

/-- Duplicate each primitive label without making new type or effect choices. -/
abbrev extra : InstrSig Code ReadOnly.Effect :=
  @InstrSig.mk _ _ (ReadOnly.Instr × Bool)
    ⟨sig.hasTy.src ∘ Prod.fst, sig.hasTy.trg ∘ Prod.fst⟩ ⟨ReadOnly.effect ∘ Prod.fst⟩

def tag : sig ⟶ extra := ⟨fun i => (i, true), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
def forget : extra ⟶ sig := ⟨Prod.fst, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem translated_wrong_slot :
    ¬ ((institution Empty .indexed).obj extra).Sat (model.reduct forget)
      (((pick false).map tag).equate ((pick true).map tag)) := by
  rw [← map_equate]
  intro h
  exact wrong_slot (((institution Empty .indexed).map tag).sat _ _ |>.mp h)

def exchange : Fin 3 ≃ Fin 3 := Equiv.swap 0 2

/-- Exchange the two reads, then select the last field instead of the first. -/
def reordered : Expr sig Closed .nil number :=
  letPar (X ∘ exchange) (fun i => (args (exchange i)).expand) (field .nil (X ∘ exchange) 2)

/-- The permuted program is valid for all environments and all models. -/
theorem reorder_valid (M : Model sig) :
    Sat M ⟨Closed, 0, .nil, number, reordered, (pick false).expand⟩ := by
  intro γ ρ
  exact eval_letPar_reindex M X (fun i => (args i).expand) exchange
    (field .nil (X ∘ exchange) 2) γ ρ

def widths : Fin 3 → Nat := ![2, 0, 1]

def layout : (Σ i, Fin (widths i)) ≃ Fin 3 :=
  finSigmaFinEquiv.trans (finCongr (by decide))

def rows (i : Fin 3) : Code := result (block X layout i)

def grouped (b : Term .indexed sig Closed (scope .nil rows).2 number) :
    Term .indexed sig Closed .nil number :=
  .bindPar (.indexed (.inl rfl)) rows
    (fun i => .par (.indexed (.inl rfl)) (block X layout i) (fun j => args (layout ⟨i, j⟩))) b

/-- Validation handles an empty middle block and an arbitrary, possibly effectful body. -/
theorem flatten_valid (M : Model sig) (b : Term .indexed sig Closed (scope .nil rows).2 number) :
    ((institution Empty .indexed).obj sig).Sat M ((grouped b).equate
      (.bindPar (.indexed (.inl rfl)) X args (Term.quote .indexed (groupBody .nil X layout b.expand)))) := by
  intro γ ρ
  change M.eval (grouped b).expand γ ρ = M.eval (letPar X (fun i => (args i).expand)
    (Term.quote .indexed (groupBody .nil X layout b.expand)).expand) γ ρ
  rw [Term.expand_quote]
  exact eval_letPar_group M X (fun i => (args i).expand) layout b.expand γ ρ

namespace Data

abbrev locals : BoundCtx Code 1 := .snoc .nil number
abbrev seq3 : IndexedProducts.Spelling .indexed 3 := .indexed (.inl rfl)
abbrev both := product number number

def read {n : Nat} {β : BoundCtx Code n} (left : Bool) : Term .indexed sig Closed β number :=
  if left then Term.op (P := sig) ReadOnly.Instr.readLeft .unit
  else Term.op (P := sig) ReadOnly.Instr.readRight .unit

def payload : Term .indexed sig Closed locals number :=
  .get seq3 X 0 (.tuple seq3 X (Fin.cons (read true) (Fin.cons .unit (fun _ => .bv 0))))

/-- The first and final arms have the same payload type. Only the last arm
returns both the ambient slot and the payload without accessing the right input. -/
def arms : (i : Fin 3) → Term .indexed sig Closed (.snoc locals (X i)) both :=
  Fin.cons (.pair (.bv 1) (read false))
    (Fin.cons (.pair (.bv 1) (read false)) (fun _ => .pair (.bv 1) (.bv 0)))

def program (first : Bool) : Term .indexed sig Closed locals (product both number) :=
  .par₂ (.switch seq3 X (if first then .tag seq3 X 0 payload else .tag seq3 X 2 payload) arms)
    (read true)

noncomputable def observe (first : Bool) : ReadOnly.Env → Part ((Nat × Nat) × Nat) :=
  ((program first).eval (Γ := Closed) model PUnit.unit (PUnit.unit, (7 : Nat))).run

theorem selected (r : Part Nat) : ((7, 3), 3) ∈ observe false (Part.some 3, r) := by
  unfold observe
  erw [Term.eval_expand]
  refine ⟨?_, ?_⟩
  · repeat' constructor
  · rfl

theorem other_tag : ((7, 9), 3) ∈ observe true inputs := by
  unfold observe
  erw [Term.eval_expand]
  refine ⟨?_, ?_⟩
  · repeat' constructor
  · rfl

theorem wrong_tag :
    ¬ ((institution Empty .indexed).obj sig).Sat model ((program false).equate (program true)) := by
  intro h
  have he := (sat_equate model _ _).1 h PUnit.unit (PUnit.unit, (7 : Nat))
  have hr : observe false inputs = observe true inputs := congrFun he inputs
  have diff := Part.mem_unique (hr ▸ selected _) other_tag
  cases diff

/-- A tuple projection keeps the effects in the fields it does not return. -/
def projected : Term .indexed sig Closed .nil number := .get seq3 X 0 (.tuple seq3 X args)

theorem projected_blocks (x : Nat) :
    x ∉ (projected.eval (Γ := Closed) model PUnit.unit PUnit.unit).run (Part.some 3, Part.none) := by
  erw [Term.eval_expand]
  rintro ⟨⟨⟨_, ⟨⟨_, ⟨⟨_, hf⟩, _⟩⟩, _⟩⟩, _⟩, _⟩
  exact hf

/-- A computation returning a unit can fail. An empty tuple binder must still run it. -/
def nullary : Term .indexed sig Closed .nil unit :=
  .letTuple (.indexed (.inl rfl)) Fin.elim0 (.let₁ (read false) .unit) .unit

theorem nullary_blocks :
    () ∉ (nullary.eval (Γ := Closed) model PUnit.unit PUnit.unit).run (Part.some 3, Part.none) := by
  erw [Term.eval_expand]
  rintro ⟨⟨⟨⟨_, hf⟩, _⟩, _⟩, _⟩
  exact hf

end Data
end Silmaril.SSA.IndexedParallel.Regression
