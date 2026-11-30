module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Encodings.Arithmetic
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Encodings.Data
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Encodings.Halting

/-! # Behavioral soundness of Church and Tromp encodings -/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings

local infixl:70 " ⬝ " => Term.app

theorem boolean_closed_normal (value : Bool) :
    Closed (boolean value) ∧ BetaNormal (boolean value) :=
  Proofs.boolean_closed_normal value

/-- A Boolean selects the corresponding closed branch by β-reduction. -/
theorem boolean_apply (value : Bool) {yes no : Term} (hy : Closed yes) (hn : Closed no) :
    BetaSteps (boolean value ⬝ yes ⬝ no) (if value then yes else no) :=
  Proofs.boolean_apply value hy hn

theorem church_closed_normal (n : Nat) : Closed (church n) ∧ BetaNormal (church n) :=
  Proofs.church_closed_normal n

/-- A Church numeral iterates a closed function on a closed seed. -/
theorem church_apply (n : Nat) {fn arg : Term} (hf : Closed fn) (ha : Closed arg) :
    BetaSteps (church n ⬝ fn ⬝ arg) (Nat.repeat (Term.app fn) n arg) :=
  Proofs.church_apply n hf ha

theorem churchSucc_apply (n : Nat) :
    BetaSteps (churchSucc ⬝ church n) (church (n + 1)) :=
  Proofs.churchSucc_apply n

theorem churchAdd_apply (m n : Nat) :
    BetaSteps (churchAdd ⬝ church m ⬝ church n) (church (m + n)) :=
  Proofs.churchAdd_apply m n

theorem churchMul_apply (m n : Nat) :
    BetaSteps (churchMul ⬝ church m ⬝ church n) (church (m * n)) :=
  Proofs.churchMul_apply m n

theorem churchSucc_halts (n : Nat) :
    ∃ steps, HaltsIn (churchSucc ⬝ church n) steps (church (n + 1)) :=
  exists_haltsIn_iff.mpr ⟨⟨by decide, (church_closed_normal n).1⟩,
    churchSucc_apply n, (church_closed_normal (n + 1)).2⟩

theorem churchAdd_halts (m n : Nat) :
    ∃ steps, HaltsIn (churchAdd ⬝ church m ⬝ church n) steps (church (m + n)) :=
  exists_haltsIn_iff.mpr ⟨⟨⟨by decide, (church_closed_normal m).1⟩, (church_closed_normal n).1⟩,
    churchAdd_apply m n, (church_closed_normal (m + n)).2⟩

theorem churchMul_halts (m n : Nat) :
    ∃ steps, HaltsIn (churchMul ⬝ church m ⬝ church n) steps (church (m * n)) :=
  exists_haltsIn_iff.mpr ⟨⟨⟨by decide, (church_closed_normal m).1⟩, (church_closed_normal n).1⟩,
    churchMul_apply m n, (church_closed_normal (m * n)).2⟩

theorem scott_closed_normal (n : Nat) : Closed (scott n) ∧ BetaNormal (scott n) :=
  Proofs.scott_closed_normal n

theorem scottSucc_apply (n : Nat) : BetaStep (scottSucc ⬝ scott n) (scott (n + 1)) :=
  Proofs.scottSucc_apply n

theorem pairValue_closed {a b : Term} (ha : Closed a) (hb : Closed b) :
    Closed (pairValue a b) :=
  Proofs.pairValue_closed ha hb

theorem pairValue_normal_iff (a b : Term) :
    BetaNormal (pairValue a b) ↔ BetaNormal a ∧ BetaNormal b :=
  Proofs.pairValue_normal_iff a b

theorem pair_apply {a b : Term} (ha : Closed a) (hb : Closed b) :
    BetaSteps (pair ⬝ a ⬝ b) (pairValue a b) :=
  Proofs.pair_apply ha hb

theorem pairValue_apply {a b k : Term} (ha : Closed a) (hb : Closed b) (hk : Closed k) :
    BetaStep (pairValue a b ⬝ k) (k ⬝ a ⬝ b) :=
  Proofs.pairValue_apply ha hb hk

theorem first_pairValue {a b : Term} (ha : Closed a) (hb : Closed b) :
    BetaSteps (first ⬝ pairValue a b) a :=
  Proofs.first_pairValue ha hb

theorem second_pairValue {a b : Term} (ha : Closed a) (hb : Closed b) :
    BetaSteps (second ⬝ pairValue a b) b :=
  Proofs.second_pairValue ha hb

/-- Full normalization of the neutral wrapper `λk.k a b` requires both
closed components to reach full normal forms. -/
theorem pairValue_halts_iff {a b : Term} (ha : Closed a) (hb : Closed b) :
    Halts (pairValue a b) ↔ Halts a ∧ Halts b :=
  Proofs.pairValue_halts_iff ha hb

theorem list_closed {items : List Term} (closed : ∀ term ∈ items, Closed term) :
    Closed (list items) :=
  Proofs.list_closed closed

theorem list_normal_iff (items : List Term) :
    BetaNormal (list items) ↔ ∀ term ∈ items, BetaNormal term :=
  Proofs.list_normal_iff items

/-- Scott indexing selects any in-bounds element of a finite list of closed terms. -/
theorem list_index {items : List Term} (closed : ∀ term ∈ items, Closed term)
    {index : Nat} {result : Term} (atIndex : items[index]? = some result) :
    BetaSteps (list items ⬝ scott index) result :=
  Proofs.list_index closed atIndex

theorem bitList_closed_normal (bits : List Bool) :
    Closed (bitList bits) ∧ BetaNormal (bitList bits) :=
  Proofs.bitList_closed_normal bits

/-- Leftmost evaluation returns the normal Boolean for an in-bounds data bit. -/
theorem bitList_index {bits : List Bool} {index : Nat} {bit : Bool}
    (atIndex : bits[index]? = some bit) :
    ∃ steps, HaltsIn (bitList bits ⬝ scott index) steps (boolean (!bit)) :=
  Proofs.bitList_index atIndex

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings
