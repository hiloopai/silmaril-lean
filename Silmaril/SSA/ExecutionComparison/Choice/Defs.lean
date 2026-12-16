module

public import Silmaril.SSA.ExecutionComparison.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms

/-! Two witness sorts for Neel Krishnaswami's countdown counterexample,
theory §3.12. Both inhale the empty heap. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.ExecutionComparison.Choice

open Nom SepAlg
open scoped Pointwise

/-- Distinguish a discrete natural from a location name. -/
structure Count where
  val : ℕ

instance : Nominal ℕ Count := Nominal.discrete ℕ Count

inductive SortCode | bit | count
abbrev Bit := Unit ⊕ Unit

@[reducible] def el : SortCode → Type
  | .bit => Bit
  | .count => Count

@[reducible] instance nominal (s : SortCode) : Nominal ℕ (el s) :=
  match s with
  | .bit => inferInstanceAs (Nominal ℕ Bit)
  | .count => inferInstanceAs (Nominal ℕ Count)

noncomputable section

abbrev W := Heap ℕ
abbrev S := ghostSig ℕ (heapSig ℕ) el W
abbrev M := (heapMachine ℕ).withGhost el

def emptyFam (s : SortCode) : Fam ℕ (el s) W :=
  ⟨fun _ => {emp}, ∅, fun π _ _ => by rw [Set.smul_set_singleton, NomSepAlg.smul_emp]⟩

abbrev a (s : SortCode) : S.Act := ⟨.inr (.inhale s), emptyFam s⟩

def coin (_ : Unit) : Tree S.R Bit := Tree.op (a .bit)
def choose (_ : Unit) : Tree S.R Count := Tree.op (a .count)

def pred : Count → Unit ⊕ Count
  | ⟨0⟩ => .inl ()
  | ⟨n+1⟩ => .inr ⟨n⟩

def down (n : Count) : Tree S.R (Unit ⊕ Count) := Tree.ret (pred n)

/-- The invariant and postcondition own no cells. -/
def emptyPart (X : Type) : Set (X × W) := {p | p.2 = emp}

end
end SSA.ExecutionComparison.Choice
