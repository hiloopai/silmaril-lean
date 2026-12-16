module

public import Silmaril.SSA.MixedSCBounds.Refinement.Thms
public import Silmaril.SSA.MixedSCBounds.Probe.Thms

/-! Two views of a history made by actual atomic allocation and
CAS, following Neel Krishnaswami's *ssa-v2*, cas.md §2.3. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] (l : 𝔸)

def initialView : RA.View 𝔸 := RA.View.zero.set l 1
def first : Hist 𝔸 := Hist.one 1 Nat.zero_lt_one (.num 0, initialView l)
def allocated : Mem 𝔸 := FMap.empty.insert l ⟨first l⟩

def writer : RA.View 𝔸 := Atomic.casVw l (initialView l) (first l).last (first l).lastTs
def pairHistory := (first l).add ((first l).lastTs + 1) (Nat.succ_pos _) (.num 1, writer l)
def updated := (allocated l).insert l ⟨pairHistory l⟩

variable (F : Type) [Nominal 𝔸 F] {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

/-- Ask for 1, replace it by 2 on success and return the full reply. -/
def testCAS : St 𝔸 (signature 𝔸 F El) (Val 𝔸 ⊕ PUnit.{1}) :=
  probe 𝔸 (signature 𝔸 F El) (.inl (.inr .cas)) (l, .num 1, .num 2)

/-- An ordinary read of the same cell. -/
def testRead : St 𝔸 (signature 𝔸 F El) (Val 𝔸) :=
  probe 𝔸 (signature 𝔸 F El) (.inl (.inl .read)) l

end Silmaril.SSA.MixedSCBounds
