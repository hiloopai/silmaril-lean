module

public import Silmaril.SSA.RADKL.Thms
public import Silmaril.SSA.RAMovingFrame.Thms

/-! Compile the DKL read fragment to Neel Krishnaswami's original RA trees.
Each history is owned whole. Key n holds the reader's view. -/

@[expose] public section

namespace SSA.RADKL

open Nom

variable {n : ℕ} {V X : Type}

abbrev Tick (n : ℕ) := Fin n → ℚ → ℕ

/-- Timestamps need only be ordered on the finitely many endpoints at each
location. No condition on gaps or interval starts is appropriate for reads. -/
def Ranks (c : Tick n) (μ : Mem n V) : Prop :=
  ∀ m ∈ μ, ∀ l ∈ μ, m.loc = l.loc →
    (c m.loc m.time ≤ c l.loc l.time ↔ m.time ≤ l.time)

/-- Canonical clock for a snapshot. Interference can change these ranks. -/
def rank (μ : Mem n V) : Tick n := fun i t =>
  (μ.filter fun m => m.loc = i ∧ m.time < t).card

def encodeView (c : Tick n) (a : View n) : RA.View ℕ where
  ts j := if h : j < n then c ⟨j, h⟩ (a ⟨j, h⟩) else 0
  fin := ⟨Finset.range n, fun j ne => Finset.mem_range.mpr (by
    by_contra bad; simp [bad] at ne)⟩

/-- A history names every payload and its published view with the same clock. -/
def History (c : Tick n) (μ : Mem n V) (i : Fin n) (H : RA.Hist ℕ V) : Prop :=
  ∀ t v U, H.msg t = some (v, U) ↔
    ∃ m ∈ μ, m.loc = i ∧ c i m.time = t ∧ m.val = v ∧ encodeView c m.view = U

variable [Nominal ℕ V]

/-- Other keys may be present. The represented histories and the private
reader view have distinct keys and no positive coordinates outside the footprint. -/
structure Represents (c : Tick n) (μ : Mem n V) (a : View n) (h : RA.WStore ℕ V) : Prop where
  valid : ValidMem μ
  down : Down μ a
  ranks : Ranks c μ
  reader : h.val.val n = some (.view (encodeView c a))
  cells : ∀ i : Fin n, ∃ H, h.val.val i.val = some (.hist H) ∧ History c μ i H

/-- Only the named reader may change. -/
def Unchanged (n : ℕ) (h k : RA.WStore ℕ V) : Prop :=
  ∀ j, j ≠ n → k.val.val j = h.val.val j

/-- Direct lowering to the pinned signature. There is no ghost or scheduler action. -/
noncomputable def lower : Code n V X → Tree (raSig ℕ V).R X
  | .ret x => Tree.ret x
  | .ask i k => Tree.node (⟨.read, (n, i.val)⟩ : (raSig ℕ V).Act) fun v => lower (k v)

/-- All compatible starting stores, allowing gaps in the numeric histories. -/
def compatible (n : ℕ) (V : Type) [Nominal ℕ V] : Set (RA.WStore ℕ V) :=
  {h | ∃ c : Tick n, ∃ μ a, Represents c μ a h}

end SSA.RADKL
