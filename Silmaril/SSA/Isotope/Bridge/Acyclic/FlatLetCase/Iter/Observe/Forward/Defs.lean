module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Defs

/-! # Inlining a row everywhere

`FiniteCFG.inlineRowAll g j` inlines row `j`'s block at every jump to `j`,
in the entry and in every block, row `j` included. When row `j` does not
jump to itself, its own block is unchanged. Afterwards no jump reaches `j`,
so the row is dead.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u}

/-- Inline row `j` at every jump to it, in the entry and every block. -/
def FiniteCFG.inlineRowAll {blocks exits : Nat} (g : FiniteCFG Φ blocks exits 0) (j : Fin blocks) :
    FiniteCFG Φ blocks exits 0 :=
  ⟨Flat.inlineRow j (g.block j) g.entry, fun k => Flat.inlineRow j (g.block j) (g.block k)⟩

/-- Inline row `j` into every block, leaving the entry. -/
def FiniteCFG.inlineRowBlocks {blocks exits : Nat} (g : FiniteCFG Φ blocks exits 0) (j : Fin blocks) :
    FiniteCFG Φ blocks exits 0 :=
  ⟨g.entry, fun k => Flat.inlineRow j (g.block j) (g.block k)⟩

/-- Inline a list of rows everywhere, in order. -/
def FiniteCFG.inlineRowsAll {blocks exits : Nat} (g : FiniteCFG Φ blocks exits 0) :
    List (Fin blocks) → FiniteCFG Φ blocks exits 0
  | [] => g
  | j :: js => (g.inlineRowAll j).inlineRowsAll js

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {α Φ : Type} [HasTy Φ (Ty α)] {blocks exits : Nat} {g : FiniteCFG Φ blocks exits 0}
  {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- The witness after inlining into every block. -/
def Witness.inlineRowBlocks (w : Witness g BoundCtx.nil R D) (j : Fin blocks) :
    Witness (g.inlineRowBlocks j) BoundCtx.nil R D where
  entry := w.entry
  block k := Body.inlineRow (w.block j) (w.block k)

/-- The witness after inlining everywhere. -/
def Witness.inlineRowAll (w : Witness g BoundCtx.nil R D) (j : Fin blocks) :
    Witness (g.inlineRowAll j) BoundCtx.nil R D where
  entry := Body.inlineRow (w.block j) w.entry
  block k := Body.inlineRow (w.block j) (w.block k)

def Witness.inlineRowsAll : {g : FiniteCFG Φ blocks exits 0} → Witness g BoundCtx.nil R D →
    (js : List (Fin blocks)) → Witness (g.inlineRowsAll js) BoundCtx.nil R D
  | _, w, [] => w
  | _, w, j :: js => (w.inlineRowAll j).inlineRowsAll js

/-- Each row of the list, when it is inlined, does not jump to itself. -/
def NoSelfAlong : (g : FiniteCFG Φ blocks exits 0) → List (Fin blocks) → Prop
  | _, [] => True
  | g, j :: js => j ∉ targets (g.block j) ∧ NoSelfAlong (g.inlineRowAll j) js

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
