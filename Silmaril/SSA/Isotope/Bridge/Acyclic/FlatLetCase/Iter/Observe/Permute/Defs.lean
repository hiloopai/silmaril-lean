module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Defs
public import Mathlib.Logic.Equiv.Defs

/-! # Permuting the rows of a flat graph

For a finite permutation `π` of the rows:
- `relabelLabel σ i` sends block label `i` to `σ i` and fixes every exit
  label, so ordered exits stay fixed.
- `Flat.relabel σ` applies it to every jump of flat code.
- `FiniteCFG.permute π g` reindexes the rows. Row `j` of the result is row
  `π j` of `g`, relabeled by `π⁻¹`. Every jump to old row `i`, from the entry
  or from a block, goes to new row `π⁻¹ i`, which holds the same code.
- `Witness.permute π` types the result with rows `R ∘ π`.
- `RowChain.relabel π` carries an inlined row along, and `RowChain.front j`
  makes inlined row `j` row `0` after the transposition `(0 j)`.

The packed state is transported by the typed bijection of state injections
that sends injection `i` of `packedExitType (ofFn R)` to injection `π⁻¹ i` of
`packedExitType (ofFn (R ∘ π))` (`Thms`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u} {blocks exits : Nat}

/-- Relabel block labels by `σ`; exit labels are fixed. -/
def relabelLabel (σ : Fin blocks → Fin blocks) (i : Fin (blocks + exits)) : Fin (blocks + exits) :=
  if h : i.val < blocks then Fin.castAdd exits (σ ⟨i.val, h⟩) else i

/-- Relabel every jump of flat code. -/
def Flat.relabel (σ : Fin blocks → Fin blocks) : {m : Nat} → Flat Φ (blocks + exits) m → Flat Φ (blocks + exits) m
  | _, .br i a => .br (relabelLabel σ i) a
  | _, .let₁ a b => .let₁ a (Flat.relabel σ b)
  | _, .let₂ a b => .let₂ a (Flat.relabel σ b)
  | _, .case e l r => .case e (Flat.relabel σ l) (Flat.relabel σ r)

/-- **Reindex the rows by `π`**: row `j` is old row `π j`, and jumps follow. -/
def FiniteCFG.permute {c : Nat} (π : Equiv.Perm (Fin blocks)) (g : FiniteCFG Φ blocks exits c) :
    FiniteCFG Φ blocks exits c :=
  ⟨g.entry.relabel π.symm, fun j => (g.block (π j)).relabel π.symm⟩

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)

variable {α Φ : Type} [HasTy Φ (Ty α)] {blocks exits : Nat}

omit [HasTy Φ (Ty α)] in
theorem append_relabel (π : Equiv.Perm (Fin blocks)) (R : Fin blocks → Ty α) (D : Fin exits → Ty α)
    (i : Fin (blocks + exits)) : append (fun j => R (π j)) D (relabelLabel π.symm i) = append R D i := by
  by_cases h : i.val < blocks
  · obtain ⟨j, rfl⟩ : ∃ j : Fin blocks, i = Fin.castAdd exits j := ⟨⟨i.val, h⟩, rfl⟩
    simp [relabelLabel, SSA.FiniteSum.append_left]
  · obtain ⟨j, rfl⟩ : ∃ j : Fin exits, i = Fin.natAdd blocks j :=
      ⟨⟨i.val - blocks, by omega⟩, Fin.ext (by simp; omega)⟩
    have h' : ¬ (Fin.natAdd blocks j).val < blocks := by simp
    simp only [relabelLabel, h', ↓reduceDIte, SSA.FiniteSum.append_right]

/-- Typing survives relabeling. -/
def Body.relabel (π : Equiv.Perm (Fin blocks)) {R : Fin blocks → Ty α} {D : Fin exits → Ty α} :
    {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (blocks + exits) m} →
      Body Φ (append R D) γ f → Body Φ (append (fun j => R (π j)) D) γ (f.relabel π.symm)
  | _, _, _, .br i a => .br _ ⟨a.1, castLD (append_relabel π R D i).symm a.2⟩
  | _, _, _, .let₁ a tail => .let₁ a (Body.relabel π tail)
  | _, _, _, .let₂ a tail => .let₂ a (Body.relabel π tail)
  | _, _, _, .case e left right => .case e (Body.relabel π left) (Body.relabel π right)

/-- **The permuted graph's witness**, with rows `R ∘ π`. -/
def Witness.permute {c : Nat} {g : FiniteCFG Φ blocks exits c} {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α}
    {D : Fin exits → Ty α} (π : Equiv.Perm (Fin blocks)) (w : Witness g β R D) :
    Witness (g.permute π) β (fun j => R (π j)) D where
  entry := w.entry.relabel π
  block j := (w.block (π j)).relabel π

/-- An inlined row after relabeling: the intermediate segments are unchanged
(they do not jump to rows); the last segment is relabeled. -/
def RowChain.relabel (π : Equiv.Perm (Fin blocks)) {R : Fin blocks → Ty α} {D : Fin exits → Ty α} :
    {A : Ty α} → RowChain Φ R D A → RowChain Φ (fun j => R (π j)) D A
  | _, .last w => .last (w.relabel π)
  | _, .cons M w rest => .cons M w (RowChain.relabel π rest)

/-- Transport a row chain along an equality of its input type. -/
def RowChain.cast {R : Fin blocks → Ty α} {D : Fin exits → Ty α} {A A' : Ty α} (h : A = A')
    (c : RowChain Φ R D A) : RowChain Φ R D A' := h ▸ c

/-- **The inlined row `j`, as row `0`** after the transposition `(0 j)`. -/
def RowChain.front {n : Nat} {R : Fin (n + 1) → Ty α} {D : Fin exits → Ty α} (j : Fin (n + 1))
    (c : RowChain Φ R D (R j)) : RowChain Φ (fun k => R (Equiv.swap 0 j k)) D ((fun k => R (Equiv.swap 0 j k)) 0) :=
  (c.relabel (Equiv.swap 0 j)).cast (by simp)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
