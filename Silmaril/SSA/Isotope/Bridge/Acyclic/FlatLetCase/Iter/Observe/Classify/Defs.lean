module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Defs

/-! # Classifying silent forwarding rows

**The interface.** A set of silent rows (`silent : Fin n → Bool`) is in
forwarding form (`SilentFwd g R silent`) when every silent row:
- has a `unit` parameter;
- has a block that is a single jump `br i a`, to a row or an ordered exit,
  with an operation-free payload `a`.

Blocks that are *derivably* such a jump are brought to this form by
#8152's `graphTm_block_congr'`.

**The solver.**
- `fwdNext g silent s` is the silent row that `s` forwards to, if any.
- `iterNext k s` is the silent row reached after `k` forwards.
- `diverges s` holds when `n` forwards from silent `s` still reach a silent
  row. On `n` rows this means the forwarding never stops.
- The other silent rows terminate: they reach a visible row or an ordered
  exit.

**The in-place collapse** (`FiniteCFG.collapseSelf g inC spin`). Every row
of `C` becomes `br spin ()`. Jumps into `C` elsewhere become
`let _ := a; br spin ()`. Nothing else changes; rows are not renumbered.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u} {n exits : Nat}

/-- The forward target of a single-jump block. -/
def Flat.fwdLabel : {m : Nat} → Flat Φ (n + exits) m → Option (Fin (n + exits))
  | _, .br i _ => some i
  | _, _ => none

/-- **The silent successor** of a silent row: the silent row it forwards to. -/
def fwdNext (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool) (s : Fin n) : Option (Fin n) :=
  if silent s then
    match (g.block s).fwdLabel with
    | some i => if h : i.val < n then (if silent ⟨i.val, h⟩ then some ⟨i.val, h⟩ else none) else none
    | none => none
  else none

/-- The silent row reached after `k` forwards. -/
def iterNext (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool) (s : Fin n) : Nat → Option (Fin n)
  | 0 => some s
  | k + 1 => (iterNext g silent s k).bind (fwdNext g silent)

/-- **Diverging silent rows**: `n` forwards still reach a silent row. -/
def diverges (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool) (s : Fin n) : Bool :=
  silent s && (iterNext g silent s n).isSome

/-- **Collapse `C` in place**: rows of `C` become `br spin ()`. -/
def FiniteCFG.collapseSelf (g : FiniteCFG Φ n exits 0) (inC : Fin n → Bool) (spin : Fin n) :
    FiniteCFG Φ n exits 0 :=
  ⟨g.entry.collapse inC id spin, fun k => if inC k then .br (Fin.castAdd exits spin) .unit
    else (g.block k).collapse inC id spin⟩

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat}

/-- **The forwarding interface**: silent rows are `unit` rows whose block is
one jump with an operation-free payload. -/
structure SilentFwd (g : FiniteCFG Φ n exits 0) (R : Fin n → Ty α) (silent : Fin n → Bool) : Prop where
  unit : ∀ s, silent s = true → R s = .unit
  fwd : ∀ s, silent s = true → ∃ i a, g.block s = .br i a ∧ opFree a = true

variable {R : Fin n → Ty α} {D : Fin exits → Ty α} (inC : Fin n → Bool) (spin : Fin n)
  (hspin : R spin = .unit)

include hspin in
theorem append_spin : append R D (Fin.castAdd exits spin) = .unit := by
  rw [SSA.FiniteSum.append_left, hspin]

/-- **Typing survives the in-place collapse.** -/
def Body.collapseSelf : {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (n + exits) m} →
    Body Φ (append R D) γ f → Body Φ (append R D) γ (f.collapse inC id spin)
  | _, γ, _, .br i a =>
    if h : i.val < n then
      if hc : inC ⟨i.val, h⟩ = true then
        (congrArg (Body Φ (append R D) γ) (by simp [Flat.collapse, h, hc] :
            Flat.collapse inC id spin (.br i a.1) = .let₁ a.1 (.br (Fin.castAdd exits spin) .unit))).mpr
          (Body.let₁ a (Body.br _ ⟨.unit, castLD (append_spin spin hspin).symm .unit⟩))
      else
        (congrArg (Body Φ (append R D) γ) (by
            simp only [Flat.collapse, h, hc, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, id]
            rfl :
            Flat.collapse inC id spin (.br i a.1) = .br i a.1)).mpr (Body.br i a)
    else
      (congrArg (Body Φ (append R D) γ) (by
          simp only [Flat.collapse, h, ↓reduceDIte]
          congr 1
          exact Fin.ext (by simp; omega) :
          Flat.collapse inC id spin (.br i a.1) = .br i a.1)).mpr (Body.br i a)
  | _, _, _, .let₁ a tail => .let₁ a (Body.collapseSelf tail)
  | _, _, _, .let₂ a tail => .let₂ a (Body.collapseSelf tail)
  | _, _, _, .case e left right => .case e (Body.collapseSelf left) (Body.collapseSelf right)

/-- The witness of the in-place collapse. -/
def Witness.collapseSelf {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D) :
    Witness (g.collapseSelf inC spin) BoundCtx.nil R D where
  entry := Body.collapseSelf inC spin hspin w.entry
  block k :=
    if hk : inC k = true then
      (congrArg (Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)))
          (by simp [FiniteCFG.collapseSelf, hk] : (g.collapseSelf inC spin).block k = .br (Fin.castAdd exits spin) .unit)).mpr
        (Body.br _ ⟨.unit, castLD (append_spin spin hspin).symm .unit⟩)
    else
      (congrArg (Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)))
          (by simp [FiniteCFG.collapseSelf, hk] :
            (g.collapseSelf inC spin).block k = (g.block k).collapse inC id spin)).mpr
        (Body.collapseSelf inC spin hspin (w.block k))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
