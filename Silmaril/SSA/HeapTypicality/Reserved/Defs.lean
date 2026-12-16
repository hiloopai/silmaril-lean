module

public import Silmaril.SSA.HeapTypicality.Defs

/-!
# Varying points-to with the pure data and finite-map states fixed

A new test of the model-class boundary in Neel Krishnaswami's C1.
Reserve the numeric content zero. Pointers keep their interpretation.
-/

@[expose] public section

namespace SSA.HeapTypicality.Reserved

open Nom Ref SSA.Std Silmaril.SSA.AssertionCompleteness

variable {N : Type}

/-- A representation of logical values in physical cells. -/
def encode : Val N → Val N
  | .name a => .name a
  | .num n => .num (n + 1)

def decode : Val N → Val N
  | .name a => .name a
  | .num n => .num (n - 1)

theorem decode_encode (v : Val N) : decode (encode v) = v := by cases v <;> rfl

variable [DecidableEq N] [Infinite N]

omit [DecidableEq N] [Infinite N] in
theorem encode_smul (π : FinPerm N) (v : Val N) : encode (π • v) = π • encode v := by
  cases v <;> rfl

/-- Transform stored values on write and allocation, and decode on read.
All physical cells remain in the state space, including reserved ones. -/
noncomputable def step (N : Type) [DecidableEq N] [Infinite N] :
    (f : SEOp) → (model N).ty (sig.esrc f) → Heap N →
      Option (Set (Res N ((model N).ty (sig.etrg f) × Heap N)))
  | .read, l, w => (w.val l).map fun v => {Res.mk ∅ (decode v, w)}
  | .write, (l, v), w => Std.step .write (l, encode v) w
  | .alloc, v, w => Std.step .alloc (encode v) w
  | .free, l, w => Std.step .free l w
  | .ch, a, w => Std.step .ch a w

noncomputable def implementation (N : Type) [DecidableEq N] [Infinite N] : Implementation N :=
  ⟨⟨fun a => step N a.kind a.arg⟩, fun _ => rfl⟩

/-- The singleton interpreting a points-to assertion. -/
def cell (l : N) (v : Val N) : Heap N := Heap.single l (encode v)

omit [Infinite N] in
theorem smul_cell (π : FinPerm N) (l : N) (v : Val N) :
    π • cell l v = cell (π l) (π • v) := by
  rw [cell, cell, encode_smul, Heap.smul_single]

/-- Exactly the same specification schemas, interpreted at the new points-to. -/
noncomputable def spec : (f : SEOp) → Spec (implementation N).model f
  | .read => {
      G := .base .val
      pre := fun (l : N) (v : Val N) => {cell l v}
      post := fun (l : N) (v x : Val N) => {h | x = v ∧ h = cell l v}
      pre_smul := fun π l v _ h => h.symm ▸ smul_cell π l v
      post_smul := fun π l v _ _ ⟨e, hw⟩ =>
        ⟨congrArg (π • ·) e, hw.symm ▸ smul_cell π l v⟩ }
  | .write => {
      G := .unit
      pre := fun a _ => {h | ∃ v, h = cell a.1 v}
      post := fun a _ _ => {cell a.1 a.2}
      pre_smul := fun π a _ _ ⟨v, h⟩ => ⟨π • v, h.symm ▸ smul_cell π a.1 v⟩
      post_smul := fun π a _ _ _ h => h.symm ▸ smul_cell π a.1 a.2 }
  | .alloc => {
      G := .unit
      pre := fun _ _ => {SepAlg.emp}
      post := fun v _ l => {cell l v}
      pre_smul := fun π _ _ _ h => h.symm ▸ NomSepAlg.smul_emp π
      post_smul := fun π v _ l _ h => h.symm ▸ smul_cell π l v }
  | .free => {
      G := .unit
      pre := fun l _ => {h | ∃ v, h = cell l v}
      post := fun _ _ _ => {SepAlg.emp}
      pre_smul := fun π l _ _ ⟨v, h⟩ => ⟨π • v, h.symm ▸ smul_cell π l v⟩
      post_smul := fun π _ _ _ _ h => h.symm ▸ NomSepAlg.smul_emp π }
  | .ch => (implementation N).spec .ch

noncomputable def specs (N : Type) [DecidableEq N] [Infinite N] : Specs (implementation N).model :=
  ⟨spec, (Std.specs N).fresh, fun _ _ _ _ => False⟩

/-- False selects the standard model. True selects the reserved representation. -/
noncomputable abbrev models (b : Bool) : Interpretation sig :=
  ⟨ℕ, Heap ℕ, (if b then implementation ℕ else standard ℕ).model⟩

variable {Γ : Ctx sig}

/-- A common points-to formula with both arguments bound. -/
noncomputable def atCell (b : Bool) : Assn (models b).model (.base .val :: .base .loc :: Γ) where
  sat δ := {if b then cell δ.1.2 δ.2 else Heap.single δ.1.2 δ.2}
  smul_mem π δ _ h := by
    cases b
    · exact h.symm ▸ Heap.smul_single π δ.1.2 δ.2
    · exact h.symm ▸ smul_cell π δ.1.2 δ.2

/-- Empty, or containing some logical cell as a subheap. -/
noncomputable def covered (b : Bool) : Assn (models b).model Γ :=
  .or .emp ((atCell b).star .top).ex.ex

/-- Test ordinary equality together with a points-to formula.
There are no arbitrary model-dependent predicates. -/
noncomputable def language : Language models where
  Pre Γ := Tm sig .pure Γ (.base .val)
  pre b _ v := .or (.eq v (.pop (S := sig) (.num 0) .unit)) (neg (covered b))
  Post _ _ := Unit
  post b Γ l _ := Pointers.unrestricted (models b).model Γ l

end SSA.HeapTypicality.Reserved
