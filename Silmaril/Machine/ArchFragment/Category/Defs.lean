module

public import Silmaril.Machine.ArchFragment.Arch.Thms
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Architecture fragments over one register schema

For a fixed schema `S` and lawful outcome functor `M`, an arrow in `ArchOver S M`
implements each target instruction by a source instruction on a possibly smaller
footprint. Its state frame must expose exactly the same schema, on both reads and writes.
The local step law implies agreement on the schema and on the whole state.

`SemanticArch M` separately inherits all whole-state arrows from `Frag M`.
Neither construction installs a category instance on `Arch M`.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

open CategoryTheory RegisterFragment RegisterLayout

/-- An architecture with the schema as a parameter, so footprints can be compared directly. -/
structure ArchOver (S : Schema) (M : Type → Type) where
  /-- Whole architectural states. -/
  State : Type
  /-- The typed register file inside the whole state. -/
  fields : RegisterFrame State (∀ k, S.Val k)
  /-- Instruction ids. -/
  Inst : Type
  /-- Declared register operands. -/
  footprint : Inst → S.Key → Bool
  /-- The action on typed storage for the declared operands. -/
  step : ∀ i, S.Storage (footprint i) → M (S.Storage (footprint i))

variable {S : Schema} {M : Type → Type}

/-- Use an existing architecture over its own schema. -/
abbrev Arch.over (A : Arch M) : ArchOver A.schema M :=
  ⟨A.State, A.fields, A.Inst, A.footprint, A.step⟩

namespace ArchOver

/-- Bundle the schema again to use the existing architecture operations and laws. -/
abbrev toArch (A : ArchOver S M) : Arch M :=
  ⟨S, A.State, A.fields, A.Inst, A.footprint, A.step⟩

variable [Functor M] [LawfulFunctor M]

/-- A framed implementation on the same schema. Only instruction choice and framing
carry data. Inclusion and preservation of the local action are propositions. -/
@[ext]
structure Hom (A B : ArchOver S M) where
  /-- Each target instruction selects a source instruction. -/
  reindex : B.Inst → A.Inst
  /-- The source state inside the target state. -/
  frame : RegisterFrame B.State A.State
  /-- Reading and writing through the source schema agrees with the target schema. -/
  regs_eq : frame.comp A.toArch.regs = B.toArch.regs
  /-- Every declared source operand is also a target operand. -/
  fp_le : ∀ j, A.toArch.fp (reindex j) ≤ B.toArch.fp j
  /-- Run the source step, leaving the extra target operands untouched in every outcome. -/
  local_eq : ∀ j, B.toArch.localStep j =
    (Footprint.widen S.V (fp_le j)).liftM (A.toArch.localStep (reindex j))

variable {A B C : ArchOver S M}

/-- Identity uses reflexive widening. -/
def Hom.id (A : ArchOver S M) : Hom A A where
  reindex j := j
  frame := RegisterFrame.id A.State
  regs_eq := rfl
  fp_le j := le_refl (A.toArch.fp j)
  local_eq j := by rw [Footprint.widen_refl, RegisterFrame.liftM_id_frame]

/-- Follow the opcode choices and state frames from the final target back to the source. -/
def Hom.comp (f : Hom A B) (g : Hom B C) : Hom A C where
  reindex k := f.reindex (g.reindex k)
  frame := g.frame.comp f.frame
  regs_eq := by rw [RegisterFrame.comp_assoc, f.regs_eq, g.regs_eq]
  fp_le k := (f.fp_le (g.reindex k)).trans (g.fp_le k)
  local_eq k := by
    rw [g.local_eq, f.local_eq, Footprint.widen_trans S.V (f.fp_le (g.reindex k)) (g.fp_le k),
      RegisterFrame.comp_liftM]

instance : Category (ArchOver S M) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- On the schema, framing the widened step cancels the widening. -/
theorem Hom.layout_sem_eq (f : A ⟶ B) (j : B.Inst) :
    B.toArch.toLayoutFrag.sem j = A.toArch.toLayoutFrag.sem (f.reindex j) := by
  change (Footprint.frame S.V _).liftM (B.toArch.localStep j) = _
  rw [f.local_eq, ← RegisterFrame.comp_liftM, Footprint.frame_comp_widen]
  rfl

/-- The register frame square transports schema agreement to the whole state. -/
theorem Hom.sem_eq (f : A ⟶ B) (j : B.Inst) :
    B.toArch.sem j = f.frame.liftM (A.toArch.sem (f.reindex j)) := by
  unfold Arch.sem
  rw [f.layout_sem_eq, ← f.regs_eq]
  exact RegisterFrame.comp_liftM f.frame A.toArch.regs _

/-- Keep the schema and instruction choice. Register names are unchanged. -/
def toLayoutFrag : ArchOver S M ⥤ LayoutFrag S.Key M S.V where
  obj A := A.toArch.toLayoutFrag
  map f := ⟨f.reindex, Rename.id S.layout, fun j => by
    change _ = (frame S.V (Rename.id S.layout)).liftM _
    rw [frame_id]
    exact (f.layout_sem_eq j).trans (RegisterFrame.liftM_id_frame _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Keep the whole-state semantics, instruction choice and state frame. -/
def toFrag : ArchOver S M ⥤ Frag M where
  obj A := A.toArch.toFrag
  map f := ⟨f.reindex, f.frame, f.sem_eq⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The schema registers embed naturally in the whole state by the existing `Arch.schemaHom`. -/
def schemaHom : (toLayoutFrag (S := S) (M := M) ⋙ LayoutFrag.toFrag) ⟶ toFrag where
  app A := A.toArch.schemaHom
  naturality A B f := by
    refine Frag.hom_ext rfl ?_
    change B.toArch.regs.comp (frame S.V (Rename.id S.layout)) = f.frame.comp A.toArch.regs
    rw [frame_id, RegisterFrame.comp_id, f.regs_eq]

end ArchOver

/-- Architectures with all framed whole-state arrows, independent of schema and footprints. -/
abbrev SemanticArch (M : Type → Type) [Functor M] [LawfulFunctor M] :=
  InducedCategory (Frag M) (Arch.toFrag (M := M))

/-- The induced projection is fully faithful by construction. -/
abbrev SemanticArch.toFrag [Functor M] [LawfulFunctor M] : SemanticArch M ⥤ Frag M :=
  inducedFunctor (Arch.toFrag (M := M))

end Silmaril.Machine.ArchFragment
