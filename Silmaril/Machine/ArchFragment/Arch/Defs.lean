module

public import Silmaril.Machine.ArchFragment.Schema.Thms
public import Silmaril.Machine.RegisterLayout.Fragment.Thms
public import Silmaril.Machine.RegisterFragment.Join.Thms

/-!
# Architecture fragments: typed instruction ids on footprints of a fixed schema

The generic API that the x86 (`ArchFragment/X86`) and RISC-V (`ArchFragment/RiscV`) examples
share, over the finite named layouts of `Machine/RegisterLayout`. Register-only: no memory, no
instruction fetch, no decoder.

`Arch M` has a fixed register schema (`Schema`: typed keys and their kinds), the whole
architectural state with the schema's cells embedded by a lens `fields`, typed instruction ids
`Inst`, a footprint of keys for each id, and a step of each id on the typed storage of its
footprint alone, with outcomes in `M`. From it, using only the published layout API:

* `A.fp i : Footprint A.schema.layout`, the instruction's footprint in the schema, and
  `A.localStep i`, its step on `Footprint.Local` (through `Schema.localEquiv`);
* `A.toLayoutFrag : LayoutFrag`, the architecture on its schema: every step framed by
  `Footprint.frame`; `A.regs` frames the schema into the whole state, and `A.sem i` is the
  whole-state step; `A.toFrag : Frag M`, with `A.schemaHom` from
  `LayoutFrag.toFrag.obj A.toLayoutFrag`;
* `A.single i : LayoutFrag`, one instruction on its footprint as a layout of its own
  (`Schema.sub`), and `A.singleHom i : A.single i ⟶ A.point i`, the promotion along
  `Schema.incl` (a `Rename.ofNames`) into the schema; `Arch/Thms.lean` proves
  `promote_single`: `(A.single i).promote (incl …) = A.point i`;
* `A.familyMap S`, `A.family S : OpFrag M`: the instructions of a family `S : Inst → Bool` as a
  partial map from ids to whole-state steps (`PMap`); other ids are unsupported opcodes;
* `A.onCarrier S G h : Frag M`: the instructions `S` on a common footprint `G` (any
  `Footprint` containing each of theirs, such as a join `fp i ⊔ fp j`), run through
  `Footprint.widen`, and `A.carrierHom : onCarrier S G h ⟶ restrict S`.

The laws (agreement with the typed-key framing, untouched registers, carrier independence,
family joins, promotion) are in `Arch/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

open CategoryTheory RegisterFragment RegisterLayout

/-- Write one key of a typed register file embedded in a state. -/
def writeKey {State Key : Type} [DecidableEq Key] {Val : Key → Type}
    (fields : RegisterFrame State (∀ k, Val k)) (s : State) (k : Key) (v : Val k) : State :=
  fields.put s (Function.update (fields.get s) k v)

/-- An architecture: a fixed register schema embedded in a state, typed instruction ids, and
for each a footprint and a step on the typed storage of that footprint alone. -/
structure Arch (M : Type → Type) where
  /-- The register schema. -/
  schema : Schema
  /-- The whole architectural state. -/
  State : Type
  /-- The schema's cells in the state, as a typed register file. -/
  fields : RegisterFrame State (∀ k, schema.Val k)
  /-- Typed instruction ids. -/
  Inst : Type
  /-- The keys each instruction reads or writes. -/
  footprint : Inst → schema.Key → Bool
  /-- The step of each instruction on its footprint. -/
  step : ∀ i, schema.Storage (footprint i) → M (schema.Storage (footprint i))

namespace Arch

variable {M : Type → Type} [Functor M] [LawfulFunctor M] (A : Arch M)

/-- The footprint of an instruction in the schema. -/
abbrev fp (i : A.Inst) : Footprint A.schema.layout := A.schema.fp (A.footprint i)

/-- The schema's registers in the whole state. -/
def regs : RegisterFrame A.State (RegisterSubset A.schema.V A.schema.layout) :=
  A.fields.comp (isoFrame A.schema.fileEquiv.symm)

/-- The step of an instruction on the registers of its footprint. -/
def localStep (i : A.Inst) :
    Footprint.Local A.schema.V (A.fp i) → M (Footprint.Local A.schema.V (A.fp i)) :=
  (isoFrame (A.schema.localEquiv (A.footprint i))).liftM (A.step i)

/-- The architecture on its schema: each step framed by its footprint. -/
def toLayoutFrag : LayoutFrag A.schema.Key M A.schema.V :=
  ⟨A.schema.layout, A.Inst, fun i => (Footprint.frame A.schema.V (A.fp i)).liftM (A.localStep i)⟩

/-- The step of an instruction on the whole state: every other register is untouched. -/
def sem (i : A.Inst) : A.State → M A.State := A.regs.liftM (A.toLayoutFrag.sem i)

/-- The architecture as a register fragment on the whole state. -/
def toFrag : Frag M := ⟨A.Inst, A.State, A.sem⟩

/-- The schema inside the whole state. -/
def schemaHom : LayoutFrag.toFragObj A.toLayoutFrag ⟶ A.toFrag :=
  ⟨fun i => i, A.regs, fun _ => rfl⟩

/-- One instruction on its footprint, as a layout of its own. -/
def single (i : A.Inst) : LayoutFrag A.schema.Key M A.schema.V :=
  ⟨A.schema.sub (A.footprint i), PUnit,
    fun _ => (isoFrame (A.schema.subEquiv (A.footprint i))).liftM (A.step i)⟩

/-- One instruction on the schema. -/
def point (i : A.Inst) : LayoutFrag A.schema.Key M A.schema.V :=
  ⟨A.schema.layout, PUnit, fun _ => A.toLayoutFrag.sem i⟩

/-- The instruction on its footprint, renamed into the schema. -/
def singleHom (i : A.Inst) : A.single i ⟶ A.point i where
  reindex _ := PUnit.unit
  rename := A.schema.incl (A.footprint i)
  sem_eq _ := (A.schema.incl_liftM (A.footprint i) (A.step i)).symm

/-- The instructions in the family `S`, as a partial map to whole-state steps. -/
def familyMap (S : A.Inst → Bool) : PMap A.Inst (A.State → M A.State) :=
  fun i => if S i then some (A.sem i) else none

/-- The instructions in the family `S`; the others are unsupported opcodes. -/
def family (S : A.Inst → Bool) : OpFrag M :=
  ⟨A.Inst, A.State, A.familyMap S⟩

/-- The instructions satisfying `S` on the whole state. -/
def restrict (S : A.Inst → Prop) : Frag M := ⟨{i // S i}, A.State, fun i => A.sem i.1⟩

/-- The instructions satisfying `S` on a common footprint `G` containing each of theirs. -/
def onCarrier (S : A.Inst → Prop) (G : Footprint A.schema.layout)
    (h : ∀ i, S i → A.fp i ≤ G) : Frag M :=
  ⟨{i // S i}, Footprint.Local A.schema.V G,
    fun i => (Footprint.widen A.schema.V (h i.1 i.2)).liftM (A.localStep i.1)⟩

/-- The common carrier, framed into the whole state. -/
def carrierHom (S : A.Inst → Prop) (G : Footprint A.schema.layout)
    (h : ∀ i, S i → A.fp i ≤ G) : A.onCarrier S G h ⟶ A.restrict S where
  reindex i := i
  frame := A.regs.comp (Footprint.frame A.schema.V G)
  sem_eq i := by
    show A.regs.liftM ((Footprint.frame _ (A.fp i.1)).liftM (A.localStep i.1)) =
      (A.regs.comp (Footprint.frame _ G)).liftM ((Footprint.widen _ (h i.1 i.2)).liftM _)
    rw [RegisterFrame.comp_liftM, ← RegisterFrame.comp_liftM (Footprint.frame _ G),
      Footprint.frame_comp_widen]

end Arch

end Silmaril.Machine.ArchFragment
