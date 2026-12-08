module

public import Silmaril.Machine.ArchFragment.Frames.Thms
public import Silmaril.Machine.RegisterFragment.Thms
public import Silmaril.Machine.RegisterFragment.Join.Thms
public import Mathlib.Order.Basic

/-!
# Architecture fragments: typed instruction ids on typed register footprints

The generic API that the x86 (`ArchFragment/X86`) and RISC-V (`ArchFragment/RiscV`) examples
share. Register-only: no memory, no instruction fetch, no decoder.

## Layouts (the adapter for a later `RegisterLayout`)

A `Layout` is what an architecture needs from a register layout:

* `State`, the whole register state of the architecture;
* `Fp`, footprints, ordered by `≤` (one lattice element per register group);
* `Local F`, typed storage for exactly the registers of the footprint `F`;
* `frame F : RegisterFrame State (Local F)`, the registers of `F` in the whole state;
* `widen h : RegisterFrame (Local G) (Local F)` for `h : F ≤ G`: a smaller footprint inside a
  larger one, the common carrier of several instructions;
* `frame_comp_widen`: framing through a larger footprint is framing directly.

`Layout` is an interface. `Layout.ofSchema` is the one instance here: a fixed backing schema,
a dependent register file `∀ k, Val k` over typed keys, embedded in the state by a lens
`fields`. A footprint is a Boolean predicate on keys (`Key → Bool`, with the pointwise order
and join of Mathlib), and its storage is Mathlib's subtype file. Every value kind is fixed by
the schema, so two footprints agree on the kind of every shared key by construction, and their
join is again a footprint of the same schema. A typed `RegisterLayout` (a finite map of names
to kinds) should instantiate `Layout` with the same coherence; nothing else here depends on
`ofSchema`.

Aliases are not keys. An overlapping view (EAX in RAX, XMM and YMM in ZMM) is a function of
one key's value; it never has storage of its own, so distinct keys are independent storage and
`RegisterFrame.subset` is a split of the whole file.

## Architectures

`Arch M` has typed instruction ids `Inst`, a footprint for each id, and a step of each id on
the storage of its footprint alone, with outcomes in `M`. From it:

* `Arch.sem i`: the step framed into the whole state (`RegisterFrame.liftM`);
* `Arch.toFrag : Frag M`, the architecture as a register fragment;
* `Arch.single i : Frag M`, the one instruction on its footprint, and
  `Arch.singleHom i : single i ⟶ point i`, its framing into the whole state;
* `Arch.familyMap S`, `Arch.family S : OpFrag M`: the instructions of a family `S : Inst → Bool`,
  as a partial map from ids to whole-state steps (`PMap`); other ids are unsupported opcodes;
* `Arch.onCarrier S G h : Frag M`: the instructions `S` on a common footprint `G` that contains
  each of their footprints, and `Arch.carrierHom : onCarrier S G h ⟶ restrict S`.

The laws (family joins, untouched preservation, carrier independence) are in
`Layout/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

open CategoryTheory RegisterFragment

/-- What an architecture needs from a register layout: footprints, their storage, frames into
the whole state, and coherent widening to a larger footprint. -/
structure Layout where
  /-- The whole register state. -/
  State : Type
  /-- Footprints. -/
  Fp : Type
  /-- The order of footprints. -/
  [le : LE Fp]
  /-- Storage for exactly the registers of a footprint. -/
  Local : Fp → Type
  /-- The registers of a footprint in the whole state. -/
  frame : ∀ F, RegisterFrame State (Local F)
  /-- A footprint inside a larger one. -/
  widen : ∀ {F G : Fp}, F ≤ G → RegisterFrame (Local G) (Local F)
  /-- Framing through a larger footprint is framing directly. -/
  frame_comp_widen : ∀ {F G : Fp} (h : F ≤ G), (frame G).comp (widen h) = frame F

attribute [instance] Layout.le

/-- The storage of the keys a footprint names, in a dependent register file. -/
abbrev Storage {Key : Type} (Val : Key → Type) (F : Key → Bool) : Type :=
  ∀ k : {k // F k = true}, Val k.1

/-- The layout of a fixed backing schema: a dependent register file `∀ k, Val k` over typed keys,
embedded in the whole state by `fields`. Footprints are predicates on keys. -/
def Layout.ofSchema {State Key : Type} (Val : Key → Type)
    (fields : RegisterFrame State (∀ k, Val k)) :
    Layout where
  State := State
  Fp := Key → Bool
  Local := Storage Val
  frame F := fields.comp (RegisterFrame.subset Val fun k => F k = true)
  widen {F G} h := RegisterFrame.widen Val fun k hk =>
    Bool.le_iff_imp.mp ((h : ∀ k, F k ≤ G k) k) hk
  frame_comp_widen h := by
    rw [RegisterFrame.comp_assoc, RegisterFrame.subset_comp_widen]

/-- Write one key of a backing schema in the whole state. -/
def writeKey {State Key : Type} [DecidableEq Key] {Val : Key → Type}
    (fields : RegisterFrame State (∀ k, Val k)) (s : State) (k : Key) (v : Val k) : State :=
  fields.put s (Function.update (fields.get s) k v)

/-- An architecture: typed instruction ids, each with a footprint of a layout and a step on the
storage of that footprint alone. -/
structure Arch (M : Type → Type) where
  /-- The register layout. -/
  layout : Layout
  /-- Typed instruction ids. -/
  Inst : Type
  /-- The registers each instruction reads or writes. -/
  footprint : Inst → layout.Fp
  /-- The step of each instruction on its footprint. -/
  step : ∀ i, layout.Local (footprint i) → M (layout.Local (footprint i))

namespace Arch

variable {M : Type → Type} [Functor M] [LawfulFunctor M] (A : Arch M)

/-- The step of an instruction on the whole state: every other register is untouched. -/
def sem (i : A.Inst) : A.layout.State → M A.layout.State :=
  (A.layout.frame (A.footprint i)).liftM (A.step i)

/-- The architecture as a register fragment. -/
def toFrag : Frag M := ⟨A.Inst, A.layout.State, A.sem⟩

/-- One instruction on its footprint alone. -/
def single (i : A.Inst) : Frag M := ⟨PUnit, A.layout.Local (A.footprint i), fun _ => A.step i⟩

/-- One instruction on the whole state. -/
def point (i : A.Inst) : Frag M := ⟨PUnit, A.layout.State, fun _ => A.sem i⟩

/-- The instruction on its footprint, framed into the whole state. -/
def singleHom (i : A.Inst) : A.single i ⟶ A.point i :=
  ⟨fun _ => PUnit.unit, A.layout.frame (A.footprint i), fun _ => rfl⟩

/-- The instructions in the family `S`, as a partial map to whole-state steps. -/
def familyMap (S : A.Inst → Bool) : PMap A.Inst (A.layout.State → M A.layout.State) :=
  fun i => if S i then some (A.sem i) else none

/-- The instructions in the family `S`; the others are unsupported opcodes. -/
def family (S : A.Inst → Bool) : OpFrag M :=
  ⟨A.Inst, A.layout.State, A.familyMap S⟩

/-- The instructions satisfying `S` on the whole state. -/
def restrict (S : A.Inst → Prop) : Frag M := ⟨{i // S i}, A.layout.State, fun i => A.sem i.1⟩

/-- The instructions satisfying `S` on a common footprint `G` containing each of theirs. -/
def onCarrier (S : A.Inst → Prop) (G : A.layout.Fp) (h : ∀ i, S i → A.footprint i ≤ G) :
    Frag M :=
  ⟨{i // S i}, A.layout.Local G, fun i => (A.layout.widen (h i.1 i.2)).liftM (A.step i.1)⟩

/-- The common carrier, framed into the whole state. -/
def carrierHom (S : A.Inst → Prop) (G : A.layout.Fp) (h : ∀ i, S i → A.footprint i ≤ G) :
    A.onCarrier S G h ⟶ A.restrict S where
  reindex i := i
  frame := A.layout.frame G
  sem_eq i := by
    show A.sem i.1 = _
    rw [sem, ← A.layout.frame_comp_widen (h i.1 i.2), RegisterFrame.comp_liftM]
    rfl

end Arch

end Silmaril.Machine.ArchFragment
