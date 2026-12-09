module

public import Silmaril.Compiler.Core.Verified.GlobalReader.Initialized.Thms

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader.Allocate
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit Bmc.Preexec
open Silmaril.Compile.Core.Verified
open Mem.Concrete (IntRange nextIntAddress allocateTyped storeTyped Pointer)

/-- Address and provenance are the concrete allocation result, not inputs from
an upstream execution. The action IDs are independent names for the three sites. -/
def observations (createId storeId : ActionId) (id addr value : Int) : Observations :=
  ⟨createId, storeId, id.toNat, ⟨addr⟩, 4, 4, -2147483648, 2147483647, some value⟩

/-- The newly allocated interval is below every existing object. This check
says nothing about disjointness among the preexisting allocations. -/
def Clear (seed : Mem.Concrete.State) : Prop :=
  ∀ a ∈ seed.allocations.entries, nextIntAddress seed + 4 ≤ a.2.base

instance (seed : Mem.Concrete.State) : Decidable (Clear seed) :=
  Multiset.decidableForallMultiset

/-- The local cursor can allocate an aligned int and its ID and address range
are available. This is not a global allocator invariant. -/
def Available (seed : Mem.Concrete.State) : Prop :=
  0 ≤ seed.nextId ∧ seed.allocations.lookup seed.nextId = none ∧
    seed.nextId ∉ seed.dead ∧ 0 < nextIntAddress seed ∧ Clear seed

instance (seed : Mem.Concrete.State) : Decidable (Available seed) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

structure Prepared (typed : TypedFile) (converter fn : Sym) (runtime : Program)
    (seed : Mem.Concrete.State) (ambient : Env) where
  source : Selected
  selected : select typed converter = some source
  available : Available seed
  bounded : IntRange source.shape.literal
  id : Int
  addr : Int
  created : Mem.Concrete.State
  allocated : allocateTyped (PureEval.tagsOf runtime seed) seed 4 (intType source.shape.ann.createType) =
    .ok (.allocated id addr, created)
  initialized : Mem.Concrete.State
  stored : storeTyped (PureEval.tagsOf runtime created) created (intType source.shape.ann.storeType)
    (.allocated id addr) (.integer (.signed .int) source.shape.literal) = .ok ((addr, 4), initialized)
  createId : ActionId
  storeId : ActionId
  reader : BodyRead.Wrapper.Prepared typed converter fn (observations createId storeId id addr source.shape.literal) ambient
  checkedInitializer : ConvInt.isConvLoadedInt runtime source.shape.converter = true
  checkedReader : ConvInt.isConvLoadedInt runtime reader.shape.control.converter = true

variable {typed : TypedFile} {converter fn : Sym} {runtime : Program}
  {seed : Mem.Concrete.State} {ambient : Env}

/-- Pure arguments of the selected initializer's conversion, with only the
pure-expression type payload erased for Core dynamics. -/
def Prepared.conversionArgs (p : Prepared typed converter fn runtime seed ambient) : List PE :=
  let s := p.source.shape
  [.mk s.ann.convertExpr () (.val (.ctype (intType s.ann.convertType))),
    .mk s.ann.argument () (.sym s.argument)]

def Prepared.specified (p : Prepared typed converter fn runtime seed ambient) : Val :=
  .loaded (.specified (.integer p.source.shape.literal))

/-- The local operand environment once the create and literal results are bound. -/
def Prepared.conversionEnv (p : Prepared typed converter fn runtime seed ambient) : Env :=
  extendEnv [(p.source.shape.value, p.specified)]
    (extendEnv [(p.source.shape.pointer, .object (.pointer (.allocated p.id p.addr)))] ambient)

/-- Run the two concrete typed memory operations and prepare the selected reader
using their allocation identity and address. The checked in-range converter
supports the literal result; this does not interpret the full initializer. -/
def prepare (typed : TypedFile) (converter fn : Sym) (runtime : Program)
    (seed : Mem.Concrete.State) (ambient : Env) (createId storeId readId : ActionId) :
    Option (Prepared typed converter fn runtime seed ambient) :=
  match selected : select typed converter with
  | none => none
  | some source => do
    if available : Available seed then
      if bounded : -2147483648 ≤ source.shape.literal ∧ source.shape.literal ≤ 2147483647 then
        match a : allocateTyped (PureEval.tagsOf runtime seed) seed 4 (intType source.shape.ann.createType) with
        | .ok (.allocated id addr, created) =>
          match w : storeTyped (PureEval.tagsOf runtime created) created (intType source.shape.ann.storeType)
              (.allocated id addr) (.integer (.signed .int) source.shape.literal) with
          | .ok ((base, size), initialized) =>
            if footprint : base = addr ∧ size = 4 then
              let reader ← BodyRead.Wrapper.prepare typed converter fn
                (observations createId storeId id addr source.shape.literal) readId ambient
              if checked : ConvInt.isConvLoadedInt runtime source.shape.converter = true ∧
                  ConvInt.isConvLoadedInt runtime reader.shape.control.converter = true then
                some ⟨source, selected, available, bounded, id, addr, created, a, initialized,
                  by simpa [footprint.1, footprint.2] using w, createId, storeId, reader, checked.1, checked.2⟩
              else none
            else none
          | .error _ => none
        | _ => none
      else none
    else none

end Silmaril.Compiler.Core.Verified.GlobalReader.Allocate
