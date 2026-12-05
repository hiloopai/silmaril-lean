module

public import Silmaril.Compiler.Core.Verified.GlobalReader.Allocate.Defs
import Silmaril.Cerberus.Mem.InitializedInt.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Thms

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader.Allocate.Proofs
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit
open Silmaril.Compile.Core.Verified
open Mem.Concrete (LiveInt nextIntAddress)

variable {typed : TypedFile} {converter fn : Sym} {runtime : Program} {seed : Mem.Concrete.State} {env : Env}

theorem footprint (p : Prepared typed converter fn runtime seed env) :
    p.id = seed.nextId ∧ p.addr = nextIntAddress seed ∧ seed.allocations.lookup p.id = none ∧
      p.addr % 4 = 0 ∧ LiveInt p.created p.id p.addr := by
  obtain ⟨m, allocated, aligned, live⟩ := Mem.Concrete.InitializedInt.allocate
    (PureEval.tagsOf runtime seed) p.source.shape.ann.createType seed p.available.2.2.2.1 p.available.2.2.1
  change Mem.Concrete.allocateTyped (PureEval.tagsOf runtime seed) seed 4
    (intType p.source.shape.ann.createType) = _ at allocated
  rw [p.allocated] at allocated
  obtain ⟨ptr, state⟩ := Prod.mk.inj (Except.ok.inj allocated)
  obtain ⟨id, addr⟩ := Mem.Concrete.Pointer.allocated.inj ptr
  rw [id, addr, state]
  exact ⟨rfl, rfl, p.available.2.1, aligned, live⟩

private theorem observed (p : Prepared typed converter fn runtime seed env) :
    p.reader.inner.global.observed = observations p.createId p.storeId p.id p.addr p.source.shape.literal :=
  ((project_iff _ _ _ _).mp p.reader.inner.globalChecked).2

theorem pointer (p : Prepared typed converter fn runtime seed env) : p.reader.pointer = .allocated p.id p.addr := by
  have resolved := ((BodyRead.read_pointer_iff _ _ _ _).mp p.reader.inner.checked).2.2
  have nonneg : 0 ≤ p.id := by rw [(footprint p).1]; exact p.available.1
  unfold BodyRead.Wrapper.Prepared.pointer
  rw [resolved]
  simp [BodyRead.fields, Projected.pointer, observed p, observations, Int.toNat_of_nonneg nonneg]

theorem literal (p : Prepared typed converter fn runtime seed env) :
    p.reader.inner.global.sourceDecl.shape.literal = p.source.shape.literal := by
  have result := p.reader.inner.global.checked.2.2.2.2.2
  rw [observed p] at result
  exact (Option.some.inj result).symm

theorem initialized (p : Prepared typed converter fn runtime seed env) :
    Mem.Concrete.InitializedInt.Holds p.initialized p.id p.addr p.reader.inner.global.sourceDecl.shape.literal := by
  rw [literal p]
  exact Mem.Concrete.InitializedInt.of_store (footprint p).2.2.2.1 (footprint p).2.2.2.2 p.bounded p.stored

theorem conversion (p : Prepared typed converter fn runtime seed env) (labels : Labels) (k : List Frame) :
    PureEval.Reaches runtime labels
      ⟨.pureExpr (.mk p.source.shape.ann.convert () (.call (.sym p.source.shape.converter) p.conversionArgs))
        p.conversionEnv, k, p.created⟩
      ⟨.value p.specified, k, p.created⟩ := by
  have valid := ((select_iff _ _ _).mp p.selected).2.1
  simp only [Silmaril.Cerberus.Bmc.GlobalScalarInit.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, _, _, key, _, _⟩ := valid.1
  apply ConvInt.specifiedInt_reaches (tyAnn := p.source.shape.ann.convertType) k p.created
    p.checkedInitializer (Mem.Concrete.InitializedInt.bounds _) p.bounded
  refine .cons .val (.cons (.sym ?_) .nil)
  let allocated := extendEnv [(p.source.shape.pointer, .object (.pointer (.allocated p.id p.addr)))] env
  change Finmap.lookup (MapKey.key p.source.shape.argument) (allocated.insert p.source.shape.value p.specified) = _
  rw [show MapKey.key p.source.shape.argument = MapKey.key p.source.shape.value from key]
  exact Map.lookup_insert _ _ _

end Silmaril.Compiler.Core.Verified.GlobalReader.Allocate.Proofs
