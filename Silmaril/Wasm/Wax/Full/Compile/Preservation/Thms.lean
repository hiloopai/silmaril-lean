module

public import Silmaril.Wasm.Wax.Full.Compile.Preservation.Defs
public import Silmaril.Wasm.Binaryen.Behaviour
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation.Expansion
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation.Guard
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation.Pipeline

public section

/-! # Common expansion for the production plain WAT and binary backends

The common input is the lowered text module. Expansion replaces character and
string instructions by their supplied instruction sequences. The shape check
does not establish that lowering selected the intended string type or width.

These are results about accepted inputs. Plain rendering can still fail after
successful binary compilation. No result here assumes or proves that a parser
or external assembler accepts the rendered string, that production bytes belong
to the independent Core binary grammar, or that decompilation is complete.
-/

namespace Silmaril.Wasm.Wax.Full.Preservation

open Pipeline SugarExpand Bridge Binary.Decode

/-- Expansion produces a checked fixed point even on unchecked input. Moving it
ahead of the backends requires the original check in the theorems below. -/
theorem expandChecked_expand (m : Target.Text.Module) :
    expandChecked (expand m) = .ok (expand m) :=
  Proofs.Wasm.Wax.Full.Compile.Preservation.expandChecked_expand m

/-- Well-shaped expansions cannot expose a conditional hidden from the WAT walk. -/
theorem guard_expand {m : Target.Text.Module} (h : check m = .ok ()) :
    (expand m).fields.any Wat.hasIfAnnotation = m.fields.any Wat.hasIfAnnotation :=
  Proofs.Wasm.Wax.Full.Compile.Preservation.guard_expand h

/-- Exact equality of the renderer results, including errors and layout. -/
theorem render_expand {t : Target.Text.Module} (h : check t = .ok ()) :
    Wat.renderModule .plain (expand t) = Wat.renderModule .plain t :=
  Proofs.Wasm.Wax.Full.Compile.Preservation.render_expand h

/-- Exact equality for every resolver option, including payload, metadata and
encoding. In particular validation, Core projection and writing bytes from a
successful output all receive identical inputs. -/
theorem resolve_expand (opts : Resolve.Options) {m : Target.Text.Module} (h : check m = .ok ()) :
    Resolve.module_ opts (expand m) = Resolve.module_ opts m :=
  Proofs.Wasm.Wax.Full.Compile.Preservation.resolve_expand opts h


/-- Plain WAT acceptance factors through the checked expansion independently of
binary acceptance. Open conditionals are impossible on a successful plain run. -/
theorem compileWat_plain_iff {opts : Options} {src : ByteArray} {s : String} :
    compileWat opts .plain src = .ok s ↔
      ∃ p t, frontEnd opts src = .ok p ∧ openConds p = [] ∧
        Lower.lowerModule p (moduleOptions opts) = .ok t ∧ check t = .ok () ∧
        Wat.renderModule .plain (expand t) = .ok s :=
  Proofs.Wasm.Wax.Full.Compile.Preservation.compileWat_plain_iff

/-- The ordinary writer on the Core domain. The Wax reader recovers the exact
payload and hence the very same Core module and layout under its readback
conditions. There is no checked-encoder or decoder-success premise. -/
theorem outputBytes_core {o : Target.Output} {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) (hc : inCoreModule o.payload = true) :
    ∃ m l, toCoreModule o.payload = .ok (m, l) ∧ toTargetModule m l = .ok o.payload ∧
      (ReaderDomain o → ∃ d, decodeModule b = .ok d ∧ d.output.payload = o.payload ∧
        toCoreModule d.output.payload = .ok (m, l) ∧
        d.outside = [] ∧ d.normalized = [] ∧ d.extras = []) :=
  Proofs.Wasm.Wax.Full.Compile.Preservation.outputBytes_core hb hc

/-- Every successful production binary run identifies a single lowered module.
Its expansion gives both the exact plain WAT result and the same validated output
that produced the bytes. Core representability and Wax readback are separate
consequences with their own hypotheses. -/
theorem compile_commutes {opts : Options} {src b : ByteArray}
    (h : compile opts src = .ok b) :
    ∃ p t o, frontEnd opts src = .ok p ∧ openConds p = [] ∧
      Lower.lowerModule p (moduleOptions opts) = .ok t ∧ check t = .ok () ∧
      compileWat opts .plain src = (Wat.renderModule .plain (expand t)).mapError Pipeline.Error.encode ∧
      Resolve.module_ (resolveOptions opts) t = .ok o ∧
      Resolve.module_ (resolveOptions opts) (expand t) = .ok o ∧
      Validate.checkModule o.payload (Lower.customDescriptorsOn p (moduleOptions opts)) = .ok ∧
      Binary.outputBytes o = .ok b ∧
      (inCoreModule o.payload = true →
        ∃ m l, toCoreModule o.payload = .ok (m, l) ∧ toTargetModule m l = .ok o.payload ∧
          (ReaderDomain o → ∃ d, decodeModule b = .ok d ∧ d.output.payload = o.payload ∧
            toCoreModule d.output.payload = .ok (m, l) ∧
            d.outside = [] ∧ d.normalized = [] ∧ d.extras = [])) :=
  Proofs.Wasm.Wax.Full.Compile.Preservation.compile_commutes h

open Execution.Core Numerics in
/-- Core observations of production bytes through the Wax reader and bridge.
Use the same numerical profile, host, initial store and imported addresses on
both sides. Instantiation is compared at each configuration and successful startup
at each resulting store and instance. Named export calls share state. Their traces
include traps, exceptions and divergence. No determinism, valid-store premise or
successful invocation is required for equality of these relations. -/
theorem outputBytes_observations {o : Target.Output} {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) (hc : inCoreModule o.payload = true)
    (r : ReaderDomain o) :
    ∃ m l d m', toCoreModule o.payload = .ok (m, l) ∧ decodeModule b = .ok d ∧
      toCoreModule d.output.payload = .ok (m', l) ∧ m' = m ∧
      ∀ {H : Type} (P : Profile) (host : HostSemantics H) (s : Store H) (imports : List ExternAddr),
        (∀ c, Instantiate P host s m imports c ↔ Instantiate P host s m' imports c) ∧
        (∀ s' mi, Binaryen.Ready P host s m imports s' mi ↔ Binaryen.Ready P host s m' imports s' mi) ∧
        ∀ calls, Binaryen.moduleObs P host s imports m calls =
          Binaryen.moduleObs P host s imports m' calls := by
  obtain ⟨m, l, hm, _, hr⟩ := outputBytes_core hb hc
  obtain ⟨d, hd, _, hp, _⟩ := hr r
  exact ⟨m, l, d, m, hm, hd, hp, rfl, fun _ _ _ _ => ⟨fun _ => .rfl, fun _ _ => .rfl, fun _ => rfl⟩⟩

end Silmaril.Wasm.Wax.Full.Preservation
