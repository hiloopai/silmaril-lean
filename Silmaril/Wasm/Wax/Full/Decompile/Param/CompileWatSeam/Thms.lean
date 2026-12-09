module

public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCompileWatSeam

/-! # The shared seam into production `compileWat`

* **The seam** (`compileWat_mode_of_parse_lower`): production `Pipeline.compileWat {} mode` on
  the bytes of `s` is Wax's `Wat.renderModule mode L`, with its error mapped by `.encode`. It
  needs three facts:
  - `parseString s = .ok p`;
  - `p` has no open conditions;
  - `Lower.lowerModule p = .ok L`.

  This is the one place the pipeline is unfolded. The operator-tree and constant-tree endpoints
  both go through it.
* **Condition-freeness up to locations** (`openConds_of_sameUpToLoc`): a module equal up to
  locations to a condition-free module has no open conditions.

Nothing here proves a parse or a lowering: both are hypotheses of the seam.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- **The `compileWat` seam**: parse, no open conditions, lowering ⇒ Wax's WAT rendering. -/
theorem compileWat_mode_of_parse_lower (mode : Wat.Mode) {s : String} {p : Module Loc}
    {L : Target.Text.Module} (hp : parseString s = .ok p) (hc : Pipeline.openConds p = [])
    (hl : Lower.lowerModule p = .ok L) :
    Pipeline.compileWat {} mode s.toUTF8 = (Wat.renderModule mode L).mapError .encode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.compileWat_mode_of_parse_lower mode hp hc hl

/-- Specialization to plain WAT. -/
theorem compileWat_of_parse_lower {s : String} {p : Module Loc} {L : Target.Text.Module}
    (hp : parseString s = .ok p) (hc : Pipeline.openConds p = [])
    (hl : Lower.lowerModule p = .ok L) :
    Pipeline.compileWat {} .plain s.toUTF8 = (Wat.renderModule .plain L).mapError .encode :=
  compileWat_mode_of_parse_lower .plain hp hc hl

/-- Transfer successful plain rendering to Wax mode, including named-module layout.
Plain preprocessing must fix the module and its fields must print identically in both modes. -/
theorem renderModule_wax_of_plain {m : Target.Text.Module} {s : String}
    (hpre : (do Aliases.expand (Resolve.declareRefs (← SugarExpand.expandChecked m))) = .ok m)
    (hf : ∀ d f, f ∈ m.fields → Wat.fieldLines .wax d f = Wat.fieldLines .plain d f)
    (hp : Wat.renderModule .plain m = .ok s) : Wat.renderModule .wax m = .ok s :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.renderModule_wax_of_plain hpre hf hp

/-- Condition-freeness transports along equality up to locations. -/
theorem openConds_of_sameUpToLoc {p m : Module Loc} (hs : SameUpToLoc p m)
    (hm : occModule m = []) : Pipeline.openConds p = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.openConds_of_sameUpToLoc hs hm

end Silmaril.Wasm.Wax.Full.Decompile.Param
