module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Reloc.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the shared `compileWat` seam

`compileWat_of_parse_lower` unfolds production `Pipeline.compileWat {} .plain` once:
* the front end (`parseBytes`, then `specialize` on a module with no open conditions);
* the condition-free branch (`toWat`);
* `moduleOptions {} = {}`.

`openConds_of_sameUpToLoc` transports condition-freeness along `SameUpToLoc` with the existing
`occModule_reloc_eq_nil`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CompileWatSeam

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

theorem compileWat_of_parse_lower {s : String} {p : Module Loc} {L : Target.Text.Module}
    (hp : parseString s = .ok p) (hc : Pipeline.openConds p = [])
    (hl : Lower.lowerModule p = .ok L) :
    Pipeline.compileWat {} .plain s.toUTF8 = (Wat.renderModule .plain L).mapError .encode := by
  have hbytes : parseBytes s.toUTF8 = .ok p := hp
  unfold Pipeline.compileWat
  simp only [frontEnd, hbytes, specialize, Except.mapError, bind, Except.bind, hc,
    List.isEmpty_nil, ↓reduceIte]
  show Pipeline.toWat {} .plain p = _
  unfold Pipeline.toWat
  have hopts : Pipeline.moduleOptions {} = ({} : Lower.ModuleOptions) := rfl
  rw [hopts, hl]
  rfl

theorem openConds_of_sameUpToLoc {p m : Module Loc} (hs : SameUpToLoc p m)
    (hm : occModule m = []) : Pipeline.openConds p = [] := by
  rw [Pipeline.openConds, collect_eq_occModule]
  refine (occModule_reloc_eq_nil Loc.dummy p).mp ?_
  rw [(sameUpToLoc_iff Loc.dummy).mp hs]
  exact (occModule_reloc_eq_nil Loc.dummy m).mpr hm

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CompileWatSeam
