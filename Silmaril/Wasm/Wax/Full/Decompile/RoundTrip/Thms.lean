module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full

theorem singleI32Const_inhabited : SingleI32Const singleI32Const := rfl

theorem sourcePrefix_of_stages (m : Wasm.Module) (d : Module Loc) (s : String) (p : Module Loc)
    (hd : Convert.decompile m = .ok d) (hr : Render.render d = .ok s)
    (hp : Full.parseString s = .ok p) :
    sourcePrefix m = .ok p := by
  have hd' : (Convert.decompile m).mapError (fun _ => "decompile rejected the module") = .ok d := by
    rw [hd]
    rfl
  have hr' : (Render.render d).mapError (fun _ => "render rejected the AST") = .ok s := by
    rw [hr]
    rfl
  have hp' : (Full.parseString s).mapError (fun _ => "the full parser rejected rendered Wax") = .ok p := by
    rw [hp]
    rfl
  unfold sourcePrefix
  simp only [hd']
  change (do
    let s ← (Render.render d).mapError (fun _ => "render rejected the AST")
    (Full.parseString s).mapError (fun _ => "the full parser rejected rendered Wax")) = .ok p
  rw [hr']
  simp only [Except.bind]
  rw [hp']

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
