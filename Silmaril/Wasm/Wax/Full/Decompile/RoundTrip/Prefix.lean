module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm.Wax.Full

def renderedSingle : String :=
  "type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    7;\n}\n"

theorem decompileRender_single :
    (do
      let d ← Convert.decompile singleI32Const |>.mapError (fun _ => "decompile rejected")
      Render.render d) = .ok renderedSingle := by
  rfl

def parsedSingleShape : Module Loc → Bool
  | [⟨.type_ _, _⟩, ⟨.func f (some t) _ (_, [i]) attrs, _⟩] =>
      f.desc == "f_0" && t.desc == "t_0" &&
        (match i.desc with | .int "7" => true | _ => false) &&
        attrs.any fun a => a.name == "export"
  | _ => false

def parseRenderedSingle : Bool :=
  match Full.parseString renderedSingle with
  | .ok m => parsedSingleShape m
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
