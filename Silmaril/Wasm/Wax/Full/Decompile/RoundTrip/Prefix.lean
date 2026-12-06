module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm.Wax.Full

def renderedSingle : String :=
  "type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    7;\n}\n"

def decompileRenderSingle : Bool :=
  match Convert.decompile singleI32Const with
  | .error _ => false
  | .ok d => match Render.render d with
    | .error _ => false
    | .ok s => s == renderedSingle

def parsedSingleShape : Module Loc → Bool
  | [⟨.type_ _, _⟩, ⟨.func f (some t) _ (_, [i]) attrs, _⟩] =>
      f.desc == "f_0" && t.desc == "t_0" &&
        (match i.desc with | .int "7" => true | _ => false) &&
        attrs.any fun a => a.name == "export"
  | _ => false

def parseRenderedSingle : Bool :=
  match Convert.decompile singleI32Const with
  | .error _ => false
  | .ok d => match Render.render d with
    | .error _ => false
    | .ok s => match Full.parseString s with
      | .ok m => parsedSingleShape m
      | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
