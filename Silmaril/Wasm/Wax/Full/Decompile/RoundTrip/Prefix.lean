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
  | [⟨.type_ [⟨(tn, st), _⟩], _⟩, ⟨.func f (some t) (some sign) (_, [i]) attrs, _⟩] =>
      let typeOk := tn.desc == "t_0" && st.final && st.supertype.isNone &&
        st.descriptor.isNone && st.describes.isNone &&
        (match st.typ with
        | .func ⟨[], [.i32]⟩ => true
        | _ => false)
      let sigOk := sign.params.isEmpty && sign.results == [.i32]
      let bodyOk := match i.desc with | .int "7" => true | _ => false
      let exportOk := attrs.any fun a =>
        a.name == "export" && a.guard.isNone &&
          (match a.value with
          | some (.mk (.string _ bytes) _ _) => bytes == "run".toUTF8.toList
          | _ => false)
      f.desc == "f_0" && t.desc == "t_0" && typeOk && sigOk && bodyOk && exportOk
  | _ => false

def parseRenderedSingle : Bool :=
  match Convert.decompile singleI32Const with
  | .error _ => false
  | .ok d => match Render.render d with
    | .error _ => false
    | .ok s => match Full.parseString s with
      | .ok m => parsedSingleShape m
      | .error _ => false

def parseFixedSingle : Bool :=
  match Full.parseString renderedSingle with
  | .ok m => parsedSingleShape m
  | .error _ => false

theorem parseFixedSingle_ok : parseFixedSingle = true := by
  decide

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
