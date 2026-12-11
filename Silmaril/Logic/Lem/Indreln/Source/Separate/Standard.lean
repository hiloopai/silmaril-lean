module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Link
public import Silmaril.Logic.Lem.Standard.Carriers

/-! # Allocate the types of separate witness groups from original sources -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate

open Elaboration (Check Key reject)
open Standard

structure Prepared (t : Surface.Target) where
  standard : Standard.Prepared t
  family : Family
  supply : Mapped.Supply standard.types
  codec : family.Codec standard.types

/-- The ordinary datatype pass visits dependencies and nested modules
in order. Its observer sees each proposal in the preceding lexical scope.
No synthetic declaration, file or annotation is submitted to the linker. -/
def prepare (t : Surface.Target) (fs : List Surface.File) (path : Key)
    (hints : Surface.Rule → Option Surface.Ty) (profile : Profile t) : Check (Prepared t) :=
  match backend? t with
  | none => reject default "expected a HOL or Isabelle target"
  | some backend =>
    let size := WordSelection.mk (wordSize fs) profile.words?
    let hs := fixed ++ (widthHeads size ++ reservedHeads fs)
    (Elaboration.validateInputs fs).bind fun _ => (Datatype.Adapter.initialEnv builtins initialEnv).bind fun E =>
      let init : Datatype.Adapter.Protected (base size) hs :=
        ⟨.empty _ {E with heads := hs ++ E.heads} builtins, fun _ h => List.mem_append_left _ h, fun _ _ => rfl⟩
      let scan := Datatype.Adapter.Scan.observe (observe t path hints)
      (Datatype.Adapter.scanFiles scan t builtins fs.length (init, {}) [] fs).bind fun (plan, outline) =>
      (outline.family path).bind fun f =>
      match f.layouts? with
      | none => reject default "uninhabited separate witness layout"
      | some ls =>
        let all := ls ++ outline.other
        (allocate all plan).bind fun a =>
          let p := finish profile none none backend all size (reservedHeads fs) a
          match p.predicates?, p.results? with
          | some Q, some R =>
            let supply : Mapped.Supply p.types := ⟨Q, p.layouts, p.witnessFields, p.witnesses, R⟩
            match f.codec? supply with
            | some C => .ok ⟨p, f, supply, C⟩
            | none => reject default "unsupported separate witness carrier"
          | _, _ => reject default "missing predicate model or result codec"

end Silmaril.Logic.Lem.Indreln.Source.Separate
