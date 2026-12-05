-- Generated from the pinned complete ACL2 8.7 PML4 parent.
module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.OuterSource

open Translated

/-- The APP-VIEW split's test. -/
def appViewTest : Raw := .call ⟨"COMMON-LISP", "NOT"⟩
    (RawArgs.ofList [
      .call ⟨"X86ISA", "APP-VIEW"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "X86"⟩])])

/-- The APP-VIEW split's return arm. -/
def appViewReturn : Raw := .call ⟨"COMMON-LISP", "CONS"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"COMMON-LISP", "T"⟩),
      .call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .quote (.integer (0)),
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "X86"⟩,
              .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])])

/-- The walking arm: the generated lambda frames around the generated remainder. -/
def walking : Raw := .lambda Source.linearFormals
    (.lambda Source.baseFormals
      (.lambda Source.addressFormals
        (.lambda Source.entryFormals
          (.lambda Source.permissionUserFormals
            (.lambda Source.permissionWriteFormals
              (.lambda Source.permissionExecuteFormals
                (.lambda Source.markingFormals
                  (.lambda Source.mvFormals
                    (.lambda Source.faultFormals
                      (Source.remainder)
                      Source.faultActuals)
                    Source.mvActuals)
                  Source.markingActuals)
                Source.permissionExecuteActuals)
              Source.permissionWriteActuals)
            Source.permissionUserActuals)
          Source.entryActuals)
        Source.addressActuals)
      Source.baseActuals)
    Source.linearActuals

/-- The complete pinned parent body. -/
def body : Raw := .lambda Source.outerFormals (.ite appViewTest walking appViewReturn) Source.outerActuals

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.OuterSource
