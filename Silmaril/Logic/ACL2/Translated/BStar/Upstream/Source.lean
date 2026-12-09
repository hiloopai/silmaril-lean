-- Generated from ACL2 8.7's translation of tests/logic/acl2/bstar-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.BStar.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.BStar.Upstream.Source

open Translated Standard

def bindFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
/-- ACL2's translated body. -/
def bindBody : Raw := .lambda [⟨"ACL2", "Z"⟩, ⟨"ACL2", "Y"⟩, ⟨"ACL2", "X"⟩]
    (.lambda [⟨"ACL2", "W"⟩, ⟨"ACL2", "Y"⟩]
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "W"⟩,
          .var ⟨"ACL2", "Y"⟩]))
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "Z"⟩,
            .var ⟨"ACL2", "X"⟩]),
        .var ⟨"ACL2", "Y"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "BINARY-+"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .var ⟨"ACL2", "Y"⟩]),
      .var ⟨"ACL2", "Y"⟩,
      .var ⟨"ACL2", "X"⟩])
/-- The submitted b* form, with leaves found verbatim in the translated body. -/
def bindForm : BStar.Form := ⟨[
    .bind ⟨"ACL2", "Z"⟩ (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .var ⟨"ACL2", "Y"⟩])),
    .bind ⟨"ACL2", "W"⟩ (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Z"⟩,
        .var ⟨"ACL2", "X"⟩]))],
  (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "W"⟩,
        .var ⟨"ACL2", "Y"⟩]))⟩

def whenReturnFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
/-- ACL2's translated body. -/
def whenReturnBody : Raw := .lambda [⟨"ACL2", "Z"⟩, ⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "Y"⟩,
          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))
      (.var ⟨"ACL2", "Z"⟩)
      (.lambda [⟨"ACL2", "W"⟩, ⟨"ACL2", "X"⟩]
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "W"⟩,
            .var ⟨"ACL2", "X"⟩]))
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "Z"⟩,
              .var ⟨"ACL2", "Y"⟩]),
          .var ⟨"ACL2", "X"⟩])))
    (RawArgs.ofList [
      .call ⟨"ACL2", "BINARY-+"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (4))]),
      .var ⟨"ACL2", "X"⟩,
      .var ⟨"ACL2", "Y"⟩])
/-- The submitted b* form, with leaves found verbatim in the translated body. -/
def whenReturnForm : BStar.Form := ⟨[
    .bind ⟨"ACL2", "Z"⟩ (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (4))])),
    .when (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Y"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])) (.var ⟨"ACL2", "Z"⟩),
    .bind ⟨"ACL2", "W"⟩ (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Z"⟩,
        .var ⟨"ACL2", "Y"⟩]))],
  (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "W"⟩,
        .var ⟨"ACL2", "X"⟩]))⟩

def shadowFormals : List Name := [⟨"ACL2", "X"⟩]
/-- ACL2's translated body. -/
def shadowBody : Raw := .lambda [⟨"ACL2", "X"⟩]
    (.lambda [⟨"ACL2", "X"⟩]
      (.var ⟨"ACL2", "X"⟩)
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩,
            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])
/-- The submitted b* form, with leaves found verbatim in the translated body. -/
def shadowForm : BStar.Form := ⟨[
    .bind ⟨"ACL2", "X"⟩ (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])),
    .bind ⟨"ACL2", "X"⟩ (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))],
  (.var ⟨"ACL2", "X"⟩)⟩

/-- ACL2's own evaluation of the admitted definitions. -/
def observations : List (String × List Object × Object) := [
  ("bind", [Object.integer (3), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"ACL2", "A"⟩).get (by decide))]], Object.ofList [Object.cons (Object.integer (3)) (Object.integer (3)), Object.symbol ((Symbol.ofName? ⟨"ACL2", "A"⟩).get (by decide))]),
  ("whenReturn", [Object.integer (3), Object.nil], Object.integer (7)),
  ("whenReturn", [Object.integer (3), Object.ofList [Object.nil]], Object.cons (Object.ofList [Object.integer (7), Object.nil]) (Object.integer (3))),
  ("shadow", [Object.symbol ((Symbol.ofName? ⟨"ACL2", "A"⟩).get (by decide))], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"ACL2", "A"⟩).get (by decide))]]),
  ("shadow", [Object.cons (Object.integer (1)) (Object.integer (2))], Object.ofList [Object.ofList [Object.cons (Object.integer (1)) (Object.integer (2))]])]

end Silmaril.Logic.ACL2.Translated.BStar.Upstream.Source
