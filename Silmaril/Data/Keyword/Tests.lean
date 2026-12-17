module

public import Silmaril.Data.Keyword.Thms

/-! Kernel-checked examples for keyword ranks and maps. -/

namespace Silmaril.Data.Keyword.Tests

open Silmaril.Data.Keyword

inductive SqlTok where
  | from
  | select
  deriving DecidableEq, Repr

def sqlTok : KeywordMap SqlTok := keywordMapAsciiFold! (α := SqlTok) [
  ("SELECT", .select),
  ("FROM", .from)]

example : sqlTok.lookupString "SELECT" = some .select := by decide +kernel
example : sqlTok.lookupString "select" = some .select := by decide +kernel
example : sqlTok.lookupString "SeLeCt" = some .select := by decide +kernel
example : sqlTok.lookupString "sel" = none := by decide +kernel
example : sqlTok.toSet.classifyString "sel" = .class .properPrefix := by decide +kernel
example : sqlTok.rankBytes? (stringBytes "from") = some ⟨0, by decide⟩ := by decide +kernel
example : sqlTok.toSet.support.keyAt ⟨1, by decide⟩ = stringBytes "select" := by decide +kernel

/-- Duplicate payloads are allowed; duplicate normalized keys are not. -/
def natPayloads : KeywordMap Nat := keywordMapExact! (α := Nat) [
  ("a", 0),
  ("m", 10),
  ("z", 10)]

example : natPayloads.lookupString "m" = some 10 := by decide +kernel
example : natPayloads.lookupString "M" = none := by decide +kernel
example : natPayloads.toSet.recognizesString "z" = true := by decide +kernel
example : (natPayloads.lookupString "missing").isSome = natPayloads.toSet.recognizesString "missing" := by
  decide +kernel

/-- Negative and boundary payloads elaborate with the requested type. -/
def intPayloads : KeywordMap Int := keywordMapExact! (α := Int) [
  ("min", -(2^63)),
  ("zero", 0),
  ("max", 2^63 - 1)]

example : intPayloads.lookupString "min" = some (-(2^63)) := by decide +kernel
example : intPayloads.lookupString "max" = some (2^63 - 1) := by decide +kernel

/-- Exact/case-sensitive and ASCII-insensitive sets share the same structures but
not the same policy. -/
def exactCase : KeywordSet := keywordSetExact!["A", "a"]
def asciiCase : KeywordSet := keywordSetAsciiFold!["A"]

example : exactCase.recognizesString "A" = true := by decide +kernel
example : exactCase.recognizesString "a" = true := by decide +kernel
example : asciiCase.recognizesString "A" = true := by decide +kernel
example : asciiCase.recognizesString "a" = true := by decide +kernel
example : asciiCase.recognizesString "é" = false := by decide +kernel
example : asciiCase.classifyString "é" = .invalid := by decide +kernel
example : exactCase.classifyBytes [0xff] = .class .none := by decide +kernel
example : asciiCase.classifyBytes [0xff] = .invalid := by decide +kernel

/-- Canonical ranks are independent of declaration insertion order for the same
normalized vocabulary. -/
def permA : KeywordSet := keywordSetAsciiFold!["B", "a", "C"]
def permB : KeywordSet := keywordSetAsciiFold!["c", "b", "A"]

example : permA.support.keys = permB.support.keys := by decide +kernel
example : permA.support.rankNat? (stringBytes "b") = permB.support.rankNat? (stringBytes "b") := by
  decide +kernel
example : permA.support.rankNat? (stringBytes "a") = some 0 := by decide +kernel
example : permA.support.rankNat? (stringBytes "c") = some 2 := by decide +kernel

/-- error: keywordSetAsciiFold!: duplicate normalized keyword "select" -/
#guard_msgs in
#check keywordSetAsciiFold!["SELECT", "select"]

/-- error: keyword map: duplicate normalized keyword "select" -/
#guard_msgs in
#check keywordMapAsciiFold! (α := SqlTok) [("SELECT", .select), ("select", .from)]

end Silmaril.Data.Keyword.Tests
