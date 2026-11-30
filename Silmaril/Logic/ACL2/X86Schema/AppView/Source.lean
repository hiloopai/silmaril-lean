-- Generated from the pinned APP-VIEW interface export.
module

public import Silmaril.Logic.ACL2.X86Run.Status.RecordDefs
public import Silmaril.Logic.ACL2.X86Schema.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Schema.AppView.Source

open Standard
open X86Run.Status

def accessor : Accessor :=
  ⟨Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide)), Object.truth, X86Schema.Source.appViewPosition⟩

def boolFix (value : Object) : Object :=
  if value = Object.nil then Object.nil else Object.truth

def create : Object := Object.nil

def readSamples : List (String × Object × Bool × Object) := [
  ("EMPTY", Object.nil, true, Object.truth),
  ("STORED-FALSE", Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], true, Object.nil),
  ("OTHER-FIELD", Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (4))]], true, Object.truth),
  ("LATER-KEY", Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (3))]], true, Object.nil),
  ("BAD-VALUE", Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (2))]], false, Object.truth),
  ("ATOM", Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), false, Object.truth),
  ("BAD-TAIL", Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), false, Object.nil)]

def fixSamples : List (Object × Object × Object × Object) := [
  (Object.nil, Object.nil, Object.nil, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]),
  (Object.truth, Object.truth, Object.truth, Object.nil),
  (Object.integer (0), Object.truth, Object.truth, Object.nil)]

end Silmaril.Logic.ACL2.X86Schema.AppView.Source
