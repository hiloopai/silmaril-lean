module

public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Literal sources and named projections of Lem's linked runtime -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow
open Elaboration

/-- Keep the parsed data separate from the check so downstream reduction
does not have to run the lexer and parser again. -/
abbrev Parsed (ss : Sources) := {fs // parseSources ss = .ok fs}

def Parsed.empty : Parsed [] := ⟨[], rfl⟩

def Parsed.cons {ss} (file text : String) (f : Surface.File)
    (h : Surface.parseFileNamed file text = .ok f) (tail : Parsed ss) :
    Parsed ((file, text) :: ss) :=
  ⟨f :: tail.val, by
    unfold parseSources
    simp only [List.mapM_cons, h, ← parseSources.eq_1, tail.property]
    rfl⟩

/-- Extract only successful checks. There is no fallback value. -/
def success {α : Type _} (result : Check α) (h : result.toOption.isSome) :
    {x // result = .ok x} :=
  ⟨result.toOption.get h, by cases result with | error => cases h | ok => rfl⟩

variable {ss prev : Sources} {r : Rules} {D : Core.TypeModel}

def Parsed.basic (p : Parsed ss) (t : Surface.Target)
    (h : (linkFiles t p.val).toOption.isSome) : SourceDevelopment t ss :=
  ⟨p.val, p.property, (success _ h).val⟩

def Parsed.link (p : Parsed ss) (r : Rules) (D : Core.TypeModel) (hooks : Hooks (some r) D)
    (h : (linkFilesWith r D hooks p.val).toOption.isSome) : SourceDevelopmentWith r D ss :=
  ⟨p.val, p.property, (success _ h).val⟩

def Parsed.after (p : Parsed ss) (imports : SourceDevelopmentWith r D prev)
    (hooks : Hooks (some r) D)
    (h : (linkAfter hooks imports.development p.val).toOption.isSome) :
    SourceDevelopmentWith r D (prev ++ ss) :=
  ⟨imports.inputs ++ p.val, by
    unfold parseSources
    simp only [List.mapM_append, ← parseSources.eq_1, imports.parsed, p.property]
    rfl, (success _ h).val⟩

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}

/-- Resolve a public spelling, retaining its separate canonical identity
and its symbol at the exact requested scheme. -/
structure Value (b : Build t reg w fs) (path : Key) (s : Core.Scheme) where
  key : Key
  resolves : (publicNames b.exports).Resolves path key
  symbol : b.world.frag.Const s
  found : b.world.lookup key = some ⟨s, symbol⟩

def value? (b : Build t reg w fs) (path : Key) (s : Core.Scheme) :
    Option (Value b path s) := do
  let k ← ((publicNames b.exports).resolve default path).toOption
  match h : b.world.lookup k.val with
  | none => none
  | some ⟨a, c⟩ =>
    if eq : a = s then
      some (eq ▸ (⟨k.val, k.property, c, h⟩ : Value b path a))
    else none

variable {b : Build t reg w fs} {path : Key} {s : Core.Scheme}

/-- Use the designated runtime even for policy-installed symbols. -/
def Value.apply (v : Value b path s) (δ : Core.TyEnv s.arity) : @Core.Val _ w.types δ s.body :=
  b.world.runtimeAt b.files.extension.types_eq s v.symbol δ

/-- Claim names are canonical. A certificate of lookup contains no proof
of the proposition. -/
structure NamedClaim (b : Build t reg w fs) (key : Key) where
  claim : Claim b.world
  found : b.claim? key = some claim

def namedClaim (b : Build t reg w fs) (key : Key) (h : (b.claim? key).isSome) :
    NamedClaim b key :=
  ⟨(b.claim? key).get h, (Option.some_get h).symm⟩

def NamedClaim.Holds (q : NamedClaim b path) : Prop := q.claim.run = true

/-- Canonical lookup in the full list, independent of executability. -/
structure NamedObligation (b : Build t reg w fs) (key : Key) where
  claim : Obligation b.world
  found : b.obligation? key = some claim

def namedObligation (b : Build t reg w fs) (key : Key) (h : (b.obligation? key).isSome) :
    NamedObligation b key :=
  ⟨(b.obligation? key).get h, (Option.some_get h).symm⟩

end Silmaril.Logic.Lem.Shallow
