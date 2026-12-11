module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Source
public import Silmaril.Logic.HOL4.FromLem.Mapping.Directives
public import Silmaril.Logic.HOL4.FromLem.Examples
public import Silmaril.Logic.Lem.Elaboration.Examples.Defs

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Mapping.Examples

open Lem
open Elaboration (Key World Namespace)
open FromLem.Examples (flipType)
open HOL4.Examples (flipScheme cDef)

def flip : Route := ⟨["Function", "flip"], ⟨"combin", "C"⟩, .imported⟩
def reverseArgs : Route := ⟨["Switch", "swap_args"], ⟨"switch", "reverse_args"⟩, .renamed⟩
def fixed : Plan := ⟨[flip, reverseArgs], by decide⟩

def functionScope : Namespace := .mk ["Function"] [("flip", flip.source)] []
def switchScope : Namespace := .mk ["Switch"] [("swap_args", reverseArgs.source)] []

def flipText := "declare hol      target_rep function flip = `combin$C`"
def renameText := "declare {hol} rename function swap_args = reverse_args"

/-- Typed linker input corresponding to the two nonrecursive declarations. -/
def flipBody : Elaboration.Body World.initial.frag flipType :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))

def functions := World.initial.extend flip.source flipType flipBody

def ids := track (.add World.initial flip.source flipType flipBody rfl) (fun _ _ => none)

def wrapper : Elaboration.Body functions.frag flipType :=
  .lam (.app (.global ⟨flipType, Sum.inr .fresh, Core.Ty.param⟩) (.var 0))

def localWorld := functions.extend reverseArgs.source flipType wrapper

def updates (w : World) (ns : Namespace) (text : String) : Option (List Directives.Update) := do
  let file ← (Surface.parseFile text).toOption
  let [d] := file.decls | none
  (Directives.prepare (Directives.resolver w ns) ns.identity d).toOption

/-- The import is resolved in the library scope. The rename applies
in the later file after the wrapper has entered the source world. -/
def parsedPlan : Option Plan := do
  let us ← updates functions functionScope flipText
  let vs ← updates localWorld switchScope renameText
  let p ← fromUpdates "switch" [flip.target] (us ++ vs)
    [(flip.source, "flip"), (reverseArgs.source, "swap_args")]
  return p.val

variable {O : TypeOps} (B : Library O)

def imported : Visible fixed functions B cDef.target flipType where
  sym := Sum.inr .fresh
  route := flip
  listed := .head _
  resolved := by simp [functions, World.extend]
  covers := (flipScheme (O := O)).covers
  declared := cDef.declared

def wrapped : Annotated fixed B cDef.target wrapper :=
  ⟨.lam (.app (.global ⟨flipType, imported B, Core.Ty.param⟩) (.var 0)), rfl⟩

def renamed : Fresh fixed functions B cDef.target flipType where
  route := reverseArgs
  listed := .tail _ (.head _)
  localName := by decide
  external := by decide
  sourceFresh := rfl
  targetFresh := rfl
  covers := (flipScheme (O := O)).covers

def reverseDef := (renamed B).define (wrapped B)

/-- The same declared scheme with the default value at each instance. -/
noncomputable def opaqueC (H : Families O) : Model (cDef (O := O)).target where
  families := H
  value _ s _ σ := @HOL.defaultValue _ H.toHOL (s.type.subst σ).lower

namespace Linked

def x : Route := ⟨["A", "x"], ⟨"a", "x"⟩, .generated⟩
def routes : Plan := ⟨[x], by decide⟩

def truth : Definition (Signature.empty O) where
  key := x.target
  external := by decide
  fresh := rfl
  scheme := ⟨0, .bool, fun i => i.elim0⟩
  rhs := .bool true

/-- Link both original files, look up the dependent label and check
the named HOL4 lowering of that exact linked claim. -/
def check (B : Library O) : Option (Sentence (truth (O := O)).target) := do
  let inputs ← (Elaboration.parseSources Elaboration.Examples.sources).toOption
  let .ok d := Elaboration.linkFiles .hol inputs | none
  let some q := d.claim? ["B", "q"] | none
  let u ← checkClaim routes B truth.target d q
  return closed (link routes d.world B truth.target) u.val

def expected (B : Library O) : Sentence (truth (O := O)).target :=
  .app (.lam .bool (.var .here)) (truth.ref (fun i => ty B (Fin.elim0 i)))

end Linked
end Silmaril.Logic.HOL4.FromLem.Mapping.Examples
