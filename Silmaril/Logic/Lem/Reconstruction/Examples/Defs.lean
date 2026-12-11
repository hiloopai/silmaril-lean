module

public import Silmaril.Logic.Lem.Reconstruction.Files
public import Silmaril.Logic.Lem.Shallow.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A candidate for two parsed files given in reverse dependency order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Examples
open Elaboration Core
open scoped Shallow

def sources := lem_files% [
  "client.lem" => "import Dep assert seen : Dep.flag",
  "dep.lem" => "let flag = true"]

def lib : Surface.File := sources.val[1]'(by decide)

def client : Surface.File := sources.val[0]'(by decide)

def span (f : Surface.File) (i j : Nat) : Surface.Span :=
  ⟨{file := f.filename, offset := i, column := i+1}, {file := f.filename, offset := j, column := j+1}⟩

def rhs : Surface.Expr := ⟨span lib 11 15, .lit (.bool true)⟩

def path : Surface.Path := ⟨⟨span client 25 28, "Dep"⟩, [⟨span client 29 33, "flag"⟩]⟩

def src : Surface.Expr := ⟨span client 25 33, .ident path⟩

def key : Key := ["Dep", "flag"]

def sig : Elaboration.Signature := ⟨[], .bool⟩

def before := fileScope [] .initial lib "Dep"

def world := World.initial.extend key sig.scheme (.bool true)

def first : File .initial world :=
  ⟨"Dep", before.bind "flag", [.definition key before.visible none rhs],
    .defn sig (.bool true) (.done world)⟩

def reg := first.register []

def incoming := fileScope reg world client "Client"

def opened := incoming.useModules .importOnly [first.finalScope.exports]

def flag : Ref world.frag 0 := ⟨sig.scheme, .inr .fresh, Fin.elim0⟩

def second (body : Linked world.frag 0 0) : File world world :=
  ⟨"Client", opened.advance {opened with labels := ["seen"]}, [.claim ["Client", "seen"] opened.visible .assertion src],
    .claim (.concrete body) (.done world)⟩

def batch (body : Linked world.frag 0 0) : Batch [] .initial :=
  ⟨[lib, client], (second body).register reg, world,
    .cons first (.cons (second body) (.nil _ _))⟩

end Silmaril.Logic.Lem.Reconstruction.Examples
