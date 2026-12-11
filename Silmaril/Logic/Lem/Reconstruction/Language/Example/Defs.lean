module

public import Silmaril.Logic.Lem.Reconstruction.Language.Thms
public import Silmaril.Logic.Lem.Reconstruction.Examples.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A parsed inline definition and a qualified assertion across an import -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Example
open Elaboration
open Examples (client src key sig span)
open scoped Shallow

def sources := lem_files% [
  "client.lem" => "import Dep assert seen : Dep.flag",
  "dep.lem" => "let inline flag = true"]

def lib : Surface.File := sources.val[1]'(by decide)
def decl : Surface.Decl := lib.decls[0]'(by decide)
def value : Surface.Expr := ⟨span lib 18 22, .lit (.bool true)⟩

def selection : Selection := ⟨.hol, some {types := scalarTypes}⟩
def store := Store.add {} [(key, sig.scheme)]
def pub : Publication := { values := ["flag"] }

def before := selection.scope [] lib "Dep"
def first : Outline := ⟨"Dep", before.install pub decl.val, [.install before decl pub]⟩
def reg := first.register []
def incoming := selection.scope reg client "Client"
def opened := incoming.useModules .importOnly [first.finalScope.exports]
def second : Outline :=
  ⟨"Client", opened.advance {opened with labels := ["seen"]}, [.claim ["Client", "seen"] opened.visible .assertion src]⟩
def exports := second.register reg

end Silmaril.Logic.Lem.Reconstruction.Language.Example
