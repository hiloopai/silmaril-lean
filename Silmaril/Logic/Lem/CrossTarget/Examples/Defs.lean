module

public import Silmaril.Logic.Lem.CrossTarget.Replay.Defs
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Named Boolean claims with different and matching interpretations -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Examples

open scoped Shallow

def parsed := lem_files% ["branch.lem" => "
  val flag : bool
  let {hol} flag = true
  let ~{hol} flag = false
  assert probe : flag
  assert stable : if flag then true else true"]

def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed

def common := lem_files% ["common.lem" => "
  assert {hol} left : (fun x -> x) (if true then true else false)
  assert {isabelle} right : if true then true else false"]

def shared := (fun {ss} (_ : Shallow.Parsed ss) => ss) common

/-- Both tagged definitions receive the same dictionary. Only one body uses it. -/
def kept := lem_files% ["kept.lem" => "
  class (A 'a) val first : 'a -> bool end
  instance (A bool) let first x = true end
  val foo [`pick`] : forall 'a. A 'a => 'a -> bool
  let {hol} foo x = first x
  let {isabelle} foo x = false
  assert probe : pick true"]
def keptSources := (fun {ss} (_ : Shallow.Parsed ss) => ss) kept

/-- The client uses Left. Right comes later and is never imported. -/
def hidden := lem_files% [
  "base.lem" => "class (Flag 'a) val flag : 'a -> bool end",
  "left.lem" => "open import Base instance (Flag bool) let flag x = true end",
  "client.lem" => "import Left let answer = Base.flag true assert test : answer",
  "right.lem" => "open import Base instance (Flag bool) let flag x = false end"]

def hiddenSources := (fun {ss} (_ : Shallow.Parsed ss) => ss) hidden

/-- The two identity definitions have different binder names. -/
def agree := lem_files% ["agree.lem" => "
  val ident [`copy`] : forall 'a. 'a -> 'a
  let {hol} ident x = x
  let {isabelle} ident y = y
  val twice : forall 'a. 'a -> 'a
  let twice z = copy (ident z)
  val flag : bool
  let {hol} flag = true
  let {isabelle} flag = false
  assert probe : twice true
  assert other : flag"]

def agreeSources := (fun {ss} (_ : Shallow.Parsed ss) => ss) agree

end Silmaril.Logic.Lem.CrossTarget.Examples
