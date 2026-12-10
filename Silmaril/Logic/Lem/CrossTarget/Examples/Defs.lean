module

public import Silmaril.Logic.Lem.CrossTarget.Defs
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

end Silmaril.Logic.Lem.CrossTarget.Examples
