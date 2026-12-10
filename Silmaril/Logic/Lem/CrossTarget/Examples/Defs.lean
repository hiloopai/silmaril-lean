module

public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Two observations of a single target-specific Boolean -/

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

end Silmaril.Logic.Lem.CrossTarget.Examples
