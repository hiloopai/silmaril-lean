module

public import Silmaril.Calculi.Forsp.Sharing.Defs
public import Silmaril.Calculi.ForspSyntax.Eval

/-! # Evaluate Forsp text with observable stack and environment sharing -/

@[expose] public section
namespace Silmaril.Calculi.Forsp.Sharing

/-- The first parsed object is the program and remaining objects feed
`read`. Use `drive` on the returned machine to resume after suspension. -/
def runFile (fuel : Nat) (text : String) (macros : ForspSyntax.Macros := .full) :
    Except ForspSyntax.ReadError Machine :=
  ForspSyntax.evalFile { macros } ForspSyntax.reference (fun body input => run fuel body input) text

end Silmaril.Calculi.Forsp.Sharing
