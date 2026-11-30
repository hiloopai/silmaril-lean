module

public import Silmaril.Logic.Milawa.Admission.Extension.Defs

@[expose] public section

namespace Silmaril.Milawa.Admission.Len

/-- The translated body of the pinned Utilities DEFINE at event 316. -/
def body : Term :=
  .call "IF" (.ofList [
    .call "CONSP" (.ofList [.var "X"]),
    .call "+" (.ofList [.quote (.nat 1), .call "LEN" (.ofList [.call "CDR" (.ofList [.var "X"])])]),
    .quote (.nat 0)])

def measure : Term := .call "RANK" (.ofList [.var "X"])

/-- The source checker requires these formulas in this order for this body and measure. -/
def terminationFormulas : List Formula :=
  let tailRank := Term.call "RANK" (.ofList [.call "CDR" (.ofList [.var "X"])])
  let trueValue := Term.quote (.symbol "T")
  [.pequal (.call "ORDP" (.ofList [measure])) trueValue,
   .por (.pequal (.call "ORD<" (.ofList [tailRank, measure])) trueValue)
     (.pequal (.call "CONSP" (.ofList [.var "X"])) (.quote .nil))]

def sourceShape (event : DefineEvent) : Bool :=
  event.name == "LEN" && event.formals == ["X"] && event.body == body && event.measure == measure

/-- Follow the selected source branch and recurse on the tail exactly for conses. -/
def value : Object → Nat
  | .cons _ tail => 1 + value tail
  | .symbol _ | .nat _ => 0

def run : List Object → Object
  | [x] => .nat (value x)
  | _ => .nil

end Silmaril.Milawa.Admission.Len
