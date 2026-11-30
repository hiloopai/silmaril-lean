module

public import Silmaril.ProofFormats.Milawa.Defs
public import Silmaril.Logic.Milawa.Admission.Defs

public section

namespace Silmaril.Milawa.Wire

open Admission

def decodeDefine (name : String) (formals rawBody rawMeasure proofs : Object)
    (decodeProofs : Object → Except String (List Appeal) := decodeAppealList) :
    Except String DefineEvent := do
  return ⟨name, ← readFormals formals, rawBody, ← translateTerm rawBody,
    ← translateTerm rawMeasure, ← decodeProofs proofs⟩

def decodeHistoryEvent : Object → Except String Event
  | event@(.cons (.symbol "VERIFY") _) => .verify <$> decodeEvent event
  | .cons (.symbol "DEFINE") (.cons (.symbol name)
      (.cons formals (.cons body (.cons measure (.cons proofs (.symbol "NIL")))))) =>
    .define <$> decodeDefine name formals body measure proofs
  | .cons (.symbol "SKOLEM") (.cons (.symbol name)
      (.cons (.symbol bound) (.cons freeVars (.cons body (.symbol "NIL"))))) => do
    return .skolem ⟨name, bound, ← readFormals freeVars, body, ← translateTerm body⟩
  | .cons (.symbol "DEFINE") _ => throw "invalid DEFINE event"
  | .cons (.symbol "SKOLEM") _ => throw "invalid SKOLEM event"
  | .cons (.symbol tag) _ => throw s!"unsupported Level 1 event {tag}"
  | _ => throw "invalid history event"

/-- The published inline export retains proof objects and drops the host inlining hint.
An external VERIFY or DEFINE proof is still a supplied source object, checked by admission. -/
def decodeStandaloneHistoryEventWith (decodeProof : Object → Except String Appeal)
    (decodeProofs : Object → Except String (List Appeal)) :
    Object → Option Object → Except String Event
  | .cons (.symbol "VERIFY") (.cons (.symbol name) (.cons statement (.symbol "NIL"))), some proof =>
    return .verify ⟨name, ← decodeFormula statement, ← decodeProof proof⟩
  | .cons (.symbol "DEFINE") (.cons (.symbol name)
      (.cons formals (.cons body (.cons measure (.cons (.symbol inlineHint) (.symbol "NIL")))))),
      some proofs => do
    if inlineHint != "T" && inlineHint != "NIL" then throw "invalid DEFINE inlining hint"
    .define <$> decodeDefine name formals body measure proofs decodeProofs
  | .cons (.symbol "VERIFY") _, _ => throw "invalid standalone VERIFY command or proof"
  | .cons (.symbol "DEFINE") _, _ => throw "invalid standalone DEFINE command or proof list"
  | header, none => decodeHistoryEvent header
  | _, some _ => throw "unexpected external proof"

def decodeStandaloneHistoryEvent : Object → Option Object → Except String Event :=
  decodeStandaloneHistoryEventWith decodeAppeal decodeAppealList

def validStagedProofPath (path : String) : Bool :=
  path.startsWith "Proofs/" &&
    !(path.splitOn "/").any (fun part => part.isEmpty || part == "." || part == "..")

def readStagedProofText (root : System.FilePath) (path : String) : IO (Except String String) := do
  if !validStagedProofPath path then
    return .error "invalid proof path"
  try
    return .ok (← IO.FS.readFile (root / path))
  catch error =>
    return .error s!"could not read staged proof: {error}"

def readStagedProof (root : System.FilePath) (path : Option String) :
    IO (Except String (Option Object)) := do
  let some path := path | return .ok none
  return (← readStagedProofText root path) >>= fun text => (readObject text).map some

/-- Decode a separately staged command and its independently scoped proof file.
The caller provides a rooted directory of inputs already verified by the staging wrapper. -/
def readStagedEvent (root : System.FilePath) (line : String) :
    IO (Except String (Object × Event)) := do
  match readStandaloneCommand line with
  | .error reason => return .error reason
  | .ok (header, path) =>
    let proof ← readStagedProof root path
    return do
      return (header, ← decodeStandaloneHistoryEvent header (← proof))

private def sourceDatum (source marker : String) (runtime := false) : Except String Object := do
  let [_, suffix] := source.splitOn marker | throw "missing or ambiguous initial-state source marker"
  (readLeadingObject suffix runtime).mapError (fun err => s!"{marker.trimAscii.toString}: {err}")

private def decodeReserved : Object → Except String (List (String × DefinitionKey))
  | .symbol "NIL" => pure []
  | .cons (.cons (.symbol name) (.symbol "NIL")) rest =>
    return (name, .reserved) :: (← decodeReserved rest)
  | _ => throw "invalid source protected name list"

private def decodePreinstalled : Object → Except String (List (String × DefinitionKey))
  | .symbol "NIL" => pure []
  | .cons (.cons (.symbol name) (.cons formals (.cons body (.symbol "NIL")))) rest =>
    return (name, .function (← readFormals formals) body) :: (← decodePreinstalled rest)
  | _ => throw "invalid source runtime definition list"

private def decodeInitialEquations : Object → Except String (List Formula)
  | .symbol "NIL" => pure []
  | .cons (.cons (.symbol "LOGIC.PEQUAL")
      (.cons (.cons (.symbol "QUOTE") (.cons lhs (.symbol "NIL")))
        (.cons (.cons (.symbol "LOGIC.TRANSLATE")
          (.cons (.cons (.symbol "QUOTE") (.cons rhs (.symbol "NIL"))) (.symbol "NIL")))
          (.symbol "NIL")))) rest =>
    return (.pequal (← decodeTerm lhs) (← translateTerm rhs)) :: (← decodeInitialEquations rest)
  | _ => throw "invalid source initial equation constructor"

private def decodeAxiomSource :
    Object → Except String (List Formula × List Formula)
  | .cons (.symbol "APP")
      (.cons (.cons (.symbol "QUOTE") (.cons axioms (.symbol "NIL")))
        (.cons (.cons (.symbol "LIST") equations) (.symbol "NIL"))) =>
    return (← decodeFormulas axioms, ← decodeInitialEquations equations)
  | _ => throw "invalid source initial axiom constructor"

private def decodeRegistrySource : Object → Except String (List (String × DefinitionKey))
  | .cons (.symbol "DEFINE-SAFE-LIST")
      (.cons (.cons (.symbol "QUOTE") (.cons reserved (.symbol "NIL")))
        (.cons (.cons (.symbol "QUOTE") (.cons installed (.symbol "NIL"))) (.symbol "NIL"))) =>
    return (← decodePreinstalled installed).reverse ++ (← decodeReserved reserved)
  | _ => throw "invalid source initial runtime definition table"

/-- Read exactly the pinned simplified source's literal tables and four equation constructors.
The caller verifies the source byte pin before this projection. No source function executes. -/
def initialState (source : String) : Except String State := do
  let base ← decodeArities (← sourceDatum source "(logic.initial-arity-table\n        ()\n        '")
  let ordinal ← decodeArities (← sourceDatum source "(core.initial-atbl ()\n                          (app '")
  let arities := ordinal ++ base
  if arities ≠ prefixContext.arities then throw "source initial arities differ"
  let (axioms, equations) ←
    decodeAxiomSource (← sourceDatum source "(core.initial-axioms\n        ()\n        ")
  if axioms.length != 52 || equations.length != 4 ||
      axioms.take 3 != prefixContext.axioms then
    throw "source initial axiom inventory differs"
  let definitions ← decodeRegistrySource (← sourceDatum source "(define 'milawa-init '()\n  '" true)
  if !(definitions.map Prod.fst).Nodup then throw "duplicate source runtime definition"
  return ⟨{ arities, axioms := axioms ++ equations, baseEval := true, induction := true }, definitions⟩

end Silmaril.Milawa.Wire
