module

public import Silmaril.ProofFormats.ACL2.Packages.Defs
public import Silmaril.Logic.ACL2.Recursive.Certificate
public import Silmaril.Logic.ACL2.OrdinalAdmission.Defs

public section

namespace Silmaril.ProofFormats.ACL2.PackageRecursive

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Recursive

inductive AdmissionError where
  | source (error : PackageSourceError)
  | measureSlot (index arity : Nat)
  | certificate
  deriving DecidableEq, Repr

@[expose] def members (source : ResolvedDefinition) : Signature :=
  Signature.empty.add source.name source.formals.length

theorem memberName {source : ResolvedDefinition} {n : Nat} (f : (members source).Symbol n) :
    f.val = source.name := by
  by_contra h
  simpa [members, Signature.add, Signature.empty, h] using f.property

theorem memberArity {source : ResolvedDefinition} {n : Nat} (f : (members source).Symbol n) :
    source.formals.length = n := by
  simpa [members, Signature.add, memberName f] using f.property

/-- Lower direct self calls, conditionals and recursive results under CONS. Other terms,
including branch tests and call arguments, elaborate in the old signature. -/
private def lowerBody (S : Signature) (source : ResolvedDefinition) :
    ResolvedDatum → Except PackageSourceError (Body S (members source) source.formals.length)
  | .cons (.atom (.symbol ⟨"COMMON-LISP", "IF"⟩)) (.cons test (.cons yes (.cons no .nil))) => do
    return .ite (← elaborateResolvedTerm S source.formals test)
      (← lowerBody S source yes) (← lowerBody S source no)
  | .cons (.atom (.symbol ⟨"COMMON-LISP", "CONS"⟩)) (.cons fst (.cons snd .nil)) => do
    let fst ← lowerBody S source fst
    let snd ← lowerBody S source snd
    return .apply (.cons (.var (0 : Fin 2)) (.var 1)) (Fin.cases fst (fun _ => snd))
  | term@(.cons (.atom (.symbol name)) tail) => do
    if name = source.name then
      let args ← elaborateResolvedArgs S source.formals tail
      let some symbol := (members source).resolve name args.length |
        throw (.wrongArity name source.formals.length args.length)
      return .call symbol (fun i => args[i.val]'i.isLt)
    return .base (← elaborateResolvedTerm S source.formals term)
  | term => return .base (← elaborateResolvedTerm S source.formals term)

/-- A lowered singleton block with the resolved source used to construct it. Its freshness
checks cover the old function and theorem tables. Termination is checked separately. -/
structure Lowered (W : World) where
  private mk ::
  source : ResolvedDefinition
  fresh : W.Fresh source.name
  body : Body W.signature (members source) source.formals.length

@[expose] def Lowered.block {W : World} (lowered : Lowered W) : Block W.signature where
  members := members lowered.source
  fresh {name n} h := by
    have same : name = lowered.source.name := memberName (n := n) ⟨name, h⟩
    simpa only [same] using lowered.fresh.1
  body f := memberArity f ▸ lowered.body

@[expose] def Lowered.self {W : World} (lowered : Lowered W) :
    lowered.block.members.Symbol lowered.source.formals.length :=
  Signature.empty.addSymbol lowered.source.name lowered.source.formals.length

def lower (env : PackageEnv) (W : World) (source : String) : Except PackageSourceError (Lowered W) := do
  let resolved ← readPackageDefinition env source
  match h₁ : W.signature.arity resolved.name, h₂ : W.theoremAt resolved.name with
  | none, none =>
    return Lowered.mk resolved ⟨h₁, h₂⟩ (← lowerBody W.signature resolved resolved.body)
  | _, _ => throw (.unavailableName resolved.name)

@[expose] def Lowered.measureArgument {W : World} (lowered : Lowered W)
    (slot : Fin lowered.source.formals.length) : MeasureArgument lowered.block.members :=
  fun f => slot.cast (memberArity f)

/-- The caller chose the measured formal and supplied the certificate. The check is
against the body that was lowered, including the branch path of each recursive call. -/
structure Admitted (W : World) where
  lowered : Lowered W
  slot : Fin lowered.source.formals.length
  certificate : Certificate
  checked : certificate.check (lowered.measureArgument slot) slot [] lowered.body = true

def admit (env : PackageEnv) (W : World) (source : String) (measureSlot : Nat)
    (certificate : Certificate) : Except AdmissionError (Admitted W) := do
  let lowered ← (lower env W source).mapError .source
  if bound : measureSlot < lowered.source.formals.length then
    let slot : Fin lowered.source.formals.length := ⟨measureSlot, bound⟩
    if checked : certificate.check (lowered.measureArgument slot) slot [] lowered.body = true then
      return ⟨lowered, slot, certificate, checked⟩
    throw .certificate
  throw (.measureSlot measureSlot lowered.source.formals.length)

@[expose] def Admitted.blockCertificate {W : World} (admitted : Admitted W) :
    BlockCertificate admitted.lowered.block :=
  fun _ => admitted.certificate

@[expose] def Admitted.ordinalMeasure {W : World} (admitted : Admitted W)
    {M : Model W.signature} (size : CdrSize M.primitives) :
    OrdinalAdmission.Measure admitted.lowered.block M :=
  fun state => .natural (size.rank (admitted.lowered.measureArgument admitted.slot) state)

end Silmaril.ProofFormats.ACL2.PackageRecursive
