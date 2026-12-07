module

public import Silmaril.Logic.Temporal.TLA.PassReference.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference

/-! # A certified compiled action denotes the reference meaning of its input

For every resolved input, LET environment pair and shape of the admitted
fragment, not only for fixtures:

* `Input.lower_denote` (pass to reference, by construct): if the fragment
  lowering of a shape is `term`, the reference meaning of the same shape exists
  and `term` evaluates to it at every rigid assignment, current and next
  flexible assignment and witness assignment, under every data, Boolean and
  external interpretation. LET environments are an explicit seam: any lowered
  environment that agrees with a meaning environment is admitted.
* `Input.certifies_denote`: a term the certificate check accepts against an
  input evaluates to that input's reference meaning.
* `CertifiedAction.eval_denote`: a compiled action certified against a
  registry and definition evaluates, at every endpoint valuation, to the
  reference meaning of the definition the registry resolves.
* `lowerActionCertified_fst`: the certified entry point returns exactly the
  compiled result of `Endpoints.lowerAction`, certificate or not.

The parser, the resolver, the level check and the compiled lowering are not
proved here. The certificate reads their outputs: the resolver's reference
table and binding records, the parsed body and the compiled term. -/

public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (ops : DataOperations V) (B : Booleans V)
  (external : ExternalInterpretation V signature) (rigid : BindingId → V)

theorem Input.lower_denote (input : Input) (shape : Shape)
    {env : List (BindingId × Term signature)} {senv : List (BindingId × Meaning V)} {site : Site}
    {term : Term signature} (agree : Agrees ops B external rigid env senv)
    (lowered : input.lower env site shape = some term) :
    ∃ meaning, input.denote ops B rigid senv site shape = some meaning ∧
      Evaluates ops B external rigid term meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.lower_denote ops B external rigid input shape agree lowered

theorem Term.sameCore_eq {a b : Term signature} (same : Term.sameCore a b = true) : a = b :=
  Proofs.Logic.Temporal.TLA.PassReference.sameCore_eq same

theorem Input.certifies_lowerBody {input : Input} {term : Term signature}
    (certified : input.certifies term = true) : input.lowerBody = some term :=
  Proofs.Logic.Temporal.TLA.PassReference.certifies_lowerBody certified

theorem Input.certifies_denote {input : Input} {term : Term signature}
    (certified : input.certifies term = true) :
    ∃ meaning, input.denoteBody ops B rigid = some meaning ∧ Evaluates ops B external rigid term meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.certifies_denote ops B external rigid certified

theorem CertifiedAction.eval_denote {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedAction registry signature id) (endpoints : Endpoints.EndpointValuation V) :
    ∃ meaning, denoteDefinition ops B endpoints.rigid registry id = some meaning ∧
      certified.action.eval ops B external endpoints = meaning endpoints.source endpoints.target :=
  Proofs.Logic.Temporal.TLA.PassReference.eval_denote ops B external certified endpoints

theorem lowerActionCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerActionCertified registry externalLevels signature maxDepth id).map Prod.fst =
      Endpoints.lowerAction registry externalLevels signature maxDepth id :=
  Proofs.Logic.Temporal.TLA.PassReference.lowerActionCertified_fst registry externalLevels maxDepth id

end Silmaril.Logic.Temporal.TLA.PassReference
