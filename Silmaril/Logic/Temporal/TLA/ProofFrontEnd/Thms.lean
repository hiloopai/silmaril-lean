module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.Soundness

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd

universe u

/-- Exact fact reuse, including assertions certified by subproofs, and rule
applications establish the denoted judgment in every interpretation. The
certificate holds expanded-term equalities only, so a leaf's `DEF` list and
its folded views restrict which certificates are built but are not premises
of this theorem. `USE` and `HIDE` only choose which known facts and definitions
a leaf may use. The certificate still names an in-scope module assumption, local
hypothesis, certified step or certified earlier theorem. A label selection is
projected to a call of a generated definition before lowering, so it only
changes which terms are compared. A `WITNESS` certificate combines certificates
for the domain formula and the instance with the checked `instantiatesAt` rule.
A `SUFFICES ASSUME NEW x \in S PROVE P` certificate combines a certificate of
the goal from `\A x \in S : P` with one of the instance of `P` at a rigid
constant that `freshIn` shows the context does not mention. An unnamed
`SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P` nests that certificate, one per `NEW`
in source order, on the assertion `\A x₁ \in S₁ : … \A xₖ \in Sₖ : P`. An unnamed
`SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F` builds that certificate on the assertion
`\A x \in S : H₁ => (… => (Hₖ => F))`, with one `HAVE` certificate per `Hᵢ` whose implicit proof
is the assumption itself. An unnamed
`SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₘ \in Sₘ, H₁, …, Hₖ PROVE F` combines both: the nested
certificates on `\A x₁ \in S₁ : … \A xₘ \in Sₘ : H₁ => (… => (Hₖ => F))` around the `HAVE`
certificates. A `TAKE x \in S`
step on the goal `\A y \in S : P` builds the same certificate, with the goal
as the assertion. A `PICK x \in S : P` certificate eliminates a certified
`\E x \in S : P`: the rest of the block proves the goal with `c \in S` and the
instance of the Boolean-valued `P` at a rigid constant `c` that `freshIn` shows
neither the existential, the goal nor the context mentions. A `HAVE F`
certificate on the goal `H => G` combines a certificate of `F` from `H` with one
of `G` from `F`, for a Boolean-valued `H`. A `CASE` split combines two
certificates of the goal, each with its step's condition as a further
hypothesis, for conditions that `Complementary` shows one of is always true. A
`SUFFICES F` cut combines a certificate of the goal with `F` as a further
hypothesis and one of `F` in the unchanged context. -/
public theorem ExactCertificate.sound {V : Type u} {obligation : Obligation}
    (certificate : ExactCertificate obligation) (model : Interpretation V) :
    obligation.Valid model :=
  Proofs.Logic.Temporal.TLA.ProofFrontEnd.exact_sound certificate model

/-- A successful standalone check establishes the obligation's denoted judgment. -/
public theorem Obligation.checkExact_sound {V : Type u} {obligation : Obligation}
    (checked : obligation.checkExact.isSome) (model : Interpretation V) :
    obligation.Valid model :=
  (obligation.checkExact.get checked).sound model

/-- Every certified entry of the declaration-order check satisfies its denoted judgment. -/
public theorem Context.checkExact_sound {V : Type u} (context : Context)
    (model : Interpretation V) :
    ∀ entry ∈ context.checkExact, entry.2.isSome → entry.1.Valid model :=
  fun entry _ checked => (entry.2.get checked).sound model

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd
