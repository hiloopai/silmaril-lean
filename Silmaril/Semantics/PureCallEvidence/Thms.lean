module

public import Silmaril.Semantics.PureCallEvidence.Defs
import Silmaril.Proofs.Semantics.PureCallEvidence.Laws

public section
namespace Silmaril.Semantics.PureCallEvidence

variable {Fact Input Obs : Type*} (d : FiniteDerivations Fact Input Obs)
variable {ι : Type*} (family : ι → Set Fact)

theorem FiniteDerivations.accepts_mono : Monotone d.accepts :=
  Proofs.Semantics.PureCallEvidence.accepts_mono d

/-- A join is preserved if every supported list enabled by the join already
fits in a single member of the family. This includes the empty-support case. -/
theorem FiniteDerivations.accepts_iSup
    (cover : ∀ a o used, d.supports a o used →
      (∀ f ∈ used, f ∈ ⨆ i, family i) → ∃ i, ∀ f ∈ used, f ∈ family i) :
    d.accepts (⨆ i, family i) = ⨆ i, d.accepts (family i) :=
  Proofs.Semantics.PureCallEvidence.accepts_iSup d family cover

/-- A nonempty directed family absorbs any finite list of premises drawn
from its union. -/
theorem FiniteDerivations.accepts_iSup_directed [Nonempty ι]
    (directed : Directed (· ≤ ·) family) :
    d.accepts (⨆ i, family i) = ⨆ i, d.accepts (family i) :=
  Proofs.Semantics.PureCallEvidence.accepts_iSup_directed d family directed

/-- A nonempty meet is preserved if each pair determines a unique list of
premises. One way to arrange this is to keep the premise list in the observation. -/
theorem FiniteDerivations.accepts_iInf [Nonempty ι]
    (unique : ∀ a o {xs ys}, d.supports a o xs → d.supports a o ys → xs = ys) :
    d.accepts (⨅ i, family i) = ⨅ i, d.accepts (family i) :=
  Proofs.Semantics.PureCallEvidence.accepts_iInf d family unique

variable {ABI Effect Result Result' : Type} {b c : Binding ABI Effect}

theorem Binding.graph_agrees_iff {defs pure : b.Interpretation} {known : Set b.Pure} :
    b.Agrees (b.graph defs known) pure ↔
      ∀ s ∈ known, ∀ arg, pure s arg = defs s arg :=
  Proofs.Semantics.PureCallEvidence.graph_agrees_iff

/-- Agreement with one fixed interpretation survives arbitrary unions. -/
theorem Binding.agrees_iSup_iff {pure : b.Interpretation} {tables : ι → Set b.Fact} :
    b.Agrees (⨆ i, tables i) pure ↔ ∀ i, b.Agrees (tables i) pure :=
  Proofs.Semantics.PureCallEvidence.agrees_iSup_iff

/-- Compare two role bindings using an operation-preserving typed reindexing.
The adapter must identify the corresponding syntax and observations and prove
support equivariance, including the open replies along the compared paths. -/
theorem execute_reindex_iff (r : Reindexing b c) {left : OpenReplies b} {right : OpenReplies c}
    {p : Program b Result} {q : Program c Result'} {o : Result} {o' : Result'}
    (equivariant : ∀ ys, Supports right q o' ys ↔
      ∃ xs, Supports left p o xs ∧ ys = xs.map r.fact)
    (facts : Set c.Fact) :
    (p, o) ∈ execute left (r.fact ⁻¹' facts) ↔ (q, o') ∈ execute right facts :=
  Proofs.Semantics.PureCallEvidence.execute_reindex_iff r equivariant facts

/-- Any set of added evidence that still agrees pointwise with the same
interpreter gives a sound execution relation under the same open replies. -/
theorem execute_soundOn {openReplies : OpenReplies b} {facts : Set b.Fact}
    {pure : b.Interpretation} (agree : b.Agrees facts pure)
    (profile : SetRel (Program b Result) Result) :
    TranslationCeiling.SoundOn profile (concrete openReplies pure) (execute openReplies facts) :=
  Proofs.Semantics.PureCallEvidence.execute_soundOn agree profile

end Silmaril.Semantics.PureCallEvidence
