module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf

/-! # Certifying a scoped `BY ONLY` leaf

`valid_of_obligation` reads validity of the leaf's selected obligation as the leaf judgment
`ByOnly.Valid`: the usable facts entail the goal. `valid_statement` weakens it to the
theorem's own judgment, since the usable facts are a sublist of the theorem's context.

`Certificate leaf` binds an `Integer.Input` (the admitted obligation and its integer lemmas)
to the leaf: its admitted obligation must be exactly `leaf.obligation`, which `check` only
returns when every citation names one fact. `Certificate.valid_of_lrat` then needs the same
evidence as `Input.valid_of_lrat` (accepted arithmetic certificates for every lemma and an
accepted LRAT refutation of the exact strengthened CNF) and proves the leaf. `reduction`
packages the binding as a `SoundReduction` to `Integer.Input`, composed with
`Integer.mixedReduction` in `mixedReduction`. No solver verdict is used.

The same holds for a `Scoped` leaf, whose selection follows its `ONLY` flag: a
`Scoped.Certificate` is bound to exactly `Scoped.obligation`, and `ByOnly.toScoped` has the
`ByOnly` leaf's usable facts, obligation and judgment (`ByOnly.toScoped_usable`,
`ByOnly.toScoped_obligation`, `ByOnly.toScoped_valid`).
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf

open Resolution DataElab DataElab.Tagged
open Data.Tagged (Value)

universe u

variable {leaf : ByOnly} {policy : Policy.{u}}

/-- The leaf judgment proves the theorem's judgment. -/
theorem ByOnly.valid_statement (valid : leaf.Valid policy) :
    leaf.statement.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf.valid_statement valid

/-- A returned obligation is the usable fact context and the goal. -/
theorem ByOnly.obligation_eq {o : Obligation} (h : leaf.obligation = .ok o) :
    o = ⟨leaf.usable.map (·.term), leaf.statement.goal⟩ :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf.obligation_eq h

/-- Validity of the leaf's obligation is the leaf judgment. -/
theorem ByOnly.valid_of_obligation {o : Obligation} (h : leaf.obligation = .ok o)
    (valid : o.Valid policy) : leaf.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf.valid_of_obligation h valid

theorem ByOnly.obligation_of_admit {a : Admitted} (h : leaf.admit = .ok a) :
    leaf.obligation = .ok a.obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf.obligation_of_admit h

/-- Supplied certificates bound to one leaf: integer lemmas over the direct encoding of an
admitted obligation that is exactly the leaf's obligation. -/
structure Certificate (leaf : ByOnly) where
  input : Input
  bound : leaf.obligation = .ok input.admitted.obligation

/-- Bind lemmas to the obligation the leaf admits. -/
def Certificate.ofAdmit {a : Admitted} (h : leaf.admit = .ok a)
    (lemmas : Silmaril.Logic.Smt.DPLLT.Problem a.encoding.atoms) : Certificate leaf :=
  ⟨⟨a, lemmas⟩, ByOnly.obligation_of_admit h⟩

/-- A leaf with its bound certificates. -/
abbrev Bound := (leaf : ByOnly) × Certificate leaf

/-- Each bound leaf emits its `Input`. -/
def reduction (policy : Policy.{u}) :
    SoundReduction (fun p : Bound => p.1.Valid policy)
      (fun q : Input => q.admitted.obligation.Valid policy) :=
  .ofFunction (fun p => p.2.input) fun p h => ByOnly.valid_of_obligation p.2.bound h

/-- Leaf validity from theory lemmas and a propositional refutation. -/
def mixedReduction (policy : Policy.{u}) :
    SoundReduction (fun p : Bound => p.1.Valid policy)
      (Smt.DPLLT.Mixed.Obligation.Valid (A := signature)) :=
  (reduction policy).comp (Integer.mixedReduction policy)

/-- Accepted integer certificates for every lemma and an accepted LRAT refutation of the
exact strengthened CNF of the bound input prove the leaf, in every policy. -/
theorem Certificate.valid_of_lrat (c : Certificate leaf)
    (accepted : ∀ C ∈ c.input.lemmas, ∃ e, Smt.DPLLT.Arith.checkClause leafKey _ C e = true)
    (proof : List Silmaril.Logic.SAT.LRAT.Step)
    (refutes : Silmaril.Logic.SAT.LRAT.check c.input.cnf proof = true) (policy : Policy.{u}) :
    leaf.Valid policy :=
  ByOnly.valid_of_obligation c.bound (c.input.valid_of_lrat accepted proof refutes policy)

/-! ### Leaves with an explicit selection -/

theorem ByOnly.toScoped_usable (leaf : ByOnly) : leaf.toScoped.usable = leaf.usable := rfl

theorem ByOnly.toScoped_obligation (leaf : ByOnly) :
    leaf.toScoped.obligation = leaf.obligation := rfl

theorem ByOnly.toScoped_valid (leaf : ByOnly) (policy : Policy.{u}) :
    leaf.toScoped.Valid policy ↔ leaf.Valid policy := Iff.rfl

section Scoped

variable {leaf : Scoped}

/-- The leaf judgment proves the theorem's judgment. -/
theorem Scoped.valid_statement (valid : leaf.Valid policy) :
    leaf.statement.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf.scoped_valid_statement valid

/-- A returned obligation is the usable fact context and the goal. -/
theorem Scoped.obligation_eq {o : Obligation} (h : leaf.obligation = .ok o) :
    o = ⟨leaf.usable.map (·.term), leaf.statement.goal⟩ :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf.scoped_obligation_eq h

/-- Validity of the leaf's obligation is the leaf judgment. -/
theorem Scoped.valid_of_obligation {o : Obligation} (h : leaf.obligation = .ok o)
    (valid : o.Valid policy) : leaf.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf.scoped_valid_of_obligation h valid

theorem Scoped.obligation_of_admit {a : Admitted} (h : leaf.admit = .ok a) :
    leaf.obligation = .ok a.obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Leaf.scoped_obligation_of_admit h

/-- A countervaluation of an admitted leaf, as an assignment
(`Integer.not_valid_of_assignment`), refutes the leaf judgment: no evidence can prove it. -/
theorem Scoped.not_valid_of_assignment {a : Admitted} (h : leaf.admit = .ok a)
    {ints : BindingId → Int} {bools : BindingId → Bool}
    (sorted : ∀ q ∈ a.problem.context, q.2 = .bool → (q.1, Kind.int) ∉ a.problem.context)
    (sat : ∀ φ ∈ a.problem.assertions, (assignmentModel a.problem.context ints bools).Holds φ) :
    ¬ leaf.Valid policy := fun valid => by
  refine Integer.not_valid_of_assignment (policy := policy) a.encoded sorted sat
    fun w holds => ?_
  rw [Scoped.obligation_eq (Scoped.obligation_of_admit h)] at holds ⊢
  exact valid w fun f member => holds _ (List.mem_map_of_mem member)

/-- Supplied certificates bound to one leaf: integer lemmas over the direct encoding of an
admitted obligation that is exactly the leaf's obligation. -/
structure Scoped.Certificate (leaf : Scoped) where
  input : Input
  bound : leaf.obligation = .ok input.admitted.obligation

/-- Bind lemmas to the obligation the leaf admits. -/
def Scoped.Certificate.ofAdmit {a : Admitted} (h : leaf.admit = .ok a)
    (lemmas : Silmaril.Logic.Smt.DPLLT.Problem a.encoding.atoms) : Scoped.Certificate leaf :=
  ⟨⟨a, lemmas⟩, Scoped.obligation_of_admit h⟩

/-- Accepted integer certificates for every lemma and an accepted LRAT refutation of the
exact strengthened CNF of the bound input prove the leaf, in every policy. -/
theorem Scoped.Certificate.valid_of_lrat (c : Scoped.Certificate leaf)
    (accepted : ∀ C ∈ c.input.lemmas, ∃ e, Smt.DPLLT.Arith.checkClause leafKey _ C e = true)
    (proof : List Silmaril.Logic.SAT.LRAT.Step)
    (refutes : Silmaril.Logic.SAT.LRAT.check c.input.cnf proof = true) (policy : Policy.{u}) :
    leaf.Valid policy :=
  Scoped.valid_of_obligation c.bound (c.input.valid_of_lrat accepted proof refutes policy)

end Scoped

/-- A `BY ONLY` leaf's certificate is bound to its `Scoped` reading, whose obligation is the
same. -/
def Certificate.toScoped (c : Certificate leaf) : Scoped.Certificate leaf.toScoped :=
  ⟨c.input, c.bound⟩


end Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf
