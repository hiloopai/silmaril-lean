module

/-!
# Restricting completed read-only queries

`F` is the file snapshot, `Q` includes SQL, bindings and explicit inputs, and
`R` is a complete answer. This has the shape of `Silmaril.Relational.QueryRel`.
All guards inspect the same triple. SQL LIMIT and OFFSET belong to the query.
-/

@[expose] public section

namespace Silmaril.SQLite.ReadOnly

universe u v w x y

abbrev Relation (F : Type u) (Q : Type v) (R : Type w) := F → Q → R → Prop

variable {F : Type u} {Q : Type v} {R : Type w} {K : Type x} {M : Type y}

abbrev Included (a b : Relation F Q R) := ∀ ⦃f q r⦄, a f q r → b f q r

def inter (a b : Relation F Q R) : Relation F Q R :=
  fun f q r => a f q r ∧ b f q r

/-- A guard can remove answers. Supplying it alone never constructs one. -/
def guarded (sql guard : Relation F Q R) : Relation F Q R := inter sql guard

/-- Select completed successes from a richer observation relation. The adapter
must return `none` for all failures and prefixes. It chooses the observation
of a whole answer, including labels, multiplicity and any guaranteed order. -/
def projectSuccess (run : Relation F Q K) (view : K → Option R) : Relation F Q R :=
  fun f q r => ∃ out, run f q out ∧ view out = some r

/-- Terminal observations and incomplete output are separate. -/
inductive Outcome (R : Type w) (Prefix : Type x) where
  | done (answer : R)
  | rejected
  | partialRows (rows : Prefix)
  | aborted (rows : Prefix)
  | failed (rows : Prefix)

/-- Project only successful completion, including a legitimate empty answer. -/
def completed (run : Relation F Q (Outcome R K)) : Relation F Q R :=
  fun f q r => run f q (.done r)

/-- Inclusive caps on independently supplied measurements. Zero is a real cap. -/
abbrev Limits (K : Type x) := K → Option Nat

def unlimited : Limits K := fun _ => none

def Tighter (small large : Limits K) : Prop :=
  ∀ k n, large k = some n → ∃ m, small k = some m ∧ m ≤ n

def within (measure : F → Q → R → K → Nat) (caps : Limits K) : Relation F Q R :=
  fun f q r => ∀ k n, caps k = some n → measure f q r k ≤ n

def withLimits (sql : Relation F Q R) (measure : F → Q → R → K → Nat)
    (caps : Limits K) : Relation F Q R :=
  guarded sql (within measure caps)

/-- Each constructor names one independent piece of evidence. Selecting a
level requires all evidence through that level on the same snapshot. -/
inductive Check where
  | quick | integrity | foreignKeys
  deriving DecidableEq, Repr

def rank : Option Check → Nat
  | none => 0
  | some .quick => 1
  | some .integrity => 2
  | some .foreignKeys => 3

def hasEvidence (evidence : F → Check → Prop) (level : Option Check) (f : F) : Prop :=
  ∀ c, rank (some c) ≤ rank level → evidence f c

def withIntegrity (sql : Relation F Q R) (evidence : F → Check → Prop)
    (level : Option Check) : Relation F Q R :=
  guarded sql (fun f _ _ => hasEvidence evidence level f)

/-- A key should include the resolved signature. A meaning includes every
observable aspect of the call, including failure or evaluation discipline. -/
abbrev Env (K : Type x) (M : Type y) := K → Option M

/-- Every retained entry has exactly its old meaning. -/
def Restricts (small large : Env K M) : Prop :=
  ∀ k m, small k = some m → large k = some m

/-- Resolution must cover every dependency, including implicit callbacks.
An adapter must establish this locality law for its evaluator. -/
def LocalOn (uses : F → Q → K → Prop) (sql : Env K M → Relation F Q R) : Prop :=
  ∀ a b f q, (∀ k, uses f q k → a k = b k) → ∀ r, sql a f q r → sql b f q r

/-- Missing entries reject the whole query, even for unused branches of a
resolved expression. The underlying semantics still has to succeed. -/
def withFunctions (sql : Env K M → Relation F Q R) (uses : F → Q → K → Prop)
    (env : Env K M) : Relation F Q R :=
  guarded (sql env) (fun f q _ => ∀ k, uses f q k → ∃ m, env k = some m)

/-- Vary all three restrictions independently on one evaluator and footprint. -/
def restricted {I : Type} (sql : Env K M → Relation F Q R) (uses : F → Q → K → Prop)
    (measure : F → Q → R → I → Nat) (evidence : F → Check → Prop)
    (env : Env K M) (caps : Limits I) (level : Option Check) : Relation F Q R :=
  withIntegrity (withLimits (withFunctions sql uses env) measure caps) evidence level

end Silmaril.SQLite.ReadOnly
