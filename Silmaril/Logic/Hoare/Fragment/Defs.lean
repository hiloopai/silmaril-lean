module

public import Silmaril.Logic.Hoare.Typed.Thms

/-!
# Typed fragments and their sequencing rules

A fragment has an entry interface and an output interface. Only the
fallthrough output of the left operand enters the right operand.
Functions, ABI contracts and closed control-flow graphs need not
themselves have a sequencing operation.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

/-- The output corresponding to an entry need not be the only possible
output index. No injectivity of `out` is assumed. The second operand
determines the entry to which the first operand falls through. -/
class Algebra (P : Program) where
  out : P.Input → P.Output
  skip (i : P.Input) : P.Code i (out i)
  seq {i j : P.Input} {o : P.Output} : P.Code i (out j) → P.Code j o → P.Code i o

open Algebra
variable (P : Program) [Algebra P]

/-- Laws on fragments, allowing syntactically different but equivalent programs. -/
class Lawful where
  equiv {i o} : Setoid (P.Code i o)
  skip_seq {i o} (a : P.Code i o) : equiv.r (seq (skip i) a) a
  seq_skip {i j} (a : P.Code i (out j)) : equiv.r (seq a (skip j)) a
  assoc {i j k o} (a : P.Code i (out j)) (b : P.Code j (out k)) (c : P.Code k o) :
    equiv.r (seq (seq a b) c) (seq a (seq b c))
  seq_congr {i j o} {a a' : P.Code i (out j)} {b b' : P.Code j o} :
    equiv.r a a' → equiv.r b b' → equiv.r (seq a b) (seq a' b')

variable {P} (L : HoareLogic P)

/-- Whether a logic observes only the chosen semantic equivalence.
No global setoid is installed on the carrier of raw syntax. -/
class Respects [Lawful P] : Prop where
  partial_iff {i o pre post} {a b : P.Code i o} (e : Lawful.equiv.r a b) :
    PartialCorrectness L pre a post ↔ PartialCorrectness L pre b post
  must_iff {i o pre} {a b : P.Code i o} (e : Lawful.equiv.r a b) :
    L.must pre a ↔ L.must pre b

/-- The post of an identity may record the relation between input and
output, even in logics whose preconditions are unary assertions. -/
class IdentityRules where
  idPost {i} : L.Pre i → L.Post i (out i)
  partial_skip {i} (p : L.Pre i) : PartialCorrectness L p (skip i) (idPost p)
  must_skip {i} (p : L.Pre i) : L.must p (skip i)

/-- `Compatible` checks the intermediate fallthrough, the composition
of the two postconditions and the escapes that bypass the second
fragment. No judgment about the second post is needed for `must_seq`. -/
class Rules where
  Compatible {i j o} : L.Post i (out j) → L.Pre j → L.Post j o → L.Post i o → Prop
  partial_seq {i j o p q r s t} {a : P.Code i (out j)} {b : P.Code j o} :
    PartialCorrectness L p a q → PartialCorrectness L r b s → Compatible q r s t →
      PartialCorrectness L p (seq a b) t
  must_seq {i j o p q r s t} {a : P.Code i (out j)} {b : P.Code j o} :
    PartialCorrectness L p a q → L.must p a → L.must r b → Compatible (o := o) q r s t →
      L.must p (seq a b)

end Silmaril.Logic.Hoare.Fragment
