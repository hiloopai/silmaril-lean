module

public import Silmaril.SSA.AssertionSigma.Limits.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Limits

/-! # The Boolean cases and the limits to effective completeness -/

public section

namespace Silmaril.SSA.AssertionSigma

variable {H G : Type*}

/-- The second dominance axiom is automatic over two truth values. -/
theorem bool_local_inf (S : Set Bool) (p q : Bool) (hp : p ∈ S) (hq : p = true → q ∈ S) :
    (p && q) ∈ S :=
  Proofs.bool_local_inf S p q hp hq

theorem bool_dominance (S : Set Bool) : true ∈ S ↔ S = {true} ∨ S = Set.univ :=
  Proofs.bool_dominance S

/-- For any group action, including finite permutations of heaps,
equivariant Boolean fibres containing truth are precisely the indicated ones. -/
theorem equivariant_fibres [Group G] [MulAction G H] (S : H → Set Bool) :
    (∀ h, true ∈ S h) ∧ (∀ (g : G) h, S (g • h) = S h) ↔
      ∃! U : Set H, (∀ (g : G) h, g • h ∈ U ↔ h ∈ U) ∧ S = fibre U :=
  Proofs.equivariant_fibres S

open Nat.Partrec.Code

/-- The transition is primitive recursive jointly in the code and state. -/
theorem searchStep_primrec : Primrec (fun p : Nat.Partrec.Code × ℕ => searchStep p.1 p.2) :=
  Proofs.searchStep_primrec

/-- The initial state has a finite exit exactly when the coded computation halts. -/
theorem search_iff (c : Nat.Partrec.Code) : () ∈ search c 0 ↔ (c.eval 0).Dom :=
  Proofs.search_iff c

theorem search_agrees_iff {B : Tests Unit} (t : Set.univ ∈ B) (c : Nat.Partrec.Code) :
    Agrees B {0} (search c) (fun _ => ∅) ↔ ¬ (c.eval 0).Dom :=
  Proofs.search_agrees_iff t c

/-- Even the single top continuation rules out a computably enumerable
sound and complete list of the codes whose loop agrees with divergence. -/
theorem agreement_not_re {B : Tests Unit} (t : Set.univ ∈ B) :
    ¬ REPred (fun c => Agrees B {0} (search c) (fun _ => ∅)) :=
  Proofs.agreement_not_re t

end Silmaril.SSA.AssertionSigma
