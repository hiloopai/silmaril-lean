module

public import Silmaril.SSA.RootedMeet.Defs
public import Silmaril.SSA.RecordBasis.Thms
import Silmaril.Proofs.SSA.RootedMeet.Prefix
import Silmaril.Proofs.SSA.RootedMeet.Rename
import Silmaril.Proofs.SSA.RootedMeet.Entries
import Silmaril.Proofs.SSA.RootedMeet.Separate
import Silmaril.Proofs.SSA.RootedMeet.Terminal

/-!
# Binary label equations and rooted heaps

Independent Silmaril proofs for Neel Krishnaswami's base calculus.
`meet_loc_iff` bounds the test on the domain of **one** remaining equation.
`meet_of_separates` and `meet_of_numerals` give sufficient conditions
on the domains alone. See `docs/ssa/ssa-v2/comparisons/rooted-meet.md`.
-/

public section
namespace SSA.RootedMeet

open Ref Nom SSA.Std RecordBasis RecordObstruction BasePreservation.Visibility
open Relation (ReflTransGen)

variable {N : Type}

section Pointers
variable {x a : N} {p q r : Heap N} {m n : ℕ}

/-- Reachability, including that of an unallocated tail, is monotone in a rooted prefix. -/
theorem Below.reachable (h : Below x p q) (t : Reachable {x} p a) : Reachable {x} q a :=
  Proofs.reachable h t

theorem Below.trans (h : Below x p q) (k : Below x q r) : Below x p r :=
  Proofs.below_trans h k

theorem Below.numeral (h : Below x p q) (t : Numeral x p n) : Numeral x q n :=
  Proofs.below_numeral h t

theorem Numeral.unique (u : Numeral x p m) (v : Numeral x p n) : m = n :=
  Proofs.numeral_unique u v

variable [DecidableEq N] {D : Set (Heap N)}

theorem Below.smul (π : FinPerm N) (h : Below x p q) : Below (π x) (π • p) (π • q) :=
  Proofs.below_smul π h

/-- Sharing a framed whole amounts to agreeing wherever both heaps are allocated. -/
theorem compatible_iff : Compatible p q ↔ ∀ i ∈ p.dom, i ∈ q.dom → p.val i = q.val i :=
  Proofs.compatible_iff

/-- Necessary at any root for any domain, even without invariance or infinite names. -/
theorem common_prefix (hp : p ∈ D) (path : ReflTransGen (Edge D) p q) (x : N) :
    ∃ r ∈ D, Below x r p ∧ Below x r q :=
  Proofs.common_prefix hp path x

variable [Infinite N]

/-- One renaming gives a heap compatible with both endpoints. It fixes every reachable name. -/
theorem move_common_prefix (left : Below x r p) (right : Below x r q) :
    ∃ π : FinPerm N, (∀ a, Reachable {x} r a → π a = a) ∧
      Compatible (π • r) p ∧ Compatible (π • r) q :=
  Proofs.move_common_prefix left right

/-- If the domain is closed under permutations fixing one root, reachability takes at most
two edges. Membership matters because a reflexive path exists even outside the domain. -/
theorem path_iff_two (stable : ∀ (π : FinPerm N), π x = x → ∀ r ∈ D, π • r ∈ D)
    (hp : p ∈ D) (hq : q ∈ D) :
    ReflTransGen (Edge D) p q ↔ ∃ r, Edge D p r ∧ Edge D r q :=
  Proofs.path_iff_two stable hp hq

/-- An admitted common rooted prefix is also sufficient when only `x` can occur in the environment’s support. -/
theorem path_iff_prefix {Γ : Ctx sig} {δ : (model N).env Γ} (h : supp (𝔸 := N) δ ⊆ {x})
    {D : Assn (model N) Γ} (hp : p ∈ D.sat δ) (hq : q ∈ D.sat δ) :
    ReflTransGen (Edge (D.sat δ)) p q ↔ ∃ r ∈ D.sat δ, Below x r p ∧ Below x r q :=
  Proofs.path_iff_prefix h hp hq

end Pointers

variable [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {P Q : Assn (model N) (A :: Γ)} {δ : (model N).env (A :: Γ)}
  {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}

/-- Pointwise characterization. Only this input's support is bounded. Overlap counts as P. -/
theorem core_at_iff {w : Heap N} (bound : (supp (𝔸 := N) δ).card ≤ 1) :
    w ∈ (core P Q).sat δ ↔ Across ((unknown P Q).sat δ) (P.sat δ) w :=
  Proofs.core_at_iff bound

theorem core_eq_twoStep (small : OneName (unknown P Q)) :
    core P Q = twoStep (unknown P Q) P :=
  Proofs.core_eq_twoStep small

/-- An equivalence of finite derivations for the same clients and exits.
The right side requires a single proof on the entire two-edge domain. -/
theorem meet_iff (d : EqAt L t u P) (e : EqAt L t u Q) (small : OneName (unknown P Q)) :
    EqAt L t u (P.or Q) ↔ EqAt L t u (twoStep (unknown P Q) P) :=
  Proofs.meet_iff d e small

/-- Exact test for the absence of exclusive crossings under the one-name bound. -/
theorem separates_iff {x : N} (hx : supp (𝔸 := N) δ ⊆ {x}) {D : Assn (model N) (A :: Γ)}
    (sub : D.sat δ ⊆ P.sat δ ∪ Q.sat δ) :
    RootSeparates (D.sat δ) (P.sat δ) (Q.sat δ) ↔
      ¬ Crosses (D.sat δ ∩ P.sat δ) (D.sat δ ∩ Q.sat δ) :=
  Proofs.separates_iff hx sub

/-- Derive the meet by separating each exclusive pair on the unknown minimal inputs.
There is no support bound or requirement to choose a root equivariantly. -/
theorem meet_of_separates (d : EqAt L t u P) (e : EqAt L t u Q)
    (sep : ∀ δ, RootSeparates ((unknown P Q).sat δ) (P.sat δ) (Q.sat δ)) :
    EqAt L t u (P.or Q) :=
  Proofs.meet_of_separates d e sep

/-- A different terminal numeral on each side suffices. Pointer paths may have arbitrary
length, and their last keys need not be the same. The clients need not traverse the paths. -/
theorem meet_of_numerals (d : EqAt L t u P) (e : EqAt L t u Q)
    (h : ∀ δ, ∃ x m n, m ≠ n ∧ (∀ p ∈ P.sat δ, Numeral x p m) ∧
      ∀ q ∈ Q.sat δ, Numeral x q n) :
    EqAt L t u (P.or Q) :=
  Proofs.meet_of_numerals d e h

section Location
variable {X Y : Assn (model N) [.base .loc]} {H : LTyR (model N) [] l}
  {f g : RTm (model N) [] l (.lab (.arr (.base .loc)))}

theorem oneName_loc (X : Assn (model N) [.base .loc]) : OneName X :=
  Proofs.oneName_loc X

theorem unknown_loc (X Y : Assn (model N) [.base .loc]) : unknown X Y = basis (X.or Y) :=
  Proofs.unknown_loc X Y

/-- In empty context with a location argument, the two-edge test uses just the joint basis. -/
theorem meet_loc_iff (d : EqAt H f g X) (e : EqAt H f g Y) :
    EqAt H f g (X.or Y) ↔ EqAt H f g (twoStep (basis (X.or Y)) X) :=
  Proofs.meet_loc_iff d e

/-- Derive the binary equation at the union for all pairs of rooted terminal numerals. -/
theorem meet_terminal {m n : ℕ} (d : EqAt H f g (terminal N m)) (e : EqAt H f g (terminal N n)) :
    EqAt H f g ((terminal N m).or (terminal N n)) :=
  Proofs.meet_terminal d e

end Location
end SSA.RootedMeet
