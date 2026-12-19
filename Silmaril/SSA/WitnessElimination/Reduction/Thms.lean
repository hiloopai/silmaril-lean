module

public import Silmaril.SSA.WitnessElimination.Reduction.Defs
public import Silmaril.SSA.WitnessElimination.Thms
import Silmaril.Proofs.SSA.WitnessElimination.Reduction
import Silmaril.Proofs.SSA.WitnessElimination.Bounds

/-! # Exact residual tests for base existential label derivability

Independent work on Neel Krishnaswami's *ssa-v2* §4.11. The tests in
this module use the standard five actions, standard effects and the
empty region equation table. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.WitnessElimination
open Ref SSA.Std Nom RecordBasis RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
  {P : Assn (model N) (A :: Y :: Γ)}

/-- An unconditional disjunction for arbitrary label derivations. Each
test uses a single entry and one unrestricted exit. No test is asserted
to have an inhabitant. The context on the right may differ from the
original one. -/
theorem failure_iff : (∃ Γ Y, ExFailure N Γ Y) ↔
    (∃ Γ, ReducedFailure N Γ) ∨ (∃ Γ, NumberFailure N Γ) ∨ (∃ Γ, NameFailure N Γ) :=
  Proofs.failure_iff

/-- Each persistent failure refutes the original direction for exactly
that context and witness sort. -/
theorem original {accept : (model N).ty Y → Prop} (f : PersistentFailure N Γ Y accept) :
    ExFailure N Γ Y := Proofs.original f

/-- Dropping individual heaps, even at a crossing, costs the binary
test in this context. Use `remaining_iff` to avoid that hypothesis. -/
theorem uncovered_iff (m : ¬ ReducedFailure N Γ) (d : EqAt L.wk t.wk u.wk P)
    (es : List (Tm sig .pure Γ Y)) :
    EqAt L t u (hidden P) ↔ EqAt L t u (uncovered P es) :=
  Proofs.uncovered_iff m d es

/-- An equation cannot fail on an empty residual domain. -/
theorem active (d : EqAt L.wk t.wk u.wk P) {es : List (Tm sig .pure Γ Y)}
    (bad : ¬ EqAt L t u (uncovered P es)) :
    ∃ γ x w, w ∈ (uncovered P es).sat (γ, x) := Proofs.active d bad

variable {Q : Assn (model N) (A :: .base .val :: Γ)}
  {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}

/-- At each input the numerical test prescribes just one number. -/
theorem unique_number (h : OneOrbit Q) {n k : ℕ}
    (a : w ∈ Q.sat ((γ, Val.num n), x)) (b : w ∈ Q.sat ((γ, Val.num k), x)) : n = k :=
  Proofs.unique_number h a b

/-- The numbers in a persistent failure have no global bound. -/
theorem unbounded (d : EqAt L.wk t.wk u.wk Q)
    (num : ∀ γ x w y, w ∈ Q.sat ((γ, y), x) → ∃ n, y = Val.num n)
    (bad : ∀ es, ¬ EqAt L t u (uncovered Q es)) (bound : ℕ) :
    ∃ γ x w n, w ∈ Q.sat ((γ, Val.num n), x) ∧ bound < n :=
  Proofs.unbounded d num bad bound

variable {b : SBase} {R : Assn (model N) (A :: .base b :: Γ)}
  {T : Assn (model N) (A :: Aliases :: Γ)}

/-- The pure projection includes pointer introduction for stored values. -/
theorem project_triple (b : SBase) (γ : (model N).env Γ) (a : N) :
    (model N).val (project Γ b) (γ, triple a) = named b a :=
  Proofs.project_triple b γ a

/-- All 123 rules survive reindexing here, including replacement. -/
theorem diagonal_premise (d : EqAt L.wk t.wk u.wk R) :
    EqAt L.wk t.wk u.wk (diagonal R) := Proofs.diagonal_premise d

/-- Hiding the triple recovers the same name-only domain. -/
theorem diagonal_covers (h : ∀ γ x w y, w ∈ R.sat ((γ, y), x) → ∃ a, y = named b a) :
    hidden (diagonal R) = hidden R := Proofs.diagonal_covers h

/-- In the name test either every fiber is inside a finite support, or
every inhabited fiber is the entire complement of that support. The
support includes stored pointers, even when their targets are unowned. -/
theorem atom_domains (h : Uniform T) (shape : ∀ γ x w y, w ∈ T.sat ((γ, y), x) → ∃ a, y = triple a) :
    (∀ γ x w a, w ∈ T.sat ((γ, triple a), x) → a ∈ supp ((γ, x), w)) ∨
    (∀ γ x w, w ∈ (hidden T).sat (γ, x) → ∀ a, w ∈ T.sat ((γ, triple a), x) ↔ a ∉ supp ((γ, x), w)) :=
  Proofs.atom_domains h shape

end SSA.WitnessElimination
