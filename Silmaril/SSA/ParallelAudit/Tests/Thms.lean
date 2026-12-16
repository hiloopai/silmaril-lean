module

public import Silmaril.SSA.ParallelAudit.Tests.Defs
import Silmaril.Proofs.SSA.ParallelAudit.Tests

/-! New proofs for **Neel Krishnaswami**'s closed test criterion
in `lab-assertions-threads.md` §10.5. -/

public section

universe u v

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 W Fml : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : HoleTy 𝔸 W Fml H} {s : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {ι : Type v}

/-- On typed fillings, the complete set of test answers determines contextual equality. -/
theorem Fill.ctxEq_iff_answers :
    Fill.CtxEq M sem ty s r r' ↔ Fill.Has M sem ty s r ∧ Fill.Has M sem ty s r' ∧
      Fill.answers M sem ty s r = Fill.answers M sem ty s r' :=
  ParallelProofs.ctxEq_iff_answers

variable (P : ι → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))

/-- A filling has the union type iff it has each branch type. Nonemptiness gives the support certificate. -/
theorem Fill.has_unionPre [Nonempty ι] :
    Fill.Has M sem (ty.unionPre P) s r ↔ ∀ i, Fill.Has M sem {ty with pre := P i} s r :=
  ParallelProofs.has_unionPre P

/-- Open equivalence splits pointwise even for the empty family. -/
theorem Fill.equiv_unionPre :
    Fill.Equiv M sem (ty.unionPre P) s r r' ↔ ∀ i, Fill.Equiv M sem {ty with pre := P i} s r r' :=
  ParallelProofs.equiv_unionPre P

/-- Each branch test is admitted at the union, including tests under forks and loops. -/
theorem Fill.testSets_unionPre (i : ι) :
    Fill.testSets M sem {ty with pre := P i} s ⊆ Fill.testSets M sem (ty.unionPre P) s :=
  ParallelProofs.testSets_unionPre P i

/-- The rule combining closed equalities is sound exactly when the tests
at the union factor through the family of branch tests on valid fillings.
This is the double orthogonality criterion. The decoder need not be computable. -/
theorem Fill.ctxEq_unionPre_iff [Nonempty ι] :
    (∀ r r', (∀ i, Fill.CtxEq M sem {ty with pre := P i} s r r') →
        Fill.CtxEq M sem (ty.unionPre P) s r r') ↔
    ∃ decode : (ι → Set (Set (Fill 𝔸 S Fml H))) → Set (Set (Fill 𝔸 S Fml H)),
      ∀ r, Fill.Has M sem (ty.unionPre P) s r →
        Fill.answers M sem (ty.unionPre P) s r = decode (fun i => Fill.answers M sem {ty with pre := P i} s r) :=
  ParallelProofs.ctxEq_unionPre_iff P

end SSA.Pool
