module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Parallel.Free
import Silmaril.Proofs.SSA.ContextsComparison.Parallel.Safety
import Silmaril.Proofs.SSA.ContextsComparison.Parallel.Tests

/-! # Open pool tests for Neel Krishnaswami’s parallel §§6.1 and 6.3 -/

public section

namespace SSA.ContextsComparison.Parallel

open Nom Heap GhostHeap InhalePar SepAlg Machine
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {k l m : 𝔸} {D : Finset 𝔸}

variable {F : Type} [Nominal 𝔸 F] {sem : F → Set (Part 𝔸 (Heap 𝔸) F)}

/-- In the older two-thread heap model the two tests agree in every fixed
frame. Embedded into the pinned run-token pools they fail even forward
refinement with no initial tokens. -/
theorem tests (hl : l ∈ D) (hm : m ∈ D) (hne : l ≠ m)
    (eqv : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) :
    (HM 𝔸).Agree (c1 l m) (c1' l m) {emp} ∧
    ¬ Pool.Le (HM 𝔸) sem D (c1 l m).thrF (c1' l m).thrF (emp, emp) :=
  Proofs.tests hl hm hne eqv

/-- Both subjects are partially safe from every owned heap with no tokens. -/
theorem tests_safe (hl : l ∈ D) (hm : m ∈ D) (h : Heap 𝔸) :
    Pool.SafeRet (HM 𝔸) sem D (c1 l m).thrF (h, emp) ∧
    Pool.SafeRet (HM 𝔸) sem D (c1' l m).thrF (h, emp) :=
  Proofs.tests_safe hl hm h

/-- Both orders are safe. The expectation that the free leaves room for
only one of the alternatives is unnecessary for safety. -/
theorem orders_safe (hk : k ∈ D) (hl : l ∈ D) (hne : k ≠ l) :
    Pool.SafeRet (HM 𝔸) sem D ((freeT l).bind fun _ => havocT k l).thrF (hStart k l, emp) ∧
    Pool.SafeRet (HM 𝔸) sem D ((havocT k l).bind fun _ => freeT l).thrF (hStart k l, emp) :=
  Proofs.orders_safe hk hl hne

/-- An independent free can enable a second alternative of a determinate
havoc. Open refinement from free-first to havoc-first fails on safe inputs. -/
theorem free_havoc (hk : k ∈ D) (hl : l ∈ D) (hne : k ≠ l)
    (eqv : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) :
    ¬ Pool.Le (HM 𝔸) sem D ((freeT l).bind fun _ => havocT k l).thrF
      ((havocT k l).bind fun _ => freeT l).thrF (hStart k l, emp) :=
  Proofs.free_havoc hk hl hne eqv

end SSA.ContextsComparison.Parallel
