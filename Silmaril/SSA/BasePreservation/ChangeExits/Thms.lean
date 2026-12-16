module

public import Silmaril.SSA.BasePreservation.ChangeExits.Defs
import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Parallel
import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Observed
import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Weakening

/-!
# Change refined exits and transport base equations through active invariance

New proofs for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-change-exits.md`.
-/

public section

namespace SSA.BasePreservation.ChangeExits
open Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg RecordSaturation CallDomain
open Conservativity.Sequential (embed)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A B : sig.Ty}
  {L K : LTyR (model N) Γ l} {P Q : Assn (model N) Γ} {ε δ : Fx} {m n μ : Mode}
  {r s t : RTm (model N) Γ l .reg}

/-! ## Standard effects, arbitrary contracts and equation tables -/

section
variable {S : Specs (model N)}
local notation "D" => Der S (HeapTypicality.effects N)

/-- Reuse a region comparison at unrelated exits that type both sides. No restriction on the syntax. -/
theorem region (a : D (.reg m L r P ε)) (b : D (.reg n L s P δ)) (e : D (.eqReg K r s P)) :
    D (.eqReg L r s P) :=
  Proofs.region a b e

/-- The old equation is equivalent to a test with all exits permissive and all inputs closed under frames. -/
theorem saturated_iff (a : D (.reg m L r P ε)) (b : D (.reg n L s P δ)) :
    D (.eqReg L r s P) ↔ D (.eqReg (exits (model N) Γ l) r s (P.star .top)) :=
  Proofs.saturated_iff a b

/-- If one side is read-only, keep the equation under the invariant and give the other side the same effect. -/
theorem invariant {F G : Assn (model N) Γ} (a : D (.reg m L r P ε)) (b : D (.reg n L s P δ))
    (e : D (.eqReg L r s P)) (h : ε.ro) (φ : Fx) :
    D (.reg n (((L.and G).star F).seq φ) s ((P.and G).star F) (ε.both φ)) ∧
      D (.eqReg (((L.and G).star F).seq φ) r s ((P.and G).star F)) :=
  Proofs.invariant a b e h φ

end

/-! ## S2 with the original five contracts and empty equation table -/

/-- Eliminate the exit contract from the fresh comparison. The two ordinary endpoint typings suffice. -/
theorem test_iff (s : Site N) (l : Proven (wk Addr s.left)) (r : Proven (wk Addr s.right)) :
    Proven (AddressTest.freshComparison s) ↔ Proven (test s) :=
  Proofs.test_iff s l r

/-- One test on the live, callable core decides unrestricted comparison after adding a location. -/
theorem site_iff (s : Site N) (c : Proven (wk Addr s.produce)) (l : Proven (wk Addr s.left))
    (r : Proven (wk Addr s.right)) : Proven (wk Addr s.equation) ↔ Proven (test (core s)) :=
  Proofs.site_iff s c l r

/-- Weakening every judgment is equivalent to just the saturated tests at live, callable sites. -/
theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
    (∀ s : Site N, AlwaysLive s → (∃ γ, (s.P.sat γ).Nonempty) →
      Proven (wk Addr s.produce) → Proven (wk Addr s.left) → Proven (wk Addr s.right) → Proven (test s)) :=
  Proofs.weakening_iff (N := N)

/-- Any obstruction must persist with unrestricted exits and a frame-closed input. -/
theorem failure {j : Site.J N} {A : sig.Ty} (h : Proven j) (b : ¬ Proven (wk A j)) :
    ∃ s : Site N, AlwaysLive s ∧ (∃ γ, (s.P.sat γ).Nonempty) ∧
      Proven (wk Addr s.produce) ∧ Proven (wk Addr s.left) ∧ Proven (wk Addr s.right) ∧
      Proven s.equation ∧ ¬ Proven (test s) :=
  Proofs.failure h b

/-! ## S7 under sequential region constructors -/

/-- Every edit is stable under simultaneous value substitution. -/
theorem Edit.subst (c : Edit r t) (σ : Subst Γ Δ) : Edit (r.subst σ) (t.subst σ) :=
  Proofs.edit_subst c σ

/-- Lift the previous rewrite of location inhales to the unrestricted test. -/
theorem generate (h : Generation.Generate r t) : Edit r t :=
  Proofs.generate h

/-- Keep the exact grade and mode, and derive the equation. All rules are allowed in the source typing. -/
theorem Edit.apply (c : Edit r t) (d : Proven (.reg μ L r P ε)) :
    Proven (.reg μ L t P ε) ∧ Proven (.eqReg L r t P) :=
  Proofs.apply_edit c d

variable {a b : RTm (model N) (Addr :: Γ) l .reg}

/-- At allocation, it suffices to type the original continuation at the ordinary postcondition, at any exits.
The auxiliary typing must be available after reindexing. -/
theorem allocation (v : Tm sig .pure Γ (sig.esrc .alloc)) (e : Edit a b)
    (h : ∀ {Θ} (σ : Subst Γ Θ), ∃ (X : LTyR (model N) Θ l) (φ : Fx),
      Proven (.reg .part X.wk (a.subst σ.lift) (allocSpec.postAt (v.subst σ) .unit) φ)) :
    Allocation v a b :=
  Proofs.allocation v e h

section
variable {x x' : RTm (model N) Γ (.arr A) .reg} {y y' : RTm (model N) Γ (.arr B) .reg}
  {r r' : RTm (model N) (B :: A :: Γ) l .reg}

/-- Simultaneously edit both threads and the join. This gives a typing only. -/
theorem parallel (u : Edit x x') (v : Edit y y') (w : Edit r r') (hx : x.Thr → x'.Thr) (hy : y.Thr → y'.Thr)
    (d : Proven (.reg μ L (.par x y r) P ε)) : Proven (.reg μ L (.par x' y' r') P ε) :=
  Proofs.parallel u v w hx hy d

end

/-! ## Changing the producer at a replacement site -/

/-- Use a different nonblocking total producer, keeping the caller frame and continuation. -/
theorem compare (s : Site N) {v : RTm (model N) s.Γ (.arr s.A) .reg} (g : Edit s.c v)
    (hl : Proven s.left) (hr : Proven s.right)
    (hb : Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) v s.P ε)) (hn : ε.nb) :
    Proven s.equation :=
  Proofs.compare s g hl hr hb hn

/-- Recover the reindexed equation from two ordinary reindexed typings and one stronger typing of the edited producer. -/
theorem substitute (s : Site N) (σ : Subst s.Γ Δ) {v : RTm (model N) s.Γ (.arr s.A) .reg}
    (g : Edit s.c v) (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ))
    (hb : Proven (({s with c := v} : Site N).target σ ε)) (hn : ε.nb) :
    Proven (subst (heapSubst N) s.equation σ) :=
  Proofs.substitute s σ g hl hr hb hn

/-- When the edited producer is an embedding, the original producer typing suffices. -/
theorem embedded (s : Site N) (w : Reg sig s.Γ (.arr s.A)) (g : Edit s.c (embed (model N) w))
    (hc : Proven s.produce) (σ : Subst s.Γ Δ)
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) :=
  Proofs.embedded s w g hc σ hl hr

/-- A failing comparison excludes all standard producer certificates reachable by these edits. -/
theorem obstruction (o : Obstruction N) {v : RTm (model N) o.site.Γ (.arr o.site.A) .reg}
    (g : Edit o.site.c v) : ¬ Producer o.site.Q v o.site.P :=
  Proofs.obstruction o g

/-- Eliminate parameterized replacement even if both endpoint proofs use active invariance. -/
theorem call {p : Parameters.Code N Γ} (u : Parameters.Call p Δ) {v : RTm (model N) Γ (.arr p.A) .reg} {d e : Fx}
    (g : Edit p.c v) (h : Producer p.Q v p.P)
    (hl : Proven (u.site d e).left) (hr : Proven (u.site d e).right) :
    Proven (u.site d e).equation :=
  Proofs.call u g h hl hr

/-! ## Exact tests for two escaping ghost producers -/

open Coarse (inspect)
open Weakening (ptr)

/-- The ordinary allocation postcondition suffices even though the observation forgets the stored pointer. -/
theorem stored (x : Var Γ Addr) :
    Edit (.op .alloc (ptr x) (inspect N .z)) (Weakening.storeLoad x) :=
  Proofs.stored x

/-- Remove the unit observation underneath generation and allocation. -/
theorem observed : Edit (Coarse.issue N []) (Weakening.code N) :=
  Proofs.observed

/-- Recover the comparison at any typed caller of the coarse observation producer. -/
theorem observed_call (u : Parameters.Call (Coarse.code N) Δ) {d e : Fx}
    (hl : Proven (u.site d e).left) (hr : Proven (u.site d e).right) :
    Proven (u.site d e).equation :=
  Proofs.observed_call u hl hr

/-- Exact syntactic test for all callers of the escaping observation, at any frame and continuation. -/
theorem observed_iff (u : Parameters.Call (Coarse.code N) Δ) :
    Proven (u.site .none .none).equation ↔
      Proven (u.site .none .none).left ∧ Proven (u.site .none .none).right :=
  Proofs.observed_iff u

/-- The same equivalence for the closed location inhale and temporary allocation. -/
theorem generated_iff (u : Parameters.Call (Generation.Test.code N) Δ) :
    Proven (u.site .none .none).equation ↔
      Proven (u.site .none .none).left ∧ Proven (u.site .none .none).right :=
  Proofs.generated_iff u

end SSA.BasePreservation.ChangeExits
