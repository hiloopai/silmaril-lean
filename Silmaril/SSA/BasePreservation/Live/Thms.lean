module

public import Silmaril.SSA.BasePreservation.Live.Defs
import Silmaril.Proofs.SSA.BasePreservation.Live.Test

/-!
# Base S2 for one-name producers with no surviving private name

New results for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-live-names.md`.
-/

public section

namespace SSA.BasePreservation.Live

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} (s : Site N)
variable {γ : (model N).env s.Γ} {p f w : Heap N} {j : Site.J N}

/-! ## Classify the results of any valid producer -/

/-- Including any compatible frame, the set of successful outcomes is exactly
the one prescribed by the statement. Fault and divergence are impossible. -/
theorem outcomes (d : s.produce.Valid) (h : p ∈ s.P.sat γ) (j : Join p f w) :
    (model N).M.OutIs (s.c.den γ) w (specOut s.Q γ f) :=
  Proofs.outcomes s d h j

/-- There is exactly one exit modulo renaming and discarding unused names. -/
theorem exists_unique (d : s.produce.Valid) (h : p ∈ s.P.sat γ) (j : Join p f w) :
    ∃! o, (model N).M.ExitsTo (s.c.den γ) w o :=
  Proofs.exists_unique s d h j

/-- On any inhabited input, every fresh witness admits a result and heap. -/
theorem at_name (d : s.produce.Valid) (hp : p ∈ s.P.sat γ) {a : N} (ha : a ∉ supp γ) :
    ∃ (x : (model N).ty s.A) (q : Heap N), q ∈ s.Q.sat ((γ, a), x) :=
  Proofs.at_name s d hp ha

/-- Each such pair is realized up to restriction. -/
theorem realized (d : s.produce.Valid) (hp : p ∈ s.P.sat γ) {y : N} (hy : y ∉ supp γ)
    {x : (model N).ty s.A} {q : Heap N} (hq : q ∈ s.Q.sat ((γ, y), x)) :
    (model N).M.ExitsTo (s.c.den γ) p (Res.mk {y} (x, q)) :=
  Proofs.realized s d hp hy hq

/-- Testing any single admitted pair at a fresh witness suffices. -/
theorem unbound_iff (d : s.produce.Valid) (hp : p ∈ s.P.sat γ) {y : N} (hy : y ∉ supp γ)
    {x : (model N).ty s.A} {q : Heap N} (hq : q ∈ s.Q.sat ((γ, y), x)) :
    Unbound s γ p ↔ y ∉ supp (x, q) :=
  Proofs.unbound_iff s d hp hy hq

/-- Every actual run has the same live count, independent of its frame.
There is no disjointness hypothesis on the chosen representative of the run. -/
theorem count (d : s.produce.Valid) {γ : (model N).env s.Γ} {p f w : Heap N}
    (hp : p ∈ s.P.sat γ) (j : Join p f w) {B : Finset N} {x : (model N).ty s.A} {u : Heap N}
    (hx : (model N).M.Exits (s.c.den γ) w B x u) :
    (Unbound s γ p ∧ (B ∩ supp (x, u)).card = 0) ∨
      (¬ Unbound s γ p ∧ (B ∩ supp (x, u)).card = 1) :=
  Proofs.count s d hp j hx

/-- A read-only promise suffices even on programs using all ghost forms. -/
theorem read_only (d : s.produce.Valid) (hr : s.ε₀.ro) : ReturnsUnbound s :=
  Proofs.read_only s d hr

/-! ## Change the ambient context -/

theorem ReturnsUnbound.avoids {s : Site N} (h : ReturnsUnbound s) (σ : Subst s.Γ Δ) :
    ¬ Exposes s σ :=
  fun ⟨_, _, _, hp, _, _, hu⟩ => hu (h _ _ hp)

/-- Exact pointwise test. Either the substitution loses no name here, or
the producer leaves no bound name in the result and owned heap. -/
theorem fiber_iff (d : s.produce.Valid) (σ : Subst s.Γ Δ) (δ : (model N).env Δ)
    {p : Heap N} (hp : p ∈ (s.P.substS σ).sat δ) :
    (∀ x, (freshExit s.Q).sat ((model N).substEnv σ δ, x) =
      (freshExit (s.Q.substS σ.lift.lift)).sat (δ, x)) ↔
      supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∨ Unbound s ((model N).substEnv σ δ) p :=
  Proofs.fiber_iff s d σ δ hp

/-- Agreement of the fresh exits over the entire input domain. -/
theorem exits_iff (d : s.produce.Valid) (σ : Subst s.Γ Δ) :
    (∀ δ, ((s.P.substS σ).sat δ).Nonempty → ∀ x,
      (freshExit s.Q).sat ((model N).substEnv σ δ, x) =
        (freshExit (s.Q.substS σ.lift.lift)).sat (δ, x)) ↔ ¬ Exposes s σ :=
  Proofs.exits_iff s d σ

/-- Adding a single address already tests every input for live names. -/
theorem location_iff : ¬ Exposes s (Subst.ofRen (Ren.wk (A := Addr))) ↔ ReturnsUnbound s :=
  Proofs.location_iff s

/-- Keep the entire grade and total mode, allowing clashes on impossible inputs.
The ordinary substituted typing is a separate premise. -/
theorem retype (d : s.produce.Valid) (σ : Subst s.Γ Δ) (hn : ¬ Exposes s σ)
    (h : Proven (subst (heapSubst N) s.produce σ)) : Proven (s.target σ s.ε₀) :=
  Proofs.retype s d σ hn h

/-! ## Entire derivations and the remaining S2 case -/

/-- Includes both previously established local criteria. -/
theorem Tracked.of_covered (h : Covered j) : Tracked j :=
  Proofs.covered h

/-- Return an ordinary pinned derivation. -/
theorem Tracked.der (d : Tracked j) : Proven j :=
  Proofs.tracked_der d

/-- All four judgments, allowing arbitrary nesting and all other inference rules. -/
theorem Tracked.substitute (d : Tracked j) (σ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j σ) :=
  Proofs.tracked_subst d σ

theorem Tracked.weaken (d : Tracked j) (A : sig.Ty) : Proven (wk A j) :=
  wk_subst j A ▸ d.substitute (Subst.ofRen (Ren.wk (A := A)))

/-- A syntactic read-only test, with no additional simulation premise. -/
theorem Tracked.readOnly (hr : s.ε₀.ro) (d : Tracked s.produce)
    (hl : Tracked s.left) (hu : Tracked s.right) : Tracked s.equation :=
  .safe s (read_only s (Proofs.valid d.der) hr) d hl hu

/-- A failure anywhere forces a newly visible name and exactly one surviving
private name on an actual input. Use `exists_unique` and `count` at that input. -/
theorem obstruction (o : Obstruction N) :
    o.site.produce.Valid ∧ Exposes o.site (Subst.ofRen (Ren.wk (A := o.added))) ∧ ¬ o.site.ε₀.ro :=
  Proofs.obstruction o

namespace Test

/-- The one-name comparison passes the input-sensitive test. -/
theorem equation : Tracked (site N).equation :=
  Proofs.test

/-- The original exit test rejects this very site. -/
theorem clash : Collision (site N).Q (Subst.ofRen (Ren.wk (A := Addr))) :=
  Proofs.clash

/-- Neither of the original syntactic producer certificates applies. -/
theorem no_certificate : ¬ Producer (site N).Q (site N).c (site N).P :=
  Proofs.no_certificate

/-- No alternative typing can achieve nonblocking without region effect transfer. -/
theorem needs_transfer {L : LTyR (model N) params (.arr Addr)} {m : Mode} {ε : Fx} (h : ε.nb) :
    ¬ On (specs N) (HeapTypicality.effects N) (· ≠ .eqEffectReg) (.reg m L (site N).c (input N) ε) :=
  Proofs.needs_transfer h

/-- The producer has the full read-only grade and never returns a bound name. -/
theorem producer : Tracked (site N).produce ∧ ReturnsUnbound (site N) :=
  Proofs.tested

end Test
end SSA.BasePreservation.Live
