module

public import Silmaril.SSA.BasePreservation.Escape.Defs
import Silmaril.Proofs.SSA.BasePreservation.Escape.Reduction

/-!
# Base S2 under Krishnaswami's original heap contracts

New results for *ssa-v2*. See `NOTICES/KrishnaswamiSSA` and
`docs/projects/compilers/ssa-v2/comparisons/base-escape.md`.
-/

public section

namespace SSA.BasePreservation.Escape

open Ref Nom SSA.Std BaseStructure BaseStructure.Standard SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {Q : Assn (model N) (A :: Addr :: Γ)} {j : Site.J N}

/-- Freshness relative to the new context always implies the transported promise. -/
theorem target_subset (σ : Subst Γ Δ) :
    (freshExit (Q.substS σ.lift.lift)).Entails ((freshExit Q).substS σ.lift) :=
  Proofs.target_subset σ

/-- Exact criterion for equality of the two exit assertions. This is a
statement about all admitted results and heaps, including unreachable ones. -/
theorem commute_iff (h : NoChoice Q) (σ : Subst Γ Δ) :
    (freshExit Q).substS σ.lift = freshExit (Q.substS σ.lift.lift) ↔ ¬ Collision Q σ :=
  Proofs.commute_iff h σ

/-- Adding one location already detects every possible escape. -/
theorem hidden_iff :
    Hidden Q ↔ ¬ Collision Q (Subst.ofRen (Ren.wk (A := Addr))) :=
  Proofs.hidden_iff

theorem Hidden.avoids (h : Hidden Q) (σ : Subst Γ Δ) : ¬ Collision Q σ :=
  fun ⟨_, _, _, _, hw, hx, _, ha⟩ => ha (h _ _ _ hw hx)

/-- Every framed run avoiding the new context and frame satisfies the stronger
exit. The producer may use all rules, including nested replacement. -/
theorem Site.framed_exit (s : Site N) (h : Proven s.produce) (σ : Subst s.Γ Δ)
    (δ : (model N).env Δ) {p f w u : Heap N} (hp : p ∈ (s.P.substS σ).sat δ) (hj : Join p f w)
    {B : Finset N} {x : (model N).ty s.A}
    (he : (model N).M.Exits ((s.c.subst σ).den δ) w B x u)
    (hb : Disjoint B (supp f ∪ supp δ)) :
    ∃ q, Join q f u ∧ q ∈ (freshExit (s.Q.substS σ.lift.lift)).sat (δ, x) :=
  Proofs.framed_exit s h σ δ hp hj he hb

/-- Semantic validity at the stronger exit, with totality and all original guarantees. -/
theorem Site.valid_target (s : Site N) (h : Proven s.produce) (σ : Subst s.Γ Δ) :
    (s.target σ s.ε₀).Valid :=
  Proofs.valid_target s h σ

theorem Site.retype (s : Site N) (σ : Subst s.Γ Δ)
    (hn : ¬ Collision s.Q σ) (h : Proven (subst (heapSubst N) s.produce σ)) :
    Proven (s.target σ s.ε₀) :=
  Proofs.retype s σ hn h

/-- Reapplying the rule needs only nonblocking at the stronger exit. -/
theorem Site.reapply (s : Site N) (σ : Subst s.Γ Δ) {ε : Fx}
    (hc : Proven (s.target σ ε)) (hb : ε.nb)
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) :=
  Proofs.reapply s σ hc hb hl hr

theorem wk_subst (j : Site.J N) (A : sig.Ty) :
    subst (heapSubst N) j (Subst.ofRen (Ren.wk (A := A))) = wk A j :=
  Proofs.wk_subst j A

/-- One unused product variable can carry the support of the whole target. -/
theorem subst_of_weaken (h : ∀ A, Proven (wk A j)) (σ : Subst (ctx j) Δ) :
    Proven (subst (heapSubst N) j σ) :=
  Proofs.subst_of_weaken h σ

theorem covered_of_noReplace (d : On (specs N) (HeapTypicality.effects N) NoReplace j) : Covered j :=
  induction_step (fun _ _ hn hs => .infer hn hs (fun _ h => h.2)) d

theorem Covered.der (d : Covered j) : Proven j :=
  Proofs.covered_der d

/-- No restrictions on modes, effects, syntax or the remaining inference rules. -/
theorem Covered.substitute (d : Covered j) (σ : Subst (ctx j) Δ) :
    Proven (subst (heapSubst N) j σ) :=
  Proofs.covered_subst d σ

theorem Covered.weaken (d : Covered j) (A : sig.Ty) : Proven (wk A j) :=
  wk_subst j A ▸ d.substitute (Subst.ofRen (Ren.wk (A := A)))

/-- Unrestricted reduction to a failing region equation at one replacement.
The site and added sort may differ from those of the original failure. -/
theorem obstruction_of_failure (d : Proven j) (A : sig.Ty) (failed : ¬ Proven (wk A j)) :
    Nonempty (Obstruction N) :=
  Proofs.obstruction_of_failure d A failed

/-- Exact remaining case, allowing any derivation of the target equation. -/
theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔ ¬ Nonempty (Obstruction N) :=
  ⟨fun h ⟨e⟩ => e.after (h _ _ e.before),
    fun h _ A d => Classical.byContradiction fun failed => h (obstruction_of_failure d A failed)⟩

end SSA.BasePreservation.Escape
