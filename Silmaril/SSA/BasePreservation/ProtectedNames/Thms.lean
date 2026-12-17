module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Defs
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Contexts
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Reduction
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.ReadOnly

/-! # Base weakening with active invariance and both effect-transfer rules

New syntactic proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/base-protected-names.md`.
-/

public section

namespace SSA.BasePreservation.ProtectedNames
open Ref SSA.Std BaseStructure Standard Footprints Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {i : sig.CTy}
  {A : sig.Ty} {P : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
  {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx} {j : Site.J N}

/-- Strengthen all exit effects to `one`. A read-only proof then yields every flag in the same mode. -/
theorem readOnly {L : LTyR (model N) Γ l} {m : Mode} {r : RTm (model N) Γ l .reg}
    (d : Proven (.reg m L r P ε)) (h : ε.ro) : Proven (.reg m (L.set .one) r P Fx.one) :=
  Proofs.readOnly L d h

/-- Heap code includes generation and exhale. No proof restriction is needed. -/
theorem heap {u : RTm (model N) Γ l i} (h : HeapCode u) : Check true u :=
  Proofs.heap_check u h

/-- Bounded ghost code passes the totality test even with effect transfer. -/
theorem bounded {u : RTm (model N) Γ l i} (h : Bounded u) : Check false u :=
  Proofs.bounded_check u h

/-! ## Retyping an arbitrary ordinary instance at the stronger fresh exit -/

variable (σ : Subst Γ Δ)

/-- Every earlier code certificate is still sufficient. -/
theorem Check.relayed {nb : Bool} {u : RTm (model N) Γ l i} (h : Check nb u) : Relayed nb u :=
  Proofs.relayed u h

/-- Tighten the fresh exit of relayed code on any domain of inputs using
only the parameter names. In a sound table, typing a direct jump gives an
entailment at its actual argument. This is the only use of soundness. -/
theorem tighten {ax : Table N} {nb : Bool} {R : Assn (model N) Δ}
    (sound : ∀ {j : Site.J N}, WithTable ax j → j.Valid)
    (hp : ∀ δ w, w ∈ R.sat δ → Nom.supp (𝔸 := N) w ⊆ Nom.supp ((model N).substEnv σ δ))
    (h : Relayed nb c)
    (d : WithTable ax (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) R ε)) :
    WithTable ax (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one)
      (c.subst σ) R (if nb then Fx.nbOnly else Fx.none)) :=
  Proofs.tighten σ sound hp h d

/-- Recover totality at the stronger exit with confined inhales and arbitrary observations before direct jumps. No uniqueness or grade premise. -/
theorem total_relayed (hp : Owned P) (h : Relayed false c)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.none) :=
  Proofs.total_relayed σ hp h d

/-- Without inhale, protect both results and heaps and derive nonblocking. -/
theorem nonblocking_relayed (hp : Owned P) (h : Relayed true c)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.nbOnly) :=
  Proofs.nonblocking_relayed σ hp h d

/-- Recover totality at the stronger exit even with confined inhales. No uniqueness or grade premise. -/
theorem total_exit (hp : Owned P) (h : Check false c)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.none) :=
  Proofs.total_exit σ hp h d

/-- Without inhale, also recover nonblocking regardless of the original grade. -/
theorem nonblocking_exit (hp : Owned P) (h : Check true c)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.nbOnly) :=
  Proofs.nonblocking_exit σ hp h d

/-- Nonblocking follows by either code test. The original proof may use all base rules. -/
theorem typed (hp : Owned P) (h : Eligible c Q σ) (hn : ε.nb)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.nbOnly) :=
  Proofs.typed σ hp h hn d

/-- The same result for a complete replacement site. Only the producer premise is needed. -/
theorem target (s : Site N) (τ : Subst s.Γ Δ) (h : Eligible s.c s.Q τ)
    (d : Proven (subst (heapSubst N) s.produce τ)) : Proven (s.target τ Fx.nbOnly) :=
  Proofs.target s τ h d

/-- Derive the unframed producer comparison. Use `ProducerTest.call` for arbitrary typed callers. -/
theorem equation {p : Code N Γ} (h : Eligible p.c p.Q σ) (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ h d

/-- Substitute through every supported inference, including nested replacement. -/
theorem Supported.substitute (d : Supported j) (τ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j τ) :=
  Proofs.substitute d τ

theorem Supported.weaken (d : Supported j) (B : sig.Ty) : Proven (wk B j) :=
  wk_subst j B ▸ d.substitute (Subst.ofRen (Ren.wk (A := B)))

theorem Supported.der (d : Supported j) : Proven j :=
  Proofs.derive d

/-! ## Residual S2 question for the original five contracts -/

variable {p : Code N Γ} {v : RTm (model N) Γ (.arr p.A) .reg}

/-- Pass the test on an edited producer. Keep the original terms in the equation. -/
theorem edited (e : ChangeExits.Edit p.c v) (h : Eligible v p.Q σ)
    (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.edited σ e h d

/-- Hide the fresh input to recover the producer typing in the original parameter context. -/
theorem original (d : Proven (trial p)) :
    Proven (.reg .tot (.arr p.A (freshExit p.Q) .one) p.c p.P Fx.nbOnly) :=
  Proofs.original d

/-- Testing only fresh inputs is equivalent to testing the ordinary weakening at the nonblocking grade. -/
theorem trial_iff :
    Proven (trial p) ↔ Proven (wk Addr (.reg .tot (.arr p.A (freshExit p.Q) .one) p.c p.P Fx.nbOnly)) :=
  Proofs.trial_iff

/-- A single typing on fresh inputs suffices when a typed edit passes the code test. -/
theorem trial_edited (d : Proven (trial p)) (e : ChangeExits.Edit p.c v)
    (h : Eligible v p.Q (Subst.ofRen (Ren.wk (A := Addr)))) : Proven (ProducerTest.fresh p) :=
  Proofs.trial_edited d e h

/-- Any failure of syntactic weakening forces a comparison failure on this restricted class. -/
theorem failure (d : Proven j) (bad : ¬ Proven (wk A j)) :
    ∃ (Γ : Ctx sig) (p : Code N Γ), ProducerTest.Escaping p ∧ Proven (trial p) ∧ Proven (ProducerTest.equation p) ∧
      (∀ v, ChangeExits.Edit p.c v → ¬ Eligible v p.Q (Subst.ofRen (Ren.wk (A := Addr)))) ∧
      ¬ Proven (ProducerTest.fresh p) :=
  Proofs.failure d bad

/-- The remaining implication is necessary and sufficient for unrestricted S2 in all four judgments. -/
theorem residual_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ Γ (p : Code N Γ), ProducerTest.Escaping p →
        (∀ v, ChangeExits.Edit p.c v → ¬ Eligible v p.Q (Subst.ofRen (Ren.wk (A := Addr)))) →
        Proven (trial p) → Proven (ProducerTest.fresh p) :=
  Proofs.residual_iff (N := N)

/-- To substitute through nested replacements it suffices to reconstruct
the bare producer equations at the checked sites. The three premise
typings are transported by the induction itself. -/
theorem WithSites.substitute {ok : Site N → Prop}
    (solve : ∀ {Θ} (s : Site N), ok s → ∀ τ : Subst s.Γ Θ,
      Proven (subst (heapSubst N) s.produce τ) →
      Proven (subst (heapSubst N) (ProducerTest.equation (ProducerTest.code s)) τ))
    (d : WithSites ok j) (σ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j σ) :=
  Proofs.substituteSites solve d σ

end SSA.BasePreservation.ProtectedNames
