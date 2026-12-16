module

public import Silmaril.SSA.BasePreservation.CallDomain.Defs
import Silmaril.Proofs.SSA.BasePreservation.CallDomain.Reduction

/-! Exact caller-domain reduction for the pinned base rules in Neel Krishnaswami's
*ssa-v2*. See `NOTICES/KrishnaswamiSSA` and the proof index in
`docs/projects/compilers/ssa-v2/comparisons/base-call-domain.md`. -/

public section

namespace SSA.BasePreservation.CallDomain

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {V X : Assn (model N) (A :: Γ)} {v : Tm sig .pure Γ A} {μ : Mode}
  {L : LTyR (model N) Γ l} {R : Assn (model N) Γ} {r : RTm (model N) (A :: Γ) l .reg} {ε : Fx}

/-- Strengthen the removed family in either mode. Only the selected footprint must be exact. -/
theorem tighten (hv : V.Entails X) (hd : ∀ γ, (X.fam γ).Determinate) (he : HeapTypicality.Exact (V.subst v))
    (hp : R.Entails ((V.subst v).star .top)) (d : Proven (.reg μ L (.exhale A X r) R ε)) :
    Proven (.reg μ L (.exhale A V r) R ε) ∧ Proven (.eqReg L (.exhale A X r) (.exhale A V r) R) :=
  Proofs.tighten hv hd he hp d

/-- Reverse direction at the same grade. Total refill may need a new room premise. -/
theorem loosen (hv : V.Entails X) (hd : ∀ γ, (X.fam γ).Determinate) (he : HeapTypicality.Exact (V.subst v))
    (hp : R.Entails ((V.subst v).star .top)) (d : Proven (.reg μ L (.exhale A V r) R ε)) :
    Proven (.reg .part L (.exhale A X r) R ε) ∧ Proven (.eqReg L (.exhale A V r) (.exhale A X r) R) :=
  Proofs.loosen hv hd he hp d

variable (s : Site N) (σ : Subst s.Γ Δ) {D : Assn (model N) Δ}

/-- Retype only on the owned heaps needed for this caller. Keep both original terms. -/
theorem localize (T : Assn (model N) Δ) (ht : T.Entails (s.P.substS σ)) (hd : D.Entails (T.star (s.F.substS σ)))
    (hc : Proven (.reg .tot (.arr s.A (freshExit (s.Q.substS σ.lift.lift)) .one) (s.c.subst σ) T ε))
    (hn : ε.nb) (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (compare s σ D) :=
  Proofs.localize s σ T ht hd hc hn hl hr

/-- On the part of the caller domain where freshness agrees, the equation always transports. -/
theorem unchanged (hd : D.Entails (input s σ)) (hg : ∀ δ w, w ∈ D.sat δ → w ∉ (changed s σ).sat δ)
    (hc : Proven (subst (heapSubst N) s.produce σ))
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (compare s σ D) :=
  Proofs.unchanged s σ hd hg hc hl hr

/-- A larger visible support and a live name are jointly necessary and sufficient. -/
theorem changed_iff (d : s.produce.Valid) (δ : (model N).env Δ) {p : Heap N}
    (hp : p ∈ (s.P.substS σ).sat δ) (w : Heap N) :
    w ∈ (changed s σ).sat δ ↔
      (∃ a : N, a ∈ supp δ ∧ a ∉ supp ((model N).substEnv σ δ)) ∧
        ¬ Live.Unbound s ((model N).substEnv σ δ) p :=
  Proofs.changed_iff s σ d δ hp w

/-- Discard every target input where the exits agree. No restrictions on the three proofs. -/
theorem remaining_iff (hc : Proven (subst (heapSubst N) s.produce σ))
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) ↔ Proven (remaining s σ) :=
  Proofs.remaining_iff s σ hc hl hr

/-- Keep exactly the callable, live inputs before substitution. Frame compatibility matters. -/
theorem core_iff (d : s.produce.Valid) (γ : (model N).env s.Γ) (p : Heap N) :
    p ∈ (core s).P.sat γ ↔ p ∈ s.P.sat γ ∧
      (∃ f w, f ∈ s.F.sat γ ∧ Join p f w) ∧ ¬ Live.Unbound s γ p :=
  Proofs.core_iff s d γ p

/-- All three ordinary premises survive restricting the site to its core. -/
theorem core_premises (hc : Proven (subst (heapSubst N) s.produce σ))
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) (core s).produce σ) ∧
    Proven (subst (heapSubst N) (core s).left σ) ∧ Proven (subst (heapSubst N) (core s).right σ) :=
  Proofs.core_premises s σ hc hl hr

/-- Equivalent test with a smaller producer input and a changed exhale in the statement. -/
theorem core_test (d : s.produce.Valid) (hc : Proven (subst (heapSubst N) s.produce σ))
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) ↔ Proven (remaining (core s) σ) :=
  Proofs.core_test s σ d hc hl hr

variable {j : Site.J N}

/-- Keep the added sort, producer, continuation and frame of an extracted obstruction. -/
theorem reduce (o : Obstruction N) :
    ∃ t : Obstruction N, t.site = core o.site ∧ t.added = o.added ∧ AlwaysLive t.site :=
  Proofs.reduce o

/-- Unrestricted S2 reduces to sites that are callable and live on every producer input. -/
theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ¬ ∃ o : Obstruction N, AlwaysLive o.site :=
  Proofs.weakening_iff (N := N)

/-- A failing region equation on an inhabited restricted input is necessary for any failure. -/
theorem failure (d : Proven j) (A : sig.Ty) (bad : ¬ Proven (wk A j)) :
    ∃ o : Obstruction N, AlwaysLive o.site ∧
      let σ := Subst.ofRen (Ren.wk (Γ := o.site.Γ) (A := o.added))
      ¬ Proven (remaining o.site σ) ∧ ∃ δ w, w ∈ ((input o.site σ).and (changed o.site σ)).sat δ :=
  Proofs.failure d A bad

end SSA.BasePreservation.CallDomain
