module

public import Silmaril.SSA.BasePreservation.ProducerTest.Defs
import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Reduction
import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Alternative

/-!
# Unframed producer equations and unrestricted S2

New results on Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA` and
`docs/projects/compilers/ssa-v2/comparisons/base-producer-test.md`.
-/

public section
namespace SSA.BasePreservation.ProducerTest
open Ref SSA.Std BaseStructure Standard Escape Parameters RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {l : sig.LTy} {P R : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
  {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ (.arr A)}
  {t : RTm (model N) Γ l (.lab (.arr A))} {u : RTm (model N) (A :: Γ) l .reg}
  {c v : RTm (model N) Γ (.arr A) .reg} {m n : Mode} {ε δ : Fx}

/-! ## Composing a comparison at an unrelated return type -/

/-- Infer a single partial interface through every structural rule, including active invariance. -/
theorem split (h : Proven (.reg m L (.slet t c) P ε)) : Split t c P :=
  Proofs.split h

/-- Use an equation of producers inside an arbitrary typed binding. No common interface is required. -/
theorem bind (a : Proven (.reg m L (.slet t c) P ε)) (b : Proven (.reg n L (.slet t v) P δ))
    (e : Proven (.eqReg K c v P)) : Proven (.eqReg L (.slet t c) (.slet t v) P) :=
  Proofs.bind a b e

/-- Extract a typed call from the three ghost binders. Compare it to the written statement at unrestricted exits. -/
theorem statement (d : Proven (.reg m L (Standard.statement P Q u) R ε)) :
    Split (.lam u) (RTm.specTm P Q) R ∧
      Proven (.eqReg (exits (model N) Γ l) (.slet (.lam u) (RTm.specTm P Q)) (Standard.statement P Q u) R) :=
  Proofs.statement d

/-- Lift a producer equation at the caller input. Keep the actual exit, including all refinements. -/
theorem compare (a : Proven (.reg m L (.slet (.lam u) c) R ε))
    (b : Proven (.reg n L (Standard.statement P Q u) R δ)) (e : Proven (.eqReg K c (RTm.specTm P Q) R)) :
    Proven (.eqReg L (.slet (.lam u) c) (Standard.statement P Q u) R) :=
  Proofs.compare a b e

/-- A total nonblocking producer at the fresh exit is equal to its specification on the exact input. -/
theorem normalize (hp : HeapTypicality.Exact P) (hq : NoChoice Q) (hn : ε.nb)
    (d : Proven (.reg .tot (.arr A (freshExit Q) .one) c P ε)) :
    Proven (.eqReg (.arr A .top .one) c (RTm.specTm P Q) P) :=
  Proofs.normalize hp hq hn d

/-! ## All callers of one producer -/

variable {p : Code N Γ} {d e : Fx}

/-- The producer equation always holds in the parameter context before substitution. -/
theorem before (h : Proven p.typing) : Proven (equation p) :=
  Proofs.before h

/-- Specialization of the comparison reindexes both assertions, including the witness and the result. -/
theorem specialized (p : Code N Γ) (σ : Subst Γ Δ) :
    subst (heapSubst N) (equation p) σ =
      .eqReg (.arr p.A .top .one) (p.c.subst σ) (RTm.specTm (p.P.substS σ) (p.Q.substS σ.lift.lift))
        (p.P.substS σ) :=
  Proofs.specialized p σ

/-- Use the bare comparison under any frame and continuation, including those using extra caller names. -/
theorem call (u : Parameters.Call p Δ) (h : Proven (subst (heapSubst N) (equation p) u.args))
    (a : Proven (u.site d e).left) (b : Proven (u.site d e).right) : Proven (u.site d e).equation :=
  Proofs.call u h a b

/-- Given a partial typing with unrestricted return, the bare test is also necessary for all typed callers. -/
theorem callers_iff (σ : Subst Γ Δ)
    (h : Proven (.reg .part (.arr p.A .top .one) (p.c.subst σ) (p.P.substS σ) Fx.none)) :
    Proven (subst (heapSubst N) (equation p) σ) ↔
      ∀ (u : Parameters.Call p Δ), u.args = σ → ∀ d e,
        Proven (u.site d e).left → Proven (u.site d e).right → Proven (u.site d e).equation :=
  Proofs.callers_iff σ h

/-- Recover the original reindexed replacement from the bare equation and the two ordinary typings. -/
theorem substitute (s : Site N) (σ : Subst s.Γ Δ)
    (h : Proven (subst (heapSubst N) (equation (code s)) σ))
    (a : Proven (subst (heapSubst N) s.left σ)) (b : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) :=
  Proofs.substitute s σ h a b

/-- The same result for adding one variable of any sort. -/
theorem weaken (s : Site N) (B : sig.Ty) (h : Proven (wk B (equation (code s))))
    (a : Proven (wk B s.left)) (b : Proven (wk B s.right)) : Proven (wk B s.equation) :=
  Proofs.weaken s B h a b

/-- Any equivalent code typable at the stronger fresh exit suffices. The comparison may use any exit. -/
theorem alternative (σ : Subst Γ Δ) {v : RTm (model N) Δ (.arr p.A) .reg}
    {K : LTyR (model N) Δ (.arr p.A)} {ε : Fx} (hn : ε.nb)
    (d : Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) v (p.P.substS σ) ε))
    (e : Proven (.eqReg K (p.c.subst σ) v (p.P.substS σ))) : Proven (subst (heapSubst N) (equation p) σ) :=
  Proofs.alternative σ hn d e

/-- Reindex an equation with certified replacements. The second implementation has a producer certificate. -/
theorem certified {v : RTm (model N) Γ (.arr p.A) .reg} {K : LTyR (model N) Γ (.arr p.A)}
    (h : Producer p.Q v p.P) (e : WithProducers (.eqReg K p.c v p.P)) (σ : Subst Γ Δ) :
    Proven (subst (heapSubst N) (equation p) σ) :=
  Proofs.certified h e σ

/-- The coarse pointer observation passes the test, even though it has no producer certificate. -/
theorem observed (σ : Subst [] Γ) : Proven (subst (heapSubst N) (equation (Coarse.code N)) σ) :=
  Proofs.observed σ

/-! ## Exact criteria for unrestricted weakening -/

variable {j : Site.J N}

/-- Test the equation only where the added location is fresh for the old environment. -/
theorem fresh_iff (d : Proven p.typing) :
    Proven (wk Addr (equation p)) ↔ Proven (fresh p) :=
  Proofs.fresh_iff d

/-- Any S2 failure has a witness with no continuation, an escaping result and an ordinary weakened typing. -/
theorem failure (d : Proven j) (bad : ¬ Proven (wk A j)) :
    ∃ (Γ : Ctx sig) (p : Code N Γ), Escaping p ∧ Proven p.typing ∧ Proven (wk Addr p.typing) ∧
      Proven (equation p) ∧ ¬ Proven (fresh p) :=
  Proofs.failure d bad

/-- All four judgments weaken exactly when every typed producer passes the one-location test. -/
theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ Γ (p : Code N Γ), Proven p.typing → Proven (wk Addr (equation p)) :=
  Proofs.weakening_iff (N := N)

/-- It suffices to test inhabited, escaping producers with both ordinary typings. -/
theorem escaping_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ Γ (p : Code N Γ), Escaping p → Proven p.typing → Proven (wk Addr p.typing) → Proven (fresh p) :=
  Proofs.escaping_iff (N := N)

/-- Unrestricted S2 is equivalent to eliminating every use of parameterized replacement. -/
theorem conservative_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ j : Site.J N, Parameters.Checked j → Proven j :=
  Proofs.conservative_iff (N := N)

end SSA.BasePreservation.ProducerTest
