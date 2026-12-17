module

public import Silmaril.SSA.HeapTypicality.Observed.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Observed.Compare

/-! # Synthesizing a fresh-output implementation and its comparison

Independent proofs for **Neel Krishnaswami**'s base SSA calculus, §§4.10–11.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/base-observed-heaps.md`. -/

public section
namespace SSA.HeapTypicality.Observed
open Ref SSA.Std BaseStructure Standard BasePreservation Escape StagedObservation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {d n : ℕ}
  {r : RTm (model N) Γ (.arr A) .reg} {P : Assn (model N) Γ} {V : Assn (model N) (A :: Γ)}
  {Q : Assn (model N) (A :: Addr :: Γ)} {p : Parameters.Code N Γ}

/-- The path bounds and observation functionality survive any substitution. -/
theorem Path.subst (hr : Path A d n r) (σ : Subst Γ Δ) : Path A d n (r.subst σ) :=
  Proofs.reindex hr σ

/-- Safety and the postcondition on unframed executions of the original
give a total nonblocking typing of its staged implementation. The input
heaps need only have uniformly bounded size. -/
theorem total (hr : Path A d n r) (hp : Named P) (ok : LocalPost n r P V) :
    Proven (.reg .tot (.arr A V .one) (stage true r) P Fx.nbOnly) :=
  Proofs.total hr hp ok

/-- Build a partial typing of the original tree at unrestricted exits
without fresh-action typing or replacement. -/
theorem checkSafe (hr : Path A d n r) (h : ∀ γ, P.sat γ ⊆ safe r γ) :
    On (specs N) (effects N) ObservationRelay.Ordinary (.reg .part (.arr A .top .one) r P Fx.none) :=
  Proofs.checkSafe hr h

variable (σ : Subst Γ Δ)

/-- With exact input the staged implementation protects every caller name.
Neither the ordinary-reply safety test nor output uniqueness is needed here. -/
theorem strong (hr : Path A d n r) (hp : Exact P) (ok : LocalPost n r P (freshExit Q)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one)
      (stage true (r.subst σ)) (P.substS σ) Fx.nbOnly) :=
  Proofs.strong σ hr hp ok

/-- The backward check supplies the syntactic comparison in every caller context.
It makes no promises about the result or output heap. -/
theorem compare (hr : Path A d n r) (h : ∀ γ, P.sat γ ⊆ safe r γ) :
    Proven (.eqReg (.arr A .top .one) (r.subst σ) (stage true (r.subst σ)) (P.substS σ)) :=
  Proofs.compare σ hr h

/-- No premise derivation or supplied implementation. Check the exit only on
actual runs. Use `ProducerTest.call` to keep any typed continuation and frame. -/
theorem equation (hr : Path p.A d n p.c) (h : ∀ γ, p.P.sat γ ⊆ safe p.c γ)
    (ok : LocalPost n p.c p.P (freshExit p.Q)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ hr h ok

/-- The trial can use every rule, including fresh allocation and effect transfer.
The visible and isolated cases both follow. -/
theorem fresh (hr : Path p.A d n p.c) (h : ∀ γ, p.P.sat γ ⊆ safe p.c γ)
    (t : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) :=
  Proofs.fresh hr h t

/-! ## Applying the construction in the record rules -/

variable {j : Site.J N} {l k : sig.LTy} {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {t u : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (A :: Γ) k}

/-- Check only the producer paths at replacements. This transports all four judgments. -/
theorem Checked.substitute (h : Checked j) (τ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j τ) :=
  ProtectedNames.WithSites.substitute Proofs.site h τ

theorem Checked.weaken (h : Checked j) (C : sig.Ty) : Proven (wk C j) :=
  wk_subst j C ▸ Checked.substitute h (Subst.ofRen (Ren.wk (A := C)))

theorem Checked.der (h : Checked j) : Proven j := by
  have a := Checked.substitute h (Subst.id (ctx j))
  cases j <;>
    simp only [subst, ctx, LTyR.substS_id, Assn.substS_id, RuleCorrespondence.subst_identity] at a <;> exact a

/-- Unite the entry domains. The proofs need not have matching cuts. -/
theorem meet (h : Checked (.eqLab L t u M)) (g : Checked (.eqLab L t u U)) :
    Proven (.eqLab L t u (M.meet U)) :=
  BaseRuleRepair.meet_at_arguments h.der g.der (fun C _ => h.weaken C) (fun C _ => g.weaken C)

/-- Hide an entry witness, including when it appears in intermediate terms. -/
theorem ex (h : Checked (.eqLab L.wk t.wk u.wk B)) : Proven (.eqLab L t u B.ex) :=
  BaseRuleRepair.ex_at_arguments h.der (fun C _ => h.weaken C)

end SSA.HeapTypicality.Observed
