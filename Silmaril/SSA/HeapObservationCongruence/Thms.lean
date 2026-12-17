module

public import Silmaril.SSA.HeapObservationCongruence.Defs
import Silmaril.Proofs.SSA.HeapObservationCongruence.Contexts
import Silmaril.Proofs.SSA.HeapObservationCongruence.Guarded

/-! # Staging observations through fresh allocation

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/base-observation-congruence.md`. -/

public section
namespace SSA.HeapObservationCongruence
open Ref SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence StagedObservation HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {ε : Fx} {m : Mode}

/-- Cross fresh allocations even with active read-only invariance and
effect transfer. Staging leaves existing labels and parallel nodes intact.
The region need not be a finite producer. -/
theorem staged (d : WithHeap (.reg m L r P ε)) :
    WithHeap (.reg m L (stage true r) P ε) ∧ WithHeap (.eqReg L r (stage true r) P) :=
  Proofs.staged d

/-! ## Unrestricted substitutions into a finite producer -/

variable {A : sig.Ty} {t : RTm (model N) Γ (.arr A) .reg} {U : LTyR (model N) Γ (.arr A)}
  {d n : ℕ} {p : Parameters.Code N Γ} {K : LTyR (model N) Γ (.arr p.A)}

/-- At unrestricted exits the inline code itself has a partial typing
in the empty table without replacement. Fresh action typing is allowed. -/
theorem partial_at_top (σ : Subst Γ Δ) (path : Observed.Path A d n t) (h : WithHeap (.reg m U t P ε)) :
    On (specs N) (effects N) NoReplace (.reg .part (.arr A .top .one) (t.subst σ) (P.substS σ) Fx.none) :=
  Proofs.partial_at_top σ path h

/-- From any typing in the full heap table, compare the original with its
staged version at every substitution. The conclusion needs only the
separately typed allocation equation. It forgets the original exit. -/
theorem compare (σ : Subst Γ Δ) (path : Observed.Path A d n t) (h : WithHeap (.reg m U t P ε)) :
    WithAlloc (.eqReg (.arr A .top .one) (t.subst σ) (stage true (t.subst σ)) (P.substS σ)) :=
  Proofs.compare σ path h

/-- Type the producer at any exit. Check the requested output only on
actual unframed runs. The code record still requires exact input and
`NoChoice` at each fixed witness. No alias or visibility test is needed. -/
theorem equation (σ : Subst Γ Δ) (path : Observed.Path p.A d n p.c) (h : WithHeap (.reg m K p.c p.P ε))
    (ok : LocalPost n p.c p.P (freshExit p.Q)) :
    WithAlloc (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ path h ok

/-- One partial typing at the original fresh exit suffices. No typing
in the larger context, totality proof or effect guarantee is needed. -/
theorem of_typing (σ : Subst Γ Δ) (path : Observed.Path p.A d n p.c) {φ : Fx}
    (h : WithHeap (.reg m (.arr p.A (freshExit p.Q) φ) p.c p.P ε)) :
    WithAlloc (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  equation σ path h (Proofs.localPost h)

/-- The single-address comparison follows for isolated and visible outputs alike. -/
theorem fresh (path : Observed.Path p.A d n p.c) (h : WithHeap (ProtectedNames.trial p)) :
    WithAlloc (ProducerTest.fresh p) :=
  Proofs.fresh path h

/-- The two caller typings may use arbitrary labels, frames and exits.
Only the finite producer needs a semantic local postcondition. -/
theorem call (u : Parameters.Call p Δ) (path : Observed.Path p.A d n p.c)
    (ok : LocalPost n p.c p.P (freshExit p.Q)) {δ δ' : Fx}
    (a : WithHeap (u.site δ δ').left) (b : WithHeap (u.site δ δ').right) : WithHeap (u.site δ δ').equation :=
  Proofs.call u path ok a b

/-- Reapply an ordinary replacement under arbitrary substitution.
Only the two caller typings need to have been transported already. -/
theorem site (s : Site N) (σ : Subst s.Γ Δ) (path : Observed.Path s.A d n s.c)
    (h : WithHeap s.produce) (a : WithHeap (subst (heapSubst N) s.left σ))
    (b : WithHeap (subst (heapSubst N) s.right σ)) : WithHeap (subst (heapSubst N) s.equation σ) :=
  Proofs.site s σ path h a b

/-! ## Substitution and entry records in the full heap table -/

variable {j : Site.J N} {k : sig.LTy} {x y : RTm (model N) Γ l (.lab k)}
  {M V : LTyR (model N) Γ k} {B : LTyR (model N) (A :: Γ) k}

/-- A replacement-free proof needs no syntax check. -/
theorem Checked.of_noReplace (h : On (RuleCorrespondence.baseSpecs N) (effects N) NoReplace j) : Checked j :=
  induction_step (fun _ _ hn hs => .infer hn hs (fun _ a => a.2)) h

/-- Forget the proof restriction without adding any rules. -/
theorem Checked.der (h : Checked j) : WithHeap j :=
  Proofs.derive h

/-- Transport all four judgments. Only producers of replacements to
be transported must be paths. Their own typing proofs are unrestricted. -/
theorem Checked.substitute (h : Checked j) (σ : Subst (ctx j) Δ) : WithHeap (subst (heapSubst N) j σ) :=
  Proofs.substitute h σ

/-- S2 for an added variable of any sort. -/
theorem Checked.weaken (h : Checked j) (C : sig.Ty) : WithHeap (wk C j) :=
  wk_subst j C ▸ h.substitute (Subst.ofRen (Ren.wk (A := C)))

/-- Unite two entry domains, keeping both partial endpoint typings.
The proof trees may have unrelated intermediate terms. -/
theorem meet (a : Entry L x y M) (b : Entry L x y V) :
    BaseRuleRepair.TypedEquation (RuleCorrespondence.baseSpecs N) (effects N) L x y (M.meet V) :=
  Proofs.meet a b

/-- Hide one entry witness even when intermediate terms depend on it. -/
theorem ex (e : Entry L.wk x.wk y.wk B) :
    BaseRuleRepair.TypedEquation (RuleCorrespondence.baseSpecs N) (effects N) L x y B.ex :=
  Proofs.ex e

/-! ## A visible pointer and a disabled alias -/

namespace Guarded
variable (N)

/-- Two names are generated, including the key of the temporary cell. -/
theorem path : Observed.Path Coarse.Data 5 2 (code N).c := Proofs.path N

/-- The closed code is total, deterministic and nonblocking in the empty table. -/
theorem typing : Proven (code N).typing := Proofs.typing N

/-- Rejecting an allocation alias fails the earlier backward safety test. -/
theorem rejects : SepAlg.emp ∉ Observed.safe (code N).c () := Proofs.rejects N

/-- The private name escapes in the return value on every allowed exit. -/
theorem visible : ProducerTest.Escaping (code N) ∧ ∀ γ, ¬ IsolatedCell.Hidden (code N).Q γ :=
  Proofs.visible N

/-- All caller substitutions work despite the failed safety test. -/
theorem comparison (σ : Subst [] Δ) :
    WithAlloc (subst (heapSubst N) (ProducerTest.equation (code N)) σ) :=
  of_typing (p := code N) σ (path N) (to_heap (of_base (typing N)))

end Guarded
end SSA.HeapObservationCongruence
