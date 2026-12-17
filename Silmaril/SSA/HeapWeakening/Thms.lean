module

public import Silmaril.SSA.HeapWeakening.Defs
import Silmaril.Proofs.SSA.HeapWeakening.Contexts
import Silmaril.Proofs.SSA.HeapWeakening.Example.Typing
import Silmaril.Proofs.SSA.HeapWeakening.Example.Boundary

/-! # Base weakening through recursive labels and fresh allocation

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/base-heap-weakening.md`. -/

public section
namespace SSA.HeapWeakening
open Ref SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence ObservationRelay HeapTypicality
open Silmaril.SSA.SpawnLaws (NoInhale)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {A : sig.Ty}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {R : Assn (model N) Δ}
  {r : RTm (model N) Γ l .reg} {x y : RTm (model N) Γ l (.lab k)}
  {M V : LTyR (model N) Γ k} {B : LTyR (model N) (A :: Γ) k}
  {m : Mode} {ε : Fx} {p : Parameters.Code N Γ} {j : Site.J N}

/-- Allocation expansion supplies the missing fresh-reply congruence. -/
theorem congruence : FreshCongruence (RuleCorrespondence.baseSpecs N) :=
  Proofs.congruence

/-- Pass every observation outside parallel syntax to a label. Preserve
the entire typing and derive the equation in the same heap table. -/
theorem region (d : WithHeap (.reg m L r P ε)) :
    WithHeap (.reg m L (relay true r) P ε) ∧ WithHeap (.eqReg L r (relay true r) P) :=
  region_all congruence d

/-- Includes well-founded feedback, existential entry domains and meets. -/
theorem label (d : WithHeap (.lab m L x M)) :
    WithHeap (.lab m L (relay true x) M) ∧ WithHeap (.eqLab L x (relay true x) M) :=
  label_all congruence d

/-! ## Tightening the fresh exit of one producer -/

/-- The implementation after relaying checks freshness against the whole
caller context. With no inhale it needs only totality at the old exit.
With confined inhales it also needs nonblocking and visible or unused
witnesses on enabled inputs. The original typing is unrestricted. -/
theorem strong (σ : Subst Γ Δ) (sub : R.Entails (p.P.substS σ))
    (h : ProtectedNames.Relayed true (relay true p.c) ∨
      ProtectedNames.Relayed false (relay true p.c) ∧ ε.nb ∧
        ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden p.Q ((model N).substEnv σ δ))
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) R ε)) :
    WithHeap (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one)
      (relay true (p.c.subst σ)) R Fx.nbOnly) :=
  Proofs.strong σ sub h d

/-- On any subdomain, derive equality of the *original* implementation
and its specification. The syntax may contain arbitrary label recursion,
observations, exhales and scheduler choice. No grade or visibility test. -/
theorem compare_noInhale (σ : Subst Γ Δ) (sub : R.Entails (p.P.substS σ)) (h : NoInhale p.c)
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) R ε)) :
    WithHeap (.eqReg (.arr p.A .top .one) (p.c.subst σ)
      (RTm.specTm (p.P.substS σ) (p.Q.substS σ.lift.lift)) R) :=
  Proofs.compare σ sub (.inl (relayed_of_noInhale h)) d

/-- The same subdomain test allowing name-confined inhales.
The non-isolation test only concerns parameters in the image of enabled inputs. -/
theorem compare_visible (σ : Subst Γ Δ) (sub : R.Entails (p.P.substS σ))
    (h : ProtectedNames.Relayed false (relay true p.c)) (hn : ε.nb)
    (visible : ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden p.Q ((model N).substEnv σ δ))
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) R ε)) :
    WithHeap (.eqReg (.arr p.A .top .one) (p.c.subst σ)
      (RTm.specTm (p.P.substS σ) (p.Q.substS σ.lift.lift)) R) :=
  Proofs.compare σ sub (.inr ⟨h, hn, visible⟩) d

/-- The substituted original typing suffices. No typing at the stronger exit is assumed. -/
theorem equation (σ : Subst Γ Δ) (h : Ready p (relay true p.c))
    (d : WithHeap (subst (heapSubst N) p.typing σ)) :
    WithHeap (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ h d

/-- The single-address comparison, using the trial on fresh inputs alone. -/
theorem fresh (h : Ready p (relay true p.c)) (d : WithHeap (ProtectedNames.trial p)) :
    WithHeap (ProducerTest.fresh p) :=
  Proofs.fresh h d

/-- No footprint or output test is required without inhales. -/
theorem fresh_of_noInhale (h : NoInhale p.c) (d : WithHeap (ProtectedNames.trial p)) :
    WithHeap (ProducerTest.fresh p) :=
  fresh (.inl (relayed_of_noInhale h)) d

/-- At a caller with an arbitrary frame and continuation, use the three
ordinary transported typings. The conclusion retains both original terms. -/
theorem site (s : Site N) (σ : Subst s.Γ Δ)
    (h : Ready (ProducerTest.code s) (relay true s.c) ∨ ¬ Collision s.Q σ)
    (c : WithHeap (subst (heapSubst N) s.produce σ))
    (a : WithHeap (subst (heapSubst N) s.left σ))
    (b : WithHeap (subst (heapSubst N) s.right σ)) : WithHeap (subst (heapSubst N) s.equation σ) :=
  Proofs.site s σ h c a b

/-! ## Substitution, weakening and entry equations -/

/-- Reuse the earlier finite-tree proof, including unrestricted producer premises. -/
theorem Checked.of_finite (h : HeapObservationCongruence.Checked j) : Checked j :=
  Proofs.previous h

/-- A recursive producer can use any number of actions and observations. -/
theorem Checked.noInhale (s : Site N) (h : NoInhale s.c)
    (p : Checked s.produce) (a : Checked s.left) (b : Checked s.right) : Checked s.equation :=
  .replace s (.inl (.inl (relayed_of_noInhale h))) p a b

/-- A replacement-free proof needs no syntax check. -/
theorem Checked.of_noReplace (h : On (RuleCorrespondence.baseSpecs N) (effects N) NoReplace j) : Checked j :=
  induction_step (fun _ _ hn hs => .infer hn hs (fun _ a => a.2)) h

/-- Forget the proof restriction without adding any rules. -/
theorem Checked.der (h : Checked j) : WithHeap j :=
  Proofs.derive h

/-- Transport all four judgments. At recursive replacements transport the
producer typing as well as the two endpoint typings. -/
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

/-- Any failure of S2 in the full table forces a failed replacement
under some pure substitution, despite transport of all three premises.
The producer must contain an inhale outside parallel syntax. Either an
inhale is unconfined or an enabled input admits an isolated output. -/
theorem failure (d : WithHeap j) (A : sig.Ty) (bad : ¬ WithHeap (wk A j)) :
    ∃ (s : Site N) (Θ : Ctx sig) (σ : Subst s.Γ Θ),
      (∀ {Ξ} (τ : Subst s.Γ Ξ), WithHeap (subst (heapSubst N) s.produce τ) ∧
        WithHeap (subst (heapSubst N) s.left τ) ∧ WithHeap (subst (heapSubst N) s.right τ)) ∧
      WithHeap s.equation ∧ ¬ WithHeap (subst (heapSubst N) s.equation σ) ∧ Collision s.Q σ ∧
      ¬ ObservationRelay.Ready (ProducerTest.code s) (ObservationRelay.relay true s.c) :=
  Proofs.failure d A bad

/-! ## A recursive choice after a fresh-only observation -/

namespace Example
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence ObservationRelay

variable (N : Type) [DecidableEq N] [Infinite N] {Δ : Ctx sig}

/-- One total nonblocking typing, using no replacement. -/
theorem typing : On (RuleCorrespondence.baseSpecs N) (HeapTypicality.effects N) NoReplace (code N).typing :=
  Proofs.typed

/-- Every parameter admits an isolated fresh output cell. -/
theorem isolated (γ : (model N).env [Addr]) : IsolatedCell.Hidden (code N).Q γ :=
  Proofs.isolated N γ

/-- No equation at all is derivable on the ordinary post, at any stoup. -/
theorem no_raw {K : LTyR (model N) [Addr, Addr] Blocks} {s : RTm (model N) [Addr, Addr] Blocks .reg} :
    ¬ WithHeap (.eqReg K (guard N) s (cell N)) :=
  Proofs.no_raw N

/-- Stopping at allocation leaves an observation of an unconfined footprint. -/
theorem stopped : ¬ Ready (code N) (relay false (code N).c) :=
  Proofs.stopped N

/-- The two-block fix is outside the finite grammar, at every pair of bounds. -/
theorem not_path (d n : ℕ) : ¬ HeapTypicality.Observed.Path .unit d n (code N).c :=
  Proofs.not_path N d n

/-- Both the recursive label and the allocation continuation are visited. -/
theorem ready : Ready (code N) (relay true (code N).c) :=
  .inl (relayed_of_noInhale (by trivial))

/-- All pure substitutions, including adding an arbitrary number of locations. -/
theorem comparison (σ : Subst [Addr] Δ) :
    WithHeap (subst (heapSubst N) (ProducerTest.equation (code N)) σ) :=
  HeapWeakening.equation σ (ready N) ((HeapWeakening.Checked.of_noReplace (typing N)).substitute σ)

end Example
end SSA.HeapWeakening
