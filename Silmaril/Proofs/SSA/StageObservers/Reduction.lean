module

public import Silmaril.SSA.StageObservers.Defs
import Silmaril.SSA.StageObservers.Restriction.Thms
import Silmaril.SSA.StageObservers.Cutoff.Thms
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms

/-! Reduce the forward marked clause of Neel Krishnaswami's uniformity
problem to noncollecting observers and principals that must keep stepping. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Compare)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

variable [MulAction (FinPerm 𝔸) E.Q] {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {τ : A → X}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {sd D K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : Option Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}

namespace Proofs

/-- A finite bottom cutoff would suffice for every peer-only marked suffix.
No refinement premise is needed. -/
theorem needed_of_no_cutoff
    (h : UnifHypR M sem J J' sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (noCut : ¬ MarksAtCutoff M sem E K T t c a p tk q) :
    NeedsPrincipal M sem E t (K, Cfg.one T t (Tree.dagger c a) p tk, q) := by
  intro v path tail
  apply noCut
  apply marksAtCutoff_iff.mpr
  exact cutoff_of_peers h.hW h.hM h.hE h.hI h.hsem h.hJ h.hcs h.hc
    (sub.trans larger) (ha.mono (Finset.coe_subset.mpr larger)) (h.hJ D K larger mem) st fit path tail

/-- When no finite bottom cutoff succeeds, deleting collections preserves
the marked observation for this particular observer in both directions. -/
theorem infs_iff_withoutCollection
    (h : UnifHypR M sem J J' sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (noCut : ¬ MarksAtCutoff M sem E K T t c a p tk q) :
    let σ := Cfg.one T t (Tree.dagger c a) p tk
    Infs M sem E K σ q ↔ Infs M sem (withoutCollection E) K σ q := by
  have need := needed_of_no_cutoff h sub larger ha mem st fit noCut
  have valid := (h.valid_dagger sub (Tree.supports_ret_iff.mpr ha) mem).valid h.hW larger st (stopOk_empty tk) fit
  exact ⟨fun run => inf_withoutCollection valid run (active_of_needed st.id need),
    fun run => sim_withoutCollection.inf rfl run⟩

/-- A failure survives deletion of collection moves, with the same starting
data. No peer-only suffix or finite bottom cutoff can supply its marks. -/
theorem restrict_failure
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (marks : Infs M sem E K (Cfg.one T t (Tree.dagger c a) p tk) q)
    (bad : ¬ Infs M sem E K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q) :
    let H := withoutCollection E
    let σ := Cfg.one T t (Tree.dagger c a) p tk
    Start H K T t p tk q ∧ NeedsPrincipal M sem H t (K, σ, q) ∧ ¬ MarksAtCutoff M sem H K T t c a p tk q ∧
      Infs M sem H K σ q ∧ ¬ Infs M sem H K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q := by
  intro H σ
  have noCut : ¬ MarksAtCutoff M sem E K T t c a p tk q :=
    fun cut => bad (infs_of_cutoff h cmp sub larger ha mem st fit cut)
  have start : Start H K T t p tk q :=
    ⟨named_withoutCollection st.env, st.id, st.tbl, st.part, st.tok, st.state⟩
  have lost : ¬ Infs M sem H K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q :=
    fun run => bad (sim_withoutCollection.inf rfl run)
  have noCut' : ¬ MarksAtCutoff M sem H K T t c a p tk q :=
    fun cut => lost (infs_of_cutoff h cmp sub larger ha mem start fit cut)
  exact ⟨start, needed_of_no_cutoff h sub larger ha mem start fit noCut', noCut',
    (infs_iff_withoutCollection h sub larger ha mem st fit noCut).mp marks, lost⟩

/-- Fix the input and both reservations. Testing all observers for forward
marked transfer is equivalent to testing noncollecting observers whose
original run needs the principal and admits no bottom cutoff with infinitely many marks. -/
theorem infs_iff_noncollecting
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D) :
    let σ := Cfg.one T t (Tree.dagger c a) p tk
    let σ' := Cfg.one T t (Tree.dagger b (τ a)) p tk
    (∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (q : E.Q),
      Start E K T t p tk q → Fits sem σ (E.part q) → Infs M sem E K σ q → Infs M sem E K σ' q) ↔
    (∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (q : E.Q),
      Start E K T t p tk q → Fits sem σ (E.part q) → Noncollecting E →
      NeedsPrincipal M sem E t (K, σ, q) → ¬ MarksAtCutoff M sem E K T t c a p tk q →
      Infs M sem E K σ q → Infs M sem E K σ' q) := by
  intro σ σ'
  constructor
  · intro all E _ q st fits _ _ _
    exact all E q st fits
  · intro test E _ q st fits run
    by_contra bad
    obtain ⟨st', must, none, run', bad'⟩ := restrict_failure h cmp sub larger ha mem st fits run bad
    exact bad' (test (withoutCollection E) q st' fits noncollecting_withoutCollection must none run')

end Proofs
end SSA.Pool.StageObservers
