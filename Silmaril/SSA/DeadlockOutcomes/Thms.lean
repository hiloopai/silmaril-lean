module

public import Silmaril.SSA.DeadlockOutcomes.Defs
public import Silmaril.SSA.ClosedPoolSafety.Thms
import Silmaril.Proofs.SSA.DeadlockOutcomes.Closed
import Silmaril.Proofs.SSA.DeadlockOutcomes.Steps

/-!
# Deadlock-sensitive observations of Neel Krishnaswami’s SSA scheduler
-/

public section

universe u

namespace SSA.DeadlockOutcomes

open Nom SepAlg
open scoped Pointwise ProdAlg

section Operational

variable {R : Type u} {O O' O'' : Set (Outcome R)}

theorem below_refl (O : Set (Outcome R)) : Below O O :=
  Proofs.below_refl O

theorem below_trans (h : Below O O') (k : Below O' O'') : Below O O'' :=
  ⟨fun a ha hn => k.1 a (h.1 a ha hn) hn, fun hd => h.2 (k.2 hd)⟩

/-- Both readings of refinement induce the same equality. -/
theorem below_both_iff : Below O O' ∧ Below O' O ↔ O = O' :=
  Proofs.below_both_iff

/-- The alternative order puts a pool with only blocked runs below every pool. -/
theorem deadlock_below (O : Set (Outcome R)) : Below {.deadlock} O :=
  ⟨fun _ h hn => (hn h).elim, fun _ => rfl⟩

/-- On fault-free programs the missing observation is exactly possible deadlock. -/
theorem eq_iff_legacy (hf : .fault ∉ O) (hf' : .fault ∉ O') :
    O = O' ↔ legacy O = legacy O' ∧ (.deadlock ∈ O ↔ .deadlock ∈ O') :=
  Proofs.eq_iff_legacy hf hf'

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {σ : St 𝔸 S X} {w : W} {c : Tree S.R X}
  {P : Set W} {Q : Set (X × W)}

/-- Forgetting blocked runs and masking faults recovers the pinned semantics, even on faults. -/
theorem legacy_outcomes : legacy (outcomes M c w) = M.out c w :=
  Proofs.legacy_outcomes

/-- Adequacy at all four tags, with exits compared up to renaming. -/
theorem outcomes_run (hE : M.Equivariant) :
    outcomes M.withSched (run σ) w = pool M σ w :=
  Proofs.outcomes_run hE

theorem legacy_pool (hE : M.Equivariant) : legacy (pool M σ w) = M.withSched.out (run σ) w :=
  Proofs.legacy_pool hE

/-- Progress ensures that even a pool with no legacy outcome has an observation. -/
theorem pool_nonempty (hE : M.Equivariant) (hI : M.NoInvent) :
    (pool M σ w).Nonempty :=
  Proofs.pool_nonempty hE hI

theorem legacy_empty_iff (hE : M.Equivariant) (hI : M.NoInvent) :
    M.withSched.out (run σ) w = some ∅ ↔ pool M σ w = {.deadlock} :=
  Proofs.legacy_empty_iff hE hI

/-- Partial correctness allows both infinite and blocked runs. -/
theorem triple_iff :
    M.Triple c P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w →
      outcomes M c w ⊆ insert .deadlock (insert .diverge (framed Q g)) :=
  Proofs.triple_iff

/-- Adding nonblocking to partial correctness still admits divergence. -/
theorem partial_nb_iff :
    (M.Triple c P Q ∧ ∀ h ∈ P, ∀ g w, Join h g w → ¬ M.Blocked c w) ↔
      ∀ h ∈ P, ∀ g w, Join h g w → outcomes M c w ⊆ insert .diverge (framed Q g) :=
  Proofs.partial_nb_iff

/-- Total correctness requires a framed exit at every observation. -/
theorem tripleTotal_iff :
    M.TripleTotal c P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w → outcomes M c w ⊆ framed Q g :=
  Proofs.tripleTotal_iff

/-- The operational total triple has a nonvacuous characterization on the pool. -/
theorem pool_total_iff (hE : M.Equivariant) (hI : M.NoInvent) :
    M.withSched.TripleTotal (run σ) P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w →
      (pool M σ w).Nonempty ∧ pool M σ w ⊆ framed Q g :=
  Proofs.pool_total_iff hE hI

/-- Inclusion preserves total specifications from the larger set to the smaller one. -/
theorem total_of_subset {c' : Tree S.R X} (ht : M.TripleTotal c' P Q)
    (hs : ∀ h ∈ P, ∀ g w, Join h g w → outcomes M c w ⊆ outcomes M c' w) :
    M.TripleTotal c P Q :=
  tripleTotal_iff.mpr fun h hp g w hj =>
    (hs h hp g w hj).trans (tripleTotal_iff.mp ht h hp g w hj)

variable {σ' : St 𝔸 S X} {w' : W} {B : Finset 𝔸} {a : Outcome (Res 𝔸 (X × W))}

theorem restrict_empty : restrict ∅ a = a :=
  Proofs.restrict_empty

/-- A step prefixes any run, including an infinite one. -/
theorem prepend (hs : M.PoolStep σ w B σ' w') (ha : a ∈ pool M σ' w') :
    restrict B a ∈ pool M σ w :=
  Proofs.prepend hs ha

/-- Expansion is valid without equivariance. Divergence uses a greatest fixed point. -/
theorem pool_unfold :
    a ∈ pool M σ w ↔ a ∈ here M σ w ∨
      ∃ B σ' w' b, M.PoolStep σ w B σ' w' ∧ b ∈ pool M σ' w' ∧ a = restrict B b :=
  Proofs.pool_unfold

/-- An unfinished pool with no enabled thread has only a deadlock. -/
theorem disabled_only (hnd : ¬ ∃ x, σ.Done x) (hn : ∀ i, ¬ σ.Enabled i) :
    pool M σ w = {.deadlock} :=
  Proofs.disabled_only hnd hn

/-- The divergent tree witnesses that all-runs nonblocking does not imply termination. -/
theorem outcomes_bot : outcomes M (⊥ : Tree S.R X) w = {.diverge} :=
  Proofs.outcomes_bot

end Operational

open Ref ClosedPoolSafety

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} [Nonempty T.Fml] {Sg : Specs I} {𝓔 : CEffAlg T}
  {Ax : CAx T} {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []} {h g w : W}

/-- A derived total SSA region has a possible exit and only framed exits,
on the full ghost machine, without any fairness or nonblocking effect premise. -/
theorem typed_total (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
    (hsg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {R : CRule → Prop}
    (hr : ¬ R .eqEffectReg) (hlab : ¬ R .eqEffectLab)
    (hd : CDerOn Sg 𝓔 Ax R (.reg .tot (.arr A ((Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) :
    (pool I.M (closedPool r) w).Nonempty ∧
      pool I.M (closedPool r) w ⊆ framed (Machine.plus (exitPostT Q)) g :=
  Proofs.typed_total he hi h1 h2 hl hsg hr hlab hd hp hj

end SSA.DeadlockOutcomes
