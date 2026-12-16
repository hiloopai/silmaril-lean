module

public import Silmaril.SSA.TraceComparison.Defs
public import Silmaril.SSA.TraceComparison.Pools.Thms
public import Silmaril.SSA.TraceComparison.Segments.Thms
import Silmaril.Proofs.SSA.TraceComparison.Before
import Silmaril.Proofs.SSA.TraceComparison.Bottom
import Silmaril.Proofs.SSA.TraceComparison.Exhaustion
import Silmaril.Proofs.SSA.TraceComparison.Silent

/-! Trace comparisons and feedback uniformity for **Neel Krishnaswami**'s *ssa-v2* pools.
New Silmaril proofs using the finite and mapped comparisons of rounds.
See NOTICES/KrishnaswamiSSA and the pool comparison headers for provenance. -/

public section

universe u

namespace SSA.Pool.RoundPrefix

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml Y}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
  {D : Finset 𝔸} {q q' : E.Q} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

/-- Every pool step before exhaustion is a pool step with any feedback
continuation. Moves retain their marks, and genuine bottoms survive. -/
theorem sim (d : A → Tree (thrSigF 𝔸 Fml S).R Y) :
    Sys.Sim (before M sem E) (sys M sem E) (Continues d) :=
  Proofs.sim d

/-- The same environment position witnesses divergence for every
continuation, including the original loop. -/
theorem divAt (r : PRel (Bnd d) InlRel σ ρ)
    (hv : DivBefore M sem E D σ q q') : DivAt M sem E D ρ q q' :=
  Proofs.divAt r hv

/-- Exact split for an arbitrary continued pool. The alternatives need
not be disjoint for a nondeterministic program. -/
theorem divAt_iff (r : PRel (Bnd d) InlRel σ ρ) :
    DivAt M sem E D ρ q q' ↔ DivBefore M sem E D σ q q' ∨ LiveBoundary M sem E d D σ ρ q q' :=
  Proofs.divAt_iff r

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {n : ℕ} {a : A}

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- Unrolling the sole initial thread leaves the table and run token alone. -/
theorem one (d : A → Tree (thrSigF 𝔸 Fml S).R Y) :
    PRel (Bnd d) InlRel (Cfg.one T t (Tree.rounds c n a) p o)
      (Cfg.one T t (Tree.cutOff c d n a) p o) :=
  ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩

/-- Either this many source rounds witness the divergence, or the source
can reach exhaustion with the same divergence still possible. -/
theorem dagger_divAt_iff (n : ℕ) :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q' ↔
      DivBefore M sem E D (Cfg.one T t (Tree.rounds c n a) p o) q q' ∨
      LiveBoundary M sem E (Tree.dagger c) D (Cfg.one T t (Tree.rounds c n a) p o)
        (Cfg.one T t (Tree.dagger c a) p o) q q' := by
  apply divAt_iff
  rw [← Tree.dagger_cutOff c n a]
  exact one _

/-- Any continuation that preserves immediate bottom can replay every
finite run to a bottom thread at the same known set and position. -/
theorem reach_bot_cutOff {B : Finset 𝔸} (hk : ∀ x, Tree.dagger c x = ⊥ → d x = ⊥)
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (B, ρ, q'))
    (hb : ρ.AtBot) :
    ∃ n υ, (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c d n a) p o, q) (B, υ, q') ∧
      υ.AtBot :=
  Proofs.reach_bot_cutOff hk hr hb

/-- Exhaustion alone can never witness pool divergence. -/
theorem not_divBefore (h : ∀ t ∈ σ.pool.dom, Awaiting σ t) : ¬ DivBefore M sem E D σ q q' :=
  Proofs.not_divBefore h

/-- A silent feedback loop diverges, although none of its finite
prefixes does. This holds even for a moving environment. -/
theorem silent {next : A → A} (h : ∀ a, c a = Tree.ret (Sum.inr (next a))) (a : A) :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q ∧
      ∀ n, ¬ DivBefore M sem E D (Cfg.one T t (Tree.rounds c n a) p o) q q :=
  Proofs.silent h a

variable [∀ k, Nominal 𝔸 (S.Arg k)] {Z : Type u}
  [Nominal 𝔸 A] [Nominal 𝔸 Z] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
  {sd s : Finset 𝔸} {c' : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {τ : A → Z}
  (H : UnifHyp M sem J J' sd c c' τ)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
  (hsd : sd ⊆ s) (ha : Supports (↑s : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
  (hm : (a, p) ∈ J s)

include H hle hsd ha hm in
/-- When the source loop at entry denotes bottom, the entire forward
order holds, even for infinitely many silent feedback returns. The
names of these states stay within the initial known set. -/
theorem unif_of_bot (hb : Tree.dagger c a = ⊥) :
    Le M sem s (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  Proofs.unif_of_bot H hle hsd ha hm hb

variable (hs : s ⊆ D) (hk : Start E D T t p o q)
  (ho : StopOk sem (fun _ => ∅) o) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))

include H hle hsd ha hm hs hk ho hf

/-- A finite run to *any* bottom thread suffices, even when bottom
arises from infinite silent feedback after an active prefix. The
target may diverge by steps instead of reaching bottom. -/
theorem unif_divAt_of_reach_bot {B : Finset 𝔸}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (B, ρ, q'))
    (hb : ρ.AtBot) : DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' :=
  Proofs.unif_divAt_of_reach_bot H hle hsd ha hm hs hk ho hf hr hb

/-- Forward divergence at a fixed position with a finite round witness.
The state map can forget names and the pool-only tail can be infinite. -/
theorem unif_divAt (hv : DivBefore M sem E D (Cfg.one T t (Tree.rounds c n a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' :=
  (Le.unif_cutOff H hle n hsd ha hm).shows.divAt E D q t T o hs hk ho
    (fits_one_iff.mp hf) q' (divAt (one _) hv)

/-- Any failure of forward divergence requires live feedback requests
at every depth. This does not extract one coherent infinite run. -/
theorem liveBoundary_of_failure
    (hv : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q')
    (hn : ¬ DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q') (n : ℕ) :
    LiveBoundary M sem E (Tree.dagger c) D (Cfg.one T t (Tree.rounds c n a) p o)
      (Cfg.one T t (Tree.dagger c a) p o) q q' :=
  ((dagger_divAt_iff n).mp hv).resolve_left
    (fun h => hn (unif_divAt H hle hsd ha hm hs hk ho hf h))

/-- The different observation of infinitely many marked moves also
transfers when witnessed within a finite number of feedback rounds. -/
theorem unif_infs (hv : (before M sem E).Inf (D, Cfg.one T t (Tree.rounds c n a) p o, q)) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q :=
  (Le.unif_cutOff H hle n hsd ha hm).shows.infs E D q t T o hs hk ho
    (fits_one_iff.mp hf) ((sim _).inf ⟨rfl, rfl, one _⟩ hv)

end SSA.Pool.RoundPrefix
