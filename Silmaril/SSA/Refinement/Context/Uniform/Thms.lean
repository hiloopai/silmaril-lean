module

public import Silmaril.SSA.Refinement.Context.Sync.Thms
public import Silmaril.SSA.Refinement.Context.Resume.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
public import Silmaril.SSA.Refinement.Context.Cut.Thms
import Silmaril.Proofs.SSA.Refinement.Context.BotLift
import Silmaril.Proofs.SSA.Refinement.Context.MappedRounds
import Silmaril.Proofs.SSA.Refinement.Context.Uniform

/-!
# Uniformity of SC loops for the five observations

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.2, 4.12,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. Uses his revised typed
uniformity hypotheses. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Context

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

section Cut

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A}
  {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}

/-- Exact characterization at the same observer endpoint, with no typing or
machine laws. Bottom is essential to the direction from a cut to the full loop. -/
theorem stuck_iff_botCut :
    StuckAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q' ↔
      ∃ n, StuckAt M sem E D (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n a) p o) q q' :=
  ⟨fun h => let ⟨n, replay⟩ := cut_stuck h; ⟨n, replay n le_rfl _⟩,
    fun ⟨n, hit⟩ => Proofs.botCut_stuck n hit⟩

end Cut

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {J₀ : Set (A × Part 𝔸 W Fml)}

/-- Transport the order through any finite number of rounds and map the final restart. -/
theorem rounds_map (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p :=
  Proofs.rounds_map H hle n hsd ha hm

/-- Transport the opposite comparison through finitely many rounds. -/
theorem rounds_back (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  Proofs.rounds_back H hle n hsd ha hm

/-- The fifth observation alone needs no name retention, even in the forward direction. -/
theorem stuck_map (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  Proofs.stuck_map H hle hsd ha hm

/-- Reflect a joint deadlock of the image loop without assuming name retention. -/
theorem stuck_back (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  Proofs.stuck_back H hle hsd ha hm

/-- Forward uniformity with the name and invariant conditions of the infinite-run theorem. -/
theorem uniform_map (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      NoFault.LeS M sem (fun _ => ∅) D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  Proofs.uniform_map H hJ₀ hN hle hsd ha hm

/-- Reverse uniformity for arbitrary supported maps taking one invariant into the other. -/
theorem uniform_back (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  Proofs.uniform_back H hle hsd ha hm

/-- Equivalence form of name-preserving loop uniformity. -/
theorem uniform_equiv (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      NoFault.EquivS M sem (fun _ => ∅) D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    NoFault.EquivS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  ⟨uniform_map H hJ₀ hN (fun D a p s n m => (hle D a p s n m).1) hsd ha hm,
    uniform_back H (fun D a p s n m => (hle D a p s n m).2) hsd ha hm⟩

end SSA.Refinement.Context
