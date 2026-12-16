module

public import Silmaril.SSA.Refinement.Context.Sync.Thms
public import Silmaril.SSA.Refinement.Context.Resume.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
public import Silmaril.SSA.Refinement.Context.Cut.Thms
import Silmaril.Proofs.SSA.Refinement.Context.MappedRounds
import Silmaril.Proofs.SSA.Refinement.Context.BotLift

/-! The fifth observation for Neel Krishnaswami’s uniformity theorem. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

private theorem finish {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    {x y : Tree (thrSigF 𝔸 Fml S).R Y}
    (four : LeRev M sem D x y p) (fifth : ShowsStuckS M sem (fun _ => ∅) D x y p) :
    NoFault.LeS M sem (fun _ => ∅) D x y p := by
  refine ⟨NoFault.Domain.of_safe four.safe, NoFault.Domain.of_safe four.safe',
    fun E _ K q t T o sub known tok fit => ⟨showsLeS_iff.mp four.shows E K q t T o sub known tok fit, ?_⟩⟩
  rintro _ rfl
  exact fifth E K q t T o sub known tok fit

omit [Nominal 𝔸 A] [Nominal 𝔸 A'] in
private theorem transport {D : Finset 𝔸} {a : A} {b : A'} {p : Part 𝔸 W Fml}
    (cuts : ∀ n, NoFault.LeS M sem (fun _ => ∅) D
      (Tree.cutOff c (fun _ => ⊥) n a) (Tree.cutOff c' (fun _ => ⊥) n b) p) :
    ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' b) p := by
  intro E _ K q t T o sub known tok fit q' hit
  obtain ⟨n, large⟩ := Context.cut_stuck hit
  apply botCut_stuck n
  exact ((cuts n).pool E K q t T o sub known tok (fits_one_iff.mp fit)).extra _ rfl q'
    (large n le_rfl (fun _ => ⊥))

private theorem bind_bot (H : UnifHypRev M sem J J' sd c c' τ)
    {D : Finset 𝔸} {p : Part 𝔸 W Fml} {x y : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} (sub : sd ⊆ D)
    (hx : M.SafeDRev sem (fun B => sumPost Set.univ (J' B)) (fun _ => ∅) D x p)
    (hy : M.SafeDRev sem (fun B => sumPost Set.univ (J' B)) (fun _ => ∅) D y p)
    (cmp : NoFault.LeS M sem (fun _ => ∅) D x y p) :
    NoFault.LeS M sem (fun _ => ∅) D (x.bind (Sum.elim Tree.ret fun _ => ⊥))
      (y.bind (Sum.elim Tree.ret fun _ => ⊥)) p := by
  let k := Sum.elim Tree.ret fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)
  have names : FunSupports (↑sd : Set 𝔸) k := by
    intro π _ z
    cases z with
    | inl y => simp [k, Tree.smul_ret]
    | inr _ => exact Tree.smul_bot π
  have typed : ∀ B (z : Y ⊕ A') p', D ⊆ B →
      Supports (↑B : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (z, p') ∈ sumPost Set.univ (J' B) →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) B (k z) p' := by
    intro B z p' _ hz _
    cases z with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.mp hz) trivial
    | inr _ => exact Machine.safeD_botRev _ _ _ _
  exact Context.bind_left H.hW H.hM H.hE H.hI H.hsem names sub cmp
    (NoFault.Domain.of_safe (Machine.SafeDRev.bind names sub hx typed))
    (NoFault.Domain.of_safe (Machine.SafeDRev.bind names sub hy typed))

private theorem four {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    {x y : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    (hx : M.SafeDRev sem (fun B => sumPost Set.univ (J' B)) (fun _ => ∅) D x p)
    (hy : M.SafeDRev sem (fun B => sumPost Set.univ (J' B)) (fun _ => ∅) D y p)
    (cmp : NoFault.LeS M sem (fun _ => ∅) D x y p) : LeRev M sem D x y p :=
  ⟨hx.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl),
    hy.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl), cmp.shows⟩

theorem stuck_map (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  apply transport
  intro n
  have cmp := bind_bot H hsd (H.safe_rounds_rmap n hsd ha hm) (H.safe_rounds' n hsd ha hm)
    (rounds_map H hle n hsd ha hm)
  rw [Tree.rmap_bind] at cmp
  exact cmp

theorem stuck_back (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p := by
  apply transport
  intro n
  have cmp := bind_bot H hsd (H.safe_rounds' n hsd ha hm) (H.safe_rounds_rmap n hsd ha hm)
    (rounds_back H hle n hsd ha hm)
  rw [Tree.rmap_bind] at cmp
  exact cmp

variable {J₀ : Set (A × Part 𝔸 W Fml)}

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
    NoFault.LeS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  refine finish (LeRev.unif H hJ₀ hN ?_ hsd ha hm) (stuck_map H hle hsd ha hm)
  intro B b r sub hb ok
  have mapped := H.safe_rmap sub (H.hc B b r sub hb ok)
  have image := H.hc' B (τ b) r sub (supports_ret_image H.hτs sub hb) (H.hτJ B b r ok)
  exact four mapped image (hle B b r sub hb ok)

theorem uniform_back (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      NoFault.LeS M sem (fun _ => ∅) D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p := by
  refine finish (LeRev.unif' H ?_ hsd ha hm) (stuck_back H hle hsd ha hm)
  intro B b r sub hb ok
  have mapped := H.safe_rmap sub (H.hc B b r sub hb ok)
  have image := H.hc' B (τ b) r sub (supports_ret_image H.hτs sub hb) (H.hτJ B b r ok)
  exact four image mapped (hle B b r sub hb ok)

end SSA.Refinement.Context.Proofs
