module

public import Silmaril.SSA.Refinement.Context.Sync.Thms
public import Silmaril.SSA.Refinement.Context.Resume.Thms
public import Silmaril.SSA.Refinement.Context.Cut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong6.Thms

/-! Congruence under the same body typings as Neel Krishnaswami’s loop theorem.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : Monotone J) (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
  (hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    NoFault.LeS M sem (fun _ => ∅) D (c a) (c' a) p)

include hc hc' hle in
private theorem old_compare (D : Finset 𝔸) (a : A) (p : Part 𝔸 W Fml) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (c a) (c' a) p :=
  ⟨(hc D a p hsd ha hm).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl),
    (hc' D a p hsd ha hm).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl),
    (hle D a p hsd ha hm).shows⟩

include hW hM hE hI hsem hJ hcs hcs' hc hc' hle

theorem dagger_cut (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p := by
  induction n generalizing D a p with
  | zero =>
    rw [Tree.cutOff, Tree.rounds, Tree.ret_bind]
    exact NoFault.On.refl (NoFault.Domain.of_safe
      (Machine.SafeDRev.dagger hcs' (Q := fun _ => Set.univ) hc' hsd ha hm))
  | succ n ih =>
    have four (m : ℕ) := LeRev.dagger_cutOff hW hM hE hI hsem (fun _ _ sub => hJ sub)
      hcs hcs' hc hc' (old_compare hc hc' hle) m hsd ha hm
    have start := NoFault.Domain.of_safe (four (n + 1)).safe
    rw [Tree.cutOff_succ] at start ⊢
    have mid := NoFault.Domain.of_safe (four 1).safe
    have zero : Tree.cutOff c (Tree.dagger c') 0 = Tree.dagger c' := by
      funext x
      rw [Tree.cutOff, Tree.rounds, Tree.ret_bind]
      rfl
    rw [Tree.cutOff_succ, zero] at mid
    have last := NoFault.Domain.of_safe (four 1).safe'
    rw [Tree.dagger_fix c' a] at last ⊢
    have mono : ∀ D₁ D₂, D₁ ⊆ D₂ →
        sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D₁) ⊆ sumPost Set.univ (J D₂) := by
      rintro D₁ D₂ sub ⟨x, p'⟩ hx
      cases x with
      | inl y => exact trivial
      | inr b => exact hJ sub hx
    have first := Context.bind_elim hW hM hE hI hsem mono (fun _ _ _ => subset_rfl)
      (hc D a p hsd ha hm) start mid (fun _ _ _ sub nz mem => ih (hsd.trans sub) nz mem)
    exact first.trans (Context.bind_left hW hM hE hI hsem hcs'.resume hsd (hle D a p hsd ha hm) mid last)

theorem dagger {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have four := LeRev.dagger hW hM hE hI hsem (fun _ _ sub => hJ sub)
    hcs hcs' hc hc' (old_compare hc hc' hle) hsd ha hm
  refine ⟨NoFault.Domain.of_safe four.safe, NoFault.Domain.of_safe four.safe',
    fun E _ K q t T o sub named tok fit => ⟨showsLeS_iff.mp four.shows E K q t T o sub named tok fit, ?_⟩⟩
  rintro _ rfl q' hit
  obtain ⟨n, large⟩ := Context.cut_stuck hit
  have cut := dagger_cut hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm
  exact (cut.pool E K q t T o sub named tok (fits_one_iff.mp fit)).extra _ rfl q'
    (large n le_rfl (Tree.dagger c'))

end SSA.Refinement.Context.Proofs
