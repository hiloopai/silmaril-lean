module

public import Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRLoopRuns.lean
   Revision 19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f.
   See docs/ssa/ssa-v2/comparisons/run-cong-interface.md. -/

public section
universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool.RunCongProofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

/-- **The rounds of a body that is valid on runs are valid on runs**, for the invariant after
them. -/
theorem ValidRuns.rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D
      (Tree.rounds c n a) p := by
  induction n generalizing D a p with
  | zero =>
    exact ValidRuns.ret (x := (Sum.inr a : Y ⊕ A)) (Machine.supports_ret_inr.2 ha)
      fun D' h => hJ D D' h hm
  | succ n ih =>
    refine ValidRuns.bind hW hM hE hI hsem (funSupports_round (funSupports_rounds hcs n)) hsd
      (hc D a p hsd ha hm) fun D' z r hD hz hzm => ?_
    cases z with
    | inl y => exact ValidRuns.ret (x := (Sum.inl y : Y ⊕ A)) hz fun _ _ => trivial
    | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm

section Loop

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
  (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
  (hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (c a) (c' a) p)

include hW hM hE hI hsem hJ hcs hcs' hc hc' hle

/-- **The rounds of a loop, on runs, for bodies valid on runs.**  Let the bodies `c` and `c'` be valid
on runs from each part of the invariant `J`, for `J` again where they do not exit, and let `c a ≤ c' a`
on runs at each part of `J`.  Then `n` rounds of `c` are below `n` rounds of `c'`, on runs. -/
theorem LeRet.rounds_runs (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.rounds c n a) (Tree.rounds c' n a) p := by
  have huniv : ∀ {D : Finset 𝔸} {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml}
      {Q : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)}, ValidRuns M sem Q (fun _ => ∅) D t p →
      ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
    fun h => h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  induction n generalizing D a p with
  | zero =>
    exact LeR.refl (ValidRuns.ret (x := (Sum.inr a : Y ⊕ A)) (Machine.supports_ret_inr.2 ha)
      fun _ _ => trivial)
  | succ n ih =>
    have hd := funSupports_round (funSupports_rounds hcs n)
    have hd' := funSupports_round (funSupports_rounds hcs' n)
    -- the rest of a round is valid
    have hk : ∀ D' (x : Y ⊕ A) p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
        (x, p') ∈ sumPost Set.univ (J D') →
        ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D'
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n) x) p' := by
      intro D' x p' hD hx hxm
      cases x with
      | inl y => exact ValidRuns.ret (x := (Sum.inl y : Y ⊕ A)) hx fun _ _ => trivial
      | inr a' =>
        exact huniv (ValidRuns.rounds hW hM hE hI hsem hJ hcs hc n (hsd.trans hD)
          (Machine.supports_ret_inr.1 hx) hxm)
    -- the first round
    have h1 : LeRet M sem D
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n)))
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n))) p :=
      LeRet.bind_left hW hM hE hI hsem hd hsd (hle D a p hsd ha hm)
        (ValidRuns.bind hW hM hE hI hsem hd hsd (hc D a p hsd ha hm) hk)
        (ValidRuns.bind hW hM hE hI hsem hd hsd (hc' D a p hsd ha hm) hk)
    -- the other rounds
    have h2 : LeRet M sem D
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n)))
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p := by
      refine LeR.bind_right_runs hW hM hE hI hsem hd hd' hsd (hc' D a p hsd ha hm)
        fun D' z p' hD hz hzm => ?_
      cases z with
      | inl y =>
        exact LeR.refl (ValidRuns.ret (x := (Sum.inl y : Y ⊕ A)) hz fun _ _ => trivial)
      | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    exact h1.trans h2

/-- **`n` rounds of `c`, and then the loop of `c'`, are below the loop of `c'`, on runs**, for bodies
valid on runs. -/
theorem LeRet.dagger_cutOff_runs (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c')) := hcs'.resume
  have hloop : ∀ D' (x : Y ⊕ A) p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
      (x, p') ∈ sumPost Set.univ (J D') →
      ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D'
        (Sum.elim Tree.ret (Tree.dagger c') x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact ValidRuns.ret (Machine.supports_ret_inl.1 hx) fun _ _ => trivial
    | inr a' =>
      exact ValidRuns.dagger hW hM hE hI hsem (Post := fun _ => Set.univ)
        (fun _ _ _ => subset_rfl) hcs' hc' (hsd.trans hD) (Machine.supports_ret_inr.1 hx) hxm
  show LeRet M sem D (Tree.bind (Tree.rounds c n a) (Sum.elim Tree.ret (Tree.dagger c'))) _ p
  rw [Tree.dagger_rounds c' n a]
  exact LeRet.bind_left hW hM hE hI hsem hres hsd
    (LeRet.rounds_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm)
    (ValidRuns.bind hW hM hE hI hsem hres hsd
      (ValidRuns.rounds hW hM hE hI hsem hJ hcs hc n hsd ha hm) hloop)
    (ValidRuns.bind hW hM hE hI hsem hres hsd
      (ValidRuns.rounds hW hM hE hI hsem hJ hcs' hc' n hsd ha hm) hloop)

/-- **Loops, on runs, the finite runs**, for bodies valid on runs.  What the pool of `c† a` shows by a
finite run, the pool of `c'† a` shows. -/
theorem showsFin_dagger_runs {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have hcut := fun n =>
    LeRet.dagger_cutOff_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm
  refine ⟨?_, ?_⟩
  · rintro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨he, D', hr⟩
    obtain ⟨n, τ', hr', heq⟩ := cut_reach_one (Tree.dagger c') hr
    obtain rfl := heq he
    exact (hcut n).shows.ends E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) _ q' ⟨he, D', hr'⟩
  · rintro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨n, τ', hr', -⟩ := cut_reach_one (Tree.dagger c') hr
    exact (hcut n).shows.covers E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' ⟨D', τ', hr'⟩

/-- **Loops, on runs, the fifth clause**, for bodies valid on runs.  Where the pool of `c† a` is stuck,
the pool of `c'† a` is. -/
theorem ShowsStuckS.dagger_runs {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p := by
  intro E _ D₁ q t T o hD hK hSp hF q' hs
  obtain ⟨n, hs'⟩ := stuck_cut (Tree.dagger c') hs
  exact (LeRet.dagger_cutOff_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm).stuck
    E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' hs'

/-- **Loops, on runs, from the two infinite clauses**, for bodies valid on runs.  Let the bodies `c`
and `c'` be valid on runs from each part of the invariant `J`, for `J` again where they do not exit,
and let `c a ≤ c' a` on runs at each part of `J`.  If the pool of `c'† a` has the divergences and the
infinite traces of the pool of `c† a`, then `c† a ≤ c'† a` on runs. -/
theorem LeRet.dagger_runs_of {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hinf : ShowsInfS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  have hfin := showsFin_dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm
  ⟨ValidRuns.dagger hW hM hE hI hsem (Post := fun _ => Set.univ) (fun _ _ _ => subset_rfl) hcs hc
      hsd ha hm,
    ValidRuns.dagger hW hM hE hI hsem (Post := fun _ => Set.univ) (fun _ _ _ => subset_rfl) hcs'
      hc' hsd ha hm,
    ⟨hfin.ends, hfin.covers, hinf.divAt, hinf.infs⟩,
    ShowsStuckS.dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm⟩

end Loop

end Pool.RunCongProofs

end SSA
