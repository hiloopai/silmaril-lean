module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawAcquire.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

theorem AcqThen.proof_of_safeDRev {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {m ℓ : 𝔸}
    {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem Q Sp D (acquireN m (acquireN ℓ r)) p) : AcqThen sem m ℓ p := by
  obtain ⟨cm, x₀, hh, hj, hall⟩ := hs.unfold.acquire m _ rfl
  refine ⟨cm, x₀, hh, hj, fun pR hpR y₁ y hy₁ hy => ?_⟩
  obtain ⟨cl, p₀, hh', hj', -⟩ := (hall pR hpR y₁ y hy₁ hy).unfold.acquire ℓ _ rfl
  exact ⟨cl, p₀, hh', hj'⟩

variable {E : Env 𝔸 W Fml X} {t ℓ m : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem LeSRev.proof_acquire_acquire {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (acquireN m r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN m (acquireN ℓ r)) p) :
    LeSRev M sem Sp D (acquireN ℓ (acquireN m r)) (acquireN m (acquireN ℓ r)) p :=
  ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o _ _ _ _ =>
    PoolLe.of_isim (aa_isim (AcqThen.proof_of_safeDRev hs')) (fun _ _ _ h => h.same)
      (AARel.start (sem := sem) (E := E) (t := t) (ℓ := ℓ) (m := m) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))⟩

end Pool

end SSA
