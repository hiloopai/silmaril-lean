module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawJoin.lean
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

variable {E : Env 𝔸 W Fml X} {t a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem LeSRev.proof_join_join {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeSRev M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p := by
  obtain ⟨Qa, pa, hja, -⟩ := hs.unfold.join a _ rfl
  obtain ⟨Qb, pb, hjb, -⟩ := hs'.unfold.join b _ rfl
  exact ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (jj_isim hSt.env.fresh ⟨Qb, pb, hjb⟩) (fun _ _ _ h => h.same)
      (JJRel.start (sem := sem) (E := E) (t := t) (a := a) (b := b) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hja)))⟩

end Pool

end SSA
