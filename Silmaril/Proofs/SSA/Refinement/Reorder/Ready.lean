module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Principal

/-! The live principal in a fault-free run with no stop. One unfolding suffices. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D K : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {p : Part 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}

structure Ready (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  known : Known E u.1 u.2.1 u.2.2
  free : Free M sem E u
  noStop : ∀ v, (sys M sem E).Reach u v → ∀ κ p, v.2.1.pool.val t ≠ some (stopN κ, p)

theorem Ready.start (hw : NomSepAlg.W1 𝔸 W)
    (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (dom : Domain M sem (fun _ => ∅) D c p) {T o}
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    Ready M sem E t (K, Cfg.one T t c p o, q) :=
  ⟨st.known (dom.supports.mono sub), dom.free _ _ _ _ _ _ sub st (stopOk_empty _) fit,
    fun _ run κ r node => principal hw hs dom _ _ _ _ _ _ sub st (stopOk_empty _) fit
      _ _ _ run κ r node _ (Finset.Subset.refl _)⟩

theorem Ready.reach (h : Ready M sem E t u) (hw : NomSepAlg.W1 𝔸 W) (path : (sys M sem E).Reach u v) :
    Ready M sem E t v :=
  ⟨Known.reach hw path h.known, h.free.reach path, fun _ run => h.noStop _ (path.trans run)⟩

theorem Ready.more (h : Ready M sem E t (D, σ, q)) (sub : D ⊆ K) : Ready M sem E t (K, σ, q) := by
  refine ⟨h.known.mono sub, h.free.more sub, fun v run => ?_⟩
  obtain ⟨w, path, _, eq⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (u := (K, σ, q)) (v := (D, σ, q)) ⟨sub, rfl⟩ run
  rw [← eq]
  exact h.noStop _ path

theorem Ready.head {z} (h : Ready M sem E t (D, σ, q)) (fit : FitsAt sem σ (E.part q) z)
    (ht : σ.pool.val t = some (c, p)) :
    M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) (fun _ => ∅) D c p := by
  refine safeDF_of_not_thrFault fit ht
    (fun bad => free_iff_no_lFault.mp h.free _ (.refl _) ⟨t, c, p, ht, bad⟩)
    (Cfg.supports_thr h.known.pool ht).2.1 (fun _ _ => Set.mem_univ _) ?_
  exact fun κ eq => h.noStop _ (.refl _) κ p (by rwa [eq] at ht)

end SSA.Refinement.Reorder.Proofs
