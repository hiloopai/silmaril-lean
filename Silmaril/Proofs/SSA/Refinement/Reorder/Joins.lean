module

import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolShows.Thms
public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawJoin.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Normalize
import Silmaril.Proofs.SSA.Refinement.Reorder.BehindWait
import Silmaril.Proofs.SSA.Refinement.Reorder.Step

/-! Exchange two joins by one thread, using the released indexed simulation. For Neel Krishnaswami’s SC pools. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs.Handles

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {D K : Finset 𝔸} {t a b : 𝔸} {Q : Fml}
  {p p₀ p' pq : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q}
  {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

variable (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {r : Tree (thrSigF 𝔸 Fml S).R X}

include hw he hs in
theorem joins (l : Domain M sem Sp D (joinN a (joinN b r)) p)
    (h : Domain M sem Sp D (joinN b (joinN a r)) p) :
    NoFault.LeS M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p := by
  refine ⟨l, h, fun E _ K q t T o sub start tok fit => ?_⟩
  have fit' := (fits_one_iff (c' := joinN b (joinN a r))).mp fit
  have left := l.free E K q t T o sub start tok fit
  have right := h.free E K q t T o sub start tok fit'
  have kn := start.known (h.supports.mono sub)
  obtain ⟨A, x, ha⟩ := permitted left (FMap.val_single_self _ _)
  obtain ⟨B, y, hb⟩ := permitted right (FMap.val_single_self _ _)
  have id := start.part (mem_supp_of_hdl ha)
  have id' := start.part (mem_supp_of_hdl hb)
  refine poolOrder_of_isim (jj_isim start.env.fresh ⟨B, y, hb⟩) (fun _ _ _ rel => rel.same) ?_
    (JJRel.start (Finset.Subset.refl K) id)
  rintro n u v path rest rel _ rfl live nb dis
  have dead : (sys M sem E).Dead u := ⟨nb, dis⟩
  have known := Known.reach hw rest kn
  cases rel with
  | done _ eq => exact same_dead hw he hs eq known live dead
  | @start D D' _ _ _ _ _ incl _ =>
    apply shrink hw he hs incl known
    exact normalize (jj_isim start.env.fresh ⟨A, x, ha⟩) (fun _ _ _ h => h.same)
      (JJRel.start (Finset.Subset.refl D) (names_of_reach path id')) live dead
  | mid incl _ _ mem entry handle part ft =>
    exact behind_dead hw he hs incl (.stopped mem entry) handle part rfl rfl
      (left.reach path) (right.reach rest) (fits_reach path fit) ft known dead

end SSA.Refinement.Reorder.Proofs.Handles
