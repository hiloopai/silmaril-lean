module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms

import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolShows.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Normalize
import Silmaril.Proofs.SSA.Refinement.Reorder.DetachEarly
import Silmaril.Proofs.SSA.Refinement.Reorder.DetachMatch

/-! Move detach earlier at a table node of Neel Krishnaswami’s SC pool. See `NOTICES/KrishnaswamiSSA`. -/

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

variable {k : ThrKind.{u}} {arg : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, arg⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

include hw he hs in
theorem late (f : k ≠ .fork) (s : k ≠ .stop)
    (l : Domain M sem Sp D (Tree.node ⟨.inr k, arg⟩ fun x => detachN a (κ x)) p)
    (h : Domain M sem Sp D (detachN a (Tree.node ⟨.inr k, arg⟩ κ)) p) :
    NoFault.LeS M sem Sp D (Tree.node ⟨.inr k, arg⟩ fun x => detachN a (κ x))
      (detachN a (Tree.node ⟨.inr k, arg⟩ κ)) p := by
  refine ⟨l, h, fun E _ K q t T o sub start tok fit => ?_⟩
  have fit' := (fits_one_iff (c' := detachN a (Tree.node ⟨.inr k, arg⟩ κ))).mp fit
  have left := l.free E K q t T o sub start tok fit
  have right := h.free E K q t T o sub start tok fit'
  have kn := start.known (h.supports.mono sub)
  obtain ⟨Q, p₀, ha, empty, B, o', ok⟩ := after_detach right fit'
  have id := start.part (mem_supp_of_hdl ha)
  refine poolOrder_of_isim (late_sim f s ha empty ok) (fun _ _ _ rel => rel.same) ?_
    (DBRel.start (Finset.Subset.refl K))
  rintro n u v path rest rel _ rfl live nb dis
  have dead : (sys M sem E).Dead u := ⟨nb, dis⟩
  have known := Known.reach hw rest kn
  cases rel with
  | done _ eq => exact same_dead hw he hs eq known live dead
  | mid _ _ _ => exact (no_dead_detach left fit path (FMap.val_single_self _ _) dead).elim
  | @start D _ _ _ _ _ _ incl =>
    apply shrink hw he hs incl known
    exact normalize (da_isim start.env.fresh (da_mid f s)) (fun _ _ _ x => x.same)
      (DARel.start (Finset.Subset.refl D) (names_of_reach path id)) live dead

end SSA.Refinement.Reorder.Proofs.Handles
