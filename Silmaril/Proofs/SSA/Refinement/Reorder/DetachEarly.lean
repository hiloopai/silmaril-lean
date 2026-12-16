module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Normalize
import Silmaril.Proofs.SSA.Refinement.Reorder.BehindWait
import Silmaril.Proofs.SSA.Refinement.Reorder.Step

/-! Move detach later at a table node of Neel Krishnaswami’s SC pool. See `NOTICES/KrishnaswamiSSA`. -/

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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem no_dead_detach {c : Tree (thrSigF 𝔸 Fml S).R X}
    (free : Free M sem E u) (fit : Fits sem u.2.1 (E.part u.2.2)) (path : (sys M sem E).Reach u v)
    (live : v.2.1.pool.val t = some (detachN a c, p)) : ¬ (sys M sem E).Dead v := by
  intro dead
  obtain ⟨z, hf⟩ := fits_reach path fit
  exact LocalOutcomes.waits_node.mp
    (((LocalOutcomes.disabled_iff hf (free _ path) dead.1).mp dead.2).1 t _ _ live)

-- Perform detach in the fitting start. The check at the reached node
-- constrains its resources even if the node itself is blocked.
omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem after_detach {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (free : Free M sem E (K, Cfg.one T t (detachN a (Tree.node ⟨.inr k, arg⟩ κ)) p o, q))
    (fit : Fits sem (Cfg.one T t (detachN a (Tree.node ⟨.inr k, arg⟩ κ)) p o) (E.part q)) :
    ∃ Q p₀, Join p₀ (hdl W a Q) p ∧ (∀ x ∈ sem Q, x = emp) ∧
      ∃ B o', LocalOutcomes.Permitted M sem B o' p₀ ⟨.inr k, arg⟩ := by
  obtain ⟨Q, p₀, hj, hQ⟩ := permitted free (FMap.val_single_self _ _)
  obtain ⟨z, hf⟩ := fit
  obtain ⟨_, _, _, act⟩ := hf.detach (FMap.val_single_self _ _) hj hQ
  have st := EStep.mk (D := K) hf (Step.detach (M := M) (FMap.val_single_self _ _) act)
    (Finset.disjoint_empty_left _)
  exact ⟨Q, p₀, hj, hQ, _, _,
    permitted (free.reach (Sys.Reach.step st)) (FMap.val_insert_self ..)⟩

include hw he hs in
theorem early (mid : ∀ (E : Pool.Env 𝔸 W Fml X) t, DAMid M sem E t a κ κ' p)
    (l : Domain M sem Sp D (detachN a (Tree.node ⟨.inr k, arg⟩ κ)) p)
    (h : Domain M sem Sp D (Tree.node ⟨.inr k, arg⟩ κ') p) :
    NoFault.LeS M sem Sp D (detachN a (Tree.node ⟨.inr k, arg⟩ κ)) (Tree.node ⟨.inr k, arg⟩ κ') p := by
  refine ⟨l, h, fun E _ K q t T o sub start tok fit => ?_⟩
  have left := l.free E K q t T o sub start tok fit
  have right := h.free E K q t T o sub start tok (fits_one_iff.mp fit)
  have kn := start.known (h.supports.mono sub)
  obtain ⟨Q, p₀, ha, _⟩ := permitted left (FMap.val_single_self _ _)
  refine poolOrder_of_isim (da_isim start.env.fresh (mid E t)) (fun _ _ _ rel => rel.same) ?_
    (DARel.start (Finset.Subset.refl K) (start.part (mem_supp_of_hdl ha)))
  rintro n u v path rest rel _ rfl live nb dis
  have dead : (sys M sem E).Dead u := ⟨nb, dis⟩
  have known := Known.reach hw rest kn
  cases rel with
  | done _ eq => exact same_dead hw he hs eq known live dead
  | start _ _ => exact (no_dead_detach left fit path (FMap.val_single_self _ _) dead).elim
  | mid incl _ _ bh handle ft =>
    exact behind_dead hw he hs incl bh handle (join_emp _) rfl rfl
      (left.reach path) (right.reach rest) (fits_reach path fit) ft known dead

end SSA.Refinement.Reorder.Proofs.Handles
