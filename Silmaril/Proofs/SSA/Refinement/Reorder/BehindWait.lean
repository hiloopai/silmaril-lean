module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawJoin.Thms

/-! Recover a wait before the other handle was consumed. For Neel Krishnaswami’s SC pools. See `NOTICES/KrishnaswamiSSA`. -/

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

open LocalOutcomes

variable {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
  {rest : Part 𝔸 W Fml} {k : ThrKind.{u}} {arg : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, arg⟩ → Tree (thrSigF 𝔸 Fml S).R X}

-- Deleting a thread-table entry cannot introduce a join wait.
omit [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem wait_before {z w : W} (del : σ.toTbl = τ.toTbl.thDel a)
    (wait : NodeWaits M σ z ⟨.inr k, arg⟩) : NodeWaits M τ w ⟨.inr k, arg⟩ := by
  cases k <;> try exact wait.elim
  · change 𝔸 at arg
    obtain ⟨R, active⟩ := wait
    have table : σ.th = τ.th.erase a := congrArg Tbl.th del
    rw [table] at active
    have ne : arg ≠ a := by
      intro eq
      rw [eq, FMap.val_erase_self] at active
      cases active
    exact ⟨R, (FMap.val_erase_of_ne _ ne).symm.trans active⟩
  · have eq := congrArg Tbl.lk del
    have table : σ.lk = τ.lk := eq
    simpa only [NodeWaits, table] using wait

include hw he hs in
theorem behind_dead (sub : K ⊆ D) (behind : Behind sem a Q pq T)
    (handle : Join p₀ (hdl W a Q) p) (part : Join p₀ pq p')
    (lo : σ = ⟨T.thDel a, FMap.single t (Tree.node ⟨.inr k, arg⟩ κ, p'), tk, out, rest⟩)
    (hi : τ = ⟨T, FMap.single t (Tree.node ⟨.inr k, arg⟩ κ', p), tk, out, rest⟩)
    (l : Free M sem E (D, σ, q)) (r : Free M sem E (K, τ, q))
    (fit : Fits sem σ (E.part q)) (ft : Fits sem τ (E.part q))
    (known : Known E K τ q) (dead : (sys M sem E).Dead (D, σ, q)) :
    StuckAt M sem E K τ q q := by
  obtain ⟨z, hf⟩ := fit
  obtain ⟨w, hf'⟩ := ft
  have nb : ¬ τ.AtBot := hi ▸ one_not_atBot
  obtain ⟨wait, quiet⟩ := (disabled_iff hf (l _ (.refl _)) dead.1).mp dead.2
  have ent : σ.pool.val t = some (Tree.node ⟨.inr k, arg⟩ κ, p') := by
    rw [lo]; exact FMap.val_single_self _ _
  have now := wait_before (a := a) (τ := τ) (w := w.1) (by rw [lo, hi])
    (waits_node.mp (wait _ _ _ ent))
  have hd : (sys M sem E).Dead (D, τ, q) := by
    refine ⟨nb, (disabled_iff hf' ((r.more sub) _ (.refl _)) nb).mpr ⟨?_, ?_⟩⟩
    · intro s c y ht
      rw [hi] at ht
      obtain rfl : s = t := one_thr_eq (FMap.mem_dom_of_eq_some ht)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans (FMap.val_single_self _ _)))
      exact waits_node.mpr now
    · intro b v move
      rw [hi] at move
      obtain ⟨_, _, _, _, _, _, _, _, _, _, mv⟩ := EMove.behind_up (c' := Tree.node ⟨.inr k, arg⟩ κ)
        handle part (Finset.Subset.refl D) behind move
      rw [lo] at quiet
      exact quiet _ _ mv
  exact ⟨_, _, .refl _, by rw [hi]; exact Finset.singleton_ne_empty _, dead_names hw he hs known hd⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem permitted (free : Free M sem E (D, σ, q))
    (ent : σ.pool.val t = some (Tree.node ⟨.inr k, arg⟩ κ, p)) :
    Permitted M sem D (σ.tok.val t) p ⟨.inr k, arg⟩ := by
  by_contra bad
  exact free _ (.refl _) ⟨t, _, p, ent, _, κ, rfl, bad⟩

end SSA.Refinement.Reorder.Proofs.Handles
