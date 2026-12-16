module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
public import Silmaril.Proofs.SSA.Refinement.Reorder.InlineState
import Silmaril.Proofs.SSA.Refinement.Reorder.InlineMatch
import Silmaril.Proofs.SSA.Refinement.Reorder.Joint
import Silmaril.Proofs.SSA.Refinement.Reorder.Flow

/-! Adapted from Neel Krishnaswami’s SC `PoolLawForkJoin`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs.Inline

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {Z : Type u} {t a : 𝔸} {Q : Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ →
    Tree (thrSigF 𝔸 Fml S).R X}
  {σ τ : Cfg 𝔸 S W Fml X} {pp pp' px ps : Part 𝔸 W Fml}

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q : E.Q}
  {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

local notation "Pair" => Aligned M sem E t Q κs Z r
local notation "SysE" => sys M sem E

variable (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))

local notation "Ordered" => Observations.PoolOrder M sem (singleton Observations.dead) E

include hw he hs in
private theorem returned (rel : Pair True (D, σ, q) (D, τ, q)) :
    Ordered D σ τ q ∧ Ordered D τ σ q := by
  cases rel with
  | @mk _ _ _ _ a pp pp' px ps x id h children left right fit done =>
    obtain ⟨b, rfl⟩ := done.mp trivial
    let k := fun _ : Z => r
    have pair : FJThr a t Q ((Tree.ret b).bind k) ((Tree.ret b).bind fun y => joinN a (k y))
        (stopN κs) pp pp' px ps σ τ := by
      unfold FJMid at h
      simpa only [Tree.ret_bind] using h
    obtain ⟨_, token, mem⟩ := not_thrFault_stop
      (fun bad => free_iff_no_lFault.mp right.free _ (.refl _) ⟨a, _, _, pair.thr_a, bad⟩)
    have eq := Option.some.inj (token.symm.trans pair.fj.tok_a)
    exact ⟨backward_order hw he hs left right
        (Backward.run (Finset.Subset.refl D) id pair children right (eq ▸ mem) left.known fit),
      forward_order hw he hs left right.free fit (Forward.run (Finset.Subset.refl D) id pair children left)⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
private theorem reflect_dead
    {L R : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (SysE).Until (SysE) L R) (rel : L u v) (hd : (SysE).Dead v) : (SysE).Dead u := by
  refine ⟨fun b => hd.1 (h.bot _ _ rel b), ?_⟩
  rintro _ (st | ⟨b, mv⟩)
  · obtain ⟨_, st', _⟩ := h.step _ _ _ rel st
    exact hd.2 _ (.inl st')
  · obtain ⟨_, _, mv', _⟩ := h.move _ _ b _ rel mv
    exact hd.2 _ (.inr ⟨_, mv'⟩)

private theorem live (rel : Pair False u v) :
    u.2.2 = v.2.2 ∧ u.2.1.pool.dom ≠ ∅ ∧ v.2.1.pool.dom ≠ ∅ := by
  cases rel with
  | mk _ h _ _ _ _ _ =>
    exact ⟨rfl, Finset.nonempty_iff_ne_empty.mp ⟨t, FMap.mem_dom_of_eq_some h.thr_s⟩,
      Finset.nonempty_iff_ne_empty.mp ⟨t, FMap.mem_dom_of_eq_some h.thr_t⟩⟩

include hw he hs in
theorem order (id : a ∈ D) (h : FJMid a t Q κs r pp pp' x px ps σ τ)
    (children : Tree.ChildStops x) (l : Ready M sem E t (D, σ, q))
    (v : Ready M sem E t (D, τ, q)) (fit : Fits sem τ (E.part q)) :
    Ordered D σ τ q ∧ Ordered D τ σ q := by
  rcases split_return id h children l v fit with rel | ended
  swap
  · exact returned hw he hs ended
  have sw : ∀ u v, Pair True u v → u.1 = v.1 ∧ u.2.2 = v.2.2 ∧
      Ordered u.1 u.2.1 v.2.1 u.2.2 ∧ Ordered v.1 v.2.1 u.2.1 v.2.2 := by
    rintro _ _ ⟨id, mid, kids, l, v, fit, done⟩
    exact ⟨rfl, rfl, returned hw he hs (.mk id mid kids l v fit done)⟩
  constructor
  · refine poolOrder_of_until (serial hw) ?_ ?_ ?_ rel
    · exact fun _ _ m => ⟨(live m).1.symm, fun empty => ((live m).2.1 empty).elim⟩
    · rintro u v m _ rfl _ nb dis
      rw [(live m).1]
      exact ⟨_, _, .refl _, (live m).2.2, reflect_dead (parallel hw) m ⟨nb, dis⟩⟩
    · exact fun _ _ m => ⟨(sw _ _ m).1.symm, (sw _ _ m).2.1.symm, (sw _ _ m).2.2.1⟩
  · refine poolOrder_of_until (parallel hw) ?_ ?_ ?_ rel
    · exact fun _ _ m => ⟨(live m).1, fun empty => ((live m).2.2 empty).elim⟩
    · rintro v u m _ rfl _ nb dis
      rw [← (live m).1]
      exact ⟨_, _, .refl _, (live m).2.1, reflect_dead (serial hw) m ⟨nb, dis⟩⟩
    · exact fun _ _ m => ⟨(sw _ _ m).1, (sw _ _ m).2.1, (sw _ _ m).2.2.2⟩

end SSA.Refinement.Reorder.Proofs.Inline
