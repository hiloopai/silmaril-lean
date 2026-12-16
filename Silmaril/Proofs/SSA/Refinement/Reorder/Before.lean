module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Step

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLawForkFirst.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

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

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {p : Part 𝔸 W Fml}

inductive Before (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (cL cR : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (D₀ : Finset 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D → D₀ ⊆ D' →
      Known E D (⟨T, FMap.single t (cL, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      Free M sem E (D, ⟨T, FMap.single t (cL, p), tk, out, rest⟩, q) →
      Free M sem E (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q) →
      Before M sem E t cL cR p D₀ (D, ⟨T, FMap.single t (cL, p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q)

/-- States in the relation have the same state of the environment, and the pools have a thread. -/
theorem Before.same {cL cR : Tree (thrSigF 𝔸 Fml S).R X} {D₀ : Finset 𝔸}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Before M sem E t cL cR p D₀ u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | mk hD hD₀ hK hG hR => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩

theorem before_lead {α : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X}
    {cR : Tree (thrSigF 𝔸 Fml S).R X} {D₀ : Finset 𝔸}
    {Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (hstep : ∀ {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
      {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}, D' ⊆ D → D₀ ⊆ D' →
      Known E D (⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      Free M sem E (D, ⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩, q) →
      Free M sem E (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q) →
      (sys M sem E).step (D, ⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩, q) u' →
      Sw u' (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q)) :
    (sys M sem E).Lead (sys M sem E) (Before M sem E t (Tree.node α κ) cR p D₀) Sw where
  step u v u' hR hs := by
    cases hR with
    | mk hD hD₀ hK hG hR => exact hstep hD hD₀ hK hG hR hs
  move u v acc u' hR hmove := by
    cases hR with
    | @mk D D' T tk out rest q hD hD₀ hK hG hR =>
      have hK' := Known.move (s := (D, _, q)) hK hmove
      have hG' := hG.reach (Sys.Reach.move hmove)
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True) (c' := cR) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨acc, _, hmv, id, Before.mk hsub (hD₀.trans (sys_move_mono hmv)) hK' hG' (hR.reach (Sys.Reach.move hmv))⟩
  bot u v hR hb := by
    cases hR with
    | mk hD hD₀ hK hG hR => exact one_not_atBot hb

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem no_dead_fork {P Q : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ →
    Tree (thrSigF 𝔸 Fml S).R X} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (nf : Free M sem E u) (fit : Fits sem u.2.1 (E.part u.2.2))
    (run : (sys M sem E).Reach u v)
    (ht : v.2.1.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) :
    ¬ (sys M sem E).Dead v := by
  intro hd
  obtain ⟨z, fit'⟩ := fits_reach run fit
  exact LocalOutcomes.waits_node.mp (((LocalOutcomes.disabled_iff fit' (nf _ run) hd.1).mp hd.2).1 t _ _ ht)

end SSA.Refinement.Reorder.Proofs
