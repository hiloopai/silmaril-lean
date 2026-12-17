module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackAux.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem LzSt.proof_shown_cell_val {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) (n : 𝔸) :
    (LzSt.shown x).2.2.1.val n =
      if n ∈ x.priv then none
      else if (x.pool.lk.val n).map (fun e => e.2.isHeld) = some false then
        (x.prod.2.2.1.val n).map fun c => c.setHeld true
      else x.prod.2.2.1.val n := by
  show (if n ∈ (x.pool.lk.dom \ x.priv).filter (fun ℓ =>
      (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false) then
    (if n ∈ x.priv then none else x.prod.2.2.1.val n).map (fun c => c.setHeld true)
    else if n ∈ x.priv then none else x.prod.2.2.1.val n) = _
  by_cases hp : n ∈ x.priv
  · simp [hp]
  · by_cases hf : (x.pool.lk.val n).map (fun e => e.2.isHeld) = some false
    · have hd : n ∈ x.pool.lk.dom := by
        rw [x.pool.lk.hdom]
        intro h
        rw [h] at hf
        simp at hf
      simp [hp, hf, hd]
    · simp [hp, hf]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem LzSt.proof_shown_cell {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (h1 : x.pool.lk.val n = some e) (hf : e.2.isHeld = false)
    (h2 : n ∉ x.priv) :
    (LzSt.shown x).2.2.1.val n = (x.prod.2.2.1.val n).map fun c => c.setHeld true := by
  rw [LzSt.proof_shown_cell_val, ite_eq_right h2, ite_eq_left (by rw [h1, Option.map_some, hf])]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem LzSt.proof_shown_cell_nf {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    (h1 : ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true) (h2 : n ∉ x.priv) :
    (LzSt.shown x).2.2.1.val n = x.prod.2.2.1.val n := by
  rw [LzSt.proof_shown_cell_val, ite_eq_right h2]
  refine ite_eq_right fun h => ?_
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 h
  have := h1 e he
  simp_all

end

end SSA.Ve2a996fe.SC.Pool
