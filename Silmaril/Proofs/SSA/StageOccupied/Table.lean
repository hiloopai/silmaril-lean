module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrAcqB.Thms

/-! Private names across Neel Krishnaswami's split tables. Independent extension. -/

public section

universe u

namespace SSA.Pool.StageOccupied.Proofs

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {D B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
  {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

open SSA.Vf590ad4c.SC.Pool (fta_fix_own)

private theorem fixKey (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) {k : 𝔸} (mem : k ∈ x.pool.lk.dom ∪ x.pool.th.dom) :
    bdPerm pre k = k := by
  obtain ⟨ρ, g, o⟩ := q
  obtain ⟨Dl, p, y⟩ := l
  have eq : y = Sum.inl x := h.st
  subst y
  exact fta_fix_own h occ mem

theorem lock (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) {k : 𝔸} {v} (has : σ.lk.val k = some v)
    (off : l.2.1.lk.val (θ k) = none) :
    θ k ∈ x.pool.lk.dom ∧ θ k ∈ x.priv ∧ (bdPerm pre)⁻¹ (θ k) = θ k := by
  have entry : (θ • σ).lk.val (θ k) = some (θ • v) := FMap.smul_val_of_some θ has
  have back := h.tbl.lk (θ k)
  change (θ • σ).lk.val (θ k) = _ at back
  rw [entry, off] at back
  let π := bdPerm pre
  cases e : x.pool.lk.val (π⁻¹ (θ k)) with
  | none =>
    have no : (bdPerm pre • x.pool).lk.val (θ k) = none := by
      change (π • x.pool.lk).val (θ k) = none
      rw [FMap.smul_val, e]; rfl
    rw [no] at back
    simp only [ite_self, reduceCtorEq] at back
  | some a =>
    have fix := fixKey h occ (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some e))
    have same : π⁻¹ (θ k) = θ k := fix.symm.trans (by simp [π])
    rw [same] at e
    refine ⟨FMap.mem_dom_of_eq_some e, ?_, same⟩
    by_contra out
    obtain ⟨φ, state⟩ := a
    cases state with
    | held =>
      have lab : (bdPerm pre • x.pool).lk.val (θ k) = some (π • φ, .held) := by
        change (π • x.pool.lk).val (θ k) = _
        rw [FMap.smul_val, same, e]; rfl
      rw [lab] at back
      change some _ = if θ k ∈ x.priv ∨ true = false then _ else none at back
      simp only [out, Bool.true_eq_false, or_self, ↓reduceIte, reduceCtorEq] at back
    | free r =>
      rcases h.phase with ⟨idle, _⟩ | ⟨_, _, inv⟩
      · exact occ idle
      · have atRound := inv.cpLk _ _ _ e out
        rw [off] at atRound
        cases atRound

theorem thread (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) {a : 𝔸} {v} (has : σ.th.val a = some v)
    (off : l.2.1.th.val (θ a) = none) :
    x.pool.th.val (θ a) ≠ none ∧ θ a ∈ x.priv ∧ (bdPerm pre)⁻¹ (θ a) = θ a := by
  have entry : (θ • σ).th.val (θ a) = some (θ • v) := FMap.smul_val_of_some θ has
  have back := h.tbl.th (θ a)
  change (θ • σ).th.val (θ a) = _ at back
  rw [entry, off] at back
  let π := bdPerm pre
  cases e : x.pool.th.val (π⁻¹ (θ a)) with
  | none =>
    have no : (bdPerm pre • x.pool).th.val (θ a) = none := by
      change (π • x.pool.th).val (θ a) = none
      rw [FMap.smul_val, e]; rfl
    simp only [no, ite_self, reduceCtorEq] at back
  | some b =>
    have fix := fixKey h occ (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some e))
    have same : π⁻¹ (θ a) = θ a := fix.symm.trans (by simp [π])
    rw [same] at e
    exact ⟨by rw [e]; exact Option.some_ne_none _, h.thPriv (FMap.mem_dom_of_eq_some e), same⟩

end SSA.Pool.StageOccupied.Proofs
