module

public import Silmaril.SSA.Refinement.Guarded.Exchange.Defs
import Silmaril.SSA.KrishnaswamiSyntax.Conc.AssnLaws.Part1.Thms
import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms

/-!
Two acquisition typings and strict separation of the two calculi.

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

open _root_.SSA.Std (sigD16)
open SC.Std (thr specs eff ax)

namespace Proofs

open ThreadAxioms.Halves (vars left right post)
open Exchange

noncomputable section

private abbrev ξ := Comp.all9BA vars
private abbrev R : FmlIn (thr ℕ) vars := SC.Std.BodyIn.emp.fml 0
private abbrev exit : CTm (thr ℕ) vars ξ (.arr .unit) .reg := .app .stoup .unit

/-- The level checks concern total typing only. Both acquisitions
consume their own share and update the obligation set. -/
private theorem acquirePair (v w : Tm sigD16 .pure ξ.ctx (.base (thr ℕ).lck))
    (x y : ℚ) (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y ≤ 1) :
    ∃ ε, CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part post (.acquire v (.acquire w exit))
      ((obsA (thr ℕ) vars ⊤ ∅).star ((lockA x hx hx' v.lg R).star (lockA y hy hy' w.lg R))) ε) := by
  let F := R.assn.star (heldA x hx hx' v.lg R)
  refine ⟨_, CDer.conseq .part (CDer.acquire .part (R := R) (F := lockA y hy hy' w.lg R)
    (ε := (eff ℕ).seq ((eff ℕ).acquire w.lg) Fx.one) (m := ⊤) (O := ∅)
    (hx := hx) (hx' := hx') (fun e => nomatch e) ?_)
    (entails_of_eq (star_assoc _ _ _).symm)⟩
  refine CDer.conseq .part (CDer.acquire .part (R := R) (F := F) (m := ⊤) (O := insert R.lv ∅)
    (𝓔 := eff ℕ) (ε := Fx.one) (hx := hy) (hx' := hy') (fun e => nomatch e) ?_) (entails_of_eq ?_)
  · exact CDer.conseq .part (CDer.app .part (𝓔 := eff ℕ) (ε := Fx.one) (.stoup .part) .unit (Fx.le_refl _))
      (fun _ _ _ => trivial)
  · rw [star_assoc (obsA _ _ _ _), star_right_comm]

private theorem typings (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1) :
    (∃ ε, CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part post left (pre x hx hx') ε)) ∧
    (∃ ε, CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part post right (pre x hx hx') ε)) := by
  constructor
  · exact acquirePair (.var .z) (.var (.s .z)) x (1 / 2) hx hx' (by norm_num) (by norm_num)
  · unfold pre
    dsimp only
    rw [star_comm (lockA x _ _ _ _) (lockA _ _ _ _ _)]
    exact acquirePair (.var (.s .z)) (.var .z) (1 / 2) x (by norm_num) (by norm_num) hx hx'

theorem unguarded : CEq (specs ℕ) (eff ℕ) (ax ℕ) true halves := by
  obtain ⟨⟨_, hl⟩, ⟨_, hr⟩⟩ := typings (1 / 2) (by norm_num) (by norm_num)
  exact CDer.law' (.acquireAcquire (.var .z) (.var (.s .z)) exit) hl hr

theorem guarded : Equation (specs ℕ) (eff ℕ) (ax ℕ) full := by
  obtain ⟨⟨_, hl⟩, ⟨_, hr⟩⟩ := typings 1 one_pos (le_refl 1)
  refine Equation.swap (.var .z) (.var (.s .z)) exit (ThreadAxioms.guard_of_full _ _ R ?_) hl hr
  unfold pre
  dsimp only
  rw [star_left_comm]
  exact star_mono (entails_refl _) (fun _ _ _ => trivial)

local instance : SepAlg (Part ℕ (Heap ℕ) (_root_.SSA.Std.Fml ℕ)) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (_root_.SSA.Std.Fml ℕ))).toSepAlg

private theorem withToken {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {γ : (SC.Std.model ℕ).env vars}
    {q : LPart ℕ (Heap ℕ) (thr ℕ).Fml}
    (h : q ∈ ((lockA x hx hx' (.var .z) R).star
      (lockA (1 / 2) (by norm_num) (by norm_num) (.var (.s .z)) R)).sat γ) :
    (q.1, Obs.obs ⊤ ∅) ∈ (pre x hx hx').sat γ := by
  have e : q.2 = Obs.none := by
    obtain ⟨_, _, h1, h2, _, hj⟩ := h
    rw [h1.2.1, h2.2.1] at hj
    exact join_func hj (Obs.join_none_right _)
  refine ⟨(emp, .obs ⊤ ∅), q, ⟨rfl, rfl⟩, h, join_comm (join_emp _), ?_⟩
  rw [e]
  exact Obs.join_none_right _

theorem inhabited (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1) :
    ((pre x hx hx').sat ((PUnit.unit, 1), 0)).Nonempty := by
  let γ : (SC.Std.model ℕ).env vars := ((PUnit.unit, 1), 0)
  let a := cellAt x hx hx' false (.var .z) R γ
  let b := cellAt (1 / 2) (by norm_num) (by norm_num) false (.var (.s .z)) R γ
  have hj : ∃ p, Join a b p := by
    unfold a b cellAt
    rw [SC.Std.val_var_s, SC.Std.val_var_z, SC.Std.val_var_z]
    exact ⟨_, Pool.join_cell_cell2 (W := Heap ℕ) Nat.zero_ne_one.symm _ _⟩
  obtain ⟨p, hj⟩ := hj
  exact ⟨_, withToken (q := (p, Obs.none)) ⟨(a, .none), (b, .none),
    ⟨rfl, rfl, SC.Std.thr_precise _⟩, ⟨rfl, rfl, SC.Std.thr_precise _⟩, hj, Obs.join_none_right _⟩⟩

theorem incomparable :
    ∃ γ, ∃ q ∈ (pre (1 / 2) (by norm_num) (by norm_num)).sat γ, ∃ D : Finset ℕ,
      supp γ ⊆ D ∧ supp q.1 ⊆ D ∧
      ¬ Pool.LeRet (SC.Std.model ℕ).Mt (thr ℕ).sem D (left.den γ) (right.den γ) q.1 ∧
      ¬ Pool.LeRet (SC.Std.model ℕ).Mt (thr ℕ).sem D (right.den γ) (left.den γ) q.1 := by
  obtain ⟨γ, q, hq, D, hD, hp, bad, bad'⟩ := ThreadAxioms.Halves.incomparable
  exact ⟨γ, _, withToken hq.2, D, hD, hp, fun h => bad h.stuck, fun h => bad' h.stuck⟩

end

end Proofs

end Ref.Guarded

end SSA.Interpreted
