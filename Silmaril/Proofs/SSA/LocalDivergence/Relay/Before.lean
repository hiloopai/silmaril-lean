module

public import Silmaril.SSA.LocalDivergence.Relay.Round.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Custody.Thms
public import Silmaril.SSA.LocalDivergence.Relay.StepPaint.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Turns.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Thms

/-! Replaying credential creation in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs.MarkEdge
open Nom Pool SepAlg
open scoped ProdAlg

variable {D B N : Finset ℤ} {σ σ' τ : Config Result} {t u y : ℤ} {e : Entry}
  {m m' : Mark} {g p z : PartR} {n : ℕ}

/-- At a fresh name the replacement is the identity on existing resources.
In particular the two trees may allocate different credentials later. -/
private theorem fresh {v : Code Result} (w : Code Result) (hd : Supports (↑D : Set ℤ) σ)
    (ht : σ.pool.val t = some (v, p)) (hy : y ∉ D) :
    Painted y (.inl n) σ (σ.setThr t w p) := by
  have h := (Painted.refl (c := .inl n) hd hy).setThr t v w p
  rw [Cfg.setThr_self ht, paint_eq_of_fresh (fun ha => hy ((Cfg.supports_thr hd ht).2.2 ha))] at h
  exact h

private theorem send_part {c : Credit} {i : ℕ} (hc : p ∈ sem (.send wire y c i)) :
    paint y (.inl n) p ∈ sem (.send wire y (.inl n) i) := by
  change Join (handling wire i false) (sealPart y c 0) p at hc
  -- Two shares at one lock must have the same formula.
  have hw : wire ≠ y := by
    rintro rfl
    rw [sealPart, fraction_zero] at hc
    have hf := (cell_sub_fml (Sub.of_join_left hc) (cell_full_sub (Sub.of_join_right hc))).1
    cases hf
  have hj := paint_join y (.inl n) hc
  rw [paint_handling hw, paint_seal] at hj
  exact hj

theorem before (he : MarkEdge t e m σ u B N m' σ')
    (pre : ∀ w s k l o, m ≠ .pair w s k l o)
    (hs : Step engine sem σ g u B N σ') (hf : FitsAt sem σ g z)
    (hd : Supports (↑D : Set ℤ) σ) (hg : supp g ⊆ D) (hb : Disjoint B D)
    (ha : Seats t e σ m) (hm : Matched t e n σ τ m) :
    ∃ N' τ', D ∪ N' = D ∪ N ∧ Step engine sem τ g u B N' τ' ∧ Matched t e n σ' τ' m' := by
  cases he with
  | @pick _ p x j _ ht =>
    obtain ⟨q, hq, rfl⟩ := hm
    have : q = p := congrArg Prod.snd (Option.some.inj (hq.symm.trans ht))
    subst q
    let v := parent mapped (.pick e.1 none)
    have hu : (σ.setThr t v p).pool.val t = some (v, p) := FMap.val_insert_self ..
    have hx := Finset.disjoint_singleton_left.mp hb
    have hf' := (fresh (n := n) v hd ht hx).fitsAt (paint_eq_of_fresh (fun h => hx (hg h))) hf hf.good
    rw [parent_pick] at ht
    obtain ⟨x', _, hxx, hx', hN, _⟩ := chooseKey_at_inv hf hs ht
    have := Finset.singleton_inj.mp hxx
    subst x'
    subst N
    have hstep := step_chooseKey_at hf' hu hx' n
    refine ⟨_, _, rfl, hstep, p, FMap.val_insert_self .., ?_⟩
    rw [Cfg.setThr_setThr, Cfg.setThr_setThr]
    rfl
  | @mint _ x c y p r T p' ht hl =>
    obtain ⟨q, hq, rfl⟩ := hm
    have : q = p := congrArg Prod.snd (Option.some.inj (hq.symm.trans ht))
    subst q
    let v := parent mapped (.mint e.1 x (.inl n))
    have hy := Finset.disjoint_singleton_left.mp hb
    have hp := fresh (n := n) v hd ht hy
    have hu : (σ.setThr t v p).pool.val t = some (v, paint y (.inl n) p) := by
      rw [paint_eq_of_fresh (fun h => hy ((Cfg.supports_thr hd ht).2.2 h))]
      exact FMap.val_insert_self ..
    obtain ⟨_, _, _, hr, _⟩ := hl.newlock_inv
    change r = emp at hr
    have hr' : paint y (.inl n) r ∈ sem (paintFormula y (.inl n) y (.credential c)) := by
      simp [paintFormula, hr, sem]
    have hu' : (σ.setThr t v p).pool.val t =
        some (newLock (paintFormula y (.inl n) y (.credential c))
          (fun a => parent mapped (.fork e.1 ⟨a, x, .inl n⟩)), paint y (.inl n) p) := by
      simpa only [paintFormula, ↓reduceIte, v, parent_mint] using hu
    have hstep := hp.step_newLock (g := g) hu' hl hr'
    refine ⟨_, _, rfl, hstep, (hp.withTbl T).setThr .., ?_⟩
    intro q hq
    simp only [Cfg.setThr, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq, true_and] at hq
    subst q
    exact FMap.val_insert_self ..
  | @fork _ w s pc p pp T p' ht hc hj hl =>
    obtain ⟨q, hq, hseal⟩ := ha
    have hg' := paint_eq_of_none (c := .inl n) (seal_custody hseal hf hq.1).env
    obtain ⟨hp, hpa⟩ := hm
    have hu := hpa p ht
    rw [parent_fork] at ht hu
    obtain ⟨_, _, _, _, s', _, hss, _, _, _, _, hpool, hout, _, hprod, hrun, _⟩ := hs.fork_inv ht
    have := Finset.singleton_inj.mp hss
    subst s'
    have hne : s ≠ t := fun h => hpool (h.symm ▸ FMap.mem_dom_of_eq_some ht)
    have hstep := hp.step_spawn hg' hu (send_part hc) hj hpool hout hl hprod hrun
    refine ⟨_, _, rfl, hstep, ?_, ⟨_, FMap.val_insert_self ..⟩, ?_⟩
    · exact (((hp.setThr ..).withTbl T).setThr ..).setTok s .done
    · intro _ q hq
      simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.val_insert_of_ne _ hne,
        FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq, true_and] at hq
      subst q
      exact (FMap.val_insert_of_ne _ hne _).trans (FMap.val_insert_self ..)
  | parent | worker => exact (pre _ _ _ _ _ rfl).elim

end SSA.LocalDivergence.Relay.Proofs.MarkEdge
