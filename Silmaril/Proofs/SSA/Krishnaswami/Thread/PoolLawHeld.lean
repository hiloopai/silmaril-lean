module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawHeld.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

theorem FitsAt.proof_whole_eq {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    (h : FitsAt sem σ g z) (h' : FitsAt sem σ' g' z') (hT : σ'.toTbl = σ.toTbl)
    (h1 : z'.1 = z.1) (h2 : z'.2.2.2 = z.2.2.2) : z' = z := by
  refine Prod.ext h1 (Prod.ext (FMap.ext_val (funext fun a => ?_))
    (Prod.ext (FMap.ext_val (funext fun ℓ => ?_)) h2))
  · rw [h'.agree.hdls, h.agree.hdls, hT]
  · rw [h'.agree.cells, h.agree.cells, hT]

theorem FitsAt.proof_one_part_eq {T : Tbl 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest g z : Part 𝔸 W Fml}
    (h : FitsAt sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z)
    (h' : FitsAt sem (⟨T, FMap.single t (c', p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z) :
    p' = p := by
  obtain ⟨R, hR, hj⟩ := Cfg.take_thr h.prod (FMap.val_single_self _ _)
  obtain ⟨R', hR', hj'⟩ := Cfg.take_thr h'.prod (FMap.val_single_self _ _)
  have hR'' : BigJoin ((⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).part g)
      ((⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).slots.erase (.thr t)) R' := by
    refine BigJoin.congr (fun i hi => ?_) hR'
    cases i with
    | thr a =>
      have ha : a ≠ t := fun e => (Finset.mem_erase.1 hi).1 (congrArg Slot.thr e)
      simp [Cfg.part, FMap.val_single_of_ne ha]
    | _ => rfl
  obtain rfl : R' = R := BigJoin.func hR'' hR
  exact join_cancel hj' hj

theorem FitsAt.proof_acquire {σ : Cfg 𝔸 S W Fml X} {g z p x₀ : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {m : 𝔸} {cm : LCell Fml} {Rm : Fml} {rm : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) (hh : cm.held = false)
    (hj : Join x₀ (cell W m cm) p) (hl : σ.lk.val m = some (Rm, .free rm)) :
    Rm = cm.fml ∧ ∃ y₁ y : Part 𝔸 W Fml, Join x₀ (cell W m (cm.setHeld true)) y₁ ∧
      Join y₁ rm y ∧ TAct sem σ.toTbl p (.acquire m rm) (σ.toTbl.lkIns m (cm.fml, .held)) y := by
  have hi : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  have hil : ∀ ℓ, Slot.thr t ≠ .lock ℓ := fun _ => by simp
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hi
  rw [Cfg.part_thr_of ht] at hpE
  have hjs : Slot.lock m ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
  obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil m).symm, hjs⟩)
  rw [Cfg.part_lock_of hl] at hje
  have hz : z.2.2.1.val m = some (LCell.full false Rm) := by
    rw [hF.agree.cells, hl]; rfl
  obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
  obtain rfl : Rm = cm.fml := (cell_sub_fml ⟨x, hxc⟩ hz).1
  obtain ⟨y, hy, hyE⟩ := join_xchg hx (cell_flip hxc hz (Or.inr rfl) true)
  obtain ⟨u, hu, hue⟩ := join_assoc' hyE hje
  exact ⟨rfl, y, u, hy, hu, TAct.acquire m cm rm hh hj hl hy hu⟩

namespace Held

variable {ℓ : 𝔸} {Rf : Fml} {rℓ p₁ p : Part 𝔸 W Fml}

theorem proof_release (h : Held sem ℓ Rf rℓ p₁ p) {T : Tbl 𝔸 W Fml}
    (hT : T.lk.val ℓ = some (Rf, .held)) :
    TAct sem T p₁ (.release ℓ rℓ) (T.lkIns ℓ (Rf, .free rℓ)) p := by
  obtain ⟨cl, p₀', p₀, hh, rfl, hj, hr, hj₀, hj'⟩ := h
  exact TAct.release ℓ cl rℓ hh hj hT hr hj₀ hj'

theorem proof_of_acquire {T T' : Tbl 𝔸 W Fml} (h : TAct sem T p (.acquire ℓ rℓ) T' p₁)
    (hG : T.Good sem) :
    ∃ Rf, Held sem ℓ Rf rℓ p₁ p ∧ T.lk.val ℓ = some (Rf, .free rℓ) ∧
      T' = T.lkIns ℓ (Rf, .held) := by
  obtain ⟨cl, p₀, pm, hh, hj, hl, hjm, hj', rfl⟩ := h.acquire_inv
  obtain ⟨x, hx, hxc⟩ := join_xchg hjm hj'
  refine ⟨cl.fml, ⟨cl.setHeld true, x, p₀, rfl, rfl, hxc, hG.free ℓ _ _ hl, join_comm hx, ?_⟩,
    hl, rfl⟩
  rw [LCell.setHeld_setHeld_of hh]
  exact hj

theorem proof_fitsAt (h : Held sem ℓ Rf rℓ p₁ p) {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest g z : Part 𝔸 W Fml} (hT : T.lk.val ℓ = some (Rf, .held))
    (hF : FitsAt sem (⟨T, FMap.single t (c, p₁), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z)
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem (⟨T.lkIns ℓ (Rf, .free rℓ), FMap.single t (c', p), tk, out, rest⟩ :
      Cfg 𝔸 S W Fml X) g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨z', hz', ez⟩ := TAct.fitsAt_thr_lk (h.proof_release hT) trivial hF
    (FMap.val_single_self _ _) c'
  rw [one_setThr] at hz'
  exact ⟨z', hz', ez⟩

end Held

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem EMove.proof_held {E : Env 𝔸 W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {ℓ : 𝔸}
    {Rf : Fml} {rℓ p₁ p : Part 𝔸 W Fml} (hH : Held sem ℓ Rf rℓ p₁ p) {D D' : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q}
    (hD : D' ⊆ D) (hT : T.lk.val ℓ = some (Rf, .held)) {acc : Bool}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D, ⟨T, FMap.single t (c, p₁), tk, out, rest⟩, q) acc u') :
    ∃ (D₁ D₁' : Finset 𝔸) (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml)
      (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)) (q₁ : E.Q),
      u' = (D₁, ⟨T₁, FMap.single t (c, p₁), tk₁, out₁, rest⟩, q₁) ∧ D ⊆ D₁ ∧ D₁' ⊆ D₁ ∧
      T₁.lk.val ℓ = some (Rf, .held) ∧
      (sys M sem E).move (D', ⟨T.lkIns ℓ (Rf, .free rℓ), FMap.single t (c', p), tk, out, rest⟩, q)
        acc (D₁', ⟨T₁.lkIns ℓ (Rf, .free rℓ), FMap.single t (c', p), tk₁, out₁, rest⟩, q₁) := by
  obtain ⟨cl, p₀', p₀, hh, -, hj, -, -, -⟩ := id hH
  exact EMove.one_tbl (f := fun T => T.lkIns ℓ (Rf, .free rℓ))
    (Inv := fun T : Tbl 𝔸 W Fml => T.lk.val ℓ = some (Rf, .held)) (fun _ => rfl)
    (fun T g l T₁ g' x hI hx h => by
      have hne := h.lockOf_ne_of_held hj hh hx hI
      obtain ⟨h1, h2⟩ := h.lkSet hne (some (Rf, .free rℓ))
      exact ⟨h2.trans hI, h1⟩)
    (fun T tk out rest g z hI hF => by
      obtain ⟨z', hz', e, -⟩ := hH.proof_fitsAt hI hF c'
      exact ⟨z', hz', e⟩) hD hT hm

end Pool

end SSA
