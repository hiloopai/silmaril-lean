module

public import Silmaril.SSA.RoundNames.Nested.Defs
import Silmaril.SSA.RoundNames.Access.Thms
import Silmaril.Proofs.SSA.RoundNames.Nested.Order
import Silmaril.Proofs.SSA.RoundNames.Nested.Run
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms

namespace SSA.Pool.RoundNames.Nested.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open PoolTraces.History

variable {x y w t a b c : 𝔸} {D : Finset 𝔸}

private theorem smul_point (π : FinPerm 𝔸) :
    π • point y (.name w) = point (π y) (.name (π w)) :=
  Prod.ext (Heap.smul_single π y _) (NomSepAlg.smul_emp π)

public theorem offer_named (hy : y ∈ D) (hw : w ∈ D) : (offer y w).Named D where
  part π fix q := by
    cases q with
    | none =>
      change point y (.name w) = π • point y (.name w)
      rw [smul_point, fix _ hy, fix _ hw]
    | some c =>
      change key (π c) (.inl y) = π • key c (.inl y)
      have eq : π • key c (.inl y) = key (π c) (.inl (π y)) := smul_cell π c _
      rw [eq, fix _ hy]
  move π fix _ _ _ _ _ _ h := by
    obtain ⟨rfl, rfl, c, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨rfl, rfl, π c, rfl, Finset.map_singleton _ _, Finset.map_singleton _ _, ?_⟩
    change MvLbl.node (Lbl.newlock (π c) (.inl (π y)) (π • point y (.name w))) = _
    rw [smul_point, fix _ hy, fix _ hw]
  known _ _ _ _ _ _ h := by
    obtain ⟨_, _, _, _, rfl, rfl, _⟩ := h
    exact Finset.Subset.refl _
  fresh _ _ _ _ _ _ h := by
    obtain ⟨_, _, _, _, rfl, _, rfl⟩ := h
    exact Finset.Subset.refl _
  made s _ _ _ _ _ _ sub _ h := by
    obtain ⟨_, _, c, rfl, rfl, _, rfl⟩ := h
    constructor
    · intro π fix
      change some (π c) = some c
      rw [fix c (by simp)]
    · apply MvLbl.supports_iff.mpr
      simp [MvLbl.names, Lbl.names, point_names, supp_inl, supp_name, Finset.insert_subset_iff, sub hy, sub hw]

public theorem offer_start (ht : t ∈ D) (hx : x ∈ D) (hy : y ∈ D) (hw : w ∈ D) :
    Start (offer y w) D Tbl.nil t (point x (.num 0)) none none :=
  ⟨offer_named hy hw, ht, Tbl.supports_nil, by simp [point_names, hx], by simp, fun _ _ => rfl⟩

public theorem offer_fit (distinct : x ≠ y) :
    Fits meaning (Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none) ((offer y w).part none) := by
  have dis : Disjoint (point x (.num 0)).1.dom (point y (.name w)).1.dom := by
    change Disjoint {x} ({y} : Finset 𝔸)
    simp [distinct]
  exact ⟨_, fitsAt_closed ⟨⟨dis, rfl⟩, join_emp _⟩⟩

private theorem send {σ : Cfg 𝔸 (Designated.SC.Std.model 𝔸).sig (Heap 𝔸) (Formula 𝔸) PUnit}
    (fit : Fits meaning σ (point y (.name w))) :
    ∃ c D', c ∉ σ.lk.dom ∧
      let τ := σ.withTbl (σ.toTbl.lkIns c (.inl y, .free (point y (.name w))))
      EMove meaning (offer y w).part (fun q B N l q' =>
        (offer y w).move q B N l true q' ∧ offered y w c = ⟨q, B, l, true, q'⟩)
        (D, σ, none) (D', τ, some c) ∧ Fits meaning τ (key c (.inl y)) := by
  obtain ⟨z, hz⟩ := fit
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (σ.lk.dom ∪ (D ∪ supp z.1))
  rw [Finset.mem_union, not_or] at hc
  have absent : σ.lk.val c = none := not_not.mp (mt (σ.lk.hdom c).mpr hc.1)
  let p := point y (.name w)
  let R : Formula 𝔸 := .inl y
  let T := σ.toTbl.lkIns c (R, .free p)
  have act : TAct meaning σ.toTbl p (.newlock c R p) T (key c R) :=
    .newlock c R p (precise R) absent ⟨_, rfl⟩ (join_emp _) (join_comm (join_emp _))
  have after := act.fitsAt_env trivial hz
  have mv : Move meaning σ p (.node (.newlock c R p)) (σ.withTbl T) (key c R) :=
    .node (.node trivial act) (Finset.disjoint_empty_left _)
  refine ⟨c, D ∪ {c} ∪ supp z.1, hc.1, ?_, after⟩
  exact .mk hz ⟨⟨rfl, rfl, c, rfl, rfl, rfl, rfl⟩, rfl⟩ mv after
    (Finset.disjoint_singleton_left.mpr hc.2)

/-- Even at the first outside deposit of w the whole share of the
inner lock can still belong to the outer lock. -/
public theorem at_disclosure (distinct : x ≠ y) :
    ∃ a b c D' τ, a ≠ b ∧
      Along (machine 𝔸) meaning (offer y w) [offered y w c]
        (D, Cfg.one Tbl.nil t (hide x w) (point x (.num 0)) none, none) (D', τ, some c) ∧
      Fits meaning τ (key c (.inl y)) ∧ w ∈ deposited (offered y w c).label ∧
      τ.lk.val a = some (.inl x, .free (point x (.name w))) ∧
      τ.lk.val b = some (.inr (a, x), .free (key a (.inl x))) ∧
      ∀ i ∈ τ.slots, i ≠ .lock b → a ∉ (τ.part (key c (.inl y)) i).2.2.1.dom := by
  obtain ⟨a, b, d, ne, pre, hf⟩ := reached (D := D) (t := t) (w := w) (offer_fit distinct)
  obtain ⟨c, d', fresh, edge, after⟩ := send (D := d) (y := y) (w := w) hf
  let τ := (buried t x w a b).withTbl ((table x w a b).lkIns c (.inl y, .free (point y (.name w))))
  have free := (buried_secret ne hf).1
  have guard : (table x w a b).lk.val b = some (.inr (a, x), .free (key a (.inl x))) :=
    FMap.val_insert_self _ _ _
  have ac : a ≠ c := fun h => fresh (h ▸ FMap.mem_dom_of_eq_some free)
  have bc : b ≠ c := fun h => fresh (h ▸ FMap.mem_dom_of_eq_some guard)
  have inner : τ.lk.val a = some (.inl x, .free (point x (.name w))) := by
    simp [τ, Cfg.withTbl, Tbl.lkIns, ac, free]
  have keep : τ.lk.val b = some (.inr (a, x), .free (key a (.inl x))) := by
    simp [τ, Cfg.withTbl, Tbl.lkIns, bc, guard]
  refine ⟨a, b, c, d', τ, ne, pre.move (offered y w c) edge, after, ?_, inner, keep, ?_⟩
  · simp [deposited, offered, point_names]
  · intro i hi diff
    apply exclusive_slot (Q := .inl x) (b := false) after
      (Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some keep)) hi diff.symm
    change Sub _ (τ.part (key c (.inl y)) (.lock b))
    rw [Cfg.part_lock_of keep]
    exact Sub.of_join_left (join_emp _)

end SSA.Pool.RoundNames.Nested.Proofs
