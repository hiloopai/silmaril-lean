module

public import Silmaril.SSA.RoundNames.Repair.Defs
import Silmaril.SSA.RoundNames.Access.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms

public section
namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] {S : ActSig}
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)}

variable {p p' q q' z : Part 𝔸 (Heap 𝔸) Fml}

theorem join_layout (left : SameLayout p p') (right : SameLayout q q') (j : Join p q z) :
    ∃ z', Join p' q' z' ∧ SameLayout z z' := by
  refine ⟨(p'.1.union q'.1, z.2), ⟨⟨?_, rfl⟩, ?_⟩, ?_, rfl⟩
  · rw [left.1, right.1]
    exact j.1.1
  · rw [left.2, right.2]
    exact j.2
  · change p'.1.dom ∪ q'.1.dom = z.1.dom
    rw [left.1, right.1, j.1.2]
    rfl

/-- Simultaneous value changes in arbitrarily many slots. -/
theorem product_layout {ι : Type*} [DecidableEq ι] {s : Finset ι} {f f' : ι → Part 𝔸 (Heap 𝔸) Fml}
    (same : ∀ i ∈ s, SameLayout (f i) (f' i)) (prod : BigJoin f s z) :
    ∃ z', BigJoin f' s z' ∧ SameLayout z z' := by
  induction prod with
  | empty => exact ⟨emp, .empty, rfl, rfl⟩
  | insert fresh _ j ih =>
    obtain ⟨_, rest, hs⟩ := ih (fun i hi => same i (Finset.mem_insert_of_mem hi))
    obtain ⟨_, add, hz⟩ := join_layout (same _ (Finset.mem_insert_self _ _)) hs j
    exact ⟨_, .insert fresh rest add, hz⟩

variable {σ τ : Cfg 𝔸 S (Heap 𝔸) Fml X} {g g' : Part 𝔸 (Heap 𝔸) Fml}

/-- Keep the table and slot keys fixed. Tree contents, outbox values
and heap values in every non-table slot can change together. -/
theorem fits_layout (fit : FitsAt sem σ g z) (tbl : τ.toTbl = σ.toTbl) (slots : τ.slots = σ.slots)
    (same : ∀ i ∈ σ.slots, SameLayout (σ.part g i) (τ.part g' i)) :
    ∃ z', FitsAt sem τ g' z' ∧ SameLayout z z' := by
  obtain ⟨z', prod, hz⟩ := product_layout same fit.prod
  have out : Disjoint τ.pool.dom τ.out.dom := by
    apply Finset.disjoint_left.mpr
    intro a ha hout
    have ha' := Cfg.thr_mem_slots.mpr ha
    have hout' := Cfg.out_mem_slots.mpr hout
    rw [slots] at ha' hout'
    exact Finset.disjoint_left.mp fit.out (Cfg.thr_mem_slots.mp ha') (Cfg.out_mem_slots.mp hout')
  have agree : τ.toTbl.Agree z' := by
    rw [tbl]
    constructor
    · rw [hz.2]; exact fit.agree.hdls
    · rw [hz.2]; exact fit.agree.cells
    · rw [hz.2]; exact fit.agree.runs
    · rw [hz.2]; exact fit.agree.stopped
  exact ⟨_, ⟨slots ▸ prod, agree, tbl ▸ fit.good, out⟩, hz⟩

/-- In the standard heap the same frames fit after changing only stored values. -/
theorem fits_env_iff (same : SameLayout g g') : Fits sem σ g ↔ Fits sem σ g' := by
  have go (p p' : Part 𝔸 (Heap 𝔸) Fml) (s : SameLayout p p') (f : Fits sem σ p) : Fits sem σ p' := by
    obtain ⟨z, hz⟩ := f
    have bound : ∀ i ∈ σ.slots, SameLayout (σ.part p i) (σ.part p' i) := by
      intro i _
      cases i <;> first | exact s | exact ⟨rfl, rfl⟩
    obtain ⟨_, f', _⟩ := fits_layout hz rfl rfl bound
    exact ⟨_, f'⟩
  exact ⟨go g g' same, go g' g ⟨same.1.symm, same.2.symm⟩⟩

variable {a : 𝔸} {Q : Fml} {r r' : Part 𝔸 (Heap 𝔸) Fml}

/-- Exact criterion for an immediate repair by this side. The free
entry does not suffice. This side must own a share and the new
payload must satisfy the lock formula. -/
theorem repair_iff (fit : Fits sem σ g) (free : σ.lk.val a = some (Q, .free r))
    (same : SameLayout r r') :
    Repair sem σ g a Q r r' ↔ a ∈ g.2.2.1.dom ∧ r' ∈ sem Q := by
  constructor
  · rintro ⟨_, _, acq, _, _, _, _, _, done⟩
    obtain ⟨_, _, _, _, split, _⟩ := acq.acquire_inv
    obtain ⟨_, e, _⟩ := cell_sub (Sub.of_join_right split)
    exact ⟨FMap.mem_dom_of_eq_some e, done.good.free a Q r' (by simp [Cfg.withTbl, Tbl.lkIns])⟩
  · rintro ⟨share, ok⟩
    obtain ⟨g₁, acq⟩ := can_acquire fit free share
    obtain ⟨z, hz⟩ := fit
    have fits₁ := acq.fitsAt_env trivial hz
    obtain ⟨cl, g₀, x, off, split, tag, flip, take, _⟩ := acq.acquire_inv
    have formula : Q = cl.fml := congrArg Prod.fst (Option.some.inj (free.symm.trans tag))
    subst Q
    obtain ⟨g₂, put, changed⟩ := join_layout (p' := x) ⟨rfl, rfl⟩ same take
    have fits₂ := (fits_env_iff changed).mp fits₁
    obtain ⟨_, rem, held⟩ := join_xchg flip put
    have rel : TAct sem (σ.toTbl.lkIns a (cl.fml, .held)) g₂ (.release a r')
        (σ.toTbl.lkIns a (cl.fml, .free r')) g := by
      rw [← Tbl.lkIns_lkIns (cl.fml, .held) (cl.fml, .free r')]
      refine .release a (cl.setHeld true) r' rfl held ?_ ok (join_comm rem) ?_
      · exact FMap.val_insert_self _ _ _
      · rwa [LCell.setHeld_setHeld_of off]
    obtain ⟨z₂, hz₂⟩ := fits₂
    have after := rel.fitsAt_env (σ := σ.withTbl (σ.toTbl.lkIns a (cl.fml, .held))) trivial hz₂
    exact ⟨g₁, g₂, acq, fits₁, changed, ⟨_, hz₂⟩, rel, after⟩

variable [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S (Heap 𝔸)}

/-- Realize the three moves in the native finite pool trace. This does
not impose the extra naming or scheduling policy of a given Env. -/
theorem repair_run (h : Repair sem σ g a Q r r') (D : Finset 𝔸) :
    ∃ g₁ g₂, Run M sem D σ g
      [(.node (.acquire a r), g₁), (.quiet, g₂), (.node (.release a r'), g)]
      D (σ.withTbl (σ.toTbl.lkIns a (Q, .free r'))) g := by
  obtain ⟨g₁, g₂, get, fit₁, same, fit₂, put, fit₃⟩ := h
  refine ⟨g₁, g₂, .move (.node (.node trivial get) (Finset.disjoint_empty_left _)) fit₁ ?_⟩
  refine .move (.quiet same.2) fit₂ ?_
  exact .move (.node (.node trivial put) (Finset.disjoint_empty_left _)) fit₃ .nil

end SSA.Pool.RoundNames.Proofs
