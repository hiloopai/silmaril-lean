module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Steps

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Machine NaturalOrder.Proofs
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

noncomputable section

abbrev full (a : A) (R : Std.Fml A) (b : Bool := false) : Resources A :=
  cell (Heap A) a (LCell.full b R)

abbrev heldShare (a : A) (R : Std.Fml A) : Resources A :=
  cell (Heap A) a ⟨1/2, true, R, Std.half_pos', Std.half_le_one⟩

theorem halves (a : A) (R : Std.Fml A) : Join (share a R) (share a R) (full a R) := by
  refine ⟨join_emp _, join_emp _, fun i => ?_, join_emp _⟩
  by_cases h : i = a
  · subst i
    simp only [share, full, cell, FMap.val_single_self]
    exact OJoin.some_iff.mpr ⟨rfl, rfl, by norm_num [LCell.full], by simp, rfl⟩
  · simp only [share, full, cell, FMap.val_single_of_ne h]
    rfl

theorem combine (h : Heap A) (t : Tok A (Std.Fml A)) :
    Join (Std.statePart h) ((emp, t) : Resources A) (h, t) :=
  ⟨join_emp h, join_comm (join_emp t)⟩

private theorem map_empty {β : Type} [NomCell A β] {u v : FMap A β}
    (hj : Join u v emp) : u = emp := by
  apply FMap.ext_val
  funext i
  refine FMap.val_eq_none fun hi => ?_
  have h := Finset.mem_union_left v.dom hi
  rw [← FMap.join_dom hj] at h
  exact Finset.notMem_empty _ h

theorem sub_cell {u v : Resources A} {x : Val A} (hj : Join u v (part l x)) :
    u = emp ∨ u = part l x := by
  have ht : u.2 = emp := Prod.ext (map_empty hj.2.1) (Prod.ext (map_empty hj.2.2.1) (map_empty hj.2.2.2))
  have own (i : A) (w : Val A) (hi : u.1.val i = some w) : i = l ∧ w = x := by
    have e := Heap.join_val hj.1 hi
    change (Heap.single l x).val i = some w at e
    rw [Heap.single_val] at e
    split at e
    · exact ⟨by assumption, (Option.some.inj e).symm⟩
    · cases e
  cases he : u.1.val l with
  | none =>
    refine .inl (Prod.ext (Heap.ext_val (funext fun i => ?_)) ht)
    cases hi : u.1.val i with
    | none => rfl
    | some w => obtain ⟨rfl, _⟩ := own _ _ hi; rw [he] at hi; cases hi
  | some w =>
    refine .inr (Prod.ext (Heap.ext_val (funext fun i => ?_)) ht)
    change u.1.val i = (Heap.single l x).val i
    rw [Heap.single_val]
    split
    · subst i; exact he.trans (congrArg some (own _ _ he).2)
    · cases hi : u.1.val i with
      | none => rfl
      | some v => exact (‹i ≠ l› (own _ _ hi).1).elim

omit [Infinite A] in
private theorem replace_single {β : Type} (a : A) (x y : β) :
    (FMap.single a x).insert a y = FMap.single a y := by
  apply FMap.ext_val
  funext b
  by_cases h : b = a <;> simp [h]

theorem flip {a : A} {R : Std.Fml A} {h : Heap A} {b : Bool} {c : LCell (Std.Fml A)}
    {e : Resources A} (hj : Join e (cell (Heap A) a c) (h, (full a R b).2))
    (hc : c.held = true ∨ b = false) (b' : Bool) :
    Join e (cell (Heap A) a (c.setHeld b')) (h, (full a R b').2) := by
  have j := cell_flip hj (FMap.val_single_self ..) hc b'
  simpa only [full, cell, replace_single] using j

theorem after_acquire {a : A} {R : Std.Fml A} {h : Heap A}
    (hs : (M).SafeDRev sem P Sp D (increment l a) (full a R)) (hm : Std.statePart h ∈ sem R) :
    ∃ K, (M).SafeDRev sem P Sp K (read l fun v => write l (next v) (deposit a)) (h, (full a R true).2) := by
  obtain ⟨cl, e, _, hj, cont⟩ := hs.unfold.acquire a _ rfl
  have eq := (cell_sub_full ⟨_, hj⟩ (FMap.val_single_self ..)).1
  rw [eq] at cont
  exact ⟨_, cont _ hm _ _ (flip hj (.inr rfl) true) (join_comm (combine h _))⟩

/-- What one increment must deposit and retain when checked at full
ownership, for an arbitrary indexed stop post. -/
theorem child_release {a : A} {R : Std.Fml A} {v : Val A}
    (hs : (M).SafeDRev sem P Sp D (increment l a) (full a R)) (hv : part l v ∈ sem R) :
    ∃ z w K, z ∈ sem R ∧ Join z w (Heap.single l (next v), (full a R).2) ∧ w ∈ Sp K := by
  obtain ⟨_, hr⟩ := after_acquire hs hv
  obtain ⟨_, hw⟩ := after_read hr
  have st : (M).ActStep (Std.writeAD16 l (next v)) (Heap.single l v) ∅ .unit (Heap.single l (next v)) :=
    actStep (Std.step_write_iffD16.mpr ⟨Std.mem_dom_single .., rfl, (Std.set_single ..).symm⟩)
  obtain ⟨_, hl⟩ := after_base hw st
  obtain ⟨c, e, z, f, held, _, hj, hz, hf, rest⟩ := hl.unfold.release a _ rfl
  have eq := (cell_sub_full ⟨_, hj⟩ (FMap.val_single_self ..)).1
  rw [eq] at hz
  obtain ⟨w, hw, hzw⟩ := join_assoc hf (flip hj (.inl held) false)
  exact ⟨z, w, _, hz, hzw, (rest w hw).unfold.stop _ rfl⟩

/-- Frame the half share up to a full share. Flipping the full cell back
and cancelling the framed stop leaves exactly the written singleton. -/
theorem closed {a : A} {R : Std.Fml A} {v : Val A}
    (hs : (M).SafeDRev sem (fun _ => ∅) (fun _ => sem (half a R)) D (increment l a) (share a R))
    (hv : part l v ∈ sem R) : part l (next v) ∈ sem R := by
  obtain ⟨z, w, _, hz, hzw, p, hp, hval⟩ := child_release (hs.frame (halves a R)) hv
  change p = share a R at hval
  subst p
  have eqw := join_func hp (halves a R)
  subst w
  have eqz := join_cancel hzw (combine (Heap.single l (next v)) (full a R).2)
  rw [eqz] at hz
  exact hz

end
end SSA.Refinement.NaturalOrder.N8.Proofs
