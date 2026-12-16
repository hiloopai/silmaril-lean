module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Parent
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Steps

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v fuel : ℕ}
  {g z : Resources A} {B N : Finset A}

/-- One unmarked step preserving the names of the framed heap.
Only numeric writes change this heap. -/
def Can (D : Finset A) (σ : Config A) (g z : Resources A) : Prop :=
  ∃ i B N τ z', Step M sem σ g i B N τ ∧ Disjoint B D ∧ FitsAt sem τ g z' ∧ supp (𝔸 := A) z'.1 = supp z.1

variable {c : Code A} {p r : Resources A} {tok : Tok A (Std.Fml A)}

private theorem can_sync {f : ThrKind} {x : (Tsig).Arg (.inr f)} {κ}
    (ht : σ.pool.val t = some (Tree.node ⟨.inr f, x⟩ κ, p)) (hz : FitsAt sem σ g z)
    (st : Step M sem σ g t B N τ) (hd : Disjoint B D) : Can D σ g z := by
  obtain ⟨z', hf, he⟩ := st.fitsAt_fst hz (by
    intro _ _ _ _ h
    cases congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans h))).1))
  exact ⟨_, _, _, _, _, st, hd, hf, congrArg supp he⟩

theorem can_read {f : Val A → Code A}
    (ht : σ.pool.val t = some (read l f, Heap.single l (.num u), tok)) (hz : FitsAt sem σ g z) :
    Can D σ g z := by
  obtain ⟨e, he, hj⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  have hv := Heap.join_val hj.1 (Std.single_val_self l (.num u))
  have st := NaturalOrder.Proofs.actStep (Std.step_read_iffD16.mpr ⟨hv, rfl, rfl⟩)
  exact ⟨_, _, _, _, _, .base ht he hj st hj.1, Finset.disjoint_empty_left _,
    (fitsAt_base hz ht he hj hj.1 _).2, rfl⟩

theorem can_write (ht : σ.pool.val t = some (write l (.num v) c, Heap.single l (.num u), tok))
    (hz : FitsAt sem σ g z) : Can D σ g z := by
  obtain ⟨e, he, hj⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  have hv := Heap.join_val hj.1 (Std.single_val_self l (.num u))
  have st : (M).ActStep (Std.writeAD16 l (.num v)) z.1 ∅ .unit (z.1.set l (.num v)) :=
    NaturalOrder.Proofs.actStep (Std.step_write_iffD16.mpr ⟨Heap.mem_dom_of_eq_some hv, rfl, rfl⟩)
  have hj' := Heap.join_set hj.1 (Finset.disjoint_left.mp hj.1.1 (Std.mem_dom_single l (.num u))) (.num v)
  change Join ((Heap.single l (.num u)).set l (.num v)) _ _ at hj'
  rw [Std.set_single] at hj'
  refine ⟨_, _, _, _, _, .base ht he hj st hj', Finset.disjoint_empty_left _,
    (fitsAt_base hz ht he hj hj' _).2, ?_⟩
  rw [Heap.w1 _ _ _ hj', Heap.w1 _ _ _ hj.1]
  simp [Heap.supp_single, Val.supp_num]

theorem can_start (ht : σ.pool.val t = some (wide l, part l (.num 0))) (hz : FitsAt sem σ g z) :
    Can D σ g z := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (D ∪ σ.lk.dom)
  simp only [Finset.mem_union, not_or] at ha
  exact can_sync ht hz (.newlock ht (.newlock a _ _ (Std.precise _) (FMap.val_eq_none ha.2)
    ⟨_, rfl⟩ (join_emp _) (join_comm (join_emp _)))) (Finset.disjoint_singleton_left.mpr ha.1)

private theorem can_spawn {f : A → Code A}
    (ht : σ.pool.val t = some (spawn l a (occupied l) f, p)) (hj : Join (share a (occupied l)) r p)
    (hz : FitsAt sem σ g z) : Can D σ g z := by
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset
    (D ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ r.2.1.dom ∪ z.2.2.2.dom)
  simp only [Finset.mem_union, not_or] at hi
  obtain ⟨⟨⟨⟨⟨hD, hp⟩, ho⟩, ht'⟩, hr⟩, htok⟩ := hi
  exact can_sync ht hz (.fork ht (Std.precise _) rfl hj hp ho
    (.fork i _ (FMap.val_eq_none ht') (join_hdl_of_not_mem _ hr)) hz.prod htok)
    (Finset.disjoint_singleton_left.mpr hD)

private theorem can_join {w : Resources A} (ht : σ.pool.val t = some (joinN i c, p))
    (hj : Join r (handle l a i) p) (hd : σ.th.val i = some (half a (occupied l), .stopped (share a (occupied l))))
    (hw : Join r (share a (occupied l)) w) (hz : FitsAt sem σ g z) : Can D σ g z :=
  can_sync ht hz (.join ht (.join i _ _ hj hd hw)) (Finset.disjoint_empty_left _)

private theorem worker_rest (hz : FitsAt sem σ g z) (hl : Lock σ l a k)
    (w : Worker σ l a i k u fuel) (hn : ¬ Can D σ g z) :
    (∃ s ∈ σ.slots, (s = .thr i ∨ s = .ent i) ∧ σ.part g s = share a (occupied l)) ∧
    (k.2 = none → σ.th.val i = some (half a (occupied l), .stopped (share a (occupied l)))) := by
  cases w with
  | waiting _ ht =>
    refine ⟨⟨_, Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht), .inl rfl, Cfg.part_thr_of ht⟩, ?_⟩
    intro he
    unfold Lock at hl
    rw [he] at hl
    exact (hn (can_sync ht hz (.acquire ht (.acquire _ _ _ rfl (join_comm (join_emp _)) hl
      (join_comm (join_emp _)) (join_comm (combine (Heap.single l (.num k.1)) (heldShare a _).2))))
      (Finset.disjoint_empty_left _))).elim
  | reading _ _ ht => exact (hn (can_read ht hz)).elim
  | writing _ _ ht => exact (hn (can_write ht hz)).elim
  | leaving _ he ht =>
    unfold Lock at hl
    rw [he] at hl
    exact (hn (can_sync ht hz (.release ht (.release _ _ _ rfl
      (combine (Heap.single l (.num (k.1+1))) (heldShare a _).2) hl ⟨_, rfl⟩
      (join_emp _) (join_comm (join_emp _)))) (Finset.disjoint_empty_left _))).elim
  | stopping run ht => exact (hn (can_sync ht hz (.stop ht run.2 run.1 rfl) (Finset.disjoint_empty_left _))).elim
  | stopped h _ _ =>
    exact ⟨⟨_, Cfg.ent_mem_slots.mpr (FMap.mem_dom_of_eq_some h), .inr rfl, Cfg.part_ent_of h⟩, fun _ => h⟩

private theorem free (hz : FitsAt sem σ g z) (hl : Lock σ l a k) (hf : Sub (full a (occupied l)) z) :
    k.2 = none := by
  cases he : k.2 with
  | none => rfl
  | some _ =>
    have eq := hz.agree.cells a
    rw [hl, he, cell_full_sub hf] at eq
    cases congrArg LCell.held (Option.some.inj eq)

theorem Phase.can {I : Finset A} (ph : Phase σ l a t k I fuel) (hz : FitsAt sem σ g z) (hl : Lock σ l a k) :
    Can D σ g z := by
  cases ph with
  | first _ ht => exact can_spawn ht (halves a _) hz
  | second _ ht hj _ => exact can_spawn ht hj hz
  | both _ _ ne ht hj w v _ =>
    by_contra hn
    obtain ⟨⟨s, hs, es, ps⟩, di⟩ := worker_rest hz hl w hn
    obtain ⟨⟨s', hs', es', ps'⟩, _⟩ := worker_rest hz hl v hn
    have he : s ≠ s' := by rcases es with rfl | rfl <;> rcases es' with rfl | rfl <;> simp [ne]
    obtain ⟨_, _, _, h₁, _, h₂⟩ := hz.prod.take2 hs hs' he
    rw [ps] at h₂
    rw [ps'] at h₁
    obtain ⟨f, h₃, h₄⟩ := join_assoc' h₂ h₁
    rw [join_func h₃ (halves a _)] at h₄
    have hd := di (free hz hl ⟨_, join_comm h₄⟩)
    exact hn (can_join ht (join_comm hj) hd
      (join_comm (join_hdl_of_not_mem _ (by simp [share, cell]))) hz)
  | last ne ht hj w _ =>
    by_contra hn
    obtain ⟨⟨s, hs, es, ps⟩, di⟩ := worker_rest hz hl w hn
    have he : s ≠ .thr t := by rcases es with rfl | rfl <;> simp [ne]
    obtain ⟨_, _, _, h₁, _, h₂⟩ :=
      hz.prod.take2 hs (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)) he
    rw [ps] at h₂
    rw [Cfg.part_thr_of ht] at h₁
    obtain ⟨_, _, h₃⟩ := join_assoc hj h₁
    obtain ⟨_, h₄, h₅⟩ := join_assoc' h₂ h₃
    rw [join_func h₄ (halves a _)] at h₅
    exact hn (can_join ht hj (di (free hz hl ⟨_, join_comm h₅⟩)) (halves a _) hz)
  | finish _ ht =>
    obtain ⟨_, _, hj⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
    rw [Cfg.part_thr_of ht] at hj
    have he := free hz hl ⟨_, join_comm hj⟩
    unfold Lock at hl
    rw [he] at hl
    exact can_sync ht hz (.destroy ht (.destroy a _ _ (join_comm (join_emp _)) hl
      (join_comm (join_emp _)))) (Finset.disjoint_empty_left _)

end SSA.Refinement.NaturalOrder.N8.Proofs
