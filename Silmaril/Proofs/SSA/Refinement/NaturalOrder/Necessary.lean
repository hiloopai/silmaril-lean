module

public import Silmaril.SSA.Refinement.NaturalOrder.ReannotationDefs
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Formulas
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Steps
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Shares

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

variable {a : A} {R Q : Std.Fml A} {p f : Resources A} {h : Heap A}

/-- If the lock can return nothing, each child must already own l.
Frame up the lock token without giving the child any additional heap. -/
private theorem needs_cell (hs : (M).SafeDRev sem P Sp D (increment l a) p)
    (hj : Join p f (h, (full a R).2)) (hm : emp ∈ sem R) : l ∈ p.1.dom := by
  have tok : Join p (emp, f.2) (p.1, (full a R).2) := ⟨join_emp _, hj.2⟩
  obtain ⟨cl, e, _, hc, cont⟩ := (hs.frame tok).unfold.acquire a _ rfl
  have eq := (cell_sub_full ⟨_, hc⟩ (FMap.val_single_self ..)).1
  rw [eq] at cont
  have hr := cont _ hm _ _ (flip hc (.inr rfl) true) (join_emp _)
  have hn := (hr.unfold.base (.inl Std.SEOpD16.read) l _ rfl _ _ (join_emp _)).1
  obtain ⟨v, hv⟩ := Std.read_ne_noneD16 (fun bad => hn ((Std.mt_stepD16 ..).trans bad))
  exact Heap.mem_dom_of_eq_some hv

/-- Framing a child's token up to full ownership forces the updated
cell into the lock. The original transfer satisfies the child's stop
formula, even if that formula differs from its entry formula. -/
private theorem recovers (hs : (M).SafeDRev sem (fun _ => ∅) (fun _ => sem Q) D (increment l a) p)
    (hj : Join p f (full a R)) (h₀ : part l (.num 0) ∈ sem R) :
    part l (.num 1) ∈ sem R ∧ p ∈ sem Q := by
  obtain ⟨z, w, _, hz, hzw, p', hp, hp'⟩ := child_release (hs.frame hj) h₀
  have shape : z ∈ sem (occupied l) := by
    rcases singleton_or_wildcard h₀ with eq | eq
    · rw [eq] at hz
      exact ⟨.num 0, hz⟩
    · rwa [eq] at hz
  obtain ⟨v, rfl⟩ := shape
  have hv := Heap.join_val hzw.1 (Std.single_val_self l v)
  have eq : v = .num 1 := Option.some.inj (hv.symm.trans (Std.single_val_self ..))
  subst v
  have eqw := join_cancel (join_comm hzw) (join_comm (combine (Heap.single l (.num 1)) (full a R).2))
  subst w
  exact ⟨hz, (join_cancel hp hj) ▸ hp'⟩

variable {F : Contract A} {G : A → Contract A}

/-- The first handle cannot hide in the second transfer: the parent's
next instruction requires it. Undo that handle insertion to recover
two disjoint child parts of the initial lock allocation. -/
private theorem forks (hs : (M).SafeDRev sem P Sp D (workers l a F G) (h, (full a R).2)) :
    emp ∉ sem R ∧
      (h = emp → part l (.num 0) ∈ sem R → part l (.num 1) ∈ sem R ∧
        ∃ K, (M).SafeDRev sem P Sp K (finish l a) (full a R)) := by
  obtain ⟨_, x, r, _, hxr, first⟩ := hs.unfold.fork F.1 F.2 _ rfl
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (D ∪ r.2.1.dom)
  simp only [Finset.mem_union, not_or] at hi
  have hir := join_hdl_of_not_mem F.2 hi.2
  obtain ⟨sx, nextFork⟩ := first i hi.1
  obtain ⟨_, y, p, _, hyp, second⟩ := (nextFork _ hir).unfold.fork (G i).1 (G i).2 _ rfl
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (insert i D ∪ p.2.1.dom)
  simp only [Finset.mem_union, not_or] at hj
  have ne : i ≠ j := fun e => hj.1 (e ▸ Finset.mem_insert_self ..)
  have hjp := join_hdl_of_not_mem (G i).2 hj.2
  obtain ⟨sy, nextJoin⟩ := second j hj.1
  have par := nextJoin _ hjp
  obtain ⟨Q, _, hQ, _⟩ := par.unfold.join i _ rfl
  have eq := hdl_sub ⟨_, hQ⟩
  change (p.2.1.insert j _).val i = some ⟨Q⟩ at eq
  rw [FMap.val_insert_of_ne _ ne] at eq
  have he := join_hdl_erase eq
  obtain ⟨r', hy, hr'⟩ := join_assoc' hyp he
  have same := (hdl_sub ⟨_, hr'⟩).symm.trans (hdl_sub ⟨_, hir⟩)
  have sameQ : Q = F.2 := congrArg (fun b => b.val) (Option.some.inj same)
  subst Q
  have sameR := join_cancel hr' hir
  subst r'
  obtain ⟨ry, hxp, hyr⟩ := join_assoc' hxr (join_comm hy)
  constructor
  · intro hm
    have hx := needs_cell sx hxr hm
    have hy' := needs_cell sy (join_comm hyr) hm
    exact Finset.disjoint_left.mp hxr.1.1 hx ((Heap.join_dom hy.1).symm ▸ Finset.mem_union_left _ hy')
  · intro hh h₀
    subst h
    obtain ⟨h₁, hx⟩ := recovers sx hxr h₀
    obtain ⟨_, hy'⟩ := recovers sy (join_comm hyr) h₀
    obtain ⟨rest, hrest, hrest'⟩ := join_assoc' (join_comm hjp) he
    have empty : j ∉ ry.2.1.dom := by
      intro hj
      have bad := Finset.mem_union_left y.2.1.dom hj
      rw [← FMap.join_dom hyr.2.1] at bad
      exact Finset.notMem_empty _ bad
    have hjy := join_hdl_of_not_mem (G i).2 empty
    obtain ⟨rest', eq', hjoin⟩ := join_assoc hxp hjy
    have ee := join_func eq' (join_comm hrest)
    subst rest'
    have s := after_join par hrest' hx (join_comm hjoin)
    exact ⟨h₁, _, after_join s hjy hy' hyr⟩

/-- Even independently chosen entry and stop annotations cannot restrict
the returned value. Each original transfer is allowed back at its join. -/
theorem annotated_necessary {F : A → Contract A} {G : A → A → Contract A}
    (hs : (M).SafeDRev sem P Sp D (annotated l R F G) (part l (.num 0))) :
    sem R = sem (occupied l) ∧ ∀ v, ∃ K, (v, part l v) ∈ P K := by
  obtain ⟨_, pc, pp, hm, hj, cont⟩ := hs.unfold.newlock R _ rfl
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  rcases sub_cell hj with he | he
  · subst pc
    have eq := join_func (join_comm (join_emp pp)) hj
    subst pp
    exact ((forks (cont a ha _ (combine (Heap.single l (.num 0)) (full a R).2))).1 hm).elim
  · subst pc
    have eq := join_cancel (join_comm hj) (join_comm (join_emp _))
    subst pp
    have par := cont a ha _ (join_comm (join_emp (full a R)))
    obtain ⟨h₁, _, hf⟩ := (forks par).2 rfl hm
    have wide := wildcard (fun h => Nat.zero_ne_one (Val.num.inj h)) hm h₁
    obtain ⟨Q, p, hp, rest⟩ := hf.unfold.destroy a _ rfl
    have eqQ : Q = R := (cell_sub_full ⟨_, hp⟩ (FMap.val_single_self ..)).1
    subst Q
    have eqp := join_cancel hp (join_comm (join_emp _))
    subst p
    refine ⟨wide, fun v => ?_⟩
    have hv : part l v ∈ sem R := wide.symm ▸ ⟨_, rfl⟩
    obtain ⟨K, hr⟩ := after_read (rest _ hv _ (join_comm (join_emp _)))
    exact ⟨K, hr.unfold.ret v rfl⟩

theorem necessary (hs : (M).SafeDRev sem P Sp D (program l R) (part l (.num 0))) :
    (∀ n : ℕ, part l (.num n) ∈ sem R) ∧
    (∀ v, part l v ∈ sem R → ∃ K, (v, part l v) ∈ P K) := by
  let f := fun a => (half a R, half a R)
  obtain ⟨eq, all⟩ := annotated_necessary (F := f) (G := fun a _ => f a) hs
  exact ⟨fun _ => eq.symm ▸ ⟨_, rfl⟩, fun v _ => all v⟩

end SSA.Refinement.NaturalOrder.N8.Proofs
