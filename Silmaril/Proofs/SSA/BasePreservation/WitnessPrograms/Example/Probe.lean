module

public import Silmaril.Proofs.SSA.BasePreservation.WitnessPrograms.Example.Route

/-! The typing of an inhale must account even for aliases which can
be avoided when taking a fresh representative of a semantic run. -/

public section
namespace SSA.BasePreservation.WitnessPrograms.Example.Proofs
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {m : Mode} {ε : Fx}

theorem no_selector (f : N → N) (h : ∀ (π : FinPerm N) x, f (π • x) = π • f x) (x : N) :
    emp ∉ (input N).sat (((), x), f x) := by
  have k := supp_map_subset f h x
  rw [supp_name, supp_name] at k
  exact fun e => ((inputs x (f x) emp).mp e).2 (Finset.mem_singleton.mp (k (Finset.mem_singleton_self _)))

private theorem collision (x b : N) (w : Heap N) :
    (model N).M.Exits ((route N).den ((((), x), b), x)) w ∅ b w := by
  let γ : (model N).env [Addr, Addr, Addr] := ((((), x), b), x)
  let F := (test N).fam γ
  have mem : emp ∈ F.sat b := (test_iff x b x b _).mpr ⟨by simp, rfl⟩
  change (model N).M.Exits (Tree.bind ((model N).observe Addr F)
    (fun a => Tree.ret ((model N).val (Γ := [Addr, Addr, Addr, Addr]) (.var .z) (γ, a)))) w ∅ b w
  simp only [Model.val_var, Model.var, Tree.bind_ret]
  refine Machine.exits_op_iff.mpr ⟨{Res.mk ∅ (b, w)}, ?_, rfl, by simp⟩
  change orFault (observeSet F w) = _
  rw [observeSet_eq (functional γ) (join_emp w) mem Heap.w1, orFault_singleton]
  rfl

theorem forced (x b : N) {L : LTyR (model N) [Addr, Addr] (.arr Addr)}
    {P : Assn (model N) [Addr, Addr]} (d : Proven (.reg m L (alternate N) P ε)) :
    P.sat (((), x), b) ⊆ L.at (((), x), b) b :=
  inhale_probe (Γ := [Addr, Addr]) (A := Addr) (l := .arr Addr) (γ := (((), x), b)) (a := x) (x := b)
    d rfl (fun w D => ⟨∅, collision x b w, Finset.disjoint_empty_left D⟩)

theorem no_full {P : Assn (model N) [Addr, Addr]} (h : ∃ γ, (P.sat γ).Nonempty) :
    ¬ Proven (.reg m (full N) (alternate N) P ε) := by
  rintro d
  obtain ⟨⟨⟨_, x⟩, b⟩, w, hw⟩ := h
  obtain ⟨a, ha, e, _⟩ := (freshExit_iff (Q := returnedName N [Addr, Addr]) _ _ _).mp (forced x b d hw)
  change b = (model N).val (Γ := [Addr, Addr, Addr]) (.var .z) ((((), x), b), a) at e
  simp only [Model.val_var, Model.var] at e
  subst a
  apply ha
  erw [supp_cons (I := model N) (Γ := [Addr]) (A := Addr) ((), x) b, supp_name b]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self b)

theorem no_direct {P : Assn (model N) [Addr]} (h : ∃ γ, (P.sat γ).Nonempty) :
    ¬ Proven (.reg m (Visibility.Example.restricted N) (code N).c.wk P ε) := by
  intro d
  obtain ⟨⟨_, x⟩, w, hw⟩ := h
  have k := inhale_probe (γ := ((), x)) (a := x) (x := x) d rfl (by
    intro t D
    refine ⟨∅, ?_, Finset.disjoint_empty_left D⟩
    change (model N).M.Exits (Tree.ret ((model N).val (Γ := [Addr, Addr]) (.var .z) (((), x), x))) t ∅ x t
    simp only [Model.val_var, Model.var]
    exact .ret _ _)
  exact ((admissible x x w).mp (k hw)).2 rfl

end SSA.BasePreservation.WitnessPrograms.Example.Proofs
