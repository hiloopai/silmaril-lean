module

public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Nom Ref SepAlg

theorem frame (h w : Cell) : ∃ g, Join h g w := by
  refine ⟨⟨xor h.bit w.bit⟩, ?_⟩
  change xor h.bit (xor h.bit w.bit) = w.bit
  cases h.bit <;> cases w.bit <;> rfl

theorem supp_cell (w : Cell) : supp (𝔸 := ℕ) w = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))

theorem w1 : NomSepAlg.W1 ℕ Cell := by
  intro h g w _
  simp only [supp_cell, Finset.empty_union]

theorem w2 : NomSepAlg.W2 ℕ Cell := fun _ _ _ _ _ h _ _ _ _ => h

theorem pair_empty (f : sig.EOp) (x : model.ty (sig.etrg f)) (q : Cell) :
    supp (𝔸 := ℕ) (x, q) = ∅ := by
  rw [supp_prod, supp_cell, Finset.union_empty]
  cases f
  · exact Std.supp_punit x
  · exact Std.supp_choice x

private theorem res_empty (f : sig.EOp) (o : Res ℕ (model.ty (sig.etrg f) × Cell)) :
    supp (𝔸 := ℕ) o = ∅ := by
  obtain ⟨B, ⟨y, h⟩, rfl, _⟩ := Res.exists_rep_disjoint o ∅
  rw [Res.supp_mk, pair_empty, Finset.empty_sdiff]

theorem noInvent : machine.NoInvent := by
  rintro ⟨f, _⟩ w O _ o _
  exact (res_empty f o).subset.trans (Finset.empty_subset _)

theorem equivariant : machine.Equivariant := by
  rintro π ⟨f, x⟩ w
  change machine.step ⟨f, x⟩ w = (machine.step ⟨f, x⟩ w).map _
  cases machine.step ⟨f, x⟩ w with
  | none => rfl
  | some O =>
    change some O = some ((π • ·) '' O)
    have hh (o : Res ℕ ((actSigOf sig base).Ret f × Cell)) : π • o = o := by
      apply smul_eq_of_fixes_supp
      intro a ha
      exact (Finset.notMem_empty a ((res_empty f o).subset ha)).elim
    exact congrArg some ((Set.image_id O).symm.trans (congrArg (· '' O) (funext hh).symm))

theorem valid (f) : ((specs model).sp f).Valid False := by
  intro a b h _ g w _
  have ex : ∃ O, machine.step ⟨f, a⟩ w = some O ∧ O ≠ ∅ := by
    cases f with
    | tick => exact ⟨_, rfl, Set.singleton_ne_empty _⟩
    | choose => exact ⟨_, rfl, Set.nonempty_iff_ne_empty.mp ⟨_, .inl rfl⟩⟩
  obtain ⟨O, he, hn⟩ := ex
  refine ⟨O, he, hn, ?_⟩
  intro o _
  obtain ⟨B, ⟨y, u⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (supp a ∪ supp b ∪ supp h ∪ supp g)
  obtain ⟨q, hq⟩ := frame g u
  refine ⟨B, y, q, u, rfl, hd, join_comm hq, trivial, ?_, False.elim⟩
  exact (pair_empty f y q).subset.trans (Finset.empty_subset _)

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
