module

public import Silmaril.SSA.MixedDerivations.Run.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
namespace Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Guarded.Ref Silmaril.SSA.MixedSafety
open Silmaril.SSA.MixedDerivations.Allocation
open scoped ProdAlg

local instance readOnlyPart : SepAlg (LPart ℕ W threads.Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ W threads.Fml)).toSepAlg

private theorem disjoint_return (γ : interp.env ctx) (l : interp.lab (.arr loc))
    (q : LPart ℕ W threads.Fml) (ht : q ∈ target.at γ l) (ho : q ∈ original.sat γ) :
    False := by
  have he : q.1.1.2 = FMap.empty := ho.1.2
  obtain ⟨a, b, ha, _, hj⟩ := ht
  obtain ⟨c, _, hc⟩ := ha.1
  have hd := FMap.join_dom hj.1.1.2
  rw [he, FMap.dom_empty, hc, FMap.dom_single] at hd
  exact Finset.notMem_empty l (hd.symm ▸ Finset.mem_union_left _ (Finset.mem_singleton_self l))

/-- A real allocation cannot preserve the entire input assertion.
This contradicts read-only invariant strengthening at an inhabited
input, even allowing fresh-name renaming at exit. -/
theorem invalid_strengthening (δ : Fx) :
    ¬ (relation threads actions app).ValidReg
      (((target.and original).star Assn.emp).seq δ) program ((pre.and original).star Assn.emp) := by
  intro h
  let v : Val ℕ := .name 0
  obtain ⟨hi, hp⟩ := admissible 0 v
  have ho : (project (owned 0 v), Obs.none) ∈ original.sat (inputs 0 v) := by
    refine ⟨⟨?_, rfl⟩, rfl, rfl⟩
    simp only [inputs, Interpretation.val.eq_1, Interpretation.var]
    exact erase_ofHeap (Heap.single 0 v)
  have hs := h (inputs 0 v) (view 0 v, owned 0 v, Obs.none)
    ⟨_, emp, ⟨hp, ho⟩, rfl, join_emp _⟩ (names 0 v)
    (Finset.subset_union_left.trans Finset.subset_union_left) hi.known
  have hw := Silmaril.SSA.MixedDerivations.starts threads actions app replies hi hs
  obtain ⟨l, _, _, hx⟩ := exits 0 v ∅
  obtain ⟨_, y, _, _, _, _, _, _, ⟨O, hq⟩, _⟩ := hw.exits hx
  rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and] at hq
  obtain ⟨a, _, ⟨ht, ho'⟩, _⟩ := hq
  exact disjoint_return (inputs 0 v) y a ht ho'

/-- `Compatible` can hold while a syntactically permitted effect
algebra misclassifies allocation as read-only. With this algebra
the full guarded rules derive an invalid typing. -/
theorem read_only_counterexample (μ : Mode) :
    ∃ E : CEffAlg threads, E.pred .ro (grade E) ∧
      CDer specs E laws (.reg μ (((target.and original).star Assn.emp).seq (E.fx (Γ := ctx) E.one))
        program ((pre.and original).star Assn.emp) (E.seq (grade E) E.one)) ∧
      ¬ ReadOrbit (moded compatible) E laws (fun _ _ => True) := by
  obtain ⟨E, hE⟩ := constant_grade threads Fx.one (Fx.has_one _)
  have hro : E.pred .ro (grade E) :=
    E.pred_seq_mk _ _ _ ((hE _ _ _).mpr (Fx.has_one _))
      (E.pred_seq_mk _ _ _ E.ro_observe (E.pred_one _))
  have hd := CDer.roInv μ (derived E μ).toCDer hro original Assn.emp E.one
  exact ⟨E, hro, hd, fun hr =>
    invalid_strengthening _ (region_valid compatible (fun _ => hr) hd.toOn)⟩

end Allocation

end Silmaril.Proofs.SSA.MixedDerivations
