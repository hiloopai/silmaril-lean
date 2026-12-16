module

public import Silmaril.SSA.Refinement.UniformReserve.Execution.Defs

/-!
# A fresh fork, child stop and join in the actual pool

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve.Repeat

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void loc erase exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

local instance : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
local instance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance

local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

namespace Proofs

theorem unfoldSource (x : ℕ) :
    loopL.den () x = Tree.node ⟨.inr .fork, (emptyFormula x, emptyFormula x)⟩
      (fjK (fun e : PEmpty => e.elim) (Tree.ret ()) (loopL.den () x)) := by
  let jump : CTm (thr ℕ) [.base .loc] (Comp.all9BA ([.base .loc] : Ctx sigD16)) (.prod void loc) .reg :=
    .app (.snd .stoup) (.var .z)
  have src : source.den () x = (forkSkip jump).den ((), x) := rfl
  conv_lhs =>
    unfold loopL
    erw [Ref.CTm.den_fix_beta, Ref.CTm.den_ssubst_lab, src]
  unfold forkSkip
  erw [Ref.CTm.den_fork, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (a | b)
  · change Tree.bind ((CTm.join (.var .z) jump.wk).den (((), x), (thr ℕ).tidN.of a)) _ = _
    erw [Ref.CTm.den_join, Ref.CTm.den_wk, Tree.bind_node]
    have hj : jump.den ((), x) = Tree.ret (.inr x) := by
      simp only [jump, Ref.CTm.den, Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    erw [hj, Tree.ret_bind]
    have ha : (thr ℕ).tidN.nm ((model ℕ).val
        (Tm.lg (c := (Comp.all9BA ([.base .loc] : Ctx sigD16)).c (A := .base (thr ℕ).tid)) (.var .z))
        (((), x), (thr ℕ).tidN.of a)) = a := by
      simp only [Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    erw [ha]
    rfl
  · change Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.stopT)) _ = _
    erw [Tree.ret_bind, Tree.stopT_bind, Tree.stopT_eq]
    change _ = Tree.bind (Tree.ret ()) _
    erw [Tree.ret_bind]

private theorem blank (x : ℕ) : emp ∈ (thr ℕ).sem (emptyFormula x) := by
  have h : (emp, Obs.none) ∈
      ((nothing (A := ℕ) (Γ := [.base .loc])).assn.sat ((), x)) := by
    rw [fml_emp_assn]
    rfl
  exact h.1

private theorem increase {s t} (h : system.step s t) : s.1 ⊆ t.1 := by
  cases h
  exact Finset.subset_union_left.trans Finset.subset_union_left

theorem cycle (tid x : ℕ) (D : Finset ℕ) :
    ∃ G, D ⊂ G ∧ ∃ s t, system.step (D, parent tid x, .unit) s ∧
      system.step s t ∧ system.step t (G, parent tid x, .unit) := by
  let p : Part ℕ (Heap ℕ) (thr ℕ).Fml := emp
  have hf : FitsAt (thr ℕ).sem (parent tid x) (still.part .unit) p :=
    fitsAt_closed (join_emp p)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (D ∪ supp p.1 ∪ {tid})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨haD, haz⟩, hat⟩ := ha
  let Q := emptyFormula x
  let r := loopL.den () x
  have ht : (parent tid x).pool.val tid = some
      (Tree.node ⟨.inr .fork, (Q, Q)⟩ (fjK (fun e : PEmpty => e.elim) (Tree.ret ()) r), p) := by
    rw [← unfoldSource]
    exact FMap.val_single_self _ _
  have hp : Join p (hdl (Heap ℕ) a Q) (hdl (Heap ℕ) a Q) := join_comm (join_emp _)
  have st := Step.fork (M := (model ℕ).Mt) ht (thr_precise Q) (blank x) (join_emp p)
    (FMap.not_mem_dom_iff.mpr (FMap.val_single_of_ne hat _))
    (FMap.not_mem_dom_iff.mpr rfl) (TAct.fork a Q rfl hp) hf.prod (FMap.not_mem_dom_iff.mpr rfl)
  have f := EStep.mk (D := D) (part := still.part) (q := PUnit.unit) hf st
    (Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_union.mp h).elim haD haz)
  obtain ⟨z, hz⟩ := st.fits ⟨_, hf⟩
  have mid := FJMid.start (κs := fun e : PEmpty => e.elim) (c := Tree.ret ()) (r := r)
    (cf := r) (T := (parent tid x).toTbl) (tk := (parent tid x).tok)
    (out := (parent tid x).out) (rest := (parent tid x).rest) hat rfl rfl rfl (join_emp p) hp
  obtain ⟨t, G, hs, hj, _⟩ := mid.finish (M := (model ℕ).Mt) (E := still) (q := PUnit.unit)
    hz (blank x) (D ∪ {a} ∪ supp p.1)
  rw [Tree.ret_bind] at hj
  have hG : D ∪ {a} ∪ supp p.1 ⊆ G := (increase hs).trans (increase hj)
  refine ⟨G, ?_, _, t, f, hs, hj⟩
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨(increase f).trans hG, fun eq => haD (eq.symm ▸ hG (by simp))⟩

theorem infiniteSteps (tid x : ℕ) (D : Finset ℕ) :
    ∃ G : ℕ → Finset ℕ, G 0 = D ∧ StrictMono G ∧
      ∀ n, ∃ s t, system.step (G n, parent tid x, .unit) s ∧
        system.step s t ∧ system.step t (G (n + 1), parent tid x, .unit) := by
  choose next hlt hc using cycle tid x
  let G : ℕ → Finset ℕ := Nat.rec D fun _ s => next s
  exact ⟨G, rfl, strictMono_nat_of_lt_succ fun n => hlt (G n), fun n => hc (G n)⟩

theorem sourceDiv (tid x : ℕ) (D : Finset ℕ) : system.Div (D, parent tid x, .unit) := by
  obtain ⟨G, h₀, _, h⟩ := infiniteSteps tid x D
  choose s t h₁ h₂ h₃ using h
  refine ⟨fun z => ∃ n, z = (G n, parent tid x, .unit) ∨ z = s n ∨ z = t n,
    ⟨0, .inl (by rw [h₀])⟩, ?_⟩
  rintro _ ⟨n, rfl | rfl | rfl⟩
  · exact .inr ⟨_, h₁ n, n, .inr (.inl rfl)⟩
  · exact .inr ⟨_, h₂ n, n, .inr (.inr rfl)⟩
  · exact .inr ⟨_, h₃ n, n + 1, .inl rfl⟩

end Proofs

end SSA.Designated.SC.Std.UniformReserve.Repeat
