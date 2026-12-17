module

import Silmaril.SSA.BasePreservation.VisibleModel.Thms
import Silmaril.SSA.BasePreservation.ObservedHeaps.Thms

/-! Public comparisons for Neel Krishnaswami's original SSA calculus. -/

open SSA SSA.Std SSA.Nom SSA.Ref SSA.SepAlg SSA.BaseStructure Standard
open SSA.BasePreservation Escape InlineModel JointExits SSA.HeapTypicality

-- The owned heap is empty on return. An alias can spoil direct retyping,
-- but the interpretation preserves every initial number in the record.
private def keys : Keys [Addr, Addr, Addr] := ⟨.var (.s .z), .var .z, .var (.s (.s .z))⟩

example (n : ℕ) : ((Assn.emp.star (keys.cells (N := ℕ) (some n))).sat ((((), 0), 1), 2)).Nonempty := by
  let f := Heap.single (0 : ℕ) (.num n)
  let g := f.set 2 (.num 1)
  refine ⟨g, emp, g, rfl, ?_, join_comm (join_emp g)⟩
  refine ⟨n, .inr rfl, ?_⟩
  simp only [keys, Keys.read, Model.val_var, Model.var]
  exact Heap.join_single (show 2 ∉ f.dom by simp [f]) _

example (σ : Subst [] [Addr, Addr, Addr]) (n : ℕ) :
    let p := Coarse.code ℕ
    let L := (LTyR.arr p.A (freshExit p.Q) .one).substS σ
    ValidReg .tot (L.star (keys.cells (some n))) (instrument keys (p.c.subst σ))
      (Assn.emp.star (keys.cells (some n))) Fx.detNb := by
  refine VisibleModel.fixed (Coarse.code ℕ).uniquePost σ keys n ?_ ?_
  · rintro γ _ _ ⟨y, _, w, _, h, hx, _⟩
    have : w = emp := h.2
    subst w
    exact Finset.notMem_empty y hx
  · refine (Coarse.issue_iff σ).mpr ?_
    intro γ y
    refine (freshExit_iff ((model ℕ).substEnv σ γ) _ _).mpr ⟨y, ?_, ?_⟩
    · rw [Weakening.empty_support]; exact Finset.notMem_empty _
    · exact (Weakening.result_iff _ _ _).mpr ⟨rfl, rfl⟩

-- The isolated output has a crossing at EVERY added address.
open ObservedBlock.Example
example (k : ℕ) (γ : (model ℕ).env Params) (z : ℕ) (hz : z ∉ supp γ) :
    let L := LTyR.arr .unit (freshExit (output ℕ k)) Fx.one
    Cross z emp (L.post γ) (L.post γ) :=
  (VisibleModel.cross_iff (inlined ℕ k).uniquePost γ .one z).mpr ⟨hz, hidden ℕ k γ⟩

private theorem path (k : ℕ) : Observed.Path .unit 3 1 (inlined ℕ k).c := by
  refine .op (n := 0) .alloc (numT k) (.observe (footprint ℕ k) ?_ (.op (n := 0) .free (.var .z) (.jump .unit)))
  rintro γ _ _ _ _ _ x y _ _ hx hy
  exact hx.1.trans hy.1.symm

-- Staging constructs a total implementation even here. No equation at
-- any stoup can identify it with the original on the shifted input.
example (k : ℕ) :
    let p := inlined ℕ k
    let σ := Subst.ofRen (Ren.wk (Γ := Params) (A := Addr))
    let r := StagedObservation.stage true (p.c.subst σ)
    Proven (.reg .tot (.arr .unit (freshExit (p.Q.substS σ.lift.lift)) .one) r (p.P.substS σ) Fx.nbOnly) ∧
      (∀ L, ¬ Proven (.eqReg L (p.c.subst σ) r (p.P.substS σ))) ∧
      ¬ (∀ γ, p.P.sat γ ⊆ Observed.safe p.c γ) := by
  let p := inlined ℕ k
  let σ := Subst.ofRen (Ren.wk (Γ := Params) (A := Addr))
  have trial := inline_trial ℕ k
  have h := (Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ a => a.elim) (ProtectedNames.original trial)).typ
  have post : LocalPost 1 p.c p.P (freshExit p.Q) := by
    intro γ w hw
    refine ⟨(h γ w hw _ _ (join_emp w)).1, fun B a v ex hd _ => ?_⟩
    obtain ⟨u, j, hu⟩ := (h γ).exits ((LTyR.arr p.A (freshExit p.Q) .one).supports_post γ) hw (join_emp w) ex
      (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd)
    rwa [join_func j (join_emp u)]
  have d := Observed.strong σ (path k) p.exactPre post
  refine ⟨d, fun _ e => ?_, fun safe => not_fresh ℕ k (Observed.fresh (path k) safe trial)⟩
  apply not_shifted ℕ k
  rw [← wk_subst]
  exact ProducerTest.alternative (p := p) σ (ε := Fx.nbOnly) trivial d e

variable {Γ : Ctx sig} {A : sig.Ty} {l j : sig.LTy}
  {L : LTyR (model ℕ) Γ l} {M V : LTyR (model ℕ) Γ j} {B : LTyR (model ℕ) (A :: Γ) j}
  {t u : RTm (model ℕ) Γ l (.lab j)}

example (a : Proven (.eqLab L t u M)) (b : Proven (.eqLab L t u V)) :
    Interpreted (.eqLab L t u (M.meet V)) := VisibleModel.meet (InlineModel.sound a) (InlineModel.sound b)

example (a : Proven (.eqLab L.wk t.wk u.wk B)) :
    Interpreted (.eqLab L t u B.ex) := VisibleModel.ex (InlineModel.sound a)

#print axioms SSA.BasePreservation.VisibleModel.cross_iff
#print axioms SSA.BasePreservation.VisibleModel.no_writer
#print axioms SSA.BasePreservation.VisibleModel.ex
