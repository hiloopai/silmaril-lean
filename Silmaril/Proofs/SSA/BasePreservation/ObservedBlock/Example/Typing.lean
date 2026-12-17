module

public import Silmaril.SSA.BasePreservation.ObservedBlock.Example.Defs

/-! Type the guarded allocation at its original exit, leaving an isolated cell. -/

public section
namespace SSA.BasePreservation.ObservedBlock.Example.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg
open scoped ProdAlg

variable (N : Type) [DecidableEq N] [Infinite N] (k : ℕ)

theorem cell (γ : (model N).env Params) (a : N) :
    Heap.single a (.num k) ∈ (output N k).sat ((γ, a), ()) := by
  change Heap.single a (.num k) = Heap.single a ((model N).val (numT k) γ)
  rw [val_numT]

theorem hidden (γ : (model N).env Params) : IsolatedCell.Hidden (code N k).Q γ := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  refine ⟨a, (), _, ha, cell N k γ a, IsolatedCell.isolated_iff.mpr ⟨by simp, ?_, ?_⟩⟩
  · change a ∉ supp (𝔸 := N) (PUnit.unit : PUnit.{1})
    simp [supp_punit]
  · intro b hb
    simp [Heap.single_val, hb]

theorem live : ProducerTest.Escaping (code N k) := by
  obtain ⟨x⟩ := Infinite.nonempty N
  refine ⟨⟨(((), x), x), _, rfl⟩, fun γ _ y a w hy h => ?_⟩
  have t := (IsolatedCell.hidden_iff (code N k).uniquePost hy h).mp (hidden N k γ)
  rw [supp_prod]
  exact Finset.mem_union_right _ (Heap.dom_subset_supp _ t.1)

local notation "E" => HeapTypicality.effects N
local notation "D" => On (specs N) (HeapTypicality.effects N) (fun r => r ≠ Rule.replace)

private theorem dispose_type (Γ : Ctx sig) (W : Assn (model N) (.unit :: Γ)) :
    D (.reg .tot (LTyR.arr .unit W .one).wk (dispose N Γ)
        ((ptAny (.var .z)).star (W.subst .unit).wk) Fx.detNb) := by
  let v : Tm sig .pure (Addr :: Γ) Addr := .var .z
  have a : D (.reg .tot (LTyR.arr .unit W .one).wk (dispose N Γ)
      ((((specs N).sp .free).preAt v .unit).star (W.subst .unit).wk) (Fx.detNb.both .one)) := by
    refine .op (𝓔 := E) (ε := Fx.one) (f := SEOp.free) (by decide) v .unit ?_
    rw [free_postAt]
    refine .conseq (by decide) (.app (by decide) (.stoup (by decide)) .unit (Fx.le_refl _)) ?_
    rintro _ _ ⟨_, q, rfl, hq, j⟩
    rw [join_func (join_comm j) (join_emp q)]
    exact hq
  rw [free_preAt] at a
  exact .subEffectReg (by decide) a
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

private theorem total : D (code N k).typing := by
  let v := numT (Γ := Params) k
  let H := footprint N k
  let W := freshExit (output N k)
  let L := LTyR.arr .unit W Fx.one
  let x : Tm sig .pure (Addr :: Params) Addr := .var (.s .z)
  let S := (((specs N).sp .alloc).postAt v .unit).star (input N).wk
  have hf : ∀ δ, (H.fam δ).Functional := fun _ _ _ _ _ _ _ _ _ _ a b => a.1.trans b.1.symm
  have call : D (.reg .tot L.wk.wk (.app (RTm.lam (dispose N Params)).wk.wk (.var .z))
      ((((H.subst x).star .emp).wk).and (Assn.eqTop x)) Fx.detNb) := by
    rw [Std.star_emp]
    have t := dispose_type N (Addr :: Addr :: Params) ((W.ren Ren.wk.lift).ren Ren.wk.lift)
    refine .conseq (by decide) (.app (by decide) (.lam (by decide) t) (.var .z) (Fx.le_refl _)) ?_
    rintro ⟨⟨γ, z⟩, a⟩ w ⟨⟨_, ⟨p, q, hp, hq, j⟩, _⟩, ha⟩
    refine ⟨p, q, ?_, ?_, j⟩
    · change a = (model N).val x (γ, z) at ha
      rw [Model.val_var] at ha
      subst a
      change p = Heap.single ((model N).val (.var .z) γ) ((model N).val (numT 0) γ) at hp
      refine ⟨(model N).val (numT 0) γ, ?_⟩
      simpa only [Model.val_var, Model.var] using hp
    · exact hq
  have obs := On.observe (𝓔 := E) (ε := Fx.detNb) (by decide) x hf call
  rw [Std.star_emp] at obs
  have ent : (S.and .fresh).Entails (H.subst x) := by
    rintro ⟨γ, z⟩ w ⟨⟨p, q, hp, hq, j⟩, hz⟩
    refine ⟨rfl, ⟨q, p, hq, ?_, join_comm j⟩, hz⟩
    exact ⟨z, hp, hz⟩
  have a := On.opFresh (𝓔 := E) (ε := Fx.one.both .detNb) (f := SEOp.alloc) (by decide) v .unit rfl
    (On.conseq (by decide) obs ent)
  refine .subEffectReg (by decide) (.conseq (by decide) a ?_)
    ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial⟩⟩
  exact fun _ w h => ⟨emp, w, rfl, h, join_comm (join_emp w)⟩

theorem trial : Proven (ProtectedNames.trial (code N k)) := by
  apply ProtectedNames.trial_iff.mpr
  exact toDer (weaken (heapSubst N) (by decide) (fun _ => by decide) (by decide) (total N k) Addr)

end SSA.BasePreservation.ObservedBlock.Example.Proofs
