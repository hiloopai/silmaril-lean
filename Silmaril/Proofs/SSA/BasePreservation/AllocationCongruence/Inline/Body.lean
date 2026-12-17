module

public import Silmaril.SSA.BasePreservation.AllocationCongruence.Inline.Defs
public import Silmaril.SSA.BasePreservation.AllocationCongruence.Thms
public import Silmaril.SSA.BasePreservation.InlineModel.Thms

/-! # A tail comparison using the observation law and no replacement

New results for Neel Krishnaswami's *ssa-v2*, base §§4.7–4.8 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/allocation-congruence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.AllocationCongruence.Inline
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits ObservedBlock.Example
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
local notation "Md" => model N
local notation "E" => HeapTypicality.effects N
local notation "Done" => LTyR.arr (I := model N) Ty.unit Assn.top Fx.one

namespace Proofs

abbrev D (j : Site.J N) := On (specs N) E (fun b => b ≠ Rule.replace) j

theorem specialize {j : Site.J N} (d : D j) (σ : Subst (ctx j) Δ) :
    Proven (subst (heapSubst N) j σ) :=
  toDer (on_subst (heapSubst N) (by decide) (fun _ => by decide) d σ (fun x => (x rfl).elim))

/-- Free the first parameter directly. -/
def disposeOld : RTm Md (Addr :: Params) (.arr .unit) .reg :=
  .op .free (.var (.s .z)) (.app .stoup .unit)

private theorem free (e : Tm sig .pure Γ Addr) :
    D (.reg .tot Done (.op .free e (.app .stoup .unit)) ((ptAny e).star .top) Fx.detNb) := by
  rw [← free_preAt e .unit]
  refine .subEffectReg (𝓔 := E) (ε := Fx.detNb.both .one) (by decide) ?_
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
  refine .op (𝓔 := E) (f := SEOp.free) (ε := Fx.one) (by decide) e .unit ?_
  exact .conseq (by decide) (.app (by decide) (.stoup (by decide)) .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

theorem tails (k : ℕ) :
    D (.reg .tot Done (observed N k) (post (numT k) (input N)) Fx.nbOnly) ∧
    D (.eqReg Done (observed N k) disposeOld (post (numT k) (input N))) := by
  let H := footprint N k
  let q : Tm sig .pure (Addr :: Params) Addr := .var (.s .z)
  have hf : ∀ δ, (H.fam δ).Functional := fun _ _ _ _ _ _ _ _ _ _ a b => a.1.trans b.1.symm
  have ent : (post (numT k) (input N)).Entails (H.subst q) := by
    rintro ⟨γ, a⟩ _ ⟨⟨p, r, hp, hr, j⟩, hz⟩
    exact ⟨rfl, ⟨r, p, hr, ⟨a, hp, hz⟩, join_comm j⟩, hz⟩
  have holds : (H.subst q).Entails ((ptAny q).star .top) := by
    rintro ⟨γ, a⟩ _ ⟨_, ⟨r, p, hr, _, j⟩, _⟩
    change r = Heap.single ((Md).val (.var .z) γ) ((Md).val (numT 0) γ) at hr
    refine ⟨r, p, ⟨(Md).val (numT 0) γ, ?_⟩, trivial, j⟩
    simpa only [q, Model.val_var, Model.var] using hr
  have g : D (.reg .tot Done (dispose N (Addr :: Params))
      ((((H.subst q).star .emp).wk).and (Assn.eqTop q)) Fx.detNb) := by
    rw [Std.star_emp]
    refine .conseq (by decide) (free (.var .z)) ?_
    rintro ⟨δ, x⟩ _ ⟨h, hx⟩
    change x = (Md).val q δ at hx
    subst x
    obtain ⟨p, f, ⟨b, hb⟩, u, j⟩ := holds δ h
    refine ⟨p, f, ⟨b, ?_⟩, u, j⟩
    erw [Model.val_var]; exact hb
  have t := On.observe (𝓔 := E) (L := Done) (ε := Fx.detNb) (by decide) q hf g
  rw [Std.star_emp] at t
  have o : D (.reg .tot Done (observed N k) (post (numT k) (input N)) Fx.nbOnly) :=
    .subEffectReg (by decide) (.conseq (by decide) t ent) ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩
  have h := On.conseq (by decide) (free (N := N) q) (fun γ _ v => holds γ (ent γ v))
  have eq : (dispose N (Addr :: Params)).subst₁ q = disposeOld := by
    simp only [RTm.subst₁, dispose, RTm.subst, Tm.subst, disposeOld, q]
    simp only [Subst.cons, Tm.up]
  have n : D (.reg .part Done ((dispose N (Addr :: Params)).subst₁ q) (post (numT k) (input N)) Fx.detNb) :=
    eq.symm ▸ On.forgetReg (by decide) h
  refine ⟨o, ?_⟩
  rw [← eq]
  exact .observeLaw (by decide) q (dispose N (Addr :: Params)) hf
    (fun γ w a => ⟨w, emp, ent γ a, trivial, join_emp w⟩) (.forgetReg (by decide) o) n

variable (k : ℕ) (σ : Subst Params Δ)

theorem specialized_post :
    (post (numT k) ((input N).substS σ)).Entails ((post (numT k) (input N)).substS σ.lift) := by
  rintro ⟨δ, x⟩ w ⟨⟨p, r, hp, hr, j⟩, hz⟩
  change w ∈ (post (numT k) (input N)).sat ((Md).substEnv σ.lift (δ, x))
  rw [Model.substEnv_lift]
  refine ⟨⟨p, r, ?_, hr, j⟩, hz.mono_right ?_⟩
  · change p = Heap.single x ((Md).val (numT k) δ) at hp
    change p = Heap.single x ((Md).val (numT k) ((Md).substEnv σ δ))
    simpa only [val_numT] using hp
  · exact supp_substEnv σ δ

theorem specialized_tail :
    Proven (.reg .tot Done ((observed N k).subst σ.lift) (post (numT k) ((input N).substS σ)) Fx.nbOnly) ∧
    Proven (.eqReg Done ((observed N k).subst σ.lift) (disposeOld.subst σ.lift)
      (post (numT k) ((input N).substS σ))) := by
  obtain ⟨d, e⟩ := tails (N := N) k
  exact ⟨.conseq (specialize d σ.lift) (specialized_post k σ),
    .conseqEq (specialize e σ.lift) (specialized_post k σ)⟩

end Proofs
end SSA.BasePreservation.AllocationCongruence.Inline
