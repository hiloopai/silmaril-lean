module

public import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Empty

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Exchange.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

-- The returned witness aliases the new address, and the heap fragment
-- consists exactly of the cell initialized there.
@[expose] noncomputable def cell (v : V Γ) : Assn (model N) (X :: X :: Γ) where
  sat δ := {h | δ.2 = δ.1.2 ∧ h = Heap.single (𝔸 := N) δ.2 ((model N).val v δ.1.1)}
  smul_mem π δ _ hh := by
    refine ⟨congrArg (fun x : N => π x) hh.1, ?_⟩
    change _ = Heap.single (π δ.2) ((model N).val v (π • δ.1.1))
    rw [hh.2, Heap.smul_single, (model N).val_smul]

private theorem functional (v : V Γ) : NoChoice (cell (N := N) v) := by
  constructor
  · intro δ a b u w ha hb
    have e : a = b := ha.1.trans hb.1.symm
    cases e
    exact ha.2.trans hb.2.symm
  · exact fun _ _ _ _ _ _ _ _ _ _ h h' => h.1.trans h'.1.symm

private theorem alloc_total (v : V Γ) :
    Der (specs N) (effects N) (.reg .tot (.arr X (hidden (cell v)) .one)
      (.op .alloc v (.app .stoup (.var .z))) .emp Fx.detNb) := by
  refine .subEffectReg (𝓔 := effects N) (ε := Fx.detNb.both Fx.one) ?_
    (Fx.le_both (Fx.le_refl _) (Fx.one_le _))
  refine .conseq (.opFresh (𝓔 := effects N) (f := SEOp.alloc) (ε := Fx.one) (F := .emp) v .unit rfl ?_)
    (fun _ _ hw => ⟨emp, _, rfl, hw, join_comm (join_emp _)⟩)
  refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
  rintro ⟨γ, x⟩ w ⟨⟨u, g, hu, rfl, hj⟩, hf⟩
  change w ∈ (hidden (cell v)).sat (γ, (model N).val (Γ := X :: Γ) (.var .z) (γ, x))
  simp only [Model.val, Model.var, join_func hj (join_emp u)]
  refine ⟨x, ?_, hf⟩
  change u ∈ (cell v).sat ((model N).renEnv Ren.swap ((γ, x), x))
  rw [Model.renEnv_swap]
  exact ⟨rfl, hu⟩

theorem expand (v : V Γ) {r : R N (X :: Γ) A} (hr : Across r) :
    Eql (.op .alloc v r) (generate (cell v) r) := by
  have hc := allocTy (N := N) v (jump (.var .z))
  have e := replace (alloc_total v) hc (functional v) hr
  have b := Der.stoupBetaReg (.sletReg (lamTy (here hr)) hc)
    (allocTy v (appTy (hr (Ren.wk (A := X)).lift) (.var .z)))
  exact (allocEq v (bind_id hr)).symmReg.transReg
    (b.symmReg.transReg (e.transReg (erase_emp (genAcross (cell v) hr))))

theorem chain_across {l : sig.LTy} {r : RTm (model N) Γ l .reg} (hc : Chains.Chain r)
    (e : l = .arr A) : Across (e ▸ r) := by
  induction hc with
  | ret a => cases e; exact fun _ => jump _
  | alloc v _ ih => cases e; exact fun ρ => allocTy (v.ren ρ) (ih rfl ρ.lift)

end SSA.TypedCompleteness.Exchange.Proofs
