module

public import Silmaril.SSA.SSAReorder.Defs

/-! Program-wide indices distinguish all the binders and labels. -/

public section

namespace SSA.Ord.Proofs

variable {S : Sig} {Γ L N M : Ctx S} {d : Option (Lab N) → Ctx S}
  {e : Option (Lab M) → Ctx S} {A : S.Ty}

theorem GLab.index_injective : Function.Injective (Ord.GLab.index (N := N) (L := L) (A := A)) := by
  let back := Var.appCases N (motive := fun _ => GLab N L A) .blk .exit
  have h (x : GLab N L A) : back x.index = x := by
    cases x <;> simp only [back, Ord.GLab.index, Var.appCases_appL, Var.appCases_appR]
  exact Function.LeftInverse.injective h

theorem GVar.index_injective :
    Function.Injective (Ord.GVar.index (Γ := Γ) (N := N) (bnd := d) (A := A)) := by
  let V := GVar Γ N d A
  let back : Var (GVar.context Γ N d) A → V :=
    Var.appCases N (motive := fun _ => V) .param
      (Var.appCases Γ (motive := fun _ => V) .inp
        (Var.appCases (d none) (motive := fun _ => V) (.bnd none)
          (Var.bindElim N (fun B c => d (some ⟨B, c⟩)) (fun B c => .bnd (some ⟨B, c⟩)))))
  have h (x : GVar Γ N d A) : back x.index = x := by
    rcases x with x | x | ⟨_ | ⟨B, c⟩, x⟩ <;>
      simp only [back, Ord.GVar.index, Var.appCases_appL, Var.appCases_appR, Var.bindElim_bindIn]
  exact Function.LeftInverse.injective h

theorem GLab.relab_injective {f : Ren M N} (hf : Inj f) :
    Function.Injective (Ord.GLab.relab (L := L) f (A := A)) := by
  intro x y h
  cases x <;> cases y
  · exact congrArg GLab.blk (hf _ _ (GLab.blk.inj h))
  · cases h
  · cases h
  · exact congrArg GLab.exit (GLab.exit.inj h)

private theorem mapNode_inj {f : Ren M N} (hf : Inj f) : Function.Injective (mapNode f) := by
  intro x y h
  rcases x with _ | ⟨B, x⟩ <;> rcases y with _ | ⟨C, y⟩
  · rfl
  · cases h
  · cases h
  · have hBC : B = C := congrArg Sigma.fst (Option.some.inj h)
    subst C
    have hxy : f x = f y := eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
    rw [hf _ _ hxy]

private theorem transport_inj {D E : Ctx S} (h : D = E) (x y : Var D A)
    (hxy : (h ▸ x : Var E A) = (h ▸ y : Var E A)) : x = y := by
  cases h
  exact hxy

theorem GVar.relab_injective {f : Ren M N} (hf : Inj f) (hb : ∀ n, e n = d (mapNode f n)) :
    Function.Injective (Ord.GVar.relab (Γ := Γ) f hb (A := A)) := by
  intro x y h
  cases x <;> cases y <;> simp only [Ord.GVar.relab, reduceCtorEq] at h
  case inp.inp => exact congrArg GVar.inp (GVar.inp.inj h)
  case param.param => exact congrArg GVar.param (hf _ _ (GVar.param.inj h))
  case bnd.bnd n x m y =>
    have hn := mapNode_inj hf (GVar.bnd.inj h).1
    subst m
    have h' := (GVar.bnd.inj h).2
    exact congrArg (GVar.bnd n) (transport_inj (hb n) x y (eq_of_heq h'))

end SSA.Ord.Proofs
