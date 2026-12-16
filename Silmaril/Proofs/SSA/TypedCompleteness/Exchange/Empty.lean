module

public import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Replace

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Exchange.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

private noncomputable abbrev Q (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) :=
  Assn.emp (I := model N) (Γ := .unit :: X :: Γ)

private theorem noChoice : NoChoice (Q N Γ) :=
  ⟨fun _ _ _ _ _ h h' => h.trans h'.symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

private theorem emp_post (γ : (model N).env Γ) (a : (model N).ty .unit) :
    emp ∈ (hidden (Q N Γ)).sat (γ, a) := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  refine ⟨y, rfl, ?_⟩
  change Disjoint (supp (𝔸 := N) y) (supp γ)
  rwa [supp_name, Finset.disjoint_singleton_left]

private theorem ret_total :
    Der (specs N) (effects N) (.reg .tot (.arr .unit (hidden (Q N Γ)) .one)
      (.app .stoup .unit) .emp Fx.detNb) := by
  refine .conseq (.app .stoup .unit (Fx.one_le _)) ?_
  rintro γ _ rfl
  exact emp_post γ _

private theorem exhale_total :
    Der (specs N) (effects N) (.reg .tot (.arr .unit (hidden (Q N Γ)) .one)
      (.exhale .unit .emp (.app .stoup (.var .z))) .emp Fx.detNb) := by
  refine .subEffectReg (𝓔 := effects N) (ε := Fx.detNb.both Fx.one) ?_
    (Fx.le_both (Fx.le_refl _) (Fx.one_le _))
  refine .conseq (.exhale (𝓔 := effects N) (ε := Fx.one) (F := .emp) .unit emp_det ?_)
    (fun _ _ hw => ⟨emp, _, rfl, hw, join_comm (join_emp _)⟩)
  refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
  rintro ⟨γ, a⟩ _ ⟨rfl, _⟩
  exact emp_post γ _

private theorem exhaleEq {t u : R N (.unit :: Γ) A} (h : Eql t u) :
    Eql (.exhale .unit .emp t) (.exhale .unit .emp u) :=
  .conseqEq (.congExhale (L := .arr A .top .none) (F := .top) .unit emp_det
    (h.conseqEq (fun _ _ _ => trivial))) (fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩)

-- Exhale emp has a non-read-only primitive grade. Compare it with a pure
-- jump through the very same one-name replacement, with emp on both sides.
theorem erase_emp {t : R N Γ A} (ht : Across t) : Eql (.exhale .unit .emp t.wk) t := by
  have hu : Across (t.wk (A := .unit)) := across_ren ht (Ren.wk (A := .unit))
  have hret := jump (N := N) (Tm.unit (S := sig) (Γ := Γ))
  have hex := exhaleTy (N := N) (Γ := Γ) (jump (.var .z))
  have eq := (replace exhale_total hex noChoice hu).transReg (replace ret_total hret noChoice hu).symmReg
  have lam := lamTy (here hu)
  have eb := Der.stoupBetaReg (.sletReg lam hex)
    (exhaleTy (appTy (hu (Ren.wk (A := .unit)).lift) (.var .z)))
  have rb := Der.stoupBetaReg (.sletReg lam hret) (appTy (here hu) .unit)
  exact (exhaleEq (bind_id hu)).symmReg.transReg (eb.symmReg.transReg (eq.transReg (rb.transReg (drop_unit ht))))

end SSA.TypedCompleteness.Exchange.Proofs
