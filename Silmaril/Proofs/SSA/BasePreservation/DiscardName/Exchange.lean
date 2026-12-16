module

public import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Expand
public import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Room

/-! Both orientations of the actual two-name exchange. Partial
typing and the equation survive the loss of totality. -/

public section

namespace SSA.BasePreservation.DiscardName.Proofs

open Ref SSA.Std BaseStructure Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

theorem swap_inner (r : RTm (model N) (Addr :: Γ) l .reg) :
    (r.wk (A := Addr)).ren Ren.swap = r.ren Ren.wk.lift := by
  have eq : (Ren.wk (Γ := Addr :: Γ) (A := Addr)).comp Ren.swap = Ren.wk.lift := by
    funext X x
    cases x <;> rfl
  rw [← subst_ofRen, wk_eq_subst, subst_subst, Subst.ofRen_comp, eq, subst_ofRen]

theorem swap_outer (r : RTm (model N) (Addr :: Γ) l .reg) :
    (r.ren (Ren.wk (A := Addr)).lift).ren Ren.swap = r.wk := by
  have eq : (Ren.wk (Γ := Γ) (A := Addr)).lift.comp Ren.swap = (Ren.wk : Ren (Addr :: Γ) (Addr :: Addr :: Γ)) := by
    funext X x
    cases x <;> rfl
  rw [← subst_ofRen, ← subst_ofRen, subst_subst, Subst.ofRen_comp, eq, ← wk_eq_subst]

variable (N)
local notation "G" => Fx.detNb.both (Fx.none.both Fx.one)

theorem total : Proven (.reg .tot (Limits.finish N) (outside N) .emp G) :=
  (noInv (mono (Limits.adjacent_total N) (fun _ h => h.1))).1

private theorem take :
    On (specs N) (HeapTypicality.effects N) Standard.NoInv (.reg .part (Limits.finish N).wk (Limits.takeCell N)
      (Assn.emp.wk.and Assn.fresh) (Fx.none.both Fx.one)) := by
  have ok (c : Rule) (h : c ≠ .roInv) : Standard.NoInv c := h
  refine .inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (ok _ (by decide))
    (.conseq (ok _ (by decide)) (.app (ok _ (by decide)) (.stoup (ok _ (by decide))) .unit (Fx.one_le _)) ?_)
  rintro ⟨⟨γ, a⟩, x⟩ w ⟨p, _, hp, ⟨rfl, _⟩, hj⟩
  rw [join_func hj (join_emp p)]
  refine ⟨a, ?_⟩
  change p ∈ (pt (𝔸 := N) (.var .z) (numT 0)).sat (γ, a) at hp
  simpa only [pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var] using hp

theorem acquire : Proven (.reg .part (Limits.finish N) (inside N) .emp G) ∧
    Proven (.eqReg (Limits.finish N) (inside N) (Limits.adjacent N) .emp) := by
  obtain ⟨h, e⟩ := noInv (take N)
  exact ⟨.new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one) h, .congNew e⟩

theorem exchange : Proven (.eqReg (Limits.finish N) (inside N) (outside N) .emp) := by
  have h := Der.forgetReg (total N)
  change Proven (.reg .part (Limits.finish N) (.new (.new ((Limits.takeCell N).ren Ren.wk.lift))) .emp G) at h
  rw [← swap_inner] at h
  have e := Der.newCommNew (acquire N).1 h
  rwa [swap_inner] at e

end SSA.BasePreservation.DiscardName.Proofs
