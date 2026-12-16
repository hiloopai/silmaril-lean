module

public import Silmaril.SSA.BaseRuleRepair.Arrow.Thms
public import Silmaril.SSA.BaseRuleRepair.Branch.Thms
public import Silmaril.SSA.BaseRuleRepair.Reset.Thms
public import Silmaril.SSA.BasePreservation.RootBeta.Thms

/-!
# Deriving endpoint typings at standard heap effects

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.5, 4.9, 4.11 and proof §§1.8–1.9.
See `NOTICES/KrishnaswamiSSA`. The operation contracts can be arbitrary.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref BaseStructure BasePreservation.RootBeta Silmaril.SSA.FixIgnores

variable {N : Type} [DecidableEq N] [Infinite N] {Sg : Specs (Std.model N)} {Γ : Ctx Std.sig}
  {l k : Std.sig.LTy} {L : LTyR (Std.model N) Γ l} {M : LTyR (Std.model N) Γ k}
  {P : Assn (Std.model N) Γ} {A B : Std.sig.Ty} {v : Tm Std.sig .pure Γ (.sum A B)}
  {r : RTm (Std.model N) (A :: Γ) l .reg} {s : RTm (Std.model N) (B :: Γ) l .reg}
  {t : RTm (Std.model N) Γ l (.lab (.arr A))} {Q H H' : Assn (Std.model N) (A :: Γ)}
  {m : Mode} {ε : Fx}

/-- At standard effects even the contracted branch typing follows. All 123 rules are permitted. -/
theorem select_left {x : Tm Std.sig .pure Γ A}
    (eq : ∀ γ, (P.sat γ).Nonempty → (Std.model N).val v γ = (Std.model N).val (.inl x) γ)
    (d : Der Sg (HeapTypicality.effects N) (.reg m L (.case v r s) P ε)) :
    Der Sg (HeapTypicality.effects N) (.reg m L (r.subst₁ x) P ε) ∧
    Der Sg (HeapTypicality.effects N) (.eqReg L (.case v r s) (r.subst₁ x) P) := by
  obtain ⟨h, e⟩ := change_case eq d
  obtain ⟨a, b⟩ := (ValueStep.value (.inl x r s) trivial).contract h
  exact ⟨a, e.transReg b⟩

/-- Right selection also retains the full mode and grade. -/
theorem select_right {x : Tm Std.sig .pure Γ B}
    (eq : ∀ γ, (P.sat γ).Nonempty → (Std.model N).val v γ = (Std.model N).val (.inr x) γ)
    (d : Der Sg (HeapTypicality.effects N) (.reg m L (.case v r s) P ε)) :
    Der Sg (HeapTypicality.effects N) (.reg m L (s.subst₁ x) P ε) ∧
    Der Sg (HeapTypicality.effects N) (.eqReg L (.case v r s) (s.subst₁ x) P) := by
  obtain ⟨h, e⟩ := change_case eq d
  obtain ⟨a, b⟩ := (ValueStep.value (.inr x r s) trivial).contract h
  exact ⟨a, e.transReg b⟩

/-- Keep the stoup, assertions and mode across a value binder. Replacement
is allowed in the typing, but read-only invariance is excluded. -/
theorem loose_label {z : RTm (Std.model N) Γ l (.lab k)}
    (d : On Sg (HeapTypicality.effects N) Standard.NoInv (.lab m L z M)) (A : Std.sig.Ty) :
    Der Sg (HeapTypicality.effects N) (.lab m (L.wk (A := A)) z.wk (M.set .none).wk) := by
  have erased := Standard.erase_lab d
  rw [Standard.seq_none, Standard.seq_none] at erased
  have h := typing_noReplace (by simp [Regular]) (by simp [Regular]) erased trivial
  have a := toDer (weaken (heapSubst N) (by simp [NoReplace]) (by simp [NoReplace])
    (fun hn => hn rfl) h A)
  exact .narrowLab a (SubD.set_none L).wk

/-- One-sided arrow η preserves all grades in the absence of read-only
invariance. Replacement, even inside effect transfer, is permitted. -/
theorem expand_arrow (d : On Sg (HeapTypicality.effects N) Standard.NoInv (.lab m L t (.arr A Q ε))) :
    Der Sg (HeapTypicality.effects N) (.lab m L (.lam (.app t.wk (.var .z))) (.arr A Q ε)) ∧
    Der Sg (HeapTypicality.effects N) (.eqLab L (.lam (.app t.wk (.var .z))) t (.arr A Q ε)) := by
  have j : Der Sg (HeapTypicality.effects N) (.reg m L.wk (.app t.wk (.var .z)) Q Fx.none) := by
    refine .conseq (.app (loose_label d A) (.var .z) (Fx.le_refl _)) ?_
    rintro ⟨γ, x⟩ w h
    simpa only [Assn.subst, Assn.map, Model.val, Model.var] using h
  exact eta (toMode_lab (toDer d) (.part _)) j

/-- Derive both reset typings from a typing of the client omitting read-only
invariance. The input equation is unrestricted. -/
theorem reset_weaken (hq : Silmaril.SSA.FixIgnores.Precise H) (e : H'.Entails H)
    (d : On Sg (HeapTypicality.effects N) Standard.NoInv (.lab .part L t (inv Q H)))
    (eq : Der Sg (HeapTypicality.effects N) (.eqLab L t (hv H t) (inv Q H))) :
    Der Sg (HeapTypicality.effects N) (.lab .part L (hv H' t) (inv Q H')) ∧
    Der Sg (HeapTypicality.effects N) (.eqLab L t (hv H' t) (inv Q H')) := by
  have hq' : Silmaril.SSA.FixIgnores.Precise H' :=
    fun γ _ _ _ _ _ _ _ h k a b => hq γ h k (e γ a) (e γ b)
  have s : SubD (inv Q H) (inv Q H') :=
    .arr (fun γ _ ⟨x, y, hx, hy, j⟩ => ⟨x, y, hx, e γ hy, j⟩) (Fx.le_refl _)
  have a := loose_label d A
  have h := ResourceLaws.hv_typed (heapSubst N) hq a
  have k := ResourceLaws.hv_typed (heapSubst N) hq' (a.subLab s.wk)
  exact ⟨k, ignores_weaken (heapSubst N) hq e (toDer d) h k eq⟩

end SSA.BaseRuleRepair.Proofs
