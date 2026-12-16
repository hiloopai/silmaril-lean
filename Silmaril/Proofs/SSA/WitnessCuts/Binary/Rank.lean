module

public import Silmaril.Proofs.SSA.WitnessCuts.Binary.Traces
public import Silmaril.SSA.BasePreservation.AddressTest.Thms

/-! Combine different variant sorts without weakening an arbitrary
decrease proof over a context containing additional names. -/

@[expose] public noncomputable section
namespace SSA.WitnessCuts.Proofs.Rank
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation Nom SepAlg
open BasePreservation.AddressTest
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {A B C : sig.Ty}

structure Tag (N : Type) [DecidableEq N] [Infinite N] (A C : sig.Ty) where
  put : (model N).ty A → (model N).ty C
  map : ∀ (π : FinPerm N) x, put (π • x) = π • put x
  names : ∀ x, supp (𝔸 := N) (put x) = supp x

def Tag.left : Tag N A (.sum A B) := ⟨.inl, fun _ _ => rfl, Res.supp_inl⟩
def Tag.right : Tag N B (.sum A B) := ⟨.inr, fun _ _ => rfl, Res.supp_inr⟩

variable (f : Tag N A C)

private def shift : Subst (A :: Γ) (A :: C :: Γ) := (Subst.ofRen Ren.wk).lift

private theorem shift_env (γ : (model N).env Γ) (z : (model N).ty C) (x : (model N).ty A) :
    (model N).substEnv shift ((γ,z),x) = (γ,x) := by
  rw [shift, Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk]

private def gate : Assn (model N) (A :: C :: Γ) where
  sat δ := {w | δ.1.2 = f.put δ.2 ∧ w = emp}
  smul_mem π δ w h := by
    refine ⟨?_, Assn.emp.smul_mem π δ w h.2⟩
    exact (congrArg (π • ·) h.1).trans (f.map _ _).symm

private theorem visible : Within 0 shift (gate (Γ := Γ) f) := by
  apply (within_zero_iff (U := gate f) (fun _ _ h => h.2)).mpr
  rintro ⟨⟨γ,z⟩,x⟩ h
  have hz : z = f.put x := h.1
  rw [shift_env, hz, supp_prod, supp_prod, supp_prod, f.names, Finset.union_assoc, Finset.union_self]

private def mark (M : LTyR (model N) (A :: Γ) k) := (M.substS shift).star (gate f)

private theorem mark_at (M : LTyR (model N) (A :: Γ) k) (γ : (model N).env Γ) (z : (model N).ty C) (x : (model N).ty A)
    (y : (model N).lab k) (w : Heap N) :
    w ∈ (mark f M).at ((γ,z),x) y ↔ z = f.put x ∧ w ∈ M.at (γ,x) y := by
  rw [mark, LTyR.at_star, LTyR.substS, LTyR.at_map, shift_env]
  constructor
  · rintro ⟨a, _, h, ⟨e,rfl⟩, j⟩
    rw [join_func j (join_emp _)]
    exact ⟨e, h⟩
  · rintro ⟨e,h⟩
    exact ⟨w, emp, h, ⟨e, rfl⟩, join_emp _⟩

private def push (M : LTyR (model N) (A :: Γ) k) := (mark f M).ex

private theorem push_at (M : LTyR (model N) (A :: Γ) k) (γ : (model N).env Γ) (z : (model N).ty C)
    (y : (model N).lab k) (w : Heap N) :
    w ∈ (push f M).at (γ,z) y ↔ ∃ x, z = f.put x ∧ w ∈ M.at (γ,x) y := by
  rw [push, LTyR.at_ex]
  exact exists_congr fun x => mark_at f M γ z x y w

variable {K D : LTyR (model N) Γ k} {M : LTyR (model N) (A :: Γ) j} {Z : LTyR (model N) (C :: Γ) j}
  {t : RTm (model N) Γ (.prod k j) (.lab j)}

private theorem carry {ρ : (model N).ty A → (model N).ty A → Prop} {τ : (model N).ty C → (model N).ty C → Prop}
    {hρ : ∀ (π : FinPerm N) x y, ρ x y → ρ (π • x) (π • y)}
    {hτ : ∀ (π : FinPerm N) x y, τ x y → τ (π • x) (π • y)}
    (order : ∀ {x y}, ρ x y → τ (f.put x) (f.put y)) (i : Inc K D) (g : Inc (push f M) Z)
    (a : Proven (.lab .part (.prod K.wk (M.lower ρ hρ)) t.wk M)) :
    Checks (.prod D.wk (Z.lower τ hτ)) t.wk (push f M) := by
  let X := K.wk.prod (M.lower ρ hρ)
  let Y := D.wk.prod (Z.lower τ hτ)
  have h : Inc (mark f X) Y.wk := by
    rintro ⟨⟨γ,z⟩,x⟩ y w hw
    obtain ⟨rfl, h⟩ := (mark_at f X γ z x y w).mp hw
    rw [LTyR.at_wk]
    cases y with
    | inl u =>
      change w ∈ K.wk.at (γ,x) u at h
      change w ∈ D.wk.at (γ,f.put x) u
      rw [LTyR.at_wk] at h ⊢
      exact i γ u h
    | inr u =>
      change w ∈ (M.lower ρ hρ).at (γ,x) u at h
      change w ∈ (Z.lower τ hτ).at (γ,f.put x) u
      rw [LTyR.at_lower] at h ⊢
      obtain ⟨n, r, b⟩ := h
      exact ⟨f.put n, order r, g _ _ ((push_at f M γ _ u w).mpr ⟨n, rfl, b⟩)⟩
  have d := transport a shift (visible f)
  change Proven (.lab .part (mark f X) (t.wk.subst shift) (mark f M)) at d
  rw [shift, subst_wk, ← wk_eq_subst] at d
  exact Checks.hide ((Checks.of_der d).output h)

variable {V : LTyR (model N) (B :: Γ) j}
    {L : LTyR (model N) Γ l} {s : RTm (model N) Γ l (.lab k)} {u : RTm (model N) Γ l (.lab j)}
    {ρ : (model N).ty A → (model N).ty A → Prop} {τ : (model N).ty B → (model N).ty B → Prop}
    {hρ : ∀ (π : FinPerm N) x y, ρ x y → ρ (π • x) (π • y)}
    {hτ : ∀ (π : FinPerm N) x y, τ x y → τ (π • x) (π • y)}

private def joint (M : LTyR (model N) (A :: Γ) j) (V : LTyR (model N) (B :: Γ) j) :=
  ((push (Tag.left (B := B)) M).meet (push (Tag.right (A := A)) V)).set .none

private theorem joint_at (γ : (model N).env Γ) (x : (model N).lab j) :
    (joint M V).ex.at γ x = (M.ex.meet V.ex).at γ x := by
  rw [LTyR.at_ex, LTyR.at_meet, LTyR.at_ex, LTyR.at_ex]
  ext w
  constructor
  · rintro ⟨a, h⟩
    rw [joint, LTyR.at_set, LTyR.at_meet] at h
    rcases h with h | h
    · obtain ⟨y, _, hw⟩ := (push_at _ _ _ _ _ _).mp h
      exact .inl ⟨y, hw⟩
    · obtain ⟨y, _, hw⟩ := (push_at _ _ _ _ _ _).mp h
      exact .inr ⟨y, hw⟩
  · rintro (⟨y, h⟩ | ⟨y, h⟩)
    · refine ⟨.inl y, ?_⟩
      rw [joint, LTyR.at_set, LTyR.at_meet]
      exact .inl ((push_at _ _ _ _ _ _).mpr ⟨y, rfl, h⟩)
    · refine ⟨.inr y, ?_⟩
      rw [joint, LTyR.at_set, LTyR.at_meet]
      exact .inr ((push_at _ _ _ _ _ _).mpr ⟨y, rfl, h⟩)

theorem unique (wf : WellFounded ρ) (wg : WellFounded τ)
    (a : Proven (.lab .part (.prod K.wk (M.lower ρ hρ)) t.wk M))
    (b : Proven (.lab .part (.prod D.wk (V.lower τ hτ)) t.wk V))
    (c : Proven (.lab .part L (.fix s t) M.ex)) (d : Proven (.lab .part L (.fix s t) V.ex))
    (e : Proven (.eqLab L u (t.ssubst (.pair s u)) (M.ex.meet V.ex))) :
    Proven (.eqLab L u (.fix s t) (M.ex.meet V.ex)) := by
  let Z := joint M V
  let R : (model N).ty (.sum A B) → (model N).ty (.sum A B) → Prop := Sum.Lex ρ τ
  have r (π : FinPerm N) (x y : (model N).ty (.sum A B)) (h : R x y) : R (π • x) (π • y) := by
    cases h with
    | inl h => exact .inl (hρ _ _ _ h)
    | inr h => exact .inr (hτ _ _ _ h)
    | sep => exact .sep _ _
  have i : Inc (push .left M) Z := fun γ x => by
    rw [show Z = joint M V from rfl, joint, LTyR.at_set]
    exact bound_left _ _ _ _
  have o : Inc (push .right V) Z := fun γ x => by
    rw [show Z = joint M V from rfl, joint, LTyR.at_set]
    exact bound_right _ _ _ _
  have l := carry .left (hτ := r) (fun h => .inl h) (bound_left K D) i a
  have k := carry .right (hτ := r) (fun h => .inr h) (bound_right K D) o b
  have small : Proven (.lab .part (.prod (K.meet D).wk (Z.lower R r)) t.wk Z) :=
    (l.union k).at_exit
  have f : Inc Z.ex (M.ex.meet V.ex) := fun γ x => (joint_at γ x).le
  have h := ((Checks.of_der (c.meet d)).input f).at_exit
  have same : Z.ex.set .none = Z.ex := by simp only [Z, joint, graded_ex, LTyR.set_set]
  unfold Types at h
  rw [same] at h
  exact limit_eq (Der.fixUnique R r (Sum.lex_wf wf wg) small h (limit_eq e f))
    (fun γ x => (joint_at γ x).ge)

end SSA.WitnessCuts.Proofs.Rank
