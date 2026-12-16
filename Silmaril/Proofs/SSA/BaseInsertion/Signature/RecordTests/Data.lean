module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Exposed
import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Take

/-!
# Exposing a name in a sequential data value

Reindex each enclosing pair, sum or stored pointer by a constructor
term. The substitution preserves support at *every* environment, so
Krishnaswami's replacement rule poses no obstacle.
-/

public section

namespace SSA.BaseInsertion.Signature.RecordTests.Proofs

open Ref Nom

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {γ : (model N).env Γ}
  {δ : (model N).env Δ} {a : N} {A B : sig.Ty}

theorem of_var (v : Var Γ loc) : Exposed γ ((model N).var v γ) :=
  ⟨Γ, .id _, γ, v, fun δ => by rw [Model.substEnv_id], Model.substEnv_id .., rfl⟩

private theorem push (σ : Subst Γ Δ) (hs : ∀ z, supp (𝔸 := N) ((model N).substEnv σ z) = supp z)
    (e : Exposed δ a) : Exposed ((model N).substEnv σ δ) a := by
  obtain ⟨Θ, τ, z, v, ht, rfl, rfl⟩ := e
  exact ⟨Θ, σ.comp τ, z, v, fun x => by rw [Model.substEnv_comp, hs, ht], Model.substEnv_comp .., rfl⟩

private theorem wrap (v : Tm sig .pure (A :: Γ) B)
    (hs : ∀ γ y, supp (𝔸 := N) ((model N).val v (γ, y)) = supp y)
    {y : (model N).ty A} (e : Exposed (Γ := A :: Γ) (γ, y) a) :
    Exposed (Γ := B :: Γ) (γ, (model N).val v (γ, y)) a := by
  let σ := Subst.wk.cons v
  have h (γ : (model N).env Γ) (y : (model N).ty A) :
      (model N).substEnv σ (γ, y) = (γ, (model N).val v (γ, y)) := by
    unfold σ
    rw [Model.substEnv_cons, Model.substEnv_wk]
  rw [← h]
  refine push σ ?_ e
  rintro ⟨δ, x⟩
  rw [h, supp_prod, supp_prod, hs]

private theorem pair {x : (model N).ty A} {y : (model N).ty B}
    (e : Exposed (Γ := B :: A :: Γ) ((γ, x), y) a) :
    Exposed (Γ := .prod A B :: Γ) (γ, (x, y)) a := by
  let σ := Subst.pair (Γ := Γ) (A := A) (B := B)
  have h (γ : (model N).env Γ) (x : (model N).ty A) (y : (model N).ty B) :
      (model N).substEnv σ ((γ, x), y) = (γ, (x, y)) := by
    unfold σ Subst.pair
    rw [Model.substEnv_cons, Model.substEnv_wk₂]
    simp only [Model.val, Model.var]
  rw [← h]
  refine push σ ?_ e
  rintro ⟨⟨δ, p⟩, q⟩
  rw [h, supp_prod, supp_prod, supp_prod, supp_prod, Finset.union_assoc]

private theorem address (γ : (model N).env Γ) (x : N) : Exposed (Γ := loc :: Γ) (γ, x) x := by
  simpa only [Model.var] using of_var (γ := ((γ, x) : (model N).env (loc :: Γ))) .z

private theorem in_data (hA : DataSort A) (x : (model N).ty A) (ha : a ∈ supp x) :
    Exposed (Γ := A :: Γ) (γ, x) a := by
  induction A generalizing Γ with
  | zero => exact x.elim
  | unit =>
    rw [Std.supp_punit] at ha
    exact (Finset.notMem_empty a ha).elim
  | base b =>
    cases b with
    | tid | lck => exact hA.elim
    | loc =>
      rw [Nom.supp_name, Finset.mem_singleton] at ha
      subst a
      exact address γ x
    | val =>
      cases x with
      | num n =>
        rw [Val.supp_num] at ha
        exact (Finset.notMem_empty a ha).elim
      | name b =>
        rw [Val.supp_name, Finset.mem_singleton] at ha
        subst a
        have hs (δ : (model N).env Γ) (y : N) :
            supp (𝔸 := N) ((model N).val (ptr (Γ := loc :: Γ) .z) (δ, y)) = supp y := by
          rw [Signature.Proofs.val_ptr, Val.supp_name, Nom.supp_name]
          rfl
        have h := wrap (ptr .z) hs (address γ b)
        rw [Signature.Proofs.val_ptr] at h
        simpa only [Model.var] using h
  | prod B C ib ic =>
    obtain ⟨y, z⟩ := x
    rw [supp_prod, Finset.mem_union] at ha
    exact pair (ha.elim (fun h => lift_exposed (ib hA.1 y h) z) (fun h => ic hA.2 z h))
  | sum B C ib ic =>
    cases x with
    | inl y =>
      rw [Res.supp_inl] at ha
      let t : Tm sig .pure (B :: Γ) (.sum B C) := .inl (.var .z)
      have hs (δ : (model N).env Γ) (y : (model N).ty B) :
          supp (𝔸 := N) ((model N).val t (δ, y)) = supp y := by
        simp only [t, Model.val, Model.var]
        exact Res.supp_inl y
      simpa only [t, Model.val, Model.var] using wrap t hs (ib (γ := γ) hA.1 y ha)
    | inr z =>
      rw [Res.supp_inr] at ha
      let t : Tm sig .pure (C :: Γ) (.sum B C) := .inr (.var .z)
      have hs (δ : (model N).env Γ) (z : (model N).ty C) :
          supp (𝔸 := N) ((model N).val t (δ, z)) = supp z := by
        simp only [t, Model.val, Model.var]
        exact Res.supp_inr z
      simpa only [t, Model.val, Model.var] using wrap t hs (ic (γ := γ) hA.2 z ha)

theorem data_exposed (hc : ∀ B ∈ Γ, DataSort B) (ha : a ∈ supp γ) : Exposed γ a := by
  induction Γ with
  | nil =>
    rw [Std.supp_punit] at ha
    exact (Finset.notMem_empty a ha).elim
  | cons A Γ ih =>
    obtain ⟨δ, x⟩ := γ
    rw [supp_prod, Finset.mem_union] at ha
    exact ha.elim (fun h => lift_exposed (ih (fun B b => hc B (.tail _ b)) h) x)
      (fun h => in_data (hc A (.head _)) x h)

end SSA.BaseInsertion.Signature.RecordTests.Proofs
