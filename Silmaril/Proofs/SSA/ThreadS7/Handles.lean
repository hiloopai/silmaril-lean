module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.OuterSoundness.Thms

/-! # Dependent handles in Neel Krishnaswami's standard heap

New Silmaril counterexamples for S7. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}
  {v w : Tm sig .pure Γ (.base .tid)} {r : CTm (thr 𝔸) Γ l .reg}

private theorem safe {s : CTm (thr 𝔸) Γ l .reg}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L s P ε)) : CValidReg L s P :=
  (OuterSoundness.standard (d.toMode_reg (.part μ))).1

/-- No derivation can start with a join on a missing handle, even through effect transfer. -/
theorem join_requires (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.join v r) P ε))
    {γ : (model 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml} (h : q ∈ P.sat γ) :
    q.1.2.1.val ((model 𝔸).val v γ) ≠ none := by
  have s := safe d γ q h (supp γ ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right
  rw [CTm.den_join] at s
  obtain ⟨Q, p, hj, _⟩ := (Machine.SafeD.unfold s).join _ _ rfl
  exact (hdl_sub ⟨p, hj⟩).trans_ne (Option.some_ne_none _)

/-- Detach also needs the handle at the start. -/
theorem detach_requires (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.detach v r) P ε))
    {γ : (model 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml} (h : q ∈ P.sat γ) :
    q.1.2.1.val ((model 𝔸).val v γ) ≠ none := by
  have s := safe d γ q h (supp γ ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right
  rw [CTm.den_detach] at s
  obtain ⟨Q, p, hj, _⟩ := (Machine.SafeD.unfold s).detach _ _ rfl
  exact (hdl_sub ⟨p, hj⟩).trans_ne (Option.some_ne_none _)

private theorem missing (γ : (model 𝔸).env Γ) (ne : (model 𝔸).val w γ ≠ (model 𝔸).val v γ) :
    ∃ q ∈ (input (𝔸 := 𝔸) v w).sat γ, q.1.2.1.val ((model 𝔸).val w γ) = none := by
  let p := hdl (Heap 𝔸) ((model 𝔸).val v γ) ((relay (𝔸 := 𝔸) w).at γ)
  let o := Obs.obs ⊤ ∅
  refine ⟨(p, o), ?_, FMap.val_single_of_ne ne _⟩
  exact ⟨(emp, o), (p, .none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_comm (join_emp p), join_emp o⟩

private theorem below (n : ℕ) : Below n ⊤ ∅ := ⟨WithTop.coe_lt_top n, by simp⟩

private theorem returns (X : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (unitExit (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) X Fx.one) :=
  .conseq .tot (.app .tot (.stoup .tot) .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

private theorem get_handle
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot L r ((Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (handle w (BodyIn.emp.fml 0))) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (.join v r) (input v w) Fx.none) := by
  have h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L r
      (((Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (relay w).assn).star .emp) ε) := by
    rwa [star_emp, relay, fml_hdl_assn]
  have g := CDer.joinTotal (v := v) (Q := relay w) (below 1) h
  rw [star_emp] at g
  exact .subEffectReg .tot g (Fx.le_none _)

/-- The first join returns the second handle. Exchanging the joins loses
typability at every grade, even if total mode is weakened to partial. -/
theorem join_join_fails (γ : (model 𝔸).env Γ) (ne : (model 𝔸).val w γ ≠ (model 𝔸).val v γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.join v (.join w (CTm.retUnit (thr 𝔸) Γ))) (input v w) Fx.none) ∧
    ∀ μ δ, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.join w (.join v (CTm.retUnit (thr 𝔸) Γ))) (input v w) δ) := by
  constructor
  · have d := CDer.joinTotal (v := w) (Q := BodyIn.emp.fml 0) (F := .emp) (below 0)
      (returns (𝔸 := 𝔸) _)
    rw [star_emp] at d
    exact get_handle d
  · obtain ⟨_, h, e⟩ := missing γ ne
    exact fun _ _ d => join_requires d h e

/-- Moving a detach to the left of the join returning its handle fails.
This is right-to-left in the pinned `detachJoin` constructor. -/
theorem detach_join_back_fails (γ : (model 𝔸).env Γ) (ne : (model 𝔸).val w γ ≠ (model 𝔸).val v γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.join v (.detach w (CTm.retUnit (thr 𝔸) Γ))) (input v w) Fx.none) ∧
    ∀ μ δ, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.detach w (.join v (CTm.retUnit (thr 𝔸) Γ))) (input v w) δ) := by
  constructor
  · have d := CDer.detach .tot (v := w) (Q := BodyIn.emp.fml 0) (fun _ _ h => h)
      (returns (Ref.obsA (thr 𝔸) Γ ⊤ ∅))
    rw [star_comm] at d
    exact get_handle d
  · obtain ⟨_, h, e⟩ := missing γ ne
    exact fun _ _ d => detach_requires d h e

end SSA.ThreadS7.Arguments
