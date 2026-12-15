module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open OmegaCompletePartialOrder

variable {Act : Type u} (R : Act → Type u) {X Y Z : Type u}

namespace Raw

variable {R}

theorem Wf.proof_root_of_dom {t : Raw R X} (h : Wf t) (s : Σ a, R a) (p : Path R)
    (hd : (t (s :: p)).Dom) : Sum.inr s.1 ∈ t [] := by
  induction p using List.reverseRecOn with
  | nil => exact h [] s hd
  | append_singleton p s' ih =>
    exact ih (Part.dom_iff_mem.2 ⟨_, h (s :: p) s' hd⟩)

theorem Wf.proof_eq_none_of_root_none {t : Raw R X} (h : Wf t) (s : Σ a, R a) (p : Path R)
    (h0 : t [] = Part.none) : t (s :: p) = Part.none := by
  rcases Part.eq_none_or_eq_some (t (s :: p)) with e | ⟨l, e⟩
  · exact e
  · have := h.proof_root_of_dom s p (by rw [e]; trivial)
    rw [h0] at this
    exact (Part.notMem_none _ this).elim

theorem Wf.proof_eq_none_of_root_ret {t : Raw R X} (h : Wf t) (s : Σ a, R a) (p : Path R) {x : X}
    (h0 : t [] = Part.some (Sum.inl x)) : t (s :: p) = Part.none := by
  rcases Part.eq_none_or_eq_some (t (s :: p)) with e | ⟨l, e⟩
  · exact e
  · have := h.proof_root_of_dom s p (by rw [e]; trivial)
    rw [h0, Part.mem_some_iff] at this
    cases this

theorem proof_bind_ret_right {t : Raw R X} (h : Wf t) (p : Path R) : bind ret p t = t p := by
  induction p generalizing t with
  | nil =>
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [bind, e]
    · cases z <;> simp [bind, e, ret]
  | cons s p ih =>
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [bind, e, h.proof_eq_none_of_root_none s p e]
    · cases z with
      | inl x => simp [bind, e, ret, h.proof_eq_none_of_root_ret s p e]
      | inr a => simp [bind, e, ih (h.child s), child]

theorem proof_bind_assoc (k : X → Raw R Y) (l : Y → Raw R Z) (p : Path R) (t : Raw R X) :
    bind l p (fun q => bind k q t) = bind (fun x q => bind l q (k x)) p t := by
  induction p generalizing t with
  | nil =>
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [bind, e]
    · cases z <;> simp [bind, e]
  | cons s p ih =>
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [bind, e]
    · cases z with
      | inl x =>
        have hc : child (fun q => bind k q t) s = child (k x) s := by
          funext q; simp [child, bind, e]
        simp [bind, e, hc]
      | inr a =>
        have hc : child (fun q => bind k q t) s = fun q => bind k q (child t s) := by
          funext q; simp [child, bind, e]
        simp only [bind, e, Part.bind_some, Sum.elim_inr, hc]
        exact ih (child t s)

theorem proof_bind_wf {t : Raw R X} (h : Wf t) {k : X → Raw R Y} (hk : ∀ x, Wf (k x)) :
    Wf (fun p => bind k p t) := by
  intro p
  induction p generalizing t with
  | nil =>
    intro s hd
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [bind, e] at hd
    · cases z with
      | inl x =>
        simp only [List.nil_append, bind, e, Part.bind_some, Sum.elim_inl] at hd ⊢
        exact hk x [] s hd
      | inr a =>
        simp only [List.nil_append, bind, e, Part.bind_some, Sum.elim_inr] at hd ⊢
        have hd' : (t [s]).Dom := by
          rcases Part.eq_none_or_eq_some (t [s]) with e' | ⟨z', e'⟩
          · simp [child, e'] at hd
          · rw [e']; trivial
        have := h [] s hd'
        rw [e, Part.mem_some_iff] at this
        rw [Part.mem_some_iff]
        exact congrArg Sum.inr (Sum.inr.inj this)
  | cons s₀ p ih =>
    intro s hd
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [bind, e] at hd
    · cases z with
      | inl x =>
        simp only [List.cons_append, bind, e, Part.bind_some, Sum.elim_inl] at hd ⊢
        exact hk x (s₀ :: p) s hd
      | inr a =>
        simp only [List.cons_append, bind, e, Part.bind_some, Sum.elim_inr] at hd ⊢
        exact ih (h.child s₀) s hd

theorem proof_bind_cont (p : Path R) :
    ωScottContinuous fun kt : (X → Raw R Y) × Raw R X => bind kt.1 p kt.2 := by
  induction p with
  | nil =>
    refine ContinuousHom.ωScottContinuous.bind (f := fun kt : (X → Raw R Y) × Raw R X => kt.2 [])
      (g := fun kt z => Sum.elim (fun x => kt.1 x []) (fun a => Part.some (Sum.inr a)) z) ?_ ?_
    · exact (ωScottContinuous.apply []).comp Prod.ωScottContinuous_snd
    · refine ωScottContinuous.of_apply₂ fun z => ?_
      cases z with
      | inl x =>
        exact (ωScottContinuous.apply []).comp
          ((ωScottContinuous.apply x).comp Prod.ωScottContinuous_fst)
      | inr a => exact ωScottContinuous.const
  | cons s p ih =>
    refine ContinuousHom.ωScottContinuous.bind (f := fun kt : (X → Raw R Y) × Raw R X => kt.2 [])
      (g := fun kt z => Sum.elim (fun x => kt.1 x (s :: p))
        (fun _ => bind kt.1 p (child kt.2 s)) z) ?_ ?_
    · exact (ωScottContinuous.apply []).comp Prod.ωScottContinuous_snd
    · refine ωScottContinuous.of_apply₂ fun z => ?_
      cases z with
      | inl x =>
        exact (ωScottContinuous.apply (s :: p)).comp
          ((ωScottContinuous.apply x).comp Prod.ωScottContinuous_fst)
      | inr a =>
        have hc : ωScottContinuous fun kt : (X → Raw R Y) × Raw R X => child kt.2 s :=
          ωScottContinuous.of_apply₂ fun q =>
            (ωScottContinuous.apply (s :: q)).comp Prod.ωScottContinuous_snd
        exact ih.comp (Prod.ωScottContinuous.prodMk Prod.ωScottContinuous_fst hc)

theorem proof_wf_ωSup (c : Chain (Raw R X)) (h : ∀ t ∈ c, Wf t) : Wf (ωSup c) := by
  intro p s hd
  obtain ⟨l, hl⟩ := Part.dom_iff_mem.1 hd
  obtain ⟨i, hi⟩ := (Part.mem_ωSup l _).1 hl
  have hi' : c i (p ++ [s]) = Part.some l := hi.symm
  have := h (c i) ⟨i, rfl⟩ p s (by rw [hi']; trivial)
  refine (Part.mem_ωSup _ _).2 ⟨i, ?_⟩
  exact (Part.eq_some_iff.2 this).symm

end Raw

end SSA
