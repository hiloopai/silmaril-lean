module

public import Silmaril.Proofs.SSA.RAPrograms.Language

public section

namespace SSA.RAF.Program.Proofs

open Nom RAV
variable {l : Language} {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D B : Finset A} {J K : Archive A} {m n : Mem A} {σ τ : Control l A X}
  {U V U' V' : RAV.Views A}

theorem expand_step (h : Related D J m) (p : Paired J U V) (hd : Disjoint B D)
    (st : RPoolStep (l.machine A) (σ, V) m B (τ, V') n) :
    ∃ K U', Step D (σ, U) J B (τ, U') K ∧ Related (reserve D B σ) K n ∧ Paired K U' V' := by
  have hu := (fresh_views h p hd).mpr st.disjoint_views
  have old : Related (reserve D B σ) J m := widen h reserve_sub
  cases st with
  | base node act hs _ =>
    obtain ⟨K, W, step, g, hh, pp⟩ := language_expand h (thread p _) (supp_arg_subset node) hd act
    exact ⟨K, _, .base node step hd hs hu, hh, setView (grow g p) _ pp⟩
  | fork node check _ _ =>
    exact ⟨J, _, .control (.fork node check (Finset.disjoint_singleton_left.mp hu)
      (by simp [FMap.supp_empty])) hd, old,
      setView p _ (thread p _)⟩
  | join node check =>
    exact ⟨J, _, .control (.join node check) hd, old,
      dropThr (setView p _ (views_join (thread p _) (thread p _))) _⟩
  | detach node check =>
    exact ⟨J, _, .control (.detach node check) hd, old,
      p⟩
  | newlock node check _ _ =>
    exact ⟨J, _, .control (.newlock node check (Finset.disjoint_singleton_left.mp hu)
      (by simp [FMap.supp_empty])) hd, old,
      setLock p _ (thread p _)⟩
  | acquire node check =>
    exact ⟨J, _, .control (.acquire node check) hd, old,
      dropLock (setView p _ (views_join (thread p _) (lock p _))) _⟩
  | release node check =>
    exact ⟨J, _, .control (.release node check) hd, old,
      setLock p _ (thread p _)⟩
  | destroy node check =>
    exact ⟨J, _, .control (.destroy node check) hd, old,
      dropLock (setView p _ (views_join (thread p _) (lock p _))) _⟩

theorem compress_step (h : Related D J m) (p : Paired J U V)
    (st : Step D (σ, U) J B (τ, U') K) :
    ∃ n V', RPoolStep (l.machine A) (σ, V) m B (τ, V') n ∧
      Related (reserve D B σ) K n ∧ Paired K U' V' := by
  cases st with
  | base node act hd hs hu =>
    obtain ⟨n, W, step, g, hh, pp⟩ := language_compress h (thread p _) (supp_arg_subset node) hd hs act
    exact ⟨n, _, .base node step hs ((fresh_views h p hd).mp hu), hh, setView (grow g p) _ pp⟩
  | control step hd =>
    have hv := (fresh_views h p hd).mp step.disjoint_views
    have hm := hd.mono_right h.names
    have old : Related (reserve D B σ) J m := widen h reserve_sub
    cases step with
    | base _ act _ _ =>
      obtain ⟨O, ho, hb, _⟩ := act
      cases ho
      exact hb.elim
    | fork node check _ _ =>
      exact ⟨m, _, .fork node check (Finset.disjoint_singleton_left.mp hv)
        (Finset.disjoint_singleton_left.mp hm), old,
        setView p _ (thread p _)⟩
    | join node check =>
      exact ⟨m, _, .join node check, old,
        dropThr (setView p _ (views_join (thread p _) (thread p _))) _⟩
    | detach node check =>
      exact ⟨m, _, .detach node check, old,
        p⟩
    | newlock node check _ _ =>
      exact ⟨m, _, .newlock node check (Finset.disjoint_singleton_left.mp hv)
        (Finset.disjoint_singleton_left.mp hm), old,
        setLock p _ (thread p _)⟩
    | acquire node check =>
      exact ⟨m, _, .acquire node check, old,
        dropLock (setView p _ (views_join (thread p _) (lock p _))) _⟩
    | release node check =>
      exact ⟨m, _, .release node check, old,
        setLock p _ (thread p _)⟩
    | destroy node check =>
      exact ⟨m, _, .destroy node check, old,
        dropLock (setView p _ (views_join (thread p _) (lock p _))) _⟩

theorem fault_here (h : Related D J m) (p : Paired J U V) :
    RPoolFault (l.machine A) (σ, V) m ↔ Fault (σ, U) J := by
  constructor
  · intro fault
    cases fault with
    | base node hf => exact .base node ((language_fault h (thread p _)).mp hf)
    | join node hf => exact .control (.join node hf)
    | detach node hf => exact .control (.detach node hf)
    | acquire node hf => exact .control (.acquire node hf)
    | release node hf => exact .control (.release node hf)
    | destroy node hf => exact .control (.destroy node hf)
  · intro fault
    cases fault with
    | base node hf => exact .base node ((language_fault h (thread p _)).mpr hf)
    | control hf =>
      cases hf with
      | base _ hf => cases hf
      | join node hf => exact .join node hf
      | detach node hf => exact .detach node hf
      | acquire node hf => exact .acquire node hf
      | release node hf => exact .release node hf
      | destroy node hf => exact .destroy node hf

end SSA.RAF.Program.Proofs
