module

public import Silmaril.SSA.BasePreservation.ProtectedNames.PointerFlow.Defs
public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Code

/-! Instantiate the shared replay with a restriction on incoming
pointers. At an inhale, recurse in the projected environment only. -/

@[expose] public section
namespace SSA.BasePreservation.PointerFlow.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape Visibility ProtectedNames.Proofs
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {i : sig.CTy} {l : sig.LTy}
  {A : sig.Ty} {D : Finset N} {u : RTm (model N) Γ l i}

def links : Guard N where
  heap := NoIncoming
  par := False
  of_safe := NoIncoming.of_disjoint
  join _ := NoIncoming.join
  smul := NoIncoming.smul
  read ha hw := hw _ _ (by rwa [Safe, supp_name, Finset.disjoint_singleton_left] at ha) (single_val_self _ _)

theorem incoming {γ : (model N).env Γ} (e : Safe D γ) {w : Heap N}
    (links : ∀ k v, w.val k = some (.name v) → k = v ∨ v ∈ supp γ) : NoIncoming D w := by
  intro k v hk hv
  cases v with
  | num n => simp [Val.supp_eq]
  | name b =>
    rw [Val.supp_eq, Val.names_name, Finset.disjoint_singleton_left]
    rcases links k b hv with rfl | h
    · exact hk
    · exact Finset.disjoint_left.mp e h

private theorem extracts {P : Assn (model N) (A :: Γ)} {γ : (model N).env Γ}
    (e : Safe D γ) : Extracts links P D γ :=
  fun hf _ _ hw hp => functional hf hp e hw

theorem checked (h : Checked u) (γ : (model N).env Γ) (e : Safe D γ) : SafeAt links false D u γ := by
  induction h with
  | stoup | top | abort => exact trivial
  | fst _ a | snd _ a => exact a γ e
  | slet _ _ a b | fix _ _ a b | pair _ _ a b => exact ⟨a γ e, b γ e⟩
  | app v _ a => exact ⟨a γ e, e.mono_left (supp_val v γ)⟩
  | lam _ a | new _ a => exact fun _ k => a _ (cons e k)
  | op _ v _ a | let_ v _ a => exact ⟨e.mono_left (supp_val v γ), fun _ k => a _ (cons e k)⟩
  | @letpair Γ _ A _ v _ _ a =>
    exact ⟨e.mono_left (supp_val v γ), fun _ _ j k => a _ (cons (Γ := A :: Γ) (cons e j) k)⟩
  | case v _ _ a b =>
    exact ⟨e.mono_left (supp_val v γ), fun _ k => a _ (cons e k), fun _ k => b _ (cons e k)⟩
  | exhale _ _ a => exact ⟨extracts e, fun _ k => a _ (cons e k)⟩
  | observe h _ a =>
    exact ⟨extracts e, fun no _ _ _ k p s q => (h.resolve_right no) _ _ _ _ (cons e k) p q s,
      fun _ k => a _ (cons e k)⟩
  | acquire σ h _ a =>
    refine ⟨rfl, fun _ _ p => incoming e (h _ _ _ p).2, ?_⟩
    rintro x ⟨w, hw⟩
    exact (safe_subst _ σ _).mpr (a _ (e.mono_left (h γ x w hw).1))

end SSA.BasePreservation.PointerFlow.Proofs
