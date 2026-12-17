module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Local

/-! The invariant on saved states is the image of recording, with the original
tokens. It is closed under all renamings that fix the environment. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {s : Finset A} {P : Set (X × State A)} {Q : Set (Y × State A)}

abbrev Respects (s : Finset A) (P : Set (X × State A)) :=
  ∀ π : FinPerm A, (∀ a ∈ s, π a = a) → ∀ x p, (x, p) ∈ P → (π • x, π • p) ∈ P

namespace LocalMap

variable (h : LocalMap s P Q) (perm : Respects s P)

def track (x : X) := record (h.run x) (start x)

theorem track_sup : FunSupports (↑s : Set A) h.track := by
  intro π hp x
  unfold track start
  rw [smul_record π, h.sup π hp, Tree.smul_fs, Tree.smul_ret]

theorem track_result {x p} (hx : (x, p) ∈ P) : Recorded (h.run x) (h.track x) p.1 x p.1 :=
  recorded (h.all hx) ⟨_, h.sup.apply x, by simp⟩ returns_start

def saved : Set ((Y × Undo A X) × State A) :=
  {t | ∃ x w, (x, (w, t.2.2)) ∈ P ∧ Ex (h.track x) w t.1 t.2.1}

def save : LocalMap s P h.saved :=
  ⟨h.track, h.track_sup, fun x => record_acts (h.acts x) _, fun hx => (h.track_result hx).all,
    fun hx e => ⟨_, _, hx, e⟩⟩

theorem saved_result {z p} (hz : (z, p) ∈ h.saved) :
    ∃ x w, (x, (w, p.2)) ∈ P ∧ Ex (h.run x) w z.1 p.1 ∧ Returns z.2 p.1 x w := by
  obtain ⟨x, w, hx, ex⟩ := hz
  exact ⟨x, w, hx, (h.track_result hx).lower ex⟩

theorem saved_mem (z : Y × Undo A X) (p : State A) (hz : (z, p) ∈ h.saved) : (z.1, p) ∈ Q := by
  obtain ⟨x, w, hx, ex, _⟩ := h.saved_result hz
  have out := h.post hx ex
  exact out

def proj : LocalMap s h.saved Q := pure Prod.fst (fun _ _ _ => rfl) h.saved_mem

include perm in
theorem saved_perm : Respects s h.saved := by
  rintro π hp z p ⟨x, w, hx, ex⟩
  refine ⟨π • x, π • w, perm π hp _ _ hx, ?_⟩
  have run := ex.smul mt_equivariant π
  rw [Finset.map_empty, h.track_sup π hp] at run
  exact run

/-- Outside the invariant an arbitrary supported tree might contain unstable
actions. Only run the inverse if it belongs to a recorded exit. -/
def resume (z : Y × Undo A X) : (model A).T X := by
  classical
  exact if ∃ p, (z, p) ∈ h.saved then z.2.1 else ⊥

theorem resume_eq {z p} (mem : (z, p) ∈ h.saved) : h.resume z = z.2.1 := by
  unfold resume
  exact ite_eq_left ⟨p, mem⟩

include perm in
theorem resume_sup : FunSupports (↑s : Set A) h.resume := by
  intro π hp z
  by_cases m : ∃ p, (z, p) ∈ h.saved
  · obtain ⟨p, mem⟩ := m
    rw [h.resume_eq mem, h.resume_eq (h.saved_perm perm π hp _ _ mem)]
    exact (FsTree.smul_val π z.2).symm
  have n : ¬ ∃ p, (π • z, p) ∈ h.saved := by
    rintro ⟨p, mem⟩
    have back := h.saved_perm perm π⁻¹ (fun a ha => π.injective (by simp [hp a ha])) _ _ mem
    rw [inv_smul_smul] at back
    exact m ⟨_, back⟩
  simp only [resume, ite_eq_right m, ite_eq_right n, Tree.smul_bot]

def restore : LocalMap s h.saved P where
  run := h.resume
  sup := h.resume_sup perm
  acts z := by
    by_cases m : ∃ p, (z, p) ∈ h.saved
    · obtain ⟨p, mem⟩ := m
      obtain ⟨_, _, _, _, done⟩ := h.saved_result mem
      rw [h.resume_eq mem]
      exact done.1.confined.1
    rw [resume, ite_eq_right m]
    exact Acts.bot _
  all m := by
    obtain ⟨_, _, _, _, done⟩ := h.saved_result m
    rw [h.resume_eq m]
    exact done.1
  post m e := by
    obtain ⟨_, _, hx, _, done⟩ := h.saved_result m
    rw [h.resume_eq m] at e
    obtain ⟨rfl, rfl⟩ := (done.2 _ _).mp e
    exact hx

end LocalMap
end
end SSA.LoopConversion.SilentTransfer.Proofs
