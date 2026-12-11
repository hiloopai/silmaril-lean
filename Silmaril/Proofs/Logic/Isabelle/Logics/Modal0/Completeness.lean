module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Consequence
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Canonical

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0

open Silmaril.Logic Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.Modal0
open Institution

universe u
variable {k : Frame}

theorem actual_model (N : ProperModel.{u} k) :
    ∃ m : Model k, ∀ s, globalTruth m s ↔ pureTruth N s := by
  obtain ⟨m, hm⟩ := Canonical.realization
    (Ground.reduct (system (.regular k)) sentence N.val) N.property
  exact ⟨m, fun s => (sat_seq m _ _).symm.trans (hm s.1 s.2)⟩

theorem improper (N : (unfolded.{u} k).Mod) (h : (unfolded k).Sat N (quote ([], [])))
    (s : Sequent) : (unfolded k).Sat N (quote s) :=
  Canonical.weaken (Ground.reduct (system (.regular k)) sentence N)
    (L := []) (R := []) (L' := s.1) (R' := s.2) h (by simp) (by simp)

theorem proper_expand (m : Model k) : ¬ (unfolded.{u} k).Sat (expand m) (quote ([], [])) :=
  fun h => List.not_mem_nil ((sat_expand m _).mp h m.val.point (by simp)).choose_spec.1

theorem observed (k : Frame) :
    Set.range (fun m : Model k => {s | globalTruth m s}) =
      Set.range (fun N : ProperModel.{u} k => {s | pureTruth N s}) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m, rfl⟩
    exact ⟨⟨expand m, proper_expand m⟩, Set.ext fun s => sat_expand_seq m s.1 s.2⟩
  · rintro _ ⟨N, rfl⟩
    obtain ⟨m, e⟩ := actual_model N
    exact ⟨m, Set.ext e⟩

theorem entails_iff (Γ : Set Sequent) (s : Sequent) :
    (unfolded.{u} k).Entails (quote '' Γ) (quote s) ↔ Entails k Γ s := by
  constructor
  · intro h m hm
    apply (sat_expand_seq m s.1 s.2).mp
    apply h (expand m)
    rintro _ ⟨t, ht, rfl⟩
    exact (sat_expand_seq m _ _).mpr (hm t ht)
  · intro h N hn
    by_cases hp : (unfolded k).Sat N (quote ([], []))
    · exact improper N hp s
    obtain ⟨m, e⟩ := actual_model ⟨N, hp⟩
    exact (e s).mp (h m fun t ht => (e t).mpr (hn _ ⟨t, ht, rfl⟩))

theorem observations_eq (k : Frame) : kripkeObservations.{u} k = pureObservations.{u} k := by
  let obs (X : Set (Set Sequent)) : CoIns.{0, 0, 0, u + 1, u + 1} :=
    Syntactic.oneSignature (Image.native (fun (m : ULift.{u + 1} ↥X) s => s ∈ m.down.val))
  exact congrArg obs (observed k)

/-- Repointing changes neither atomic truth nor the accessibility relation. -/
private theorem repoint (M : Modal.Model atoms) (p : Modal.Formula atoms) (v w : M.World) :
    p.Holds {M with point := v} w ↔ p.Holds M w := by
  induction p generalizing w with
  | atom _ | bot => rfl
  | imp _ _ h g => exact imp_congr (h w) (g w)
  | box _ h => exact forall_congr' fun u => imp_congr_right fun _ => h u

theorem pointed_valid (s : Sequent) :
    Entails k ∅ s ↔ ∀ m : Model k, Modal.Sat m.val (translate s) := by
  constructor
  · exact fun h m => h m (by simp) m.val.point
  · intro h m _ w
    exact (repoint m.val _ w w).mp (h ⟨{m.val with point := w}, m.property⟩)

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0
