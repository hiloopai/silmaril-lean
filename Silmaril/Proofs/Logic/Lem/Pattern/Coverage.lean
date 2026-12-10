module

public import Silmaril.Logic.Lem.Pattern.Coverage.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Compile

public section

namespace Silmaril.Logic.Lem.Pattern.Proofs

open Core

private theorem restrict_sound (bits : Bits) (c d : Cube) (key : Path)
    (e : c.restrict key (bits key) = some d) (h : d.accepts bits) : c.accepts bits := by
  unfold Cube.restrict at e
  split at e
  · cases e
  · rename_i ok
    cases e
    rintro ⟨p, b⟩ ht
    by_cases eq : p = key
    · subst p
      cases b <;> cases hb : bits key <;> simp_all
    · exact h _ (List.mem_filter.mpr ⟨ht, by simp [eq]⟩)

private theorem empty_wins {cs : List Cube} (bits : Bits) (h : cs.any List.isEmpty = true) :
    ∃ c ∈ cs, c.accepts bits := by
  obtain ⟨c, hc, e⟩ := List.any_eq_true.mp h
  cases List.isEmpty_iff.mp e
  exact ⟨[], hc, by simp [Cube.accepts]⟩

theorem cube_covers_sound (bits : Bits) {fuel : Nat} {cs : List Cube}
    (h : Cube.covers fuel cs = true) : ∃ c ∈ cs, c.accepts bits := by
  induction fuel generalizing cs with
  | zero => exact empty_wins bits h
  | succ k ih =>
    unfold Cube.covers at h
    split at h
    · exact empty_wins bits ‹_›
    · split at h
      · rename_i key b ts rest _
        let cs : List Cube := ((key, b) :: ts) :: rest
        have hs := Bool.and_eq_true_iff.mp h
        have splitOk : Cube.covers k (cs.filterMap (Cube.restrict key (bits key))) = true := by
          cases bits key
          · exact hs.1
          · exact hs.2
        obtain ⟨d, hd, ha⟩ := ih splitOk
        obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp hd
        exact ⟨c, hc, restrict_sound bits c d key e ha⟩
      · cases h

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n : Nat}
  {l : Locals n} {a r : Ty n}

theorem cube_sound (p : Pat M a) {c : Cube} (h : p.cube = some c) (δ : TyEnv n)
    (x : Val δ a) (ρ : Env δ l.ctx) (ha : c.accepts (observe δ a x)) :
    ∃ σ, p.Matches δ x l ρ σ := by
  induction p generalizing c l with
  | wild | bind => exact ⟨_, rfl⟩
  | both p q ip iq =>
    simp only [Pat.cube] at h
    cases hp : p.cube <;> cases hq : q.cube <;> rw [hp, hq] at h <;> cases h
    obtain ⟨τ, ep⟩ := ip hp x ρ (fun t ht => ha t (List.mem_append_left _ ht))
    obtain ⟨σ, eq⟩ := iq hq x τ (fun t ht => ha t (List.mem_append_right _ ht))
    exact ⟨σ, τ, ep, eq⟩
  | via v p ih =>
    simp only [Pat.cube] at h
    cases e : v.route? with
    | none =>
      simp only [e] at h
      split at h
      · exact irrefutable δ _ x ρ ‹_›
      · cases h
    | some route =>
      simp only [e] at h
      cases hp : p.cube <;> rw [hp] at h <;> cases h
      obtain ⟨y, hy, path⟩ := route.sound δ x (fun t ht => ha t (List.mem_append_left _ ht))
      obtain ⟨σ, hm⟩ := ih hp y ρ (fun t ht =>
        (path t.1).trans (ha _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
      exact ⟨σ, y, hy, hm⟩

theorem covers_of_hasCatchAll {cs : List (Clause M l a r)} (h : hasCatchAll cs = true) : Covers cs := by
  obtain ⟨c, hc, hp⟩ := List.any_eq_true.mp h
  exact fun δ ρ x => (first_exists_iff δ ρ x cs).mpr ⟨c, hc, irrefutable δ c.pat x ρ hp⟩

theorem covered_sound {cs : List (Clause M l a r)} (h : covered cs = true) : Covers cs := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact covers_of_hasCatchAll h
  intro δ ρ x
  obtain ⟨c, hc, ha⟩ := cube_covers_sound (observe δ a x) h
  obtain ⟨row, hr, he⟩ := List.mem_filterMap.mp hc
  exact (first_exists_iff δ ρ x cs).mpr ⟨row, hr, cube_sound row.pat he δ x ρ ha⟩

end Silmaril.Logic.Lem.Pattern.Proofs
