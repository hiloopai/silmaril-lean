module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Subtype.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Canon

public section

/-! # The invariant of `canonTable`, over production names

`Canon`'s invariant (`inv_canonTable`, `locate`) is stated with that proof module's own
`flat` and `refAt`. Here both are rewritten to explicit terms (`flat_eq`, `refAt_eq`, from the
public `flat_append`, `flat_cons`, `refAt_append` and `canonStep_f`), so that `Canon.Thms` can
restate the invariant over production definitions only. No `Canon` proof is repeated. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CanonExplicit

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate
open Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

theorem flat_nil' : flat [] = [] := by
  have h := flat_append [] []
  simp only [List.append_nil] at h
  have := congrArg List.length h
  simpa using this

theorem flat_eq (G : List BRecType) : flat G = G.flatMap fun g => g.toList.map (·.2) := by
  induction G with
  | nil => exact flat_nil'
  | cons g G ih => rw [flat_cons, ih]; simp

theorem refAt_eq (T : Array (Nat × Nat)) (b n : Nat) (hb : b ≤ T.size) :
    refAt T b n = fun y => if y < b then CIdx.canon T[y]!.1 T[y]!.2
      else if y < b + n then .inner (y - b) else .bad y := by
  have hT : T.extract 0 b ++ T.extract b T.size = T := by
    rw [Array.extract_append_extract]; simp; omega
  have hs : (T.extract 0 b).size = b := by simp; omega
  have h1 := refAt_append (T := T.extract 0 b) (X := T.extract b T.size) (b := b) (n := n)
    (by omega)
  rw [hT] at h1
  have h2 := canonStep_f ⟨T.extract 0 b, #[]⟩ n
  simp only [hs] at h2
  rw [h1, ← h2]
  funext y
  by_cases hy : y < b
  · simp only [hy, dite_true, ite_true]
    have hyT : y < T.size := by omega
    rw [getElem!_pos T y hyT]
    simp [Array.getElem_extract]
  · simp [hy]

theorem canonTable_size (G : List BRecType) :
    (canonTable G).size = (G.flatMap fun g => g.toList.map (·.2)).length := by
  rw [← flat_eq]; exact (inv_canonTable G).size

theorem canonTable_group {G L R : List BRecType} {g : BRecType} (h : G = L ++ g :: R) :
    let b := (L.flatMap fun g => g.toList.map (·.2)).length
    ∃ gid, (G.foldl canonStep {}).keys[gid]? =
        some (g.toList.map fun p => mapSub (fun y =>
          if y < b then CIdx.canon (canonTable G)[y]!.1 (canonTable G)[y]!.2
          else if y < b + g.size then .inner (y - b) else .bad y) p.2) ∧
      ∀ q < g.size, (canonTable G)[b + q]? = some (gid, q) := by
  intro b
  have I := inv_canonTable G
  have hb : b ≤ (canonTable G).size := by
    rw [canonTable_size, h]; simp [b]
  obtain ⟨gid, hk, hm⟩ := I.grp L g R h
  rw [flat_eq] at hk hm
  rw [show (List.foldl canonStep {} G).tbl = canonTable G from rfl, refAt_eq _ _ _ hb] at hk
  exact ⟨gid, hk, hm⟩

theorem canonTable_locate (G : List BRecType) (x : Nat)
    (hx : x < (G.flatMap fun g => g.toList.map (·.2)).length) :
    ∃ L g R, G = L ++ g :: R ∧ (L.flatMap fun g => g.toList.map (·.2)).length ≤ x ∧
      x < (L.flatMap fun g => g.toList.map (·.2)).length + g.size ∧
      (G.flatMap fun g => g.toList.map (·.2))[x]? =
        (g.toList.map (·.2))[x - (L.flatMap fun g => g.toList.map (·.2)).length]? := by
  rw [← flat_eq] at hx
  obtain ⟨L, g, R, h, h1, h2, h3⟩ := locate G x hx
  rw [flat_eq, flat_eq] at *
  exact ⟨L, g, R, h, h1, h2, h3⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CanonExplicit
