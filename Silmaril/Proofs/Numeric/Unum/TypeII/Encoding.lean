module

public import Silmaril.Numeric.Unum.TypeII.Defs
import Silmaril.Proofs.Numeric.Unum.TypeII.Mapping
import Silmaril.Proofs.Numeric.Unum.TypeII.Observations

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeII

open Silmaril.Numeric.Unum.TypeII

variable {n : Nat} (E : Env ℚ n)

/-- The rank known to contain `x` stays strictly inside the search range. -/
private theorem bisect_eq (x : ℚ) (r : Word n) (hx : (E.atRank r).contains (some x))
    (d lo : Nat) (h : lo + 2 ^ d ≤ 2 * quarter n)
    (lower : 2 * lo < r.val) (upper : r.val < 2 * (lo + 2 ^ d)) :
    E.bisect x d lo h = r := by
  induction d generalizing lo with
  | zero =>
    apply Fin.ext
    change 2 * lo + 1 = r.val
    omega
  | succ k ih =>
    have hp := Nat.two_pow_pos k
    rw [pow_succ] at upper
    have bound : lo + 2 ^ k * 2 ≤ 2 * quarter n := by simpa [pow_succ] using h
    let i : Index n := ⟨lo + 2 ^ k - 1, by omega⟩
    let p : Word n := ⟨2 * (lo + 2 ^ k), by omega⟩
    have he := atRank_point E i p (by dsimp [p, i]; omega)
    have hy : (E.atRank p).contains (some (E.knot i)) := by rw [he]; rfl
    rw [Env.bisect]
    rcases lt_trichotomy r.val p.val with lt | eq | gt
    · rw [ite_eq_left (ordered E r p _ _ hx hy lt)]
      exact ih lo _ lower lt
    · have hr := Fin.ext eq
      rw [hr, he] at hx
      change x = E.knot i at hx
      rw [hx, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      exact hr.symm
    · have hyx := ordered E p r _ _ hy hx gt
      rw [ite_eq_right hyx.not_gt, ite_eq_left hyx]
      exact ih _ _ gt (by omega)

private theorem encode_of_contains {x : ℚ} {w : Word n} (hx : (E.decode w).contains (some x)) :
    E.encode x = w := by
  have lower : 0 < (cut w).val := by
    by_contra h
    have h0 : (cut w).val = 0 := by omega
    simp [Env.decode, Env.atRank, h0, Cell.contains] at hx
  have upper : (cut w).val < 2 * (0 + 2 ^ (n + 1)) := by
    have := (cut w).isLt
    simp only [quarter, pow_succ] at *
    omega
  rw [Env.encode, bisect_eq E x (cut w) hx (n + 1) 0 _ lower upper, cut_cut]

theorem encode_eq_iff (x : ℚ) (w : Word n) :
    E.encode x = w ↔ (E.decode w).contains (some x) := by
  refine ⟨?_, encode_of_contains E⟩
  obtain ⟨v, hv, _⟩ := partition E (some x)
  rw [encode_of_contains E hv]
  rintro rfl
  exact hv

private theorem decoded_iff (x : ℚ) (r : Word n) :
    E.decode (E.encode x) = E.atRank r ↔ (E.atRank r).contains (some x) := by
  have h : E.decode (cut r) = E.atRank r := by rw [Env.decode, cut_cut]
  rw [← h]
  constructor
  · intro he
    rw [← he]
    exact (encode_eq_iff E x _).1 rfl
  · intro hx
    rw [(encode_eq_iff E x _).2 hx]

theorem encode_point_iff (x : ℚ) :
    E.decode (E.encode x) = .point x ↔ ∃ i, E.knot i = x := by
  constructor
  · unfold Env.decode Env.atRank
    split_ifs <;> intro h <;> try contradiction
    exact ⟨_, Cell.point.inj h⟩
  · rintro ⟨i, rfl⟩
    let r : Word n := ⟨2 * i.val + 2, by omega⟩
    have h := decoded_iff E (E.knot i) r
    rw [atRank_point E i r rfl] at h
    exact h.2 rfl

theorem encode_between_iff (x : ℚ) (i j : Index n) (hij : j.val = i.val + 1) :
    E.decode (E.encode x) = .between (E.knot i) (E.knot j) ↔ E.knot i < x ∧ x < E.knot j := by
  let r : Word n := ⟨2 * i.val + 3, by omega⟩
  have h := decoded_iff E x r
  rw [atRank_between E i j r hij rfl] at h
  exact h

theorem encode_below_iff (x : ℚ) (i : Index n) (hi : i.val = 0) :
    E.decode (E.encode x) = .below (E.knot i) ↔ x < E.knot i := by
  rcases i with ⟨i, h⟩
  change i = 0 at hi
  subst i
  exact decoded_iff E x ⟨1, by omega⟩

theorem encode_above_iff (x : ℚ) (i : Index n) (hi : i.val = 2 * quarter n - 2) :
    E.decode (E.encode x) = .above (E.knot i) ↔ E.knot i < x := by
  have hq := quarter_pos n
  let r : Word n := ⟨4 * quarter n - 1, by omega⟩
  have hr : r.val + 1 = 4 * quarter n := by dsimp [r]; omega
  have he : E.atRank r = .above (E.knot i) := by
    unfold Env.atRank
    split
    · omega
    split
    · omega
    exact congrArg (fun j => Cell.above (E.knot j)) (Fin.ext hi.symm)
  have h := decoded_iff E x r
  rw [he] at h
  exact h

open Silmaril.Numeric.Approx

theorem isPoint_encode_iff (x : ℚ) :
    IsPoint (E.decode (E.encode x)) ↔ ∃ i, E.knot i = x := by
  have hx := (encode_eq_iff E x (E.encode x)).1 rfl
  let c := E.decode (E.encode x)
  have hc : c.real.contains (some (toReal x)) := (real_contains c (some x)).2 hx
  change IsPoint c.real ↔ _
  rw [isPoint_iff c.real ⟨_, hc⟩, ← encode_point_iff]
  change (∃ y, c.real = .point y) ↔ c = .point x
  change c.contains (some x) at hx
  cases h : c <;> simp_all [Cell.real, Cell.contains]

theorem encode_only_finite (x : ℚ) (v : Value) (hv : v ∈ enclose (E.decode (E.encode x))) :
    IsFinite v := by
  have hx := (encode_eq_iff E x (E.encode x)).1 rfl
  have hi : ¬ (E.decode (E.encode x)).real.contains none := by
    cases h : E.decode (E.encode x) <;> simp_all [Cell.real, Cell.contains]
  rcases v with (_ | (_ | y)) | _
  · exact (hi hv).elim
  · exact (hi hv).elim
  · exact ⟨y, rfl⟩
  · exact hv.elim

end Silmaril.Proofs.Numeric.Unum.TypeII
