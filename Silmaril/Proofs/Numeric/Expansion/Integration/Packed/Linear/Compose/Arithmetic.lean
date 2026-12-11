module

public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose.Defs
public import Silmaril.Numeric.Expansion.Linear.Scale.Defs
import Silmaril.Numeric.Expansion.Linear.Scale.Thms
import Silmaril.Numeric.Expansion.Linear.FastSum.Binary64.Thms

/-! Reuse the raw fast-sum repair and scale preservation theorems on every row. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Compose

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed
open Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose (Nonadjacent)
open Silmaril.Numeric.Expansion.Linear (Shape nonadjacent_strong shape_normal)
open Silmaril.Numeric.Expansion.Linear.Scale (Backend fast_ordered)

variable {o : Ops Binary64} {xs ys zs : List Binary64} {a : Binary64}

theorem sum_strong_spec (hx : Shape ops bands .strong xs) (hy : Shape ops bands .strong ys)
    (h : Linear.Compose.sum? xs ys = some zs) :
    value ops zs = value ops xs + value ops ys ∧ zs.length ≤ xs.length + ys.length ∧ Nonadjacent zs := by
  obtain ⟨ws, hw, hc⟩ := Option.bind_eq_some_iff.mp h
  exact Expansion.Linear.FastSum.Binary64.compressed hx hy hw hc

/-- Shape and value depend only on the observation shared by the two backends. -/
private theorem observe (b : Backend o) (xs : List Binary64) :
    value o xs = value ops xs ∧ (Shape o bands .nonadjacent xs ↔ Nonadjacent xs) := by
  induction xs with
  | nil => exact ⟨rfl, Iff.rfl⟩
  | cons x xs ih =>
    have hv : o.val x = ops.val x := congrFun b.observe x
    constructor
    · rw [value, value, hv, ih.1]
    · unfold Nonadjacent at *
      rw [Shape, Shape, hv, ih.2]

theorem scale_spec (b : Backend o) (hx : Nonadjacent xs) (h : Linear.Compose.scale? o xs a = some zs) :
    value ops zs = value ops xs * ops.val a ∧ zs.length ≤ 2 * xs.length ∧ Nonadjacent zs := by
  unfold Linear.Compose.scale? at h
  split at h <;> try contradiction
  rename_i ha
  have hi := (observe b xs).2.mpr hx
  rw [← Expansion.Linear.Scale.run_eq_raw b fast_ordered ha (shape_normal hi)] at h
  obtain ⟨he, hl, _, hn⟩ := Expansion.Linear.Scale.run_spec b fast_ordered h
  rw [(observe b zs).1, (observe b xs).1, b.observe] at he
  exact ⟨he, hl, (observe b zs).2.mp (hn hi)⟩

theorem product_finite (h : Linear.Compose.product? o xs ys = some zs) :
    ∀ y ∈ ys, Finite y := by
  induction ys generalizing zs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨_, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hs, _⟩ := Option.bind_eq_some_iff.mp ht
    unfold Linear.Compose.scale? at hr
    split at hr <;> try contradiction
    exact List.forall_mem_cons.mpr ⟨by assumption, ih hs⟩

theorem product_spec (b : Backend o) (hx : Nonadjacent xs)
    (h : Linear.Compose.product? o xs ys = some zs) :
    value ops zs = value ops xs * value ops ys ∧ zs.length ≤ 2 * xs.length * ys.length ∧
      Nonadjacent zs := by
  induction ys generalizing zs with
  | nil => cases h; simp [value, Nonadjacent, Shape]
  | cons y ys ih =>
    obtain ⟨row, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hs, hc⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨vr, lr, nr⟩ := scale_spec b hx hr
    obtain ⟨vs, ls, ns⟩ := ih hs
    have step : value ops zs = value ops row + value ops rest ∧
        zs.length ≤ row.length + rest.length ∧ Nonadjacent zs := by
      cases rest with
      | nil => cases hc; simp [value, nr]
      | cons z ws => exact sum_strong_spec (nonadjacent_strong nr) (nonadjacent_strong ns) hc
    obtain ⟨ve, le, ne⟩ := step
    refine ⟨?_, ?_, ne⟩
    · rw [ve, vr, vs, value, mul_add]
    · rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Compose
