module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Defs

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity.Proofs

open Codec

private theorem refl (l : Layout) (s : State) : Framed l s s :=
  ⟨rfl, rfl, List.prefix_rfl, fun _ _ => rfl⟩

private theorem trans {l : Layout} {s t u : State} (a : Framed l s t) (b : Framed l t u) :
    Framed l s u :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1,
    fun i hi => (a.2.2.2 i hi).trans (b.2.2.2 i (a.1 ▸ hi))⟩

private theorem writes (xs : Array (Option UInt8)) (start n v : Nat) :
    let ys := (List.range n).foldl (fun bytes j =>
      bytes.setIfInBounds (start + j) (some (v / 256^j).toUInt8)) xs
    xs.size = ys.size ∧ ∀ i, i < start ∨ start + n ≤ i → xs[i]? = ys[i]? := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simpa using ih.1, fun i hi => ?_⟩
    rw [Array.getElem?_setIfInBounds_ne (by omega)]
    exact ih.2 i (by omega)

private theorem store_frame {l : Layout} {s t : State} {p n v : Nat}
    (whereTo : (p = l.buffer ∨ p = l.buffer + 1) ∧ n = 1 ∨ p = l.result ∧ n = 8)
    (h : store l s p n v = .ok t) : Framed l s t := by
  unfold store at h
  split at h <;> try contradiction
  cases hr : region l s .store p n with
  | error _ => rw [hr] at h; contradiction
  | ok tag =>
    rw [hr] at h
    cases h
    have lo : s.base ≤ p := by
      by_cases bad : s.base ≤ p
      · exact bad
      simp [region, bad] at hr
      contradiction
    obtain ⟨size, same⟩ := writes s.bytes (p - s.base) n v
    refine ⟨rfl, size, by simp, fun i hi => same i ?_⟩
    unfold Outside at hi
    omega

private theorem load_frame {l : Layout} {s t : State} {p v : Nat}
    (h : load l s p = .ok (v, t)) : Framed l s t := by
  unfold load at h
  cases hr : region l s .load p 1 with
  | error _ => rw [hr] at h; contradiction
  | ok tag =>
    simp only [hr, bind, Except.bind] at h
    split at h <;> try contradiction
    cases h
    exact ⟨rfl, rfl, by simp, fun _ _ => rfl⟩

private theorem call_frame (c : Short.Call) {l : Layout} {s t : State} {n : UInt64}
    (h : Short.callSpec c s l = .ok (n, t)) : Framed l s t := by
  cases c with
  | length _ => cases h; exact refl l s
  | put x =>
    simp only [Short.callSpec, Short.putSpec, bind, Except.bind, pure, Except.pure] at h
    grind only [→ store_frame, → trans]
  | get =>
    simp only [Short.callSpec, Short.getSpec, bind, Except.bind, pure, Except.pure] at h
    grind (gen := 16) only [→ store_frame, → load_frame, → trans]

public theorem spec_frame (p : Program Short.Call) {s t : State} {l : Layout} {ns : List UInt64}
    (h : spec p s l (.ok (ns, t))) : Framed l s t := by
  induction p generalizing s t ns with
  | skip => cases h; exact refl l _
  | call c =>
    obtain ⟨y, hy, eq⟩ := h
    rcases y with _ | ⟨n, u⟩
    · contradiction
    · cases eq
      exact call_frame c hy.symm
  | choice _ _ a b => exact h.elim a b
  | seq _ _ a b =>
    obtain ⟨y, hy, rest⟩ := h
    rcases y with _ | ⟨ms, u⟩
    · contradiction
    · obtain ⟨z, hz, eq⟩ := rest
      rcases z with _ | ⟨ks, v⟩
      · contradiction
      · cases eq
        exact trans (a hy) (b hz)

end Silmaril.Machine.Ghidra.Varint.Monotonicity.Proofs
