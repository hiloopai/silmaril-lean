module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Defs
import Silmaril.Machine.Ghidra.Varint.Short.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.Monotonicity.Programs

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity.Proofs

open Codec (State Layout)
open Short (Call)

private theorem throw_eq {α : Type} (e : Codec.Fault) : (throw e : Except Codec.Fault α) = .error e := rfl

private theorem store_backed {s t : State} {l : Layout} {p v : Nat}
    (h : Codec.store l s p 1 v = .ok t) :
    s.base ≤ p ∧ p + 1 ≤ s.base + s.bytes.size ∧ s.base = t.base := by
  simp only [throw_eq, Codec.store, Codec.region, bind, Except.bind, pure, Except.pure,
    Bool.and_eq_true, decide_eq_true_eq] at h
  grind only

private theorem short_after_put (x : UInt64) (s t : State) (l : Layout) (hx : x.toNat < 16384)
    {n : UInt64} (ran : Short.putSpec x s l = .ok (n, t)) : Short.shortInput t l := by
  have pre : l.valid ∧ Short.backed s l.buffer (Short.width x).toNat := by
    simp only [throw_eq, Short.putSpec, bind, Except.bind, pure, Except.pure] at ran
    unfold Short.backed Short.width
    split <;> simp <;> grind only [→ store_backed]
  obtain ⟨u, ok, hu⟩ := Short.put_ok x s l hx pre.1 pre.2
  rw [Short.put_eq x s l hx, ran] at ok
  cases ok
  exact hu

public theorem mix_admitted (w x : UInt64) (hx : x.toNat < 16384) (s : State) (l : Layout) :
    Admitted (mix w x) s l := by
  apply (line_admitted _ s l).mpr
  simp only [Short.InDomain, Call.allowed, Short.callSpec, hx, true_and, implies_true, and_true]
  intro _ _ _ n t ran
  exact short_after_put x _ t l hx ran

public theorem mix_success (w x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384)
    (hl : l.valid) (hb : Short.backed s l.buffer (Short.width x).toNat)
    (hr : Short.backed s l.result 8) :
    ∃ t, (∀ y, translated (mix w x) s l y ↔ y = .ok ([measured w, measured x, measured x], t)) ∧
      t.events.back? = some ⟨.store, .result, l.result, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → Short.byteAt? t (l.result + i) = some (x.toNat / 256^i).toUInt8 := by
  obtain ⟨u, t, put, hs, get, event, bytes⟩ := Short.roundtrip x s l hx hl hb hr
  rw [Short.put_eq x s l hx] at put
  rw [Short.get_eq u l hs] at get
  refine ⟨t, fun y => ?_, event, bytes⟩
  rw [translated, runs_iff pcode_exact _ _ _ (mix_admitted w x hx s l), mix, line_spec]
  simp [Short.callsSpec, Short.callSpec, put, get, bind, Except.bind, pure, Except.pure]

public theorem strict_mix (w : UInt64) :
    let a := translated (mix w 128)
    let b := translated (.choice (mix w 128) (mix w 129))
    RefinesOn (fun _ _ => True) a b ∧ ¬ RefinesOn (fun _ _ => True) b a := by
  refine ⟨fun _ _ _ _ h => .inl h, fun rev => ?_⟩
  obtain ⟨t, a, ea, _⟩ := mix_success w 128 {} {} (by decide) (by decide)
    (by unfold Short.backed; decide) (by unfold Short.backed; decide)
  obtain ⟨u, b, eb, _⟩ := mix_success w 129 {} {} (by decide) (by decide)
    (by unfold Short.backed; decide) (by unfold Short.backed; decide)
  have eq := (a _).mp (rev {} {} trivial _ (.inr ((b _).mpr rfl)))
  have same := congrArg Prod.snd (Except.ok.inj eq)
  change u = t at same
  rw [same, ea] at eb
  contradiction

end Silmaril.Machine.Ghidra.Varint.Monotonicity.Proofs
