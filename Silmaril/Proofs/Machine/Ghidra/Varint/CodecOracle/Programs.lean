module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Defs
import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Calls

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs

open Monotonicity
open Short (Call)
open Codec (State)

public theorem call_iff {c : Call} {s : State} (h : Backing s) (hc : Input c s) (r : Reply) :
    oracle c s layout r ↔ pcode (lower c) s layout r := by
  obtain ⟨n, t, ran, eq, _⟩ := calls h hc
  rw [pcode_exact c s layout (allowed h hc) r, eq]
  simp [oracle, ran]

public theorem admitted {p : Program Call} {s : State} (h : Scoped p s) : Admitted p s layout := by
  induction p generalizing s with
  | skip => trivial
  | call c => exact allowed h.1 h.2
  | choice _ _ a b => exact ⟨a h.1, b h.2⟩
  | seq _ _ a b => exact ⟨a h.1, fun ns t ht => b (h.2 ns t ht)⟩

public theorem runs_iff {p : Program Call} {s : State} (h : Scoped p s) (y : Outcome) :
    runs oracle p s layout y ↔ translated p s layout y := by
  induction p generalizing s y with
  | skip => rfl
  | call c => simp only [translated, compile, runs, call_iff h.1 h.2]
  | choice p q a b => exact or_congr (a h.1 y) (b h.2 y)
  | seq p q a b =>
    change sequence (runs oracle p) (runs oracle q) s layout y ↔
      sequence (translated p) (translated q) s layout y
    unfold sequence
    apply exists_congr
    intro v
    rw [a h.1]
    apply and_congr_right
    intro hv
    rcases v with _ | ⟨ns, t⟩
    · rfl
    · have hs := (translated_iff (admitted h.1) _).mp hv
      simp only [b (h.2 ns t hs)]

public theorem invariant (p : Program Call) (hp : ShortProgram p) {s : State} (hs : ready s layout) :
    Scoped p s ∧ ∀ ns t, spec p s layout (.ok (ns, t)) → ready t layout := by
  induction p generalizing s with
  | skip => exact ⟨trivial, fun _ _ eq => by cases eq; exact hs⟩
  | call c =>
    have input : Input c s := by
      cases c with
      | length _ => exact hp.elim
      | put _ => exact .put hp
      | get => exact hs.2.2
    obtain ⟨n, t, _, eq, ht⟩ := calls hs.2.1 input
    refine ⟨⟨hs.2.1, input⟩, ?_⟩
    simp only [spec, runs, requests, eq, exists_eq_left]
    intro _ _ after
    cases after
    exact ⟨rfl, ht⟩
  | choice _ _ a b =>
    obtain ⟨x, ax⟩ := a hp.1 hs
    obtain ⟨y, by'⟩ := b hp.2 hs
    exact ⟨⟨x, y⟩, fun ns t h => h.elim (ax ns t) (by' ns t)⟩
  | seq _ _ a b =>
    obtain ⟨x, ax⟩ := a hp.1 hs
    refine ⟨⟨x, fun ns t h => (b hp.2 (ax ns t h)).1⟩, ?_⟩
    rintro ns t ⟨v, hv, rest⟩
    rcases v with _ | ⟨ms, u⟩
    · contradiction
    · obtain ⟨k, hk, eq⟩ := rest
      rcases k with _ | ⟨ks, w⟩
      · contradiction
      · cases eq
        exact (b hp.2 (ax ms u hv)).2 ks _ hk

public theorem put_first {x : UInt64} (hx : x.toNat < 16384) {q : Program Call}
    (hq : ShortProgram q) {s : State} (hs : Backing s) :
    Scoped (.seq (.call (.put x)) q) s := by
  refine ⟨⟨hs, .put hx⟩, ?_⟩
  obtain ⟨n, t, _, eq, ht⟩ := calls hs (.put hx)
  simp only [spec, runs, requests, eq, exists_eq_left]
  intro _ _ after
  cases after
  exact (invariant q hq ⟨rfl, ht⟩).1

public theorem order {d : Domain} {p q : Program Call}
    (h : ∀ s l, d s l → l = layout ∧ Scoped p s ∧ Scoped q s) :
    RefinesOn d (runs oracle p) (runs oracle q) ↔ RefinesOn d (translated p) (translated q) := by
  unfold RefinesOn
  refine forall_congr' fun s => forall_congr' fun l => imp_congr_right fun hd => ?_
  obtain ⟨rfl, hp, hq⟩ := h s l hd
  simp only [runs_iff hp, runs_iff hq]

public theorem success {p : Program Call} {s : State} (h : Scoped p s)
    {y : Outcome} (run : runs oracle p s layout y) : ∃ ns t, y = .ok (ns, t) := by
  induction p generalizing s y with
  | skip => exact ⟨[], s, run⟩
  | call _ =>
    obtain ⟨_, ⟨_, ⟨n, t⟩, _, rfl⟩, out⟩ := run
    exact ⟨[n], t, out⟩
  | choice _ _ a b => exact run.elim (a h.1) (b h.2)
  | seq _ _ a b =>
    obtain ⟨v, hv, rest⟩ := run
    obtain ⟨ns, t, rfl⟩ := a h.1 hv
    obtain ⟨k, hk, out⟩ := rest
    have hs := (translated_iff (admitted h.1) _).mp ((runs_iff h.1 _).mp hv)
    obtain ⟨ms, u, rfl⟩ := b (h.2 ns t hs) hk
    exact ⟨ns ++ ms, u, out⟩

end Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs
