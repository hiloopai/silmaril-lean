module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Defs
import Silmaril.Machine.Ghidra.Varint.Short.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.Monotonicity.Fuel

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity.Proofs

open Codec (State Layout)
open Short (Call)

public theorem pcode_exact : Exact pcode := by
  intro c s l hc h
  have exec := Short.exec_iff c s l hc h
  cases c <;> exact exec

public theorem runs_iff {m : Machine Invocation} (hm : Exact m)
    (p : Program Call) (s : State) (l : Layout) (adm : Admitted p s l) (y : Outcome) :
    runs m (compile p) s l y ↔ spec p s l y := by
  induction p generalizing s y with
  | skip => rfl
  | call c =>
    simp only [spec, compile, runs, hm c s l adm, requests]
  | choice p q ihp ihq =>
    exact or_congr (ihp s adm.1 y) (ihq s adm.2 y)
  | seq p q ihp ihq =>
    unfold compile spec runs sequence
    apply exists_congr
    intro h
    rw [ihp s adm.1 h]
    apply and_congr_right
    intro hh
    cases h with
    | error _ => rfl
    | ok pair =>
      obtain ⟨ns, t⟩ := pair
      simp only [ihq t (adm.2 ns t hh), spec]

public theorem spec_nonempty (p : Program Call) (s : State) (l : Layout) :
    ∃ y, spec p s l y := by
  induction p generalizing s with
  | skip => exact ⟨_, rfl⟩
  | call _ => exact ⟨_, _, rfl, rfl⟩
  | choice _ _ ih _ =>
    obtain ⟨y, hy⟩ := ih s
    exact ⟨y, .inl hy⟩
  | seq _ _ ihp ihq =>
    obtain ⟨h, hh⟩ := ihp s
    cases h with
    | error _ => exact ⟨_, _, hh, rfl⟩
    | ok pair =>
      obtain ⟨k, hk⟩ := ihq pair.2
      exact ⟨_, _, hh, k, hk, rfl⟩

public theorem sequence_mono {d post : Domain} {p p' q q' : Relation Outcome}
    (hp : RefinesOn d p p') (hq : RefinesOn post q q')
    (reach : ∀ s l, d s l → ∀ ns t, p s l (.ok (ns, t)) → post t l) :
    RefinesOn d (sequence p q) (sequence p' q') := by
  rintro s l hd y ⟨h, hh, rest⟩
  refine ⟨h, hp s l hd h hh, ?_⟩
  cases h with
  | error _ => exact rest
  | ok pair =>
    obtain ⟨k, hk, hy⟩ := rest
    exact ⟨k, hq _ l (reach s l hd _ _ hh) k hk, hy⟩

public theorem refines_iff {m : Machine Invocation} (hm : Exact m)
    {d : Domain} {p q : Program Call} (hp : AdmittedOn d p) (hq : AdmittedOn d q) :
    RefinesOn d (runs m (compile p)) (runs m (compile q)) ↔ RefinesOn d (spec p) (spec q) := by
  unfold RefinesOn
  apply forall_congr'; intro s
  apply forall_congr'; intro l
  apply imp_congr_right; intro hd
  simp only [runs_iff hm p s l (hp s l hd), runs_iff hm q s l (hq s l hd)]

public theorem oracle_criterion (oracle : Machine Invocation) :
    Exact oracle ↔ ∀ c s l, c.allowed s l →
      (∃ y, oracle (lower c) s l y) ∧
      (∀ y, oracle (lower c) s l y → pcode (lower c) s l y) := by
  constructor
  · intro h c s l hc
    exact ⟨⟨_, (h c s l hc _).mpr rfl⟩,
      fun y hy => (pcode_exact c s l hc y).mpr ((h c s l hc y).mp hy)⟩
  · intro h c s l hc y
    obtain ⟨⟨z, hz⟩, incl⟩ := h c s l hc
    have unique := fun v hv => (pcode_exact c s l hc v).mp (incl v hv)
    exact ⟨unique y, fun hy => ((unique z hz).trans hy.symm) ▸ hz⟩

public theorem line_spec (cs : List Call) (s : State) (l : Layout) (y : Outcome) :
    spec (line cs) s l y ↔ y = Short.callsSpec cs s l := by
  induction cs generalizing s y with
  | nil => rfl
  | cons c cs ih =>
    change sequence (spec (.call c)) (spec (line cs)) s l y ↔ _
    simp only [sequence, show spec (.call c) = runs requests (.call c) from rfl,
      runs, requests, exists_eq_left, Short.callsSpec]
    cases Short.callSpec c s l with
    | error _ => rfl
    | ok pair =>
      obtain ⟨n, t⟩ := pair
      simp only [Except.map, ih, exists_eq_left]
      rfl

public theorem line_admitted (cs : List Call) (s : State) (l : Layout) :
    Admitted (line cs) s l ↔ Short.InDomain cs s l := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [line, Admitted, Short.InDomain, spec, runs, requests, exists_eq_left, ih]
    rcases Short.callSpec c s l with _ | ⟨n, t⟩ <;> simp [Except.map]

public theorem terminates (p : Program Call) (s : State) (l : Layout) (adm : Admitted p s l) :
    Terminates p s l := by
  induction p generalizing s with
  | skip => trivial
  | choice _ _ ihp ihq => exact ⟨ihp s adm.1, ihq s adm.2⟩
  | seq p _ ihp ihq =>
    refine ⟨ihp s adm.1, fun ns t ht => ihq t (adm.2 ns t ?_)⟩
    exact (runs_iff pcode_exact p s l adm.1 _).mp ht
  | call c =>
    intro fuel enough
    have ran := (pcode_exact c s l adm _).mpr rfl
    cases c with
    | length x =>
      obtain ⟨r, hr, _, _⟩ := finished { rdi := x.toNat } x.toNat_lt budget (Nat.le_refl _)
      have eq := length_eq x s
      simp only [runLength, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at eq
      refine ⟨r, ?_, congrArg Except.ok eq.symm⟩
      rw [length_stable _ _ (show budget ≤ fuel from enough) (by rw [hr]; simp), hr]
    | put x =>
      obtain ⟨_, _, finite⟩ := ran
      exact ⟨Short.checked_put x s l adm fuel enough, finite⟩
    | get =>
      obtain ⟨_, _, finite⟩ := ran
      exact ⟨Short.checked_get s l adm fuel enough, finite⟩

end Silmaril.Machine.Ghidra.Varint.Monotonicity.Proofs
