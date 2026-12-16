module

public import Silmaril.SSA.HeapTypicality.Reserved.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Reserved
import Silmaril.Proofs.SSA.HeapTypicality.Footprint

/-! Action properties of the reserved representation, including on physical zero cells. -/

public section

namespace SSA.HeapTypicality.Reserved.Proofs

open Nom Ref SepAlg SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N]

theorem readOnly : (implementation N).model.ReadOnly SEOp.read := by
  intro (l : N) w O h
  change (implementation N).machine.step ⟨.read, l⟩ w = some O at h
  rw [stepRead] at h
  cases e : w.val l with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    exact ⟨decode v, (Option.some.inj h).symm⟩

theorem deterministic (f : SEOp) (hf : f ≠ .ch) : (implementation N).model.Deterministic f := by
  intro a w O h
  cases f with
  | read =>
    obtain ⟨x, rfl⟩ := readOnly a w O h
    exact fun _ hv _ hu => hv.trans hu.symm
  | write =>
    obtain ⟨l, v⟩ := a
    exact deterministic_write (l, encode v) w O h
  | alloc => exact deterministic_alloc (encode a) w O h
  | free => exact deterministic_free a w O h
  | ch => exact (hf rfl).elim

private theorem std_enabled (f : SEOp) (v : (model N).ty (sig.esrc f)) (w : Heap N) :
    (mach N).step ⟨f, v⟩ w ≠ some ∅ := by
  intro he
  have pre : ∃ e h g, h ∈ ((Std.specs N).sp f).pre v e ∧ Join h g w := by
    by_cases hf : f = .ch
    · subst f
      exact ⟨PUnit.unit, _, _, rfl, join_comm (join_emp w)⟩
    · exact HeapTypicality.Proofs.footprint hf (he ▸ Option.some_ne_none _)
  obtain ⟨e, h, g, hh, hj⟩ := pre
  obtain ⟨_, ho, hn, _⟩ := Std.specs_valid f v e h hh g w hj
  exact hn (Option.some.inj (ho.symm.trans he))

theorem enabled (a : (asig N).Act) (w : Heap N) : (implementation N).machine.step a w ≠ some ∅ := by
  obtain ⟨k, v⟩ := a
  cases k with
  | read =>
    intro h
    obtain ⟨x, hx⟩ := readOnly v w _ h
    exact Set.singleton_ne_empty _ hx.symm
  | write =>
    obtain ⟨l, x⟩ := v
    exact std_enabled .write (l, encode x) w
  | alloc => exact std_enabled .alloc (encode v) w
  | free => exact std_enabled .free v w
  | ch => exact std_enabled .ch v w

private theorem transport {f : SEOp} (a b : (model N).ty (sig.esrc f))
    (hs : ∀ w, (implementation N).machine.step ⟨f, a⟩ w = (mach N).step ⟨f, b⟩ w)
    (he : supp (𝔸 := N) (⟨f, a⟩ : (asig N).Act) = supp (⟨f, b⟩ : (asig N).Act)) :
    (implementation N).machine.LocalAct ⟨f, a⟩ := by
  obtain ⟨h₁, h₂, h₃⟩ := Std.localAct (𝔸 := N) ⟨f, b⟩
  constructor
  · simpa only [hs] using @h₁
  · simpa only [hs, he] using @h₂
  · simpa only [hs, he] using @h₃

private theorem read_frame {l : N} {h : Heap N} (hn : (implementation N).machine.step ⟨.read, l⟩ h ≠ none) :
    ∃ v : Val N, ∀ {g w}, Join h g w →
      (implementation N).machine.step ⟨.read, l⟩ w = some {Res.mk ∅ (v, w)} := by
  rw [stepRead] at hn
  cases e : h.val l with
  | none => rw [e] at hn; exact (hn rfl).elim
  | some v =>
    refine ⟨decode v, fun hj => ?_⟩
    rw [stepRead, Heap.join_val hj e]
    rfl

private theorem localRead (l : N) : (implementation N).machine.LocalAct ⟨.read, l⟩ where
  safe hn hj := by
    obtain ⟨_, he⟩ := read_frame hn
    rw [he hj]
    exact Option.some_ne_none _
  frame hn hj hs ho _ _ _ := by
    obtain ⟨_, he⟩ := read_frame hn
    rw [Option.some.inj (hs.symm.trans (he hj))] at ho
    obtain rfl := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp ho)).1
    exact ⟨_, hj⟩
  move hn hj hs ho hb _ _ hj' hj₂ _ := by
    obtain ⟨v, he⟩ := read_frame hn
    rw [Option.some.inj (hs.symm.trans (he hj))] at ho
    obtain ⟨e, hd⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp ho)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain rfl := join_cancel hj' hj
    obtain rfl := (Finset.inter_eq_left.mpr hb).symm.trans (Finset.disjoint_iff_inter_eq_empty.mp hd)
    exact ⟨_, _, hj₂, he hj₂, Set.mem_singleton _⟩

theorem localAct (a : (asig N).Act) : (implementation N).machine.LocalAct a := by
  obtain ⟨k, v⟩ := a
  cases k with
  | read => exact localRead (N := N) v
  | free | ch => exact transport v v (fun _ => rfl) rfl
  | alloc =>
    change Val N at v
    exact transport (f := .alloc) v (encode v) (fun _ => rfl)
      (by rw [Std.supp_alloc, Std.supp_alloc, encode_support])
  | write =>
    obtain ⟨l, x⟩ := v
    exact transport (f := .write) (l, x) (l, encode x) (fun _ => rfl) (write_support l x).symm

end SSA.HeapTypicality.Reserved.Proofs
