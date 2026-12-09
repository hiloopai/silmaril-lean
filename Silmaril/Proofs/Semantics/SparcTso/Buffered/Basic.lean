module

public import Silmaril.Semantics.SparcTso.Buffered.Defs
public import Silmaril.Semantics.Pomset.Thms

/-!
# SPARC TSO buffered denotation: interface laws and examples
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Buffered

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-! ## `β` -/

section Lookup

variable [DecidableEq Loc]

theorem lookup_nil (y : Loc) : Buf.lookup ([] : Buf Loc Val) y = none := rfl

theorem lookup_snoc (L : Buf Loc Val) (x : Loc) (v : Val) (y : Loc) :
    Buf.lookup (L ++ [(x, v)]) y = if x = y then some v else Buf.lookup L y := by
  simp [Buf.lookup, List.foldl_append]

theorem foldl_lookup (L : Buf Loc Val) (f : Loc → Option Val) (y : Loc) :
    L.foldl (fun f p => fun y => if p.1 = y then some p.2 else f y) f y =
      (Buf.lookup L y).or (f y) := by
  induction L generalizing f with
  | nil => rfl
  | cons p L ih =>
      simp only [List.foldl_cons, Buf.lookup] at ih ⊢
      rw [ih, ih (fun y => if p.1 = y then some p.2 else none)]
      split <;> simp

theorem lookup_append (L₁ L₂ : Buf Loc Val) (y : Loc) :
    Buf.lookup (L₁ ++ L₂) y = (Buf.lookup L₂ y).or (Buf.lookup L₁ y) := by
  rw [Buf.lookup, List.foldl_append]
  exact foldl_lookup L₂ _ y

end Lookup

/-! ## `split` -/

theorem mem_split {L L₂ : Buf Loc Val} {P : TPomset Loc Val} :
    (P, L₂) ∈ Buf.split L ↔ ∃ L₁, L = L₁ ++ L₂ ∧ P = Buf.pomset L₁ := by
  constructor
  · rintro ⟨L₁, L₂', rfl, h⟩
    cases h
    exact ⟨L₁, rfl, rfl⟩
  · rintro ⟨L₁, rfl, rfl⟩
    exact ⟨L₁, L₂, rfl, rfl⟩

theorem split_nil_left (L : Buf Loc Val) : (Buf.pomset [], L) ∈ Buf.split L :=
  ⟨[], L, rfl, rfl⟩

theorem split_all (L : Buf Loc Val) : (Buf.pomset L, []) ∈ Buf.split L :=
  ⟨L, [], (List.append_nil L).symm, rfl⟩

/-- Membership in `P_T` in terms of the two flushed prefixes. -/
theorem mem_flushAround {A : Type*} {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    {L : Buf Loc Val} {P : TPomset Loc Val} {a : A} {L' : Buf Loc Val} :
    (P, a, L') ∈ flushAround pb L ↔ ∃ L₁ L₂ Q L₃ L₄, L = L₁ ++ L₂ ∧ (Q, a, L₃) ∈ pb L₂ ∧
      L₃ = L₄ ++ L' ∧ P = seq (seq (Buf.pomset L₁) Q) (Buf.pomset L₄) := by
  constructor
  · rintro ⟨P₁, a', b, P₂, b', ⟨F, L₂, Q, ⟨a'', L₃⟩, hs₁, hpb, he₁⟩, hs₂, he₂⟩
    simp only [Prod.mk.injEq] at he₁ he₂
    obtain ⟨rfl, rfl, rfl⟩ := he₂
    obtain ⟨rfl, rfl, rfl⟩ := he₁
    obtain ⟨L₁, rfl, rfl⟩ := mem_split.mp hs₁
    obtain ⟨L₄, rfl, rfl⟩ := mem_split.mp hs₂
    exact ⟨L₁, L₂, Q, _, L₄, rfl, hpb, rfl, rfl⟩
  · rintro ⟨L₁, L₂, Q, L₃, L₄, rfl, hpb, rfl, rfl⟩
    exact ⟨_, a, L₄ ++ L', _, L', ⟨_, L₂, Q, (a, L₄ ++ L'), mem_split.mpr ⟨L₁, rfl, rfl⟩, hpb,
      rfl⟩, mem_split.mpr ⟨L₄, rfl, rfl⟩, rfl⟩

/-- Membership in `P_T` of a command in terms of the two flushed prefixes. -/
theorem mem_flushAroundCmd {pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val} :
    (P, L') ∈ flushAroundCmd pb L ↔ ∃ L₁ L₂ Q L₃ L₄, L = L₁ ++ L₂ ∧ (Q, L₃) ∈ pb L₂ ∧
      L₃ = L₄ ++ L' ∧ P = seq (seq (Buf.pomset L₁) Q) (Buf.pomset L₄) := by
  constructor
  · rintro ⟨P₁, L₃, P₂, b', ⟨F, L₂, Q, L₃', hs₁, hpb, he₁⟩, hs₂, he₂⟩
    simp only [Prod.mk.injEq] at he₁ he₂
    obtain ⟨rfl, rfl⟩ := he₂
    obtain ⟨rfl, rfl⟩ := he₁
    obtain ⟨L₁, rfl, rfl⟩ := mem_split.mp hs₁
    obtain ⟨L₄, rfl, rfl⟩ := mem_split.mp hs₂
    exact ⟨L₁, L₂, Q, _, L₄, rfl, hpb, rfl, rfl⟩
  · rintro ⟨L₁, L₂, Q, L₃, L₄, rfl, hpb, rfl, rfl⟩
    exact ⟨_, L₄ ++ L', _, L', ⟨_, L₂, Q, L₄ ++ L', mem_split.mpr ⟨L₁, rfl, rfl⟩, hpb, rfl⟩,
      mem_split.mpr ⟨L₄, rfl, rfl⟩, rfl⟩

/-- The pomset of the empty buffer is `∅`. -/
def pomsetNil : Iso (Buf.pomset ([] : Buf Loc Val)) empty where
  toEquiv :=
    { toFun := fun i => i.elim0
      invFun := fun a => a.elim
      left_inv := fun i => i.elim0
      right_inv := fun a => a.elim }
  lt_iff i _ := i.elim0
  label_eq i := i.elim0

/-- Flushing nothing before and after: `[] ; P ; [] ≅ P`. -/
noncomputable def flushNothing (P : TPomset Loc Val) :
    Iso (seq (seq (Buf.pomset []) P) (Buf.pomset [])) P :=
  Iso.trans (seqCongr (seqCongr pomsetNil (Iso.refl P)) pomsetNil)
    (Iso.trans (seqCongr (emptySeq P) (Iso.refl _)) (seqEmpty P))

/-- Every basic triple is, up to `Iso`, a `P_T` triple (flush nothing). -/
theorem pb_sub_flushAround {A : Type*}
    (pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)) {L : Buf Loc Val}
    {P : TPomset Loc Val} {a : A} {L' : Buf Loc Val} (h : (P, a, L') ∈ pb L) :
    ∃ Q, (Q, a, L') ∈ flushAround pb L ∧ Nonempty (Iso Q P) :=
  ⟨_, mem_flushAround.mpr ⟨[], L, P, L', [], rfl, h, rfl, rfl⟩, ⟨flushNothing P⟩⟩

theorem pb_sub_flushAroundCmd (pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val} (h : (P, L') ∈ pb L) :
    ∃ Q, (Q, L') ∈ flushAroundCmd pb L ∧ Nonempty (Iso Q P) :=
  ⟨_, mem_flushAroundCmd.mpr ⟨[], L, P, L', [], rfl, h, rfl, rfl⟩, ⟨flushNothing P⟩⟩

/-! ## Reads observe the newest pending write (axiom Vb) -/

variable [DecidableEq Loc]

/-- If the final buffer of a read still holds a write to `x`, the read returned the
value of the newest such write. -/
theorem read_sees_pending {x : Loc} {L L' : Buf Loc Val} {P : TPomset Loc Val} {v u : Val}
    (h : (P, v, L') ∈ (VExp.var x).pt L) (hu : L'.lookup x = some u) : v = u := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, -, ⟨w, hw, he⟩, rfl, -⟩ := mem_flushAround.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  rw [lookup_append, hu] at hw
  simpa [eq_comm] using hw

/-! ## The example of §3.3: `P_T_L(x)` for `L = [x:=3, y:=2]` -/

section Example

variable {x y : Loc} (hxy : x ≠ y)
include hxy

/-- Read `3` from the buffer without flushing. -/
theorem ex_read_noflush :
    (seq (seq (Buf.pomset []) (single (.read x 3))) (Buf.pomset []), (3 : ℤ), [(x, 3), (y, 2)])
      ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  mem_flushAround.mpr ⟨[], _, _, _, [], rfl,
    ⟨3, Or.inl (by simp [Buf.lookup, hxy.symm]), rfl⟩, rfl, rfl⟩

/-- Read `3` from the buffer, then flush `x := 3`. -/
theorem ex_read_flush_one :
    (seq (seq (Buf.pomset []) (single (.read x 3))) (Buf.pomset [(x, 3)]), (3 : ℤ), [(y, 2)])
      ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  mem_flushAround.mpr ⟨[], _, _, _, [(x, 3)], rfl,
    ⟨3, Or.inl (by simp [Buf.lookup, hxy.symm]), rfl⟩, rfl, rfl⟩

/-- Read `3` from the buffer, then flush both writes. -/
theorem ex_read_flush_both :
    (seq (seq (Buf.pomset []) (single (.read x 3))) (Buf.pomset [(x, 3), (y, 2)]), (3 : ℤ),
      ([] : Buf Loc ℤ)) ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  mem_flushAround.mpr ⟨[], _, _, _, [(x, 3), (y, 2)], rfl,
    ⟨3, Or.inl (by simp [Buf.lookup, hxy.symm]), rfl⟩, rfl, rfl⟩

/-- Flush `x := 3`, then read any value. -/
theorem ex_flush_read (v : ℤ) :
    (seq (seq (Buf.pomset [(x, 3)]) (single (.read x v))) (Buf.pomset []), v, [(y, 2)])
      ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  mem_flushAround.mpr ⟨[(x, 3)], [(y, 2)], _, _, [], rfl,
    ⟨v, Or.inr (by simp [Buf.lookup, hxy.symm]), rfl⟩, rfl, rfl⟩

/-- Flush `x := 3`, read any value, flush `y := 2`. -/
theorem ex_flush_read_flush (v : ℤ) :
    (seq (seq (Buf.pomset [(x, 3)]) (single (.read x v))) (Buf.pomset [(y, 2)]), v,
      ([] : Buf Loc ℤ)) ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  mem_flushAround.mpr ⟨[(x, 3)], [(y, 2)], _, _, [(y, 2)], rfl,
    ⟨v, Or.inr (by simp [Buf.lookup, hxy.symm]), rfl⟩, rfl, rfl⟩

omit hxy in
/-- Flush both writes, then read any value. -/
theorem ex_flush_all_read (v : ℤ) :
    (seq (seq (Buf.pomset [(x, 3), (y, 2)]) (single (.read x v))) (Buf.pomset []), v,
      ([] : Buf Loc ℤ)) ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  mem_flushAround.mpr ⟨[(x, 3), (y, 2)], [], _, _, [], rfl, ⟨v, Or.inr rfl, rfl⟩, rfl, rfl⟩

/-- Without a flush of `x`, the read cannot return anything but `3`. -/
theorem ex_no_flush_reads_three {P : TPomset Loc ℤ} {v : ℤ} {L' : Buf Loc ℤ}
    (h : (P, v, L') ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ))
    (hL' : L' = [(x, 3), (y, 2)] ∨ L' = [(x, 3)]) : v = 3 := by
  refine read_sees_pending h ?_
  rcases hL' with rfl | rfl <;> simp [Buf.lookup, hxy.symm]

end Example

/-! ## Stores are buffered; programs end with flushed buffers -/

/-- `x := 1` from an empty buffer may leave `x := 1` pending: `δ → x̄:=1`. -/
theorem ex_store_buffered (x : Loc) :
    (seq (seq (Buf.pomset [])
        (seq (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])) (single (.bufWrite x 1))))
      (Buf.pomset []), ([(x, 1)] : Buf Loc ℤ)) ∈ (Cmd.assign x (.val 1)).pt [] :=
  mem_flushAroundCmd.mpr ⟨[], [], _, [(x, 1)], [], rfl,
    ⟨_, 1, [], mem_flushAround.mpr ⟨[], [], _, [], [], rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩

/-- The TSO pomset `δ → x̄:=1 → x:=1` of the program `x := 1`. -/
theorem ex_store_ptso (x : Loc) :
    seq (seq (Buf.pomset [])
        (seq (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])) (single (.bufWrite x 1))))
      (Buf.pomset [(x, 1)]) ∈ (Cmd.assign x (.val (1 : ℤ))).ptso :=
  mem_flushAroundCmd.mpr ⟨[], [], _, [(x, 1)], [(x, 1)], rfl,
    ⟨_, 1, [], mem_flushAround.mpr ⟨[], [], _, [], [], rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩

/-- Fork and join leave an empty buffer. -/
theorem par_pb_empty (c₁ c₂ : Cmd Loc Val) {L : Buf Loc Val} {q} (h : q ∈ (Cmd.par c₁ c₂).pb L) :
    q.2 = [] := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

end Silmaril.Proofs.Semantics.SparcTso.Buffered
