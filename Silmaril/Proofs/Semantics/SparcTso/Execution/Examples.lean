module

public import Silmaril.Proofs.Semantics.SparcTso.Execution.Basic
public import Silmaril.Proofs.Semantics.SparcTso.Execution.Chain
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Set.Finite.Range

/-!
# Proofs: execution examples

* `lin_of_pairwise`: a duplicate-free list of all events of `P` that never puts
  a later event of `<_P` first is a linearisation `Λ ∈ Lin(P)`.
* The Dekker example of §3.4: the second Dekker TSO pomset of §3.3 is executed
  from the all-zero state with empty buffers to the state where every location,
  in particular `z` and `w`, is `1`. The derivation is the one the paper
  describes: `Par` (with `Λ` such that `y=0 < y:=1` and `x=0 < x:=1`), then `Seq`
  along each thread.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Execution

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Footprint

universe u v w

variable {Loc : Type v} {Val : Type w}

theorem lin_of_pairwise {P : Pomset.{u} (Act Loc Val)} (es : List P.E) (hnd : es.Nodup)
    (hall : ∀ e, e ∈ es) (hpw : es.Pairwise fun a b => ¬ P.lt b a) :
    Lin P (es.map .inl) := by
  have hnd' : (es.map (Sum.inl : P.E → Slot P)).Nodup := hnd.map Sum.inl_injective
  refine ⟨⟨fun e => ?_, fun i j a b hi hj hab => ?_⟩, fun w hw => by simp at hw⟩
  · obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_map_of_mem (f := Sum.inl) (hall e))
    exact ⟨i, hi, fun j hj => (List.nodup_iff_injective_get.1 hnd') (hj.trans hi.symm)⟩
  · rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst h
      obtain rfl : a = b := Sum.inl_injective (hi.symm.trans hj)
      exact absurd hab (P.lt_irrefl a)
    · have hi' : es.get ⟨i, by simpa using i.2⟩ = a := by simpa using hi
      have hj' : es.get ⟨j, by simpa using j.2⟩ = b := by simpa using hj
      have := List.pairwise_iff_get.1 hpw ⟨j, by simpa using j.2⟩ ⟨i, by simpa using i.2⟩ h
      rw [hi', hj'] at this
      exact absurd hab this

theorem parProj_pos {P : Pomset.{u} (Act Loc Val)} {D : P.E → Prop} {e : P.E} (h : D e) :
    Slot.parProj D (.inl e) = some (.inl ⟨e, h⟩) := by
  simp [Slot.parProj, h]

theorem parProj_neg {P : Pomset.{u} (Act Loc Val)} {D : P.E → Prop} {e : P.E} (h : ¬ D e) :
    Slot.parProj D (.inl e) = match P.label e with
      | .write x v => some (.inr (x, v))
      | _ => none := by
  simp [Slot.parProj, h]; rfl

/-- Membership of a concrete element in a concrete list, by position. -/
local macro "mem_tac" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil]
    first
      | exact List.mem_cons_self
      | exact List.mem_cons_of_mem _ List.mem_cons_self
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))

theorem fm_pos {P : Pomset.{u} (Act Loc Val)} {D : P.E → Prop} {e : P.E} (h : D e)
    (l : List (Slot P)) : (Sum.inl e :: l).filterMap (Slot.parProj D) =
      .inl ⟨e, h⟩ :: l.filterMap (Slot.parProj D) := by
  simp [parProj_pos h]

theorem fm_none {P : Pomset.{u} (Act Loc Val)} {D : P.E → Prop} {e : P.E} (h : ¬ D e)
    (hl : ∀ x v, P.label e ≠ .write x v) (l : List (Slot P)) :
    (Sum.inl e :: l).filterMap (Slot.parProj D) = l.filterMap (Slot.parProj D) := by
  rw [List.filterMap_cons, parProj_neg h]
  cases hle : P.label e with
  | write x v => exact absurd hle (hl x v)
  | _ => rfl

theorem fm_write {P : Pomset.{u} (Act Loc Val)} {D : P.E → Prop} {e : P.E} (h : ¬ D e)
    {x : Loc} {v : Val} (hl : P.label e = .write x v) (l : List (Slot P)) :
    (Sum.inl e :: l).filterMap (Slot.parProj D) = .inr (x, v) :: l.filterMap (Slot.parProj D) := by
  rw [List.filterMap_cons, parProj_neg h, hl]

namespace Dekker

open ExecutionExamples L4

/-- Every state over `L4` is finite. -/
theorem finite_l4 (σ : BState L4 ℕ) : σ.Finite := by
  let f : Fin 8 → Locs L4 := fun
    | 0 => .glob .x | 1 => .glob .y | 2 => .glob .z | 3 => .glob .w
    | 4 => .buf .x | 5 => .buf .y | 6 => .buf .z | 7 => .buf .w
  refine (Set.finite_range f).subset fun l _ => ?_
  rcases l with (_ | _ | _ | _) | (_ | _ | _ | _)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]

/-- Decide a pointwise statement about states over `L4` location by location. -/
theorem forall_locs {p : Locs L4 → Prop}
    (h : p (.glob .x) ∧ p (.glob .y) ∧ p (.glob .z) ∧ p (.glob .w) ∧
      p (.buf .x) ∧ p (.buf .y) ∧ p (.buf .z) ∧ p (.buf .w)) : ∀ l, p l := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  rintro ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> assumption

theorem compat_l4 {σ τ : BState L4 ℕ}
    (h : OC (σ (.glob .x)) (τ (.glob .x)) ∧ OC (σ (.glob .y)) (τ (.glob .y)) ∧
      OC (σ (.glob .z)) (τ (.glob .z)) ∧ OC (σ (.glob .w)) (τ (.glob .w)) ∧
      OC (σ (.buf .x)) (τ (.buf .x)) ∧ OC (σ (.buf .y)) (τ (.buf .y)) ∧
      OC (σ (.buf .z)) (τ (.buf .z)) ∧ OC (σ (.buf .w)) (τ (.buf .w))) : Compat σ τ :=
  forall_locs (p := fun l => OC (σ l) (τ l)) h

theorem zeta_l4 {σ : BState L4 ℕ}
    (h : ∀ a : L4, ∀ e, σ (.buf a) = some e → e = .zero) : Zeta σ := h

/-- Pointwise equality of states over `L4`. -/
theorem ext_l4 {σ τ : BState L4 ℕ}
    (h : σ (.glob .x) = τ (.glob .x) ∧ σ (.glob .y) = τ (.glob .y) ∧
      σ (.glob .z) = τ (.glob .z) ∧ σ (.glob .w) = τ (.glob .w) ∧
      σ (.buf .x) = τ (.buf .x) ∧ σ (.buf .y) = τ (.buf .y) ∧
      σ (.buf .z) = τ (.buf .z) ∧ σ (.buf .w) = τ (.buf .w)) : σ = τ :=
  funext (forall_locs (p := fun l => σ l = τ l) h)

/-- Unit footstep. -/
abbrev u : Footstep L4 ℕ := (BState.empty, BState.empty)

/-- `([x̄:v₀], [x̄:1₁]) ∈ ⟦x̄:=1⟧`. -/
abbrev bw (a : L4) : Footstep L4 ℕ := (bf a .zero, bf a (.succ 1 0))
/-- `([x:0, x̄:v₀], [ ]) ∈ ⟦x=0⟧`. -/
abbrev rd (a : L4) : Footstep L4 ℕ := (union (gl a 0) (bf a .zero), BState.empty)
/-- `([x:0, x̄:1₁], [x:1, x̄:v₀]) ∈ ⟦x:=1⟧`. -/
abbrev wr (a : L4) : Footstep L4 ℕ :=
  (union (gl a 0) (bf a (.succ 1 0)), union (gl a 1) (bf a .zero))
/-- `([x:0], [x:1]) ∈ ⟦x:=1⟧*`. -/
abbrev ev (a : L4) : Footstep L4 ℕ := (gl a 0, gl a 1)

theorem bw_mem (a : L4) : bw a ∈ (Act.bufWrite a 1).footprint := ⟨0, 0, rfl⟩
theorem rd_mem (a : L4) : rd a ∈ (Act.read a 0).footprint := Or.inl rfl
theorem wr_mem (a : L4) : wr a ∈ (Act.write a 1).footprint := ⟨0, 1, 0, rfl⟩
theorem u_mem : u ∈ (unitFp : Set (Footstep L4 ℕ)) := rfl

theorem ev_mem (a : L4) {S : Set (Footstep L4 ℕ)} {s : Footstep L4 ℕ} (hs : s ∈ S)
    (ok : SeqOk (ev a) s) : (ev a).seq s ∈ seqFp (envStep a 1) S :=
  mem_seqFp ⟨0, rfl⟩ hs ok

/-- Location-by-location simplification of concrete states. -/
local macro "l4" : tactic => `(tactic| first
  | (apply compat_l4; simp [OC, Footstep.seq, gl, bf, BState.empty])
  | (apply ext_l4; simp [Footstep.seq, gl, bf, BState.empty, allAt])
  | (apply zeta_l4; intro a e h; cases a <;> simp [Footstep.seq, gl, bf, BState.empty] at h <;>
    exact h.symm))

/-- The footstep of the first thread `x̄:=1 → y=0 → x:=1 → z̄:=1 → z:=1` under
`Λ₁ = [x̄:=1, y=0, x:=1, z̄:=1, z:=1, y:=1, w:=1]`. -/
abbrev sF : Footstep L4 ℕ :=
  u.seq (((bw .x).seq u).seq (((rd .y).seq u).seq (((wr .x).seq u).seq
    (((bw .z).seq u).seq (((wr .z).seq ((ev .y).seq ((ev .w).seq u))).seq u)))))

/-- The footstep of the second thread `ȳ:=1 → x=0 → y:=1 → w̄:=1 → w:=1` under
`Λ₂ = [ȳ:=1, x=0, x:=1, z:=1, y:=1, w̄:=1, w:=1]`. -/
abbrev sT : Footstep L4 ℕ :=
  u.seq (((bw .y).seq u).seq (((rd .x).seq ((ev .x).seq ((ev .z).seq u))).seq
    (((wr .y).seq u).seq (((bw .w).seq u).seq (((wr .w).seq u).seq u)))))

theorem sF_mem : sF ∈ seqFp (envFp []) (chainFp [(.bufWrite .x 1, []), (.read .y 0, []),
    (.write .x 1, []), (.bufWrite .z 1, []), (.write .z 1, [(.y, 1), (.w, 1)])]) := by
  refine mem_seqFp u_mem (mem_seqFp (mem_seqFp (bw_mem _) u_mem ?_) (mem_seqFp
    (mem_seqFp (rd_mem _) u_mem ?_) (mem_seqFp (mem_seqFp (wr_mem _) u_mem ?_) (mem_seqFp
      (mem_seqFp (bw_mem _) u_mem ?_) (mem_seqFp (mem_seqFp (wr_mem _)
        (ev_mem _ (ev_mem _ u_mem ?_) ?_) ?_) u_mem ?_) ?_) ?_) ?_) ?_) ?_ <;> l4

theorem sT_mem : sT ∈ seqFp (envFp []) (chainFp [(.bufWrite .y 1, []),
    (.read .x 0, [(.x, 1), (.z, 1)]), (.write .y 1, []), (.bufWrite .w 1, []),
    (.write .w 1, [])]) := by
  refine mem_seqFp u_mem (mem_seqFp (mem_seqFp (bw_mem _) u_mem ?_) (mem_seqFp
    (mem_seqFp (rd_mem _) (ev_mem _ (ev_mem _ u_mem ?_) ?_) ?_) (mem_seqFp
      (mem_seqFp (wr_mem _) u_mem ?_) (mem_seqFp (mem_seqFp (bw_mem _) u_mem ?_)
        (mem_seqFp (mem_seqFp (wr_mem _) u_mem ?_) u_mem ?_) ?_) ?_) ?_) ?_) ?_ <;> l4

/-- Events of the first thread. -/
abbrev DF : dekker₂.E → Prop := fun e => e.1 = false

/-- Events of the second thread. -/
abbrev NF : dekker₂.E → Prop := fun e => ¬ DF e

theorem dekker_lin : Lin dekker₂ dekkerΛ := by
  refine lin_of_pairwise _ (by decide) (fun e => ?_) ?_
  · obtain ⟨t, i⟩ := e
    cases t <;> fin_cases i <;> simp
  · simp

theorem dekker_fp : FP dekker₂ dekkerΛ (allAt 0, allAt 1) := by
  have hF : FP (dekker₂.induced DF) (dekkerΛ.filterMap (Slot.parProj DF)) sF := by
    have := chain_mem (P := dekker₂.induced DF)
      [(⟨(false, 0), rfl⟩, []), (⟨(false, 1), rfl⟩, []), (⟨(false, 2), rfl⟩, []),
        (⟨(false, 3), rfl⟩, []), (⟨(false, 4), rfl⟩, [(.y, 1), (.w, 1)])]
      (by simp) (by simp [Pomset.induced]) (fun e => by
        obtain ⟨⟨t, i⟩, h⟩ := e
        cases h; fin_cases i <;> mem_tac) [] sF sF_mem
    convert this using 2
    simp only [dekkerΛ, List.map_cons, List.map_nil]
    rw [fm_pos (D := DF) (e := (false, 0)) rfl, fm_pos (D := DF) (e := (false, 1)) rfl,
      fm_none (D := DF) (e := (true, 0)) (by decide) (by intro _ _ h; cases h),
      fm_none (D := DF) (e := (true, 1)) (by decide) (by intro _ _ h; cases h),
      fm_pos (D := DF) (e := (false, 2)) rfl, fm_pos (D := DF) (e := (false, 3)) rfl,
      fm_pos (D := DF) (e := (false, 4)) rfl, fm_write (D := DF) (e := (true, 2)) (by decide) rfl,
      fm_none (D := DF) (e := (true, 3)) (by decide) (by intro _ _ h; cases h),
      fm_write (D := DF) (e := (true, 4)) (by decide) rfl]
    rfl
  have hT : FP (dekker₂.induced fun e => ¬ DF e)
      (dekkerΛ.filterMap (Slot.parProj fun e => ¬ DF e)) sT := by
    have := chain_mem (P := dekker₂.induced fun e => ¬ DF e)
      [(⟨(true, 0), by simp⟩, []), (⟨(true, 1), by simp⟩, [(.x, 1), (.z, 1)]),
        (⟨(true, 2), by simp⟩, []), (⟨(true, 3), by simp⟩, []), (⟨(true, 4), by simp⟩, [])]
      (by simp) (by simp [Pomset.induced]) (fun e => by
        obtain ⟨⟨t, i⟩, h⟩ := e
        cases t
        · exact absurd rfl h
        · fin_cases i <;> mem_tac) [] sT sT_mem
    convert this using 2
    simp only [dekkerΛ, List.map_cons, List.map_nil]
    rw [fm_none (D := NF) (e := (false, 0)) (by decide) (by intro _ _ h; cases h),
      fm_none (D := NF) (e := (false, 1)) (by decide) (by intro _ _ h; cases h),
      fm_pos (D := NF) (e := (true, 0)) (by decide), fm_pos (D := NF) (e := (true, 1)) (by decide),
      fm_write (D := NF) (e := (false, 2)) (by decide) rfl,
      fm_none (D := NF) (e := (false, 3)) (by decide) (by intro _ _ h; cases h),
      fm_write (D := NF) (e := (false, 4)) (by decide) rfl,
      fm_pos (D := NF) (e := (true, 2)) (by decide), fm_pos (D := NF) (e := (true, 3)) (by decide),
      fm_pos (D := NF) (e := (true, 4)) (by decide)]
    rfl
  have := FP.par dekker₂ DF (fun a b ha hb => ⟨fun h => hb (h.1.symm.trans ha), fun h => hb (h.1.trans ha)⟩)
    dekkerΛ sF sT hF hT (by l4) (by l4) (by l4) (by l4) (by l4) (by l4)
  convert this using 2 <;> l4

theorem dekker_exec : (allAt 0, allAt 1) ∈ Exec dekker₂ :=
  ⟨finite_l4 _, dekkerΛ, dekker_lin, (allAt 0, allAt 1),
    ⟨dekker_fp, fun a e h => by cases a <;> simpa [allAt] using h.symm,
      fun a e h => by cases a <;> simpa [allAt] using h.symm⟩,
    fun _ _ h => h, by l4⟩

end Dekker

end Silmaril.Proofs.Semantics.SparcTso.Execution
