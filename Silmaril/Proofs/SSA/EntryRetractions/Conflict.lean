module

public import Silmaril.Proofs.SSA.EntryRetractions.Factor
public import Silmaril.SSA.EntryExchange.Thms
public import Silmaril.SSA.RecordBasis.Thms

/-! Conflicting minimal footprints survive the joint core when their common extension owns no ambient key. -/

public noncomputable section

namespace SSA.EntryRetractions.Proofs
open Nom Ref SSA.Std SepAlg RecordBasis EntryExchange

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
    {γ : (model N).env Γ} {x : (model N).ty A} {p : Heap N}
    {P Q : Assn (model N) (A :: Γ)}

omit [Infinite N] in
theorem below {a b w : Heap N} {G : Finset N}
    (j : Join a b w) (d : Disjoint w.dom G) : Disjoint a.dom G := by
  rw [Heap.join_dom j] at d
  exact d.mono_left Finset.subset_union_left

/-- Frames can contain both an admitted footprint and a renamed copy
requiring a different argument. -/
theorem ambiguous_of_disjoint (off : Disjoint p.dom (supp γ)) (hx : ¬ supp (𝔸 := N) x ⊆ supp γ)
    (h : p ∈ P.sat (γ, x)) : p ∈ (ambiguous P).sat (γ, x) := by
  obtain ⟨π, fix, ne, ⟨d, _⟩, _⟩ := separate hx off p.dom ∅ (Finset.disjoint_empty_left _)
  have eq : π • γ = γ := smul_eq_of_fixes_supp fix
  have mem := P.smul_mem π (γ, x) p h
  change π • p ∈ P.sat (π • γ, π • x) at mem
  rw [eq] at mem
  have j := Heap.join_iff.mpr ⟨d, rfl⟩
  exact ⟨h, π • x, ne, _, mem, _, _, _, join_comm j, j⟩

theorem not_staged (off : Disjoint p.dom (supp γ)) (hx : ¬ supp (𝔸 := N) x ⊆ supp γ)
    (h : p ∈ P.sat (γ, x)) : ¬ Staged P := by
  intro s
  cases s with
  | visible v =>
    have sub : supp (𝔸 := N) x ⊆ supp γ := v (γ, x) h
    exact hx sub
  | recover rec =>
    obtain ⟨_, y, ne, q, k, w, f, g, i, j⟩ := ambiguous_of_disjoint off hx h
    exact ne (rec γ j i k h)
  | step e ok _ =>
    have sub := Ref.supp_val (I := model N) (.var e.slot) γ
    change supp (𝔸 := N) (e.address γ) ⊆ supp γ at sub
    rw [supp_name] at sub
    obtain ⟨_, _, v, _, _, _, j, _⟩ := ok γ x p h
    have t := below j off
    rw [Heap.single_dom, Finset.disjoint_singleton_left] at t
    exact t (sub (Finset.mem_singleton_self _))

private theorem minimal {w : Heap N} (g : w ∈ (P.or Q).sat (γ, x)) :
    ∃ a f, a ∈ (basis (P.or Q)).sat (γ, x) ∧ Join a f w := by
  obtain ⟨a, f, k, _, j⟩ := basis_covers (P.or Q) (γ, x) g
  exact ⟨a, f, k, j⟩

private theorem opposite {q f g w : Heap N} (h : Reduced P Q)
    (hp : p ∈ P.sat (γ, x)) (hq : q ∈ Q.sat (γ, x))
    (j : Join p f w) (k : Join q g w) (off : Disjoint w.dom (supp γ)) :
    Conflict (supp γ) (P.sat (γ, x)) (Q.sat (γ, x)) := by
  refine ⟨p, hp, q, hq, ?_, ?_, w, f, g, j, k, off⟩
  · rintro ⟨a, f, ha, _, j⟩
    rw [h.antichain _ _ _ _ (.inr ha) (.inl hp) j] at j
    rw [join_func j (join_emp a)] at hp
    exact Set.disjoint_left.mp (h.disjoint (γ, x)) hp ha
  · rintro ⟨a, f, ha, _, j⟩
    rw [h.antichain _ _ _ _ (.inl ha) (.inr hq) j] at j
    rw [join_func j (join_emp a)] at hq
    exact Set.disjoint_left.mp (h.disjoint (γ, x)) ha hq

/-- An exclusive conflict at arbitrary owned parts persists after
minimizing both sides and removing name-free and unambiguous entries. -/
theorem conflict_core (hx : ¬ supp (𝔸 := N) x ⊆ supp γ)
    (h : Conflict (supp γ) (P.sat (γ, x)) (Q.sat (γ, x))) :
    Conflict (supp γ) (((core P Q).and P).sat (γ, x)) ((diff (core P Q) P).sat (γ, x)) := by
  obtain ⟨p, hp, q, hq, np, nq, w, f, g, j, k, off⟩ := h
  obtain ⟨a, _, ha, i⟩ := minimal (P := P) (Q := Q) (.inl hp)
  obtain ⟨b, _, hb, m⟩ := minimal (P := P) (Q := Q) (.inr hq)
  have na : a ∉ Q.sat (γ, x) := fun s => np ⟨a, _, s, trivial, i⟩
  have nb : b ∉ P.sat (γ, x) := fun s => nq ⟨b, _, s, trivial, m⟩
  obtain ⟨_, _, j'⟩ := join_assoc i j
  obtain ⟨_, _, k'⟩ := join_assoc m k
  have ha' : a ∈ (unknown P Q).sat (γ, x) := ⟨ha, hx⟩
  have hb' : b ∈ (unknown P Q).sat (γ, x) := ⟨hb, hx⟩
  have side : a ∈ P.sat (γ, x) := ha.1.resolve_right na
  have c : Compatible a b := ⟨w, _, _, join_comm j', join_comm k'⟩
  have start : a ∈ (boundary ((unknown P Q).and P) (diff (unknown P Q) P)).sat (γ, x) :=
    ⟨⟨ha', side⟩, b, ⟨hb', nb⟩, c⟩
  have seed : a ∈ (mixed P Q).sat (γ, x) := ⟨ha', a, start, .refl⟩
  have other : b ∈ (mixed P Q).sat (γ, x) := ⟨hb', a, start, .single ⟨ha', hb', c⟩⟩
  have amb := ambiguous_of_disjoint (below j' off) hx seed
  have ca : a ∈ (core P Q).sat (γ, x) := ⟨seed, a, amb, .refl⟩
  have cb : b ∈ (core P Q).sat (γ, x) := ⟨other, a, amb, .single ⟨seed, other, c⟩⟩
  exact opposite (core_reduced P Q) ⟨ca, side⟩ ⟨cb, nb⟩ j' k' off

variable {l k : sig.LTy} {L R : LTyR (model N) Γ l} {U V : LTyR (model N) Γ k}

theorem no_meet_entries (h : ConflictAt L R γ) :
    ¬ MeetEntries L R := by
  induction L with
  | top => obtain ⟨x, _⟩ := h; cases x
  | arr A P φ =>
    cases R with
    | arr _ Q _ =>
      obtain ⟨x, hx, h⟩ := h
      obtain ⟨p, hp, _, _, _, _, _, _, _, j, _, off⟩ := conflict_core (P := P) (Q := Q) hx h
      exact not_staged (below j off) hx hp.1
  | prod M U i j =>
    cases R with
    | prod V W =>
      obtain ⟨x, hx, h⟩ := h
      cases x with
      | inl y => exact fun t => i ⟨y, fun e => hx ((Res.supp_inl y).subset.trans e), h⟩ t.1
      | inr y => exact fun t => j ⟨y, fun e => hx ((Res.supp_inr y).subset.trans e), h⟩ t.2

/-- When the environment carries no names, every inhabited reduced test
has the required saturated conflict. -/
theorem conflict_of_reduced {φ ψ : Fx} (closed : supp (𝔸 := N) γ = ∅)
    (h : Reduced P Q) (active : ((P.or Q).sat (γ, x)).Nonempty) :
    ConflictAt (.arr A P φ) (.arr A Q ψ) γ := by
  have ne : ¬ supp (𝔸 := N) x ⊆ supp γ := h.missing (γ, x) active
  obtain ⟨w, k⟩ := active
  obtain ⟨_, p, ⟨hp, q, hq, c⟩, _⟩ := h.conflict (γ, x) k
  obtain ⟨v, _, _, j, k⟩ := c
  exact ⟨x, ne, opposite h hp hq (join_comm j) (join_comm k) (by rw [closed]; simp)⟩

end SSA.EntryRetractions.Proofs
