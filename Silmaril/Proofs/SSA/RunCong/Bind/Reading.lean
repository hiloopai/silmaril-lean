module

public import Silmaril.SSA.RunCong.Bind.Defs

/-! Facts about the two pools in **Neel Krishnaswami**'s §4.15 reading.
The reservation of the reading agrees with that of the pool being split.
Steps cannot recreate an id that is already known. -/

public section

namespace SSA.RunCong.Bind.Proofs

open Nom Pool
open scoped ProdAlg

universe u

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {sem : F → Set (Part A W F)} {E : Pool.Env A W F Y}
  {d d' : Z → Tree (thrSigF A F S).R Y}
  {u u' : State S E} {v : Shadow S E Z} {t : A}

theorem projections (r : Reads sem E d u v) :
    u.1 ⊆ v.1 ∧ u.2.2 = v.2.2.2.2 ∧ u.2.1.pool.dom = v.2.1.pool.dom ∪ v.2.2.1.pool.dom := by
  obtain ⟨K, σ₁, σ₂, g, q⟩ := v
  obtain ⟨ρ, hp, hj⟩ := r
  cases hj with
  | mk sp _ _ sub _ =>
    refine ⟨sub, rfl, ?_⟩
    ext i
    rw [sp.pool.mem_dom, hp.pool.dom_eq, Finset.mem_union]

theorem raise (r : Reads sem E d u v) : Reads sem E d (v.1, u.2) v := by
  obtain ⟨K, σ₁, σ₂, g, q⟩ := v
  obtain ⟨ρ, hp, hj⟩ := r
  cases hj with
  | mk sp side fit _ ids => exact ⟨ρ, hp, .mk sp side fit subset_rfl ids⟩

theorem finished (r : Reads sem E d u v) (r' : Reads sem E d' u' v)
    (empty : u.2.1.pool.dom = ∅) : u'.2.1 = u.2.1 := by
  obtain ⟨K, σ₁, σ₂, g, q⟩ := v
  have none : σ₁.pool.dom = ∅ :=
    Finset.union_eq_empty.mp ((projections r).2.2.symm.trans empty) |>.1
  obtain ⟨ρ, hp, hj⟩ := r
  obtain ⟨ρ', hp', hj'⟩ := r'
  have rel : PRel (Cont d) NoRes σ₁ ρ' := by
    refine ⟨hp'.tbl, hp'.rest, ?_, hp'.out, hp'.tok⟩
    intro i
    rcases hp'.pool i with absent | ⟨_, _, hit, _⟩
    · exact .inl absent
    · exact (Finset.notMem_empty i (none ▸ FMap.mem_dom_of_eq_some hit)).elim
  obtain rfl := hp.cont_func rel
  cases hj with
  | mk sp _ _ _ _ =>
    cases hj' with
    | mk sp' _ _ _ _ => exact sp'.func sp

theorem bottom (r : Reads sem E d u v) (nr : NoRet v.2.1) :
    u.2.1.AtBot ↔ v.2.1.AtBot ∨ v.2.2.1.AtBot := by
  obtain ⟨K, σ₁, σ₂, g, q⟩ := v
  obtain ⟨ρ, hp, hj⟩ := r
  have iffBot : ρ.AtBot ↔ σ₁.AtBot := by
    constructor
    · rintro ⟨i, p, hit⟩
      obtain ⟨c, hc, he⟩ := hp.thr' hit
      rcases Tree.bind_eq_bot he.symm with rfl | ⟨z, rfl, _⟩
      · exact ⟨i, p, hc⟩
      · exact (nr i z p hc).elim
    · rintro ⟨i, p, hit⟩
      obtain ⟨c, hc, he⟩ := hp.thr hit
      rw [show c = _ from he, Tree.bot_bind] at hc
      exact ⟨i, p, hc⟩
  cases hj with
  | mk sp _ _ _ _ => exact sp.atBot_iff.trans (or_congr_left iffBot)

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}

theorem split_move {b : Bool} (r : Reads sem E d u v) (eq : v.1 = u.1)
    (mv : (sys M sem E).move u b u') :
    ∃ v', (W3r M sem E d).joined.move v b v' ∧ Reads sem E d u' v' ∧ v'.1 = u'.1 ∧
      v'.2.1.pool = v.2.1.pool := by
  obtain ⟨K, σ₁, σ₂, g, q⟩ := v
  obtain ⟨ρ, hp, hj⟩ := r
  cases hj with
  | mk sp side _ _ ids =>
    obtain rfl := eq
    cases mv with
    | mk fit env move fit' fresh =>
      obtain ⟨_, ρ', _, _, trans, rel, join, _, same⟩ :=
        rsplit_move (M := M) hp sp side ids fit env move fit' fresh
      exact ⟨_, trans, ⟨ρ', rel, join⟩, rfl, same⟩

variable [Nominal A Y]

theorem split_step (hW : NomSepAlg.W1 A W) (r : Reads sem E d u v) (eq : v.1 = u.1)
    (nr : NoRet v.2.1) (sound : Sound M sem E u) (ht : t ∈ u.1) (st : (sys M sem E).step u u') :
    ∃ v', (W3r M sem E d).joined.step v v' ∧ Reads sem E d u' v' ∧ v'.1 = u'.1 ∧
      (t ∈ v'.2.1.pool.dom → t ∈ v.2.1.pool.dom) := by
  obtain ⟨K, σ₁, σ₂, g, q⟩ := v
  obtain ⟨ρ, hp, hj⟩ := r
  cases hj with
  | mk sp side _ _ ids =>
    obtain rfl := eq
    cases st with
    | mk fit step fresh =>
      obtain ⟨_, ρ', _, _, trans, rel, join, _, _, dom⟩ :=
        rsplit_step hW hp sp side ids fit step fresh (nr _) (fun c p hit => by
          obtain ⟨nf, hs⟩ := sound.thread (sp.pool.right hit)
          exact ⟨fun _ _ _ e => not_thrFault_step (e ▸ nf), hs⟩)
      refine ⟨_, trans, ⟨ρ', rel, join⟩, rfl, fun hm => ?_⟩
      exact (Finset.mem_union.mp (dom hm)).resolve_right
        (fun h => Finset.disjoint_left.mp fresh h (Finset.mem_union_left _ ht))

end SSA.RunCong.Bind.Proofs
