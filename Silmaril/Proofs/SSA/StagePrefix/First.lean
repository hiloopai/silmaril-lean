module

public import Silmaril.SSA.StagePrefix.Defs

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

namespace Proofs

variable {H : SSA.Pool.Env 𝔸 W Fml Y} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × H.Q}

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- Exactly continuation moves remove an outbox key. Pool steps may add keys. -/
theorem out_changed {σ σ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ' g') :
    σ'.out.dom ≠ σ.out.dom ↔ ∃ t z p tk, l = .cont t z p tk := by
  cases h with
  | quiet => simp
  | node => exact ⟨fun ne => (ne rfl).elim, fun ⟨_, _, _, _, eq⟩ => nomatch eq⟩
  | cont hv _ _ =>
    refine ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ he => ?_⟩
    have ht := FMap.mem_dom_iff.mpr ⟨_, hv⟩
    rw [← he] at ht
    exact Finset.notMem_erase _ _ ht

/-- Split a finite run just before the first observer collection, if there is one. -/
theorem first_reach (h : (sys M sem H).Reach u v) :
    (before M sem H).Reach u v ∨
    ∃ w acc w', (before M sem H).Reach u w ∧ (sys M sem H).move w acc w' ∧
      w'.2.1.out.dom ≠ w.2.1.out.dom ∧ (sys M sem H).Reach w' v := by
  induction h with
  | refl => exact .inl (.refl _)
  | @tail a b _ tr ih =>
    rcases ih with pre | ⟨w, acc, w', pre, m, ne, post⟩
    · rcases tr with st | ⟨acc, m⟩
      · exact .inl (pre.tail (.inl st))
      by_cases e : b.2.1.out.dom = a.2.1.out.dom
      · exact .inl (pre.tail (.inr ⟨acc, m, e⟩))
      exact .inr ⟨a, acc, b, pre, m, e, .refl _⟩
    · exact .inr ⟨w, acc, w', pre, m, ne, post.tail tr⟩

/-- Either infinitely many marked moves are possible without collection, or
a first collection leaves a suffix with infinitely many marked moves. -/
theorem first_inf (h : (sys M sem H).Inf u) :
    (before M sem H).Inf u ∨
    ∃ w acc w', (before M sem H).Reach u w ∧ (sys M sem H).move w acc w' ∧
      w'.2.1.out.dom ≠ w.2.1.out.dom ∧ (sys M sem H).Inf w' := by
  by_cases hit : ∃ w acc w', (before M sem H).Reach u w ∧ (sys M sem H).move w acc w' ∧
      w'.2.1.out.dom ≠ w.2.1.out.dom ∧ (sys M sem H).Inf w'
  · exact .inr hit
  left
  refine ⟨fun s => (before M sem H).Reach u s ∧ (sys M sem H).Inf s, ⟨.refl _, h⟩, ?_⟩
  rintro s ⟨pre, hi⟩
  obtain ⟨a, b, ha, hm, hb⟩ := hi.unfold
  rcases first_reach ha with keep | ⟨w, acc, w', hw, m, ne, post⟩
  · have eq : b.2.1.out.dom = a.2.1.out.dom := by
      by_contra ne
      exact hit ⟨a, true, b, pre.trans keep, hm, ne, hb⟩
    exact ⟨a, b, keep, ⟨hm, eq⟩, (pre.trans keep).tail (.inr ⟨true, hm, eq⟩), hb⟩
  · exact (hit ⟨w, acc, w', pre.trans hw, m, ne, .of_reach (post.tail (.inr ⟨true, hm⟩)) hb⟩).elim

/-- Forget the restriction on observer moves. -/
theorem before_sim : Sys.Sim (before M sem H) (sys M sem H) Eq := by
  exact ⟨fun _ _ v e h => ⟨v, e ▸ h, rfl⟩,
    fun _ _ b v e h => ⟨b, v, e ▸ h.1, id, rfl⟩,
    fun _ _ e h => e ▸ h⟩

end Proofs

end SSA.Pool.StagePrefix
