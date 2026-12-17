module

public import Silmaril.SSA.RunCong.Bind.Defs

/-!
# Changing the reservation at a switch

Independent extension of **Neel Krishnaswami**'s `PoolLe.of_until`
for *ssa-v2*, `notes/concurrent/refinement.md` §4.15, row 1.
-/

public section

namespace SSA.RunCong.Bind.Proofs

open Nom Pool

universe u

variable {A W F Y : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {D K : Finset A} {σ τ : Cfg A S W F Y} {q : E.Q}

theorem of_until_sub {R Sw : State S E → State S E → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (sw : ∀ u v, Sw u v → v.1 ⊆ u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2)
    (start : R (D, σ, q) (K, τ, q)) :
    (∀ ρ r, Ends M sem E D σ q ρ r → Ends M sem E K τ q ρ r) ∧
    (∀ r, Covers M sem E D σ q r → Covers M sem E K τ q r) ∧
    (∀ r, DivAt M sem E D σ q r → DivAt M sem E K τ q r) ∧
    (Infs M sem E D σ q → Infs M sem E K τ q) := by
  have transfer (u v : State S E) (hit : Sw u v) :
      (∀ ρ r, Ends M sem E u.1 u.2.1 u.2.2 ρ r → Ends M sem E v.1 v.2.1 v.2.2 ρ r) ∧
      (∀ r, Covers M sem E u.1 u.2.1 u.2.2 r → Covers M sem E v.1 v.2.1 v.2.2 r) ∧
      (∀ r, DivAt M sem E u.1 u.2.1 u.2.2 r → DivAt M sem E v.1 v.2.1 v.2.2 r) ∧
      (Infs M sem E u.1 u.2.1 u.2.2 → Infs M sem E v.1 v.2.1 v.2.2) := by
    obtain ⟨sub, same, le⟩ := sw u v hit
    obtain ⟨he, hc, hd, hi⟩ := PoolLe.of_until (M := M) (sem := sem) (E := E)
      (fewer_sim.until (fun _ _ => False))
      (fun _ _ rel => ⟨congrArg Prod.snd rel.2, fun _ => congrArg Prod.fst rel.2⟩)
      (fun _ _ bad => bad.elim) (σ := v.2.1) (q := u.2.2) ⟨sub, rfl⟩
    rw [same]
    exact ⟨fun ρ r x => he ρ r (le.ends ρ r x), fun r x => hc r (le.covers r x),
      fun r x => hd r (le.divAt r x), fun x => hi (le.infs x)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ρ r ⟨empty, L, run⟩
    rcases h.reach start run with ⟨⟨_, _, _⟩, pre, rel⟩ | ⟨a, b, pre, hit, tail⟩
    · obtain ⟨rfl, eq⟩ := hq _ _ rel
      obtain rfl := eq empty
      exact ⟨empty, _, pre⟩
    · obtain ⟨_, _, rest⟩ := (transfer a b hit).1 ρ r ⟨empty, L, tail⟩
      exact ⟨empty, _, pre.trans rest⟩
  · rintro r ⟨L, ρ, run⟩
    rcases h.reach start run with ⟨⟨_, _, _⟩, pre, rel⟩ | ⟨a, b, pre, hit, tail⟩
    · obtain rfl := (hq _ _ rel).1
      exact ⟨_, _, pre⟩
    · obtain ⟨_, _, rest⟩ := (transfer a b hit).2.1 r ⟨L, ρ, tail⟩
      exact ⟨_, _, pre.trans rest⟩
  · rintro r ⟨L, ρ, run, dv⟩
    rcases h.reach start run with ⟨⟨_, _, r'⟩, pre, rel⟩ | ⟨a, b, pre, hit, tail⟩
    · obtain rfl : r' = r := (hq _ _ rel).1
      rcases h.div rel dv with dv' | ⟨a, b, more, hit, dv'⟩
      · exact ⟨_, _, pre, dv'⟩
      · have same : a.2.2 = r' := (sw a b hit).2.1.symm.trans (sreach_env more)
        obtain ⟨_, _, rest, div⟩ := (transfer a b hit).2.2.1 a.2.2 ⟨_, _, .refl _, dv'⟩
        exact same ▸ ⟨_, _, (pre.trans more.reach).trans rest, div⟩
    · obtain ⟨_, _, rest, div⟩ := (transfer a b hit).2.2.1 r ⟨L, ρ, tail, dv⟩
      exact ⟨_, _, pre.trans rest, div⟩
  · intro inf
    rcases h.inf start inf with done | ⟨a, b, pre, hit, rest⟩
    · exact done
    · exact Sys.Inf.of_reach pre ((transfer a b hit).2.2.2 rest)

variable [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q]

theorem stuck_fewer (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (sub : K ⊆ D) (hk : Known E K σ q) {r : E.Q} (h : StuckAt M sem E D σ q r) :
    StuckAt M sem E K σ q r := by
  obtain ⟨L, ρ, run, live, dead⟩ := h
  obtain ⟨⟨_, _, _⟩, run', _, eq⟩ := fewer_sim.reach (u := (D, σ, q)) (v := (K, σ, q)) ⟨sub, rfl⟩ run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨_, _, run', live, dead_names hW hE hsem (Known.reach hW run' hk) dead⟩

end SSA.RunCong.Bind.Proofs
