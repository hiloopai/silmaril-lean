module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.Defs

/-!
# From action support to absence of recurring contacts

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml X Y : Type u}

namespace ObserverProofs

private theorem stays_empty {α : (thrSigF 𝔸 Fml S).Act}
    (ok : α.1 ≠ .inr .fork) (r : (thrSigF 𝔸 Fml S).R α) :
    pending ∅ α r = ∅ := by
  rcases α with ⟨_ | k, v⟩
  · rfl
  cases k with
  | fork => exact (ok rfl).elim
  | join => exact Finset.erase_empty _
  | _ => rfl

theorem forkFree_joined {w : Tree (thrSigF 𝔸 Fml S).R X} (h : ForkFree w) : Joined ∅ w := by
  intro n
  induction n generalizing w with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun _ _ => rfl, ?_⟩
    rintro α κ rfl
    obtain ⟨ok, below⟩ := Machine.Acts.node h
    refine ⟨fun _ => rfl, fun r => ?_⟩
    rw [stays_empty ok r]
    exact ih (below r)

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {W Z : Type u} [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Set (X × Part 𝔸 W Fml)} {sc : Finset 𝔸}
  {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {τ : X → Z}

theorem not_recurs (h : JoinedBatches J c) : ¬ Contact.Recurs M sem J sc c τ := by
  rintro ⟨E, act, D, T, t, a, p, o, q, _, entry, _, fit, n, often⟩
  obtain ⟨m, late, joined⟩ := h a p entry n
  obtain ⟨v, _, _, _, _, _, path, _, live, out, _⟩ := often m late
  have empty := joined_out joined (fits_one_iff.mp fit) path (FMap.mem_dom_of_eq_some out)
  exact Finset.nonempty_iff_ne_empty.mp live empty

end ObserverProofs
end SSA.Pool.UniformSwap
