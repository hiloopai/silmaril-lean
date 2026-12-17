module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs

/-!
# Iterating late contacts and ruling them out by well-founded induction

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Descendants

namespace Proofs

variable {v : A × Part 𝔸 W Fml} {P : Finset 𝔸 → A × Part 𝔸 W Fml → Prop}

theorem founded (h : ∀ a, After M sem sd c v a → ∀ (ctx : Trial M sem sd c a) n,
    ∃ m ≥ n, ∀ w, ctx.hit τ m w → Founded M sem sd c τ w) : Founded M sem sd c τ v := by
  classical
  have go : ∀ a (ctx : Trial M sem sd c a) n, ∃ d, After M sem sd c v a →
      ∀ w, ctx.hit τ (n + d) w → Founded M sem sd c τ w := by
    intro a ctx n
    by_cases r : After M sem sd c v a
    · obtain ⟨m, le, win⟩ := h a r ctx n
      exact ⟨m - n, fun _ => by rwa [Nat.add_sub_of_le le]⟩
    · exact ⟨0, fun e => (r e).elim⟩
  choose d hd using go
  exact .intro v d (fun a r ctx n => hd a ctx n r)

variable (B : A × Part 𝔸 W Fml → Prop)
  (bad : B v)
  (step : ∀ x, B x → ∃ a, After M sem sd c x a ∧ ∃ (ctx : Trial M sem sd c a) (n : ℕ),
    ∀ m ≥ n, ∃ w, ctx.hit τ m w ∧ P ctx.names w ∧ B w)

include bad step in
theorem not_founded : ¬ Founded M sem sd c τ v := by
  intro ok
  induction ok with
  | intro x delay _ ih =>
    obtain ⟨a, path, ctx, n, all⟩ := step x bad
    obtain ⟨w, hit, _, more⟩ := all (n + delay a ctx n) (Nat.le_add_right _ _)
    exact ih a path ctx n w hit more

include bad step in
theorem chain : ∃ x a m ctx, Chain M sem sd c τ P v x a m ctx ∧ ∀ i, B (x i) := by
  classical
  let Bad := {w // B w}
  have next : ∀ (i : ℕ) (x : Bad), ∃ (a : A × Part 𝔸 W Fml) (m : ℕ) (ctx : Trial M sem sd c a) (y : Bad),
      After M sem sd c x.val a ∧ i < m ∧ (ctx.hit τ m y.val ∧ P ctx.names y.val) ∧
      ∀ k ≥ m, ∃ z, ctx.hit τ k z ∧ P ctx.names z := by
    intro i x
    obtain ⟨a, r, ctx, n, all⟩ := step x.val x.property
    obtain ⟨y, hit, ev, hy⟩ := all (n + i + 1) (by omega)
    refine ⟨a, _, ctx, ⟨y, hy⟩, r, by omega, ⟨hit, ev⟩, fun k le => ?_⟩
    obtain ⟨z, hit, ev, _⟩ := all k (by omega)
    exact ⟨z, hit, ev⟩
  choose a m ctx y reach grows live all using next
  let f : ℕ → Bad := Nat.rec ⟨v, bad⟩ y
  exact ⟨fun i => (f i).val, fun i => a i (f i), fun i => m i (f i), fun i => ctx i (f i),
    ⟨rfl, fun i => reach i (f i), fun i => live i (f i), fun i => grows i (f i), fun i => all i (f i)⟩,
    fun i => (f i).property⟩

end Proofs
end Descendants
end SSA.Pool.UniformSwap.Contact
