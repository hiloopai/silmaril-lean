module

public import Silmaril.SSA.Refinement.UniformReserve.History.Defs

/-!
# From coinductive runs to linked marked checkpoints

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Pool.PoolTraces.History

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {E : Env A W F X}

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s : Finset A × Cfg A S W F X × E.Q}

namespace Proofs

private theorem chain {α : Type*} {P : α → Prop} {R : α → α → Prop} {a : α} (h : P a)
    (next : ∀ b, P b → ∃ c, R b c ∧ P c) :
    ∃ f : ℕ → α, f 0 = a ∧ ∀ n, R (f n) (f (n + 1)) := by
  choose g hg hg' using next
  let f : ℕ → Subtype P := Nat.rec ⟨a, h⟩ fun _ v => ⟨g v v.2, hg' v v.2⟩
  exact ⟨fun n => (f n).1, rfl, fun n => hg (f n).1 (f n).2⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem inf_iff_marked : (sys M sem E).Inf s ↔ ∃ r, Marked M sem s r := by
  constructor
  · intro h
    refine chain (P := fun v : Checkpoint S E => (sys M sem E).Inf v.state) h ?_
    rintro ⟨x, v⟩ hx
    obtain ⟨y, z, hxy, hyz, hz⟩ := hx.unfold
    obtain ⟨w, hw⟩ := reach_iff.mp hxy
    cases hyz with
    | @mk D σ τ q q' B N l p hf he hm hf' hd =>
      let e : Event E := ⟨q, B, l, true, q'⟩
      exact ⟨⟨_, v ++ w ++ [e]⟩, ⟨w, _, e, hw, .mk hf ⟨he, rfl⟩ hm hf' hd, rfl⟩, hz⟩
  · rintro ⟨r, h, hr⟩
    refine ⟨fun x => ∃ n, (r n).state = x, ⟨0, congrArg Checkpoint.state h⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨w, y, e, hw, he, _⟩ := hr n
    refine ⟨y, (r (n + 1)).state, reach_iff.mpr ⟨w, hw⟩, ?_, n + 1, rfl⟩
    generalize (r (n + 1)).state = z at he ⊢
    cases he with
    | mk hf he hm hf' hd => exact .mk hf he.1 hm hf' hd

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem longer {r : ℕ → Checkpoint S E} (h : Marked M sem s r) :
    StrictMono (fun n => (r n).word.length) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨_, _, _, _, _, e⟩ := h.2 n
  rw [e, List.length_append, List.length_append, List.length_singleton]
  omega

end Proofs

end SSA.Pool.PoolTraces.History
