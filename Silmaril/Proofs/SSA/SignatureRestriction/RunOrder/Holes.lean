module

public import Silmaril.SSA.SignatureRestriction.RunOrder.Holes.Defs

/-! Safety and mutual run order at the types of all holes. -/

public section

namespace SSA.SignatureRestriction.Holes.Proofs

open Nom Pool
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
  {S U H : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 U W} {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {sem : F → Set (Part 𝔸 W F)} {ty : HoleTy 𝔸 W F H} {s : Finset 𝔸} {r t : Fill 𝔸 S F H}

private theorem root (hr : Fill.Supports s r) {k : H.Kind} {a : H.Arg k} {D : Finset 𝔸}
    (hs : s ⊆ D) (ha : supp a ⊆ D) : Supports (↑D : Set 𝔸) (r k a) :=
  ((hr k).apply a).mono (Finset.coe_subset.mpr (Finset.union_subset hs ha))

/-- The image can lose names. A source support together with the typed image
is both necessary and sufficient. -/
theorem has_iff :
    Fill.HasRev (M.restrict f) sem ty s r ↔ Fill.Supports s r ∧ Fill.HasRev M sem ty s (map hf r) := by
  constructor
  · intro h
    exact ⟨h.1, supports hf h.1, fun k a D p hs ha hp hm => safe hf (h.2 k a D p hs ha hp hm)⟩
  · rintro ⟨hr, ht⟩
    exact ⟨hr, fun k a D p hs ha hp hm => safe_back hf (root hr hs ha) (ht.2 k a D p hs ha hp hm)⟩

/-- All five open tests are preserved and reflected at the given hole types.
No stage-1 validity premise is needed. -/
theorem le_iff (hr : Fill.Supports s r) (ht : Fill.Supports s t) :
    Fill.LeR (M.restrict f) sem ty s r t ↔ Fill.LeR M sem ty s (map hf r) (map hf t) := by
  constructor
  · intro h k a D p hs ha hp hm
    exact ((leR_iff hf).mp (h k a D p hs ha hp hm)).2.2
  · intro h k a D p hs ha hp hm
    exact (leR_iff hf).mpr ⟨root hr hs ha, root ht hs ha, h k a D p hs ha hp hm⟩

theorem equiv_iff (hr : Fill.Supports s r) (ht : Fill.Supports s t) :
    Fill.EquivR (M.restrict f) sem ty s r t ↔ Fill.EquivR M sem ty s (map hf r) (map hf t) := by
  simp only [Fill.EquivR, EquivRet, EquivR, forall_and]
  exact and_congr (le_iff hf hr ht) (le_iff hf ht hr)

/-- Substitute the images in any safe target context, even one using operations
outside the image. The open comparison allows threads to stop and needs no I0. -/
theorem target_le (w1 : NomSepAlg.W1 𝔸 W) (pers : ∀ a, M.PersAct a)
    (eqv : M.Equivariant) (inv : M.NoInvent)
    (hs : ∀ (π : FinPerm 𝔸) (φ : F) (p : Part 𝔸 W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev (M.restrict f) sem ty s r) (ht : Fill.HasRev (M.restrict f) sem ty s t)
    (hl : Fill.LeR (M.restrict f) sem ty s r t)
    {X : Type u} [Nominal 𝔸 X] {Φ : Fill 𝔸 U F H → Tree (thrSigF 𝔸 F U).R X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}
    {D : Finset 𝔸} {p : Part 𝔸 W F} (ctx : HoledRev M sem ty Φ Q Sp D p)
    (hm : Monotone Sp) (hd : s ⊆ D) :
    LeR M sem Sp D (Φ (map hf r)) (Φ (map hf t)) p := by
  exact ctx.leR w1 pers eqv inv hs (fun _ _ h => hm h)
    ((has_iff hf).mp hr).2 ((has_iff hf).mp ht).2 ((le_iff hf hr.1 ht.1).mp hl) hd

end SSA.SignatureRestriction.Holes.Proofs
