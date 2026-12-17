module

public import Silmaril.SSA.SignatureRestriction.RunOrder.Holes.Defs

import Silmaril.Proofs.SSA.SignatureRestriction.RunOrder.Holes

/-! Safety and mutual run order at the types of all holes. -/

public section

namespace SSA.SignatureRestriction.Holes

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

/-- The image can lose names. A source support together with the typed image
is both necessary and sufficient. -/
theorem has_iff :
    Fill.HasRev (M.restrict f) sem ty s r ↔ Fill.Supports s r ∧ Fill.HasRev M sem ty s (map hf r) :=
  Proofs.has_iff hf

/-- All five open tests are preserved and reflected at the given hole types.
No stage-1 validity premise is needed. -/
theorem le_iff (hr : Fill.Supports s r) (ht : Fill.Supports s t) :
    Fill.LeR (M.restrict f) sem ty s r t ↔ Fill.LeR M sem ty s (map hf r) (map hf t) :=
  Proofs.le_iff hf hr ht

theorem equiv_iff (hr : Fill.Supports s r) (ht : Fill.Supports s t) :
    Fill.EquivR (M.restrict f) sem ty s r t ↔ Fill.EquivR M sem ty s (map hf r) (map hf t) :=
  Proofs.equiv_iff hf hr ht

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
    LeR M sem Sp D (Φ (map hf r)) (Φ (map hf t)) p :=
  Proofs.target_le hf w1 pers eqv inv hs hr ht hl ctx hm hd

end SSA.SignatureRestriction.Holes
