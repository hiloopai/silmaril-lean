module

public import Silmaril.SSA.SignatureRestriction.Institution.Defs
import Silmaril.Proofs.SSA.SignatureRestriction.Institution

/-! Identity and composition on the machines, trees and corridors. -/

public section

namespace SSA.SignatureRestriction

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

open Silmaril.Logic.Institution CategoryTheory

variable {V : ActSig.{u}} [∀ k, Nominal 𝔸 (V.Arg k)] [∀ k, Nominal 𝔸 (V.Ret k)]
  {g : ActSig.Hom 𝔸 U V} (hg : g.RetBij)

theorem restrict_id (m : Machine 𝔸 S W) : m.restrict (identity 𝔸 S) = m :=
  Proofs.restrict_id m

theorem restrict_comp (m : Machine 𝔸 V W) :
    m.restrict (compose f g) = (m.restrict g).restrict f :=
  Proofs.restrict_comp m

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X] in
theorem relabel_id (c : Tree (thrSigF 𝔸 F S).R X) :
    Tree.relabel (identity 𝔸 S) identityReplies c = c :=
  Proofs.relabel_id c

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X] in
theorem relabel_comp (c : Tree (thrSigF 𝔸 F S).R X) :
    Tree.relabel (compose f g) (composeReplies hf hg) c =
      Tree.relabel g hg (Tree.relabel f hf c) :=
  Proofs.relabel_comp hf hg c

theorem corridor_id : corridor identityReplies = 𝟙 (room X S sem) :=
  Proofs.corridor_id

theorem corridor_comp :
    corridor (X := X) (sem := sem) (composeReplies hf hg) = corridor hf ≫ corridor hg :=
  Proofs.corridor_comp hf hg

end SSA.SignatureRestriction
