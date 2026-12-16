module

public import Silmaril.SSA.ImplementationMaps.Pullback.Defs

import Silmaril.Proofs.SSA.ImplementationMaps.Pullback

/-! Action outcomes and the nominal laws of Krishnaswami's §7.2 pullback. -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] {M : Machine 𝔸 T W} {N : Machine 𝔸 S W}
  {C : Code S T} {c : Tree T.R X} {w : W}

theorem collapse_some {O : Set (Res 𝔸 (X × W))} :
    collapse M c w = some O ↔ Accepts M c w ∧ O = {o | M.ExitsTo c w o} :=
  Proofs.collapse_some

theorem collapse_none : collapse M c w = none ↔
    M.Faults c w ∨ M.Diverges c w ∨ ∀ o, ¬ M.ExitsTo c w o :=
  Proofs.collapse_none

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem pull_nonempty {a : S.Act} {O} (h : (pull M C).step a w = some O) : O.Nonempty :=
  Proofs.pull_nonempty h

theorem natural_support (h : Natural (𝔸 := 𝔸) C) (a : S.Act) :
    Supports (↑(supp (𝔸 := 𝔸) a) : Set 𝔸) (C a) :=
  Proofs.natural_support h a

theorem pull_noInvent (h : Natural (𝔸 := 𝔸) C) (hi : M.NoInvent) : (pull M C).NoInvent :=
  Proofs.pull_noInvent h hi

theorem collapse_smul (he : M.Equivariant) (π : FinPerm 𝔸) (c : Tree T.R X) (w : W) :
    collapse M (π • c) (π • w) = (collapse M c w).map fun O => (π • ·) '' O :=
  Proofs.collapse_smul he π c w

theorem pull_equivariant (h : Natural (𝔸 := 𝔸) C) (he : M.Equivariant) :
    (pull M C).Equivariant :=
  Proofs.pull_equivariant h he

theorem out_iff {d : Tree S.R X} (hn : ¬ N.Faults d w) :
    N.out d w = M.out c w ↔ ¬ M.Faults c w ∧
      (∀ o, N.ExitsTo d w o ↔ M.ExitsTo c w o) ∧ (N.Diverges d w ↔ M.Diverges c w) :=
  Proofs.out_iff hn

theorem pull_op (a : S.Act) : Preserves M (pull M C) (Tree.op a) (C a) :=
  Proofs.pull_op a

theorem collapse_op {a : T.Act} {O} (h : M.step a w = some O) (hn : O.Nonempty) :
    collapse M (Tree.op a) w = some O :=
  Proofs.collapse_op h hn

theorem collapse_return (x : X) (w : W) :
    collapse M (Tree.ret x) w = some {Res.mk ∅ (x, w)} :=
  Proofs.collapse_return x w

variable {Sg : Sig} {I : Model 𝔸 Sg W}

theorem code_natural (F : Syntax I) : Natural (𝔸 := 𝔸) F.code :=
  Proofs.code_natural F

end SSA.Ref.ImplementationMaps
