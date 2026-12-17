module

public import Silmaril.SSA.LoopConversion.Square.Defs

import Silmaril.Proofs.SSA.LoopConversion.Square

/-! Checks on the two sides of the round square for the SC order on runs. -/

public section
universe u
namespace SSA.LoopConversion

open Nom SepAlg Machine

variable {A W X Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {M : Machine A S W} {s : Finset A} {I : X → W → Prop} {J : Z → W → Prop}
  {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {x : X} {y : Y} {z : Z} {w v r : W}

variable {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}

/-- Exact comparison at the parameters, entry and owned part. -/
theorem below_iff (L : Bridge M sem) {f g : X → Tree S.R Y}
    (sf : FunSupports (↑s : Set A) f) (sg : FunSupports (↑s : Set A) g)
    (hf : Confined M (f x) w) (hg : Confined M (g x) w) :
    Below M sem s x w (f x) (g x) ↔
      (∀ y v, M.Exits (f x) w ∅ y v → M.Exits (g x) w ∅ y v) ∧
      (M.Diverges (f x) w → M.Diverges (g x) w) :=
  Proofs.below_iff L sf sg hf hg

/-- At least one converted entry exists. -/
theorem conversion_exit (L : Bridge M sem) (k : Conversion M s I J m) (hi : I x w) :
    ∃ z v, M.Exits (m x) w ∅ z v :=
  Proofs.conversion_exit L k hi

omit [Nominal A X] in
/-- One nominal outcome fixes both the entry and its owned part. -/
theorem unique_exit (hone : M.OneOut (m x) w) {a : Z}
    (ex : M.Exits (m x) w ∅ z v) (ex' : M.Exits (m x) w ∅ a r) :
    z = a ∧ v = r :=
  Proofs.unique_exit hone ex ex'

/-- Run the conversion before a safe stable continuation. -/
theorem prefix_safe (he : M.Equivariant) (k : Conversion M s I J m) (hi : I x w)
    {f : Z → Tree S.R Y} (act : ∀ z, Acts (StableAct M) (f z))
    (nf : ∀ z v, J z v → ¬ M.Faults (f z) v) :
    Confined M (Tree.bind (m x) f) w :=
  Proofs.prefix_safe he k hi act nf

omit [DecidableEq A] [Infinite A] in
/-- Compose two families on the same parameter set. -/
theorem support_bind {f : X → Tree S.R Z} {g : Z → Tree S.R Y}
    (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑s : Set A) g) :
    FunSupports (↑s : Set A) (fun x => Tree.bind (f x) g) :=
  Proofs.support_bind hf hg

/-- Support of the conversion on backedges. -/
theorem hat_support (k : Conversion M s I J m) :
    FunSupports (↑s : Set A) (hat (Y := Y) m) :=
  Proofs.hat_support k

/-- Running the conversion only on backedges stays confined. -/
theorem square_safe (he : M.Equivariant) (a : Body M s I c) (k : Conversion M s I J m)
    (hi : I x w) : Confined M (Tree.bind (c x) (hat m)) w :=
  Proofs.square_safe he a k hi

/-- An exit skips the conversion. -/
theorem square_done (he : M.Equivariant) (a : Body M s I c) (k : Conversion M s I J m) :
    M.Exits (Tree.bind (c x) (hat m)) w ∅ (.inl y) r ↔ M.Exits (c x) w ∅ (.inl y) r :=
  Proofs.square_done he a k

/-- A backedge changes the local representation after the round. -/
theorem square_more (he : M.Equivariant) (a : Body M s I c) (k : Conversion M s I J m) :
    M.Exits (Tree.bind (c x) (hat m)) w ∅ (.inr z) r ↔
      ∃ i u, M.Exits (c x) w ∅ (.inr i) u ∧ M.Exits (m i) u ∅ z r :=
  Proofs.square_more he a k

/-- A total backedge conversion adds no possible divergence. -/
theorem square_div (he : M.Equivariant) (a : Body M s I c) (k : Conversion M s I J m)
    (hi : I x w) : M.Diverges (Tree.bind (c x) (hat m)) w ↔ M.Diverges (c x) w :=
  Proofs.square_div he a k hi

end SSA.LoopConversion
