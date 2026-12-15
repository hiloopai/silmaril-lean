module

public import Silmaril.SSA.Krishnaswami.Thread.TEqLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqFrameRun.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The first segment of a safe tree, from a part and a frame

A run of the first segment of a safe thread tree from `h · f` beside an environment is a run from
`h` beside the environment with `f` in each of its frames: a safe tree leaves `f` alone.  So an
agreement of two first segments at `h` is one at `h · f`.  This is the part of the frame law of
`≈_T` ((G5) (b)) that is about the first segments.

* `Env.plus E f`: the environment with `f` in each of its frames.  It makes only the moves to
  states whose frame composes with `f`, with the marks of `E`.  `Env.plus_frame`,
  `Env.Named.plus`, `Env.fits_plus`.
* `SafeD.cut_step`: a step of the first segment of a safe tree, in a frame, keeps the frame, and the
  tree after is safe.
* `SafeD.aexits_unframe`: a run of the first segment of a safe tree from `h · f` beside `E`, to an
  end, is one from `h` beside `E.plus f`.  `asys_unframe`: so is each step, each move and `⊥`: the
  system of the first segment at `h · f` beside `E` is simulated by the one at `h` beside
  `E.plus f`.  So the states that a run comes to, the states at which a run diverges
  (`SafeD.adiv_unframe`) and the infinite runs are the same.
* `AExits.plus_frame`, `asys_plus_frame`, `ADiv.plus_frame`: the same for any tree, from `h` beside
  `E.plus f` to `h · f` beside `E`.
* `EndSafe`: an end of a first segment that is not an exit is a thread node, safe with the part
  there.
* `RelHalf.cut_frame`, `RelNom.cut_frame`: agreement of the first segments of two safe trees at `h`
  is agreement at `h · f`, with the ends related at the part without `f`.  It says also that the names
  of that part are known, and that one of the two ends is safe there.

The names of the frame are known.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

/-! ## The environment with a frame -/

open Classical in
/-- The environment with `f` in each of its frames.  It makes only the moves to states whose frame
composes with `f`. -/
noncomputable def Env.plus (E : Env 𝔸 W) (f : W) : Env 𝔸 W where
  Q := E.Q
  frame q := if h : ∃ w, Join f (E.frame q) w then h.choose else emp
  move q N acc q' := E.move q N acc q' ∧ ∃ w, Join f (E.frame q') w

/-- The action on the states of `E.plus f`: that of `E`. -/
instance Env.plusAction (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (f : W) :
    MulAction (FinPerm 𝔸) (E.plus f).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) E.Q)

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-! ## Agreement of first segments, beside a frame -/

/-- An end of a first segment that is not an exit is a thread node, safe with the part there. -/
def EndSafe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (τ : Tok 𝔸 Fml) (D : Finset 𝔸) (e : Tree.End 𝔸 Fml S X) (h : W) : Prop :=
  ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr t → M.SafeD sem Q Sp D t.1 (h, τ) ∧
    ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
      (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ

end Machine

end SSA
