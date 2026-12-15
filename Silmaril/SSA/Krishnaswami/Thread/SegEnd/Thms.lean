module

public import Silmaril.SSA.Krishnaswami.Thread.SegEnd.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.SegEnd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SegEnd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- The one end of `ret z`. -/
theorem SegEnd.of_ret {D D' : Finset 𝔸} {z z' : Z} {h h' : W}
    (hx : M.SegEnd D (Tree.ret z) h D' z' h') : z' = z ∧ h' = h ∧ D' = D :=
  SegEnd.proof_of_ret hx

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- `⊥` has no end. -/
theorem SegEnd.not_bot {D D' : Finset 𝔸} {z : Z} {h h' : W} :
    ¬ M.SegEnd D (⊥ : Tree S.R Z) h D' z h' :=
  SegEnd.proof_not_bot

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- The names known grow. -/
theorem SegEnd.subset {D D' : Finset 𝔸} {c : Tree S.R Z} {z : Z} {h h' : W}
    (hx : M.SegEnd D c h D' z h') : D ⊆ D' :=
  SegEnd.proof_subset hx

/-- The names known at an end support it. -/
theorem SegEnd.supports {D D' : Finset 𝔸} {c : Tree S.R Z} {z : Z} {h h' : W}
    (hx : M.SegEnd D c h D' z h') (hs : Supports (↑D : Set 𝔸) c) :
    Supports (↑D' : Set 𝔸) (Tree.ret z : Tree S.R Z) :=
  SegEnd.proof_supports hx hs

/-! ## Sequencing -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- An end of `c`, and then an end of `k` there, is an end of `c ; k`. -/
theorem SegEnd.bind {D D₁ D' : Finset 𝔸} {c : Tree S.R X} {k : X → Tree S.R Y} {x : X} {y : Y}
    {h h₁ h' : W} (h1 : M.SegEnd D c h D₁ x h₁) (h2 : M.SegEnd D₁ (k x) h₁ D' y h') :
    M.SegEnd D (Tree.bind c k) h D' y h' :=
  SegEnd.proof_bind h1 h2

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- An end of `c ; k` is an end of `c`, and then an end of `k` there. -/
theorem SegEnd.of_bind {D D' : Finset 𝔸} {c : Tree S.R X} {k : X → Tree S.R Y} {y : Y}
    {h h' : W} (hx : M.SegEnd D (Tree.bind c k) h D' y h') :
    ∃ D₁ x h₁, M.SegEnd D c h D₁ x h₁ ∧ M.SegEnd D₁ (k x) h₁ D' y h' :=
  SegEnd.proof_of_bind hx

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- Rounds that do nothing, before others. -/
theorem Rounds.of_silent {f : X → Tree S.R (Y ⊕ X)} {D D' : Finset 𝔸} {x x' : X} {y : Y}
    {h h' : W} (hs : Tree.Silent f x x') (hr : M.Rounds f D x' h D' y h') :
    M.Rounds f D x h D' y h' :=
  Rounds.proof_of_silent hs hr

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- An end of `t ; [ret, f†]` is an end of `t` that leaves the loop, or an end of `t` that
enters it and then rounds of the loop. -/
theorem SegEnd.of_dagger_bind {f : X → Tree S.R (Y ⊕ X)} {D D' : Finset 𝔸}
    {t : Tree S.R (Y ⊕ X)} {y : Y} {h h' : W}
    (hx : M.SegEnd D (Tree.bind t (Sum.elim Tree.ret (Tree.dagger f))) h D' y h') :
    M.SegEnd D t h D' (Sum.inl y) h' ∨
      ∃ D₁ x₁ h₁, M.SegEnd D t h D₁ (Sum.inr x₁) h₁ ∧ M.Rounds f D₁ x₁ h₁ D' y h' :=
  SegEnd.proof_of_dagger_bind hx

/-! ## A frame -/

/-- Every action of a tree is an action. -/
theorem acts_true (c : Tree S.R Z) : Acts (fun _ : S.Act => True) c :=
  proof_acts_true c

/-- An end from `h · f` is an end from `h`, beside `f`.  The tree does not fault from `h` alone,
and the actions of the machine keep the frame.  Uses (W1). -/
theorem SegEnd.unframe (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D D' : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h f hf hf' : W} (hs : Supports (↑D : Set 𝔸) c)
    (hnf : ¬ M.Faults c h) (hj : Join h f hf) (hx : M.SegEnd D c hf D' z hf') :
    ∃ h', Join h' f hf' ∧ M.SegEnd D c h D' z h' :=
  SegEnd.proof_unframe hW hP hs hnf hj hx

/-- A run in one frame whose names avoid the names known and those shown is an end, for a tree
that does not fault from its part alone, in a machine whose actions keep the frame.  With
`Exits.avoiding`, each outcome of a run in one frame is an end, up to its names. -/
theorem ExitsAv.segEnd (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h g w w' : W} {B : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hnf : ¬ M.Faults c h) (hj : Join h g w) (hx : M.ExitsAv D c w B z w') :
    ∃ D' h', M.SegEnd D c h D' z h' ∧ Join h' g w' :=
  ExitsAv.proof_segEnd hW hP hs hnf hj hx

/-! ## The ends of a first segment -/

variable {Fml : Type u} [Nominal 𝔸 Fml]

/-- An end of a first segment that is not an exit is a thread node. -/
theorem SegEnd.thr_of_cut {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {h h' : W} (hs : Supports (↑D : Set 𝔸) c)
    (hx : M.SegEnd D (Tree.cut c) h D' (Sum.inr t) h') :
    ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
      (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ :=
  SegEnd.proof_thr_of_cut hs hx

end Machine

end SSA
