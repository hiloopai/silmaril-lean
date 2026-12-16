module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeForget.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomSmul.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PiSafeTEqPsi

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeTEqPsi.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `Ψ_nb`, `Ψ_ro` and `Ψ_det` are kept by `≈_T` at the first segment
(notes/concurrent/theorems.md (T4) (b))

The hypothesis `KeepsSeg` of `PiSafe.of_teq` (`Thread/PiSafeTEq.lean`), for the three predicates
on segments.

* `TEq.cut_rel`: if `c ≈_T c'` at `p`, the first segments agree along frames from the state of
  `p` in any frame, with ends related at some part.
* `keepsSeg_nb`: `Ψ_nb`.  A tree that agrees with one that is not blocked, up to a relation on the
  ends, is not blocked (`NbAt.of_relNom`): the relation on the ends is not read.
* `PiSafe.end_eq`: for generators of which only `stop` has `π`, an end of the first segment of a
  `π`-safe tree is an exit or a `stop`, and an end related to an exit is that exit, and one
  related to a `stop` is that `stop`, which has no continuation.  So an end related to it is it.
* `keepsSeg_ro`: `Ψ_ro`, for generators of which only `stop` has `ro`.  `Ψ_ro` says that the first
  segment agrees with `⊥` or with one `ret e'`, and that reads the end `e'` up to equality, not up
  to the relation on ends.  The two are the same here, by `PiSafe.end_eq`.
* `keepsSeg_det`: `Ψ_det`, for generators of which only `stop` has `det`.  `Ψ_det` counts the
  outcomes of the first segment in each frame, and an outcome has its end, so it reads the ends up
  to equality too.  Every exit of the first segment of the `det`-safe tree beside an environment
  is an end of the segment from the part (`AExits.segEnd`), so it is an exit or a `stop`, and the
  first segments agree along frames with equal ends: `AgreeNom`.  Trees that agree have the same
  outcomes (`AgreeNom.oneOut`).
* `PiSafe.of_teq_nb`, `PiSafe.of_teq_ro`, `PiSafe.of_teq_det`: **`nb`-safety, `ro`-safety and
  `det`-safety are kept by `≈_T`.**

For a first segment alone, with ends that may be other thread nodes, `Ψ_ro` and `Ψ_det` are not
kept by the relation; see the note at the end.  The generators of the calculus are such that only
`stop` has `ro` or `det` (`thrGen_ro`, `thrGen_det`, `Thread/Gen.lean`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

/-- If `c ≈_T c'` at `p`, knowing `De`, the first segments agree along frames from the state of
`p` in the frame `g`, knowing the names of the frame too; two ends are related at some part. -/
theorem TEq.cut_rel (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {De : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {g w : W}
    (hteq : M.TEq sem (fun _ => Set.univ) (fun _ => Set.univ) De c c' p) (hj : Join p.1 g w) :
    M.RelNom (fun G e e' _ => ∃ h', EndRel sem (M.TEq sem) (fun _ => Set.univ)
        (fun _ => Set.univ) G e e' (h', p.2))
      (De ∪ supp g ∪ supp w) (Tree.cut c) (Tree.cut c') w :=
  TEq.proof_cut_rel hI hW hteq hj

/-- **`Ψ_nb` is kept by `≈_T` at the first segment.** -/
theorem keepsSeg_nb (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    KeepsSeg M sem (psiNb M) gen :=
  proof_keepsSeg_nb hE hI hW

/-- An end of the first segment of a `π`-safe tree, for generators of which only `stop` has `π`,
is an exit or a `stop`.  So an end related to it by the relation on ends of `≈_T` is it: an end
related to an exit is that exit, and one related to a `stop` is that `stop`, which has no
continuation. -/
theorem PiSafe.end_eq {Ψ : M.SegPred} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    {D D₂ : Finset 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hpi : M.PiSafe sem Ψ gen Q Sp D c' p) {e' : Tree.End 𝔸 Fml S X} {h₂ : W}
    (hx' : M.SegEnd D (Tree.cut c') p.1 D₂ e' h₂) {e : Tree.End 𝔸 Fml S X} {G : Finset 𝔸}
    {q : Part 𝔸 W Fml}
    (hrel : EndRel sem (M.TEq sem) (fun _ => Set.univ) (fun _ => Set.univ) G e e' q) :
    e = e' :=
  PiSafe.proof_end_eq hgen hpi hx' hrel

/-- **`Ψ_ro` is kept by `≈_T` at the first segment**, for generators of which only `stop` has
`ro`.  The actions of the machine keep the frame. -/
theorem keepsSeg_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop) : KeepsSeg M sem M.psiRo gen :=
  proof_keepsSeg_ro hE hI hW hP hgen

/-- **`Ψ_det` is kept by `≈_T` at the first segment**, for generators of which only `stop` has
`det`.  The actions of the machine keep the frame.  An exit of the first segment of the
`det`-safe tree, beside any environment, is an end of the segment from the part, so it is an exit
or a `stop`, and an end related to it is it: the two first segments agree along frames, and trees
that agree have the same outcomes. -/
theorem keepsSeg_det (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop) : KeepsSeg M sem (psiDet M) gen :=
  proof_keepsSeg_det hE hI hW hP hgen

/-! ## The three theorems -/

variable {Q₀ Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp₀ Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **`nb`-safety is kept by `≈_T`.** -/
theorem PiSafe.of_teq_nb (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂) (hL : LocksPrecise sem p)
    (h : M.TEq sem Q₀ Sp₀ D c c' p) (hs : M.PiSafe sem (psiNb M) gen Q Sp D c' p) :
    M.PiSafe sem (psiNb M) gen Q Sp D c p :=
  PiSafe.of_teq hE hI hW hP hsemL (keepsSeg_nb hE hI hW) hQ hSp hL h hs

/-- **`ro`-safety is kept by `≈_T`**, for generators of which only `stop` has `ro`. -/
theorem PiSafe.of_teq_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂) (hL : LocksPrecise sem p)
    (h : M.TEq sem Q₀ Sp₀ D c c' p) (hs : M.PiSafe sem M.psiRo gen Q Sp D c' p) :
    M.PiSafe sem M.psiRo gen Q Sp D c p :=
  PiSafe.of_teq hE hI hW hP hsemL (keepsSeg_ro hE hI hW hP hgen) hQ hSp hL h hs

/-- **`det`-safety is kept by `≈_T`**, for generators of which only `stop` has `det`. -/
theorem PiSafe.of_teq_det (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂) (hL : LocksPrecise sem p)
    (h : M.TEq sem Q₀ Sp₀ D c c' p) (hs : M.PiSafe sem (psiDet M) gen Q Sp D c' p) :
    M.PiSafe sem (psiDet M) gen Q Sp D c p :=
  PiSafe.of_teq hE hI hW hP hsemL (keepsSeg_det hE hI hW hP hgen) hQ hSp hL h hs

/-! ## Generators with `det` or `ro` at a thread node

`Ψ_det` of a first segment says that in each frame the segment does not fault and has one
outcome: it diverges and has no exit, or it has one exit `νB. (e, w')` and does not diverge
(`OneOut`).  The outcome has the end `e`, which may be a thread node with its continuation.  Two
trees equal at the type have ends that are the same node with continuations that are equal at the
type, not the same continuation.  So for generators that give `det` to a thread node that has a
continuation, say `fork`, `c ≈_T c'` and `det`-safety of `c'` do not give `Ψ_det` of the first
segment of `c`.  Let `a` be an action with two results that leaves the state, and `κ₁ ≈_T κ₂` two
trees that are not the same, each `det`-safe: `a ▹ (fork ▹ κ₁ | fork ▹ κ₁)` is `det`-safe, its
first segment has the one end `fork ▹ κ₁`; it is equal at the type to
`a ▹ (fork ▹ κ₁ | fork ▹ κ₂)` (`TEq.bind`, `TEq.thr`), whose first segment has two ends.  That is
why the hypothesis on the generators is there, and why no thread generator of the calculus has
`det` (decision 31 of the plan; `thrGen_det`).

`PiSafe.of_teq` asks of the predicate only `KeepsSeg`.  For generators with `det` at thread nodes
that holds of a predicate that reads the outcome up to the relation on ends of `≈_T` (`EndRel`):
in each frame the segment does not fault, and it diverges and has no exit, or it does not diverge,
has an exit, and any two of its exits are at the same part and have related ends, up to a
permutation that fixes the names known and the state at the entry.  Such a predicate is not a
`SegPred`: it takes the relation on the ends, and so `π`-safety at `det` would be defined after
`≈_T`.  None of this is in Lean.
-/

end Machine

end SSA
