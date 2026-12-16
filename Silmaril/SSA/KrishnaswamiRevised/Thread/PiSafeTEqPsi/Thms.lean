module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEqPsi.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeForget.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PiSafeTEqPsi

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeTEqPsi.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
theorem TEqRev.cut_rel (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {De : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {g w : W}
    (hteq : M.TEqRev sem (fun _ => Set.univ) (fun _ => Set.univ) De c c' p) (hj : Join p.1 g w) :
    M.RelNom (fun G e e' _ => ∃ h', EndRel sem (M.TEqRev sem) (fun _ => Set.univ)
        (fun _ => Set.univ) G e e' (h', p.2))
      (De ∪ supp g ∪ supp w) (Tree.cut c) (Tree.cut c') w :=
  TEqRev.proof_cut_rel hI hW hteq hj

/-- **`Ψ_nb` is kept by `≈_T` at the first segment.** -/
theorem keepsSeg_nbRev (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    KeepsSegRev M sem (psiNb M) gen :=
  proof_keepsSeg_nbRev hE hI hW

/-- An end of the first segment of a `π`-safe tree, for generators of which only `stop` has `π`,
is an exit or a `stop`.  So an end related to it by the relation on ends of `≈_T` is it: an end
related to an exit is that exit, and one related to a `stop` is that `stop`, which has no
continuation. -/
theorem PiSafeRev.end_eq {Ψ : M.SegPred} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    {D D₂ : Finset 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hpi : M.PiSafeRev sem Ψ gen Q Sp D c' p) {e' : Tree.End 𝔸 Fml S X} {h₂ : W}
    (hx' : M.SegEnd D (Tree.cut c') p.1 D₂ e' h₂) {e : Tree.End 𝔸 Fml S X} {G : Finset 𝔸}
    {q : Part 𝔸 W Fml}
    (hrel : EndRel sem (M.TEqRev sem) (fun _ => Set.univ) (fun _ => Set.univ) G e e' q) :
    e = e' :=
  PiSafeRev.proof_end_eq hgen hpi hx' hrel

/-- **`Ψ_ro` is kept by `≈_T` at the first segment**, for generators of which only `stop` has
`ro`.  The actions of the machine keep the frame. -/
theorem keepsSeg_roRev (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop) : KeepsSegRev M sem M.psiRo gen :=
  proof_keepsSeg_roRev hE hI hW hP hgen

/-- **`Ψ_det` is kept by `≈_T` at the first segment**, for generators of which only `stop` has
`det`.  The actions of the machine keep the frame.  An exit of the first segment of the
`det`-safe tree, beside any environment, is an end of the segment from the part, so it is an exit
or a `stop`, and an end related to it is it: the two first segments agree along frames, and trees
that agree have the same outcomes. -/
theorem keepsSeg_detRev (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop) : KeepsSegRev M sem (psiDet M) gen :=
  proof_keepsSeg_detRev hE hI hW hP hgen

/-! ## The three theorems -/

variable {Q₀ Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp₀ Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **`nb`-safety is kept by `≈_T`.** -/
theorem PiSafeRev.of_teq_nb (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂)
    (h : M.TEqRev sem Q₀ Sp₀ D c c' p) (hs : M.PiSafeRev sem (psiNb M) gen Q Sp D c' p) :
    M.PiSafeRev sem (psiNb M) gen Q Sp D c p :=
  PiSafeRev.of_teq hE hI hW hP (keepsSeg_nbRev hE hI hW) hQ hSp h hs

/-- **`ro`-safety is kept by `≈_T`**, for generators of which only `stop` has `ro`. -/
theorem PiSafeRev.of_teq_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂)
    (h : M.TEqRev sem Q₀ Sp₀ D c c' p) (hs : M.PiSafeRev sem M.psiRo gen Q Sp D c' p) :
    M.PiSafeRev sem M.psiRo gen Q Sp D c p :=
  PiSafeRev.of_teq hE hI hW hP (keepsSeg_roRev hE hI hW hP hgen) hQ hSp h hs

/-- **`det`-safety is kept by `≈_T`**, for generators of which only `stop` has `det`. -/
theorem PiSafeRev.of_teq_det (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂)
    (h : M.TEqRev sem Q₀ Sp₀ D c c' p) (hs : M.PiSafeRev sem (psiDet M) gen Q Sp D c' p) :
    M.PiSafeRev sem (psiDet M) gen Q Sp D c p :=
  PiSafeRev.of_teq hE hI hW hP (keepsSeg_detRev hE hI hW hP hgen) hQ hSp h hs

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
