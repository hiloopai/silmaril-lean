module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PiSafeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeTEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X] {Z : Type u} [Nominal 𝔸 Z]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-! ## The first segment of a safe tree does not fault -/

/-- A run of the first segment of a safe tree, in a frame, with names apart from those known: it
keeps the frame, and the tree it reaches is safe with the part there. -/
theorem SafeD.reachesAv_cut (hI : M.NoInvent) {τ : Tok 𝔸 Fml} {g : W} {D₁ : Finset 𝔸}
    {T T' : Tree S.R (Tree.End 𝔸 Fml S X)} {w w' : W} (hr : M.ReachesAv D₁ T w T' w') :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W}, Tree.cut c = T → D ⊆ D₁ →
      supp w ⊆ D₁ → Supports (↑D₁ : Set 𝔸) T → M.SafeD sem Q Sp D c (h, τ) → Join h g w →
      ∃ (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (h₁ : W) (D' : Finset 𝔸), Tree.cut c₁ = T' ∧
        Join h₁ g w' ∧ M.SafeD sem Q Sp D' c₁ (h₁, τ) :=
  @SafeD.proof_reachesAv_cut 𝔸 _ _ S W _ _ _ Fml _ X _ M sem Q Sp hI τ g D₁ T T' w w' hr

/-- The first segment of a safe tree does not fault, from the part in any frame. -/
theorem SafeD.not_faults_cut (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {g w : W}
    (hs : M.SafeD sem Q Sp D c p) (hj : Join p.1 g w) : ¬ M.Faults (Tree.cut c) w :=
  SafeD.proof_not_faults_cut hE hI hs hj

/-- An end of a segment is the exit of a run from the part alone, beside the environment that does
nothing, knowing any set of names that has those known at the start and whose other names are not
names known at the end.  The tree does not fault from the part alone, and the actions of the
machine keep the frame.  Uses (W1). -/
theorem SegEnd.aexits_triv (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D D' : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h h' : W} (hx : M.SegEnd D c h D' z h') :
    ∀ {D₁ : Finset 𝔸}, Supports (↑D : Set 𝔸) c → ¬ M.Faults c h → D ⊆ D₁ →
      Disjoint (D₁ \ D) D' →
      ∃ B, B ⊆ D' ∧ M.AExits (Env.triv 𝔸 W) D₁ c h PUnit.unit B ∅ z h' PUnit.unit :=
  @SegEnd.proof_aexits_triv 𝔸 _ _ S W _ _ _ Z _ M hW hP D D' c z h h' hx

variable {R : TEqRel 𝔸 S W Fml X} {G : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- An end related to a thread node is a thread node of the same kind, with the same argument,
and the continuations are related. -/
theorem EndRel.of_node {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {e' : Tree.End 𝔸 Fml S X}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (h : EndRel sem R Q Sp G (Sum.inr t) e' p)
    (ht : t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :
    ∃ (t' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      e' = Sum.inr t' ∧ t'.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' ∧
        NodeRel sem R Q Sp G k v κ κ' p :=
  EndRel.proof_of_node h ht

/-- **The ends of the first segments of two equal trees correspond.**  Let `c ≈_T c'` at `p`,
knowing `De`.  An end of the first segment of `c` from the part, for `c` knowing `D`, whose names
are apart from the names of `De` that are not in `D`, is matched by an end of the first segment of
`c'`, for `c'` knowing `D''`, at the same part; the two ends are related.  The names that the run
of `c'` makes and that of `c` does not avoid `F`. -/
theorem TEq.segEnd (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D De D'' D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {e : Tree.End 𝔸 Fml S X} {h' : W} (hteq : M.TEq sem Q Sp De c c' p)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D'' : Set 𝔸) c') (hDe : D ⊆ De)
    (hD'' : D'' ⊆ De) (hx : M.SegEnd D (Tree.cut c) p.1 D' e h') (hdis : Disjoint (De \ D) D')
    (F : Finset 𝔸) :
    ∃ (B B' D₂ : Finset 𝔸) (e' : Tree.End 𝔸 Fml S X), B ⊆ D' ∧ Disjoint (B' \ B) F ∧
      D₂ ⊆ De ∪ B' ∧ M.SegEnd D'' (Tree.cut c') p.1 D₂ e' h' ∧
      EndRel sem (M.TEq sem) Q Sp (De ∪ (B ∪ B')) e e' (h', p.2) :=
  TEq.proof_segEnd hE hI hW hP hteq hc hc' hDe hD'' hx hdis F

/-! ## What a clause gives, knowing other names -/

section Gives

variable {G' G₂ : Finset 𝔸} {p' : Part 𝔸 W Fml} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}

/-- What the clause of a thread node gives does not depend on the names known, but for the names
it gives being apart from them: knowing `G₂`, it gives the same part, and then knows no more than
`G₂` and what it knew. -/
theorem Gives.change_le (h : Gives sem G p k v r m G' p') (hd : Disjoint G' (G₂ \ G)) :
    ∃ G₂', Gives sem G₂ p k v r m G₂' p' ∧ G₂ ⊆ G₂' ∧ G₂' ⊆ G₂ ∪ G' :=
  Gives.proof_change_le h hd

end Gives

/-- The clause of a thread node in safety, from a clause for the same node and the same part,
which has the split, and the relation on the continuation at each thing that the clause gives.
The first clause may be for other postconditions, and for another relation. -/
theorem SafeDF.of_gives {R₀ R : SafeRelD 𝔸 S W Fml X}
    {Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hF : M.SafeDF sem R₀ Q₀ Sp₀ D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hstop : k = .stop → p ∈ Sp D)
    (h : ∀ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml) (G' : Finset 𝔸) (p' : Part 𝔸 W Fml),
      Gives sem D p k v r m G' p' → R (m.post Q) (m.stop sem Sp) G' (κ r) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDF.proof_of_gives hF hstop h

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

/-- **`π`-safety is kept by `≈_T`** ((T4) (b)).  If `c ≈_T c'` at the part `p` and `c'` is
`π`-safe with `p`, then `c` is `π`-safe with `p`.  The predicate on segments is kept at the first
segment (`KeepsSeg`).  The postconditions of the `π`-safety read the names known only as a bound
on the names of the part; those of the equality are any.  The locks of the part, and of the parts
of the formulas, have precise formulas. -/
theorem PiSafe.of_teq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    (hK : KeepsSeg M sem Ψ gen) {Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂) (hL : LocksPrecise sem p)
    (h : M.TEq sem Q₀ Sp₀ D c c' p) (hs : M.PiSafe sem Ψ gen Q Sp D c' p) :
    M.PiSafe sem Ψ gen Q Sp D c p :=
  PiSafe.proof_of_teq hE hI hW hP hsemL hK hQ hSp hL h hs

end Machine

end SSA
