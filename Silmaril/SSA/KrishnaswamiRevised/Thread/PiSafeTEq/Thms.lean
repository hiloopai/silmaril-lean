module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeTEq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PiSafeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeTEq.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
theorem SafeDRev.reachesAv_cut (hI : M.NoInvent) {τ : Tok 𝔸 Fml} {g : W} {D₁ : Finset 𝔸}
    {T T' : Tree S.R (Tree.End 𝔸 Fml S X)} {w w' : W} (hr : M.ReachesAv D₁ T w T' w') :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W}, Tree.cut c = T → D ⊆ D₁ →
      supp w ⊆ D₁ → Supports (↑D₁ : Set 𝔸) T → M.SafeDRev sem Q Sp D c (h, τ) → Join h g w →
      ∃ (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (h₁ : W) (D' : Finset 𝔸), Tree.cut c₁ = T' ∧
        Join h₁ g w' ∧ M.SafeDRev sem Q Sp D' c₁ (h₁, τ) :=
  @SafeDRev.proof_reachesAv_cut 𝔸 _ _ S W _ _ _ Fml _ X _ M sem Q Sp hI τ g D₁ T T' w w' hr

/-- The first segment of a safe tree does not fault, from the part in any frame. -/
theorem SafeDRev.not_faults_cut (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {g w : W}
    (hs : M.SafeDRev sem Q Sp D c p) (hj : Join p.1 g w) : ¬ M.Faults (Tree.cut c) w :=
  SafeDRev.proof_not_faults_cut hE hI hs hj

variable {R : TEqRel 𝔸 S W Fml X} {G : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- **The ends of the first segments of two equal trees correspond.**  Let `c ≈_T c'` at `p`,
knowing `De`.  An end of the first segment of `c` from the part, for `c` knowing `D`, whose names
are apart from the names of `De` that are not in `D`, is matched by an end of the first segment of
`c'`, for `c'` knowing `D''`, at the same part; the two ends are related.  The names that the run
of `c'` makes and that of `c` does not avoid `F`. -/
theorem TEqRev.segEnd (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D De D'' D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {e : Tree.End 𝔸 Fml S X} {h' : W} (hteq : M.TEqRev sem Q Sp De c c' p)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D'' : Set 𝔸) c') (hDe : D ⊆ De)
    (hD'' : D'' ⊆ De) (hx : M.SegEnd D (Tree.cut c) p.1 D' e h') (hdis : Disjoint (De \ D) D')
    (F : Finset 𝔸) :
    ∃ (B B' D₂ : Finset 𝔸) (e' : Tree.End 𝔸 Fml S X), B ⊆ D' ∧ Disjoint (B' \ B) F ∧
      D₂ ⊆ De ∪ B' ∧ M.SegEnd D'' (Tree.cut c') p.1 D₂ e' h' ∧
      EndRel sem (M.TEqRev sem) Q Sp (De ∪ (B ∪ B')) e e' (h', p.2) :=
  TEqRev.proof_segEnd hE hI hW hP hteq hc hc' hDe hD'' hx hdis F

/-- The clause of a thread node in safety, from a clause for the same node and the same part,
which has the split, and the relation on the continuation at each thing that the clause gives.
The first clause may be for other postconditions, and for another relation. -/
theorem SafeDFRev.of_gives {R₀ R : SafeRelD 𝔸 S W Fml X}
    {Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hF : M.SafeDFRev sem R₀ Q₀ Sp₀ D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hstop : k = .stop → p ∈ Sp D)
    (h : ∀ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml) (G' : Finset 𝔸) (p' : Part 𝔸 W Fml),
      Gives sem D p k v r m G' p' → R (m.post Q) (m.stop sem Sp) G' (κ r) p') :
    M.SafeDFRev sem R Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDFRev.proof_of_gives hF hstop h

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

/-- **`π`-safety is kept by `≈_T`** ((T4) (b)).  If `c ≈_T c'` at the part `p` and `c'` is
`π`-safe with `p`, then `c` is `π`-safe with `p`.  The predicate on segments is kept at the first
segment (`KeepsSeg`).  The postconditions of the `π`-safety read the names known only as a bound
on the names of the part; those of the equality are any. -/
theorem PiSafeRev.of_teq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hK : KeepsSegRev M sem Ψ gen) {Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂)
    (h : M.TEqRev sem Q₀ Sp₀ D c c' p) (hs : M.PiSafeRev sem Ψ gen Q Sp D c' p) :
    M.PiSafeRev sem Ψ gen Q Sp D c p :=
  PiSafeRev.proof_of_teq hE hI hW hP hK hQ hSp h hs

end Machine

end SSA
