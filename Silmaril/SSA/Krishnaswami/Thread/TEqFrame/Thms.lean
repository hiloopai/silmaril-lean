module

public import Silmaril.SSA.Krishnaswami.Thread.TEqFrame.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqFrame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqFrame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Mode

variable {sem : Fml → Set (Part 𝔸 W Fml)} {G₁ G₁' G₂ G₂' : Finset 𝔸} {p₁ p₁' p₂ p₂' : Part 𝔸 W Fml}
  {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {r : ThrKind.Ret 𝔸 k} {m₁ m₂ : EndMode Fml}

/-- The postconditions of a continuation are determined by the node and the result. -/
theorem Gives.mode_unique (h₁ : Gives sem G₁ p₁ k v r m₁ G₁' p₁')
    (h₂ : Gives sem G₂ p₂ k v r m₂ G₂' p₂') : m₁ = m₂ :=
  Gives.proof_mode_unique h₁ h₂

end Mode

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- The clause of a thread node in safety holds for the relation "the clause gives", whatever the
continuations of the node. -/
theorem SafeDF.gives_node {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {Y : Type u}
    [Nominal 𝔸 Y] {κ₀ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R Y}
    (Q₀ : Finset 𝔸 → Set (Y × Part 𝔸 W Fml))
    (hF : M.SafeDF sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hsup : Supports (↑G : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ₀)) :
    M.SafeDF sem (GivesRel sem G p k v κ₀ Q₀) Q₀ (fun _ => Set.univ) G
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ₀) p :=
  SafeDF.proof_gives_node Q₀ hF hsup

/-- What the clause of a thread node gives from `p · f`, if the node is safe at `p`: the part that
it gives from `p`, with `f`; and for a child of a `fork`, the part that it gives from `p`. -/
theorem Gives.unframe (hW1 : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {f pf : Part 𝔸 W Fml}
    (hF : M.SafeDF sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hj : Join p f pf) (hpf : supp pf ⊆ G) (hL : LocksPrecise sem pf) {r : ThrKind.Ret 𝔸 k}
    {m : EndMode Fml} {G' : Finset 𝔸} {p'' : Part 𝔸 W Fml} (hg : Gives sem G pf k v r m G' p'') :
    ∃ p', Gives sem G p k v r m G' p' ∧
      ((m = .main ∧ Join p' f p'') ∨ ((∃ Qf, m = .child Qf) ∧ p'' = p')) ∧
      supp p'' ⊆ G' ∧ LocksPrecise sem p'' :=
  Gives.proof_unframe hW1 hsemL hF hj hpf hL hg

/-! ## The frame law -/

/-- (G5) (b), the frame: if `c ≈_T c'` at `p`, then at `p · f`, for the postconditions beside `f`.
The names of the frame are known, and the locks of `p · f` have precise formulas. -/
theorem TEq.frame (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) {f pf : Part 𝔸 W Fml}
    (h : M.TEq sem Q Sp D c c' p) (hj : Join p f pf) (hfD : supp f ⊆ D)
    (hL : LocksPrecise sem pf) :
    M.TEq sem (framePostD Q f) (frameStopD Sp f) D c c' pf :=
  TEq.proof_frame hI hW hsemL h hj hfD hL

end Machine

end SSA
