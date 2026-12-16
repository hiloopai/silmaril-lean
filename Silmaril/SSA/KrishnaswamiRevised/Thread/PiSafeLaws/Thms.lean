module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PiSafeLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeLaws.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {Ψ : SegPred M}
  {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-! ## Sequencing -/

/-- The thread node at an end of the first segment of `c`, with `; d` after it. -/
theorem SafeDFRev.bind_end {R₀ : SafeRelD 𝔸 S W Fml X} {R : SafeRelD 𝔸 S W Fml Y}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D sd : Finset 𝔸} {p : Part 𝔸 W Fml}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (e : t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ)
    (hg : ∀ a κ, t.1 = Tree.node a κ → gen a p) (hF : M.SafeDFRev sem R₀ Q Sp D t.1 p)
    (hmain : ∀ D' r p', D ⊆ D' → R₀ Q Sp D' (κ r) p' → R Q' Sp D' (Tree.bind (κ r) d) p')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' → R₀ (fun _ => ∅) (fun _ => sem Qf) D' (κ r) p' →
      R (fun _ => ∅) (fun _ => sem Qf) D' (Tree.bind (κ r) d) p') :
    (∀ a κ', (Tree.fs 𝔸 (Tree.bind t.1 d)).1 = Tree.node a κ' → gen a p) ∧
      M.SafeDFRev sem R Q' Sp D (Tree.fs 𝔸 (Tree.bind t.1 d)).1 p :=
  SafeDFRev.proof_bind_end hd hsd e hg hF hmain hchild

/-- Sequencing.  The second tree is `π`-safe from each part of the postcondition of the first,
whatever names the first has shown. -/
theorem PiSafeRev.bind (hΨ : M.SegLaws Ψ) {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.PiSafeRev sem Ψ gen Q Sp D c p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q D' → M.PiSafeRev sem Ψ gen Q' Sp D' (d x) p') :
    M.PiSafeRev sem Ψ gen Q' Sp D (Tree.bind c d) p :=
  PiSafeRev.proof_bind hΨ hd hsd hc hk

/-! ## The frame rule -/

/-- The frame rule.  The actions of the machine keep the frame, and a generator that has `π` at a
part has it beside a frame.  Uses (W1). -/
theorem PiSafeRev.frame (hΨ : M.SegLaws Ψ) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hgen : ∀ a (p f pf : Part 𝔸 W Fml), gen a p → Join p f pf → gen a pf)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) (hj : Join p f pf) :
    M.PiSafeRev sem Ψ gen (framePostD Q f) (frameStopD Sp f) D c pf :=
  PiSafeRev.proof_frame hΨ hW hP hgen hs hj

/-! ## Loops -/

/-- The rule for loops: each round is `π`-safe from each part of the invariant, for the
postcondition of the loop or the invariant again.  A child of a `fork` of a round runs the rest of
the loop; it does not return, so nothing is asked of the loop for it. -/
theorem PiSafeRev.dagger (hΨ : M.SegLaws Ψ) {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p) ∈ J D → M.PiSafeRev sem Ψ gen (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.PiSafeRev sem Ψ gen Q Sp D (Tree.dagger c x) p :=
  PiSafeRev.proof_dagger hΨ hcs hc hsc hx hm

end Machine

end SSA
