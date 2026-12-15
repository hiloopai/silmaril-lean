module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafe.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PiSafeLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of `π`-safety (notes/concurrent/theorems.md (L3) (e))

For a predicate on segments with `SegLaws`.

* `PiSafe.bind`: sequencing.
* `PiSafe.frame`: the frame rule.  The actions of the machine keep the frame, and the predicate on
  generators is kept by a frame.
* `PiSafe.dagger`: loops under an invariant.
-/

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

omit [Infinite 𝔸] in
/-- A support of an exit of a first segment supports the exit. -/
theorem supports_ret_of_inl {s : Set 𝔸} {x : X}
    (h : Supports s (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))) :
    Supports s (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_supports_ret_of_inl h

/-! ## Sequencing -/

/-- The thread node at an end of the first segment of `c`, with `; d` after it. -/
theorem SafeDF.bind_end {R₀ : SafeRelD 𝔸 S W Fml X} {R : SafeRelD 𝔸 S W Fml Y}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D sd : Finset 𝔸} {p : Part 𝔸 W Fml}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (e : t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ)
    (hg : ∀ a κ, t.1 = Tree.node a κ → gen a p) (hF : M.SafeDF sem R₀ Q Sp D t.1 p)
    (hmain : ∀ D' r p', D ⊆ D' → R₀ Q Sp D' (κ r) p' → R Q' Sp D' (Tree.bind (κ r) d) p')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' → R₀ (fun _ => ∅) (fun _ => sem Qf) D' (κ r) p' →
      R (fun _ => ∅) (fun _ => sem Qf) D' (Tree.bind (κ r) d) p') :
    (∀ a κ', (Tree.fs 𝔸 (Tree.bind t.1 d)).1 = Tree.node a κ' → gen a p) ∧
      M.SafeDF sem R Q' Sp D (Tree.fs 𝔸 (Tree.bind t.1 d)).1 p :=
  SafeDF.proof_bind_end hd hsd e hg hF hmain hchild

/-- Sequencing.  The second tree is `π`-safe from each part of the postcondition of the first,
whatever names the first has shown. -/
theorem PiSafe.bind (hΨ : M.SegLaws Ψ) {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.PiSafe sem Ψ gen Q Sp D c p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q D' → M.PiSafe sem Ψ gen Q' Sp D' (d x) p') :
    M.PiSafe sem Ψ gen Q' Sp D (Tree.bind c d) p :=
  PiSafe.proof_bind hΨ hd hsd hc hk

/-! ## The frame rule -/

/-- The frame rule.  The actions of the machine keep the frame, and a generator that has `π` at a
part has it beside a frame.  Uses (W1). -/
theorem PiSafe.frame (hΨ : M.SegLaws Ψ) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hgen : ∀ a (p f pf : Part 𝔸 W Fml), gen a p → Join p f pf → gen a pf)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hs : M.PiSafe sem Ψ gen Q Sp D c p) (hj : Join p f pf) :
    M.PiSafe sem Ψ gen (framePostD Q f) (frameStopD Sp f) D c pf :=
  PiSafe.proof_frame hΨ hW hP hgen hs hj

/-! ## Loops -/

/-- The rule for loops: each round is `π`-safe from each part of the invariant, for the
postcondition of the loop or the invariant again.  A child of a `fork` of a round runs the rest of
the loop; it does not return, so nothing is asked of the loop for it. -/
theorem PiSafe.dagger (hΨ : M.SegLaws Ψ) {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p) ∈ J D → M.PiSafe sem Ψ gen (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.PiSafe sem Ψ gen Q Sp D (Tree.dagger c x) p :=
  PiSafe.proof_dagger hΨ hcs hc hsc hx hm

end Machine

end SSA
