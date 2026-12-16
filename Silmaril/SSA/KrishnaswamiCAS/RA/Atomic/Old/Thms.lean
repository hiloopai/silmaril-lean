module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Old.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.Atomic.Old

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Old.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

section Old

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

/-- **A node of an action of step 1.**  The action does not fault on the machine of step 1 from the
memory of the part beside any frame, and each step leaves the frame and goes on safely, with the
cells and the tokens of the part as they were. -/
theorem aSafe_old_base {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {κ : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node ⟨.inl (.inl k), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B (b, V') mm' → Disjoint B D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ∀ D₂ : Finset 𝔸,
            D ∪ supp (𝔸 := 𝔸) mm ∪
                supp (𝔸 := 𝔸) (((b, V'), mm') : (Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) × RA.View 𝔸) × Mem 𝔸) ⊆ D₂ →
              ASafe599 semR app Q Sp D₂ V' (κ b) ((pm', p.1.2), p.2)) :
    ASafe599 semR app Q Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) p :=
  proof_aSafe_old_base hsup hV hb

/-- **The cells are a frame for an action of step 1.**  If the one action is RA-safe in step 1 from
the memory of the part, and the stage goes on safely from each exit of it, the node is RA-safe in
the stage.  The names known at an exit may be more than those of step 1: the memory has the
cells. -/
theorem aSafe_old_of_rSafeD {Fml₀ : Type} [Nominal 𝔸 Fml₀] {semR₀ : RSem 𝔸 (Mem 𝔸) Fml₀}
    {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {κ : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    {Q₀ : RPostQ 𝔸 (Mem 𝔸) Fml₀ (Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k))} {Sp₀ : RPostS 𝔸 (Mem 𝔸) Fml₀}
    {tok₀ : Tok 𝔸 Fml₀}
    (h1 : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V
      (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml₀ (Std.asigD16 𝔸)).Act) Tree.ret) (p.1.1, tok₀))
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node ⟨.inl (.inl k), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X))
    (hκ : ∀ (D₁ D₂ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (pm' : Mem 𝔸),
      D ⊆ D₁ → D₁ ⊆ D₂ → (b, V', (pm', tok₀)) ∈ Q₀ D₁ →
        ASafe599 semR app Q Sp D₂ V' (κ b) ((pm', p.1.2), p.2)) :
    ASafe599 semR app Q Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) p :=
  proof_aSafe_old_of_rSafeD h1 hsup hκ

/-- A node of an action of step 1 with nothing after it: each step leaves the frame, and the new
part is in the postcondition at the new view. -/
theorem aSafe_old_op {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {B : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → VAssn 𝔸 Fam Fml} (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B₀ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B₀ (b, V') mm' → Disjoint B₀ D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ((pm', p.1.2), p.2) ∈ B b V') :
    ASafe599 semR app (retPost B) Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) p :=
  proof_aSafe_old_op hv hV hb

/-! ## The heap actions -/

section Heap

variable {s : Finset 𝔸}

/-- **`read`.**  From `l ↦ v`: the result is `v`, and the part is as it was.  The view does not
move: it is current for the location. -/
theorem ATriple.read {l : 𝔸} {v : Val 𝔸} (hl : l ∈ s) :
    ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.read), l⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun x => vstar (vpure 𝔸 Fam Fml (x = v)) (ptsTo Fam Fml l v) :=
  ATriple.proof_read hl

/-- **`write`.**  From `l ↦ v` to `l ↦ w`: the history is the one new entry, and the new view is
current for it. -/
theorem ATriple.write {l : 𝔸} {v w : Val 𝔸} (hl : l ∈ s) (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.write), (l, w)⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun _ => ptsTo Fam Fml l w :=
  ATriple.proof_write hl hw

/-- **`alloc`.**  The new location has the one entry, and the new view is current for it. -/
theorem ATriple.alloc {v : Val 𝔸} (hv : supp (𝔸 := 𝔸) v ⊆ s) :
    ATriple semR app s (vpure 𝔸 Fam Fml True)
      (Tree.node (⟨.inl (.inl SEOpD16.alloc), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun l => ptsTo Fam Fml l v :=
  ATriple.proof_alloc hv

/-- **`free`.**  From `l ↦ v`: nothing is left. -/
theorem ATriple.free {l : 𝔸} {v : Val 𝔸} (hl : l ∈ s) :
    ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.free), l⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun _ => vpure 𝔸 Fam Fml True :=
  ATriple.proof_free hl

end Heap

end Old

section NoAtDef

variable {𝔸 : Type} {Fml X : Type}

variable {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}

theorem NoAt.root (h : NoAt c) : ¬ AtRoot c :=
  NoAt.proof_root h

/-- The subtrees of a tree with no atomic node have none. -/
theorem NoAt.sub {a : (thrSigF 𝔸 Fml (asig 𝔸)).Act}
    {κ : (thrSigF 𝔸 Fml (asig 𝔸)).R a → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (h : NoAt (Tree.node a κ)) (r : (thrSigF 𝔸 Fml (asig 𝔸)).R a) : NoAt (κ r) :=
  NoAt.proof_sub h r

theorem noAt_ret (x : X) : NoAt (Tree.ret x : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) :=
  proof_noAt_ret x

theorem noAt_bot : NoAt (⊥ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) :=
  proof_noAt_bot

/-- A node whose action is not of an atomic kind, with subtrees with no atomic node. -/
theorem noAt_node {a : (thrSigF 𝔸 Fml (asig 𝔸)).Act}
    {κ : (thrSigF 𝔸 Fml (asig 𝔸)).R a → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (ha : ∀ k : Op, a.kind ≠ .inl (.inr k)) (hκ : ∀ r, NoAt (κ r)) : NoAt (Tree.node a κ) :=
  proof_noAt_node ha hκ

/-- A node of an action of step 1. -/
theorem noAt_old {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {κ : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hκ : ∀ r, NoAt (κ r)) :
    NoAt (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) :=
  noAt_node (fun _ h => by cases h) hκ

/-- A thread node. -/
theorem noAt_thr {k : ThrKind} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hκ : ∀ r, NoAt (κ r)) :
    NoAt (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) :=
  noAt_node (fun _ h => by cases h) hκ

/-- Sequencing. -/
theorem NoAt.bind {Y : Type} {d : X → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R Y} (hc : NoAt c)
    (hd : ∀ x, NoAt (d x)) : NoAt (Tree.bind c d) :=
  NoAt.proof_bind hc hd

end NoAtDef

/-! ## (TR2) -/

section TR2

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

omit [Nominal 𝔸 X] in
/-- A tree with no atomic node is old for the family of the stage. -/
theorem NoAt.xOld {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (h : NoAt c) :
    XOld (atFam599 semR app) c :=
  NoAt.proof_xOld h

/-- One unfolding of step 1 asks its relation at the subtrees of the root only. -/
theorem _root_.SSA.RAV.RSafeDF.sub_map {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
    {MR : Machine 𝔸 (S.withView 𝔸) Mem} {semR : RSem 𝔸 Mem Fml}
    {R₀ R : RSafeRel 𝔸 S Mem Fml X} {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hF : RSafeDF MR semR R₀ Q Sp D V c p)
    (h : ∀ (a : (thrSigF 𝔸 Fml S).Act) κ, c = Tree.node a κ → ∀ r Q Sp D V p,
      R₀ Q Sp D V (κ r) p → R Q Sp D V (κ r) p) :
    RSafeDF MR semR R Q Sp D V c p :=
  _root_.SSA.RAV.RSafeDF.proof_sub_map hF h

/-- **(TR2).**  For a tree with no atomic node, RA-safety with the four clauses is RA-safety of
step 1, on the machine beside the cells.  A part may have cells: no clause of step 1 reads them. -/
theorem aSafe_iff_of_noAt {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hc : NoAt c) :
    ASafe599 semR app Q Sp D V c p ↔ RSafeD (machC 𝔸 Fam) semR Q Sp D V c p :=
  proof_aSafe_iff_of_noAt hc

end TR2

end Atomic

end RAV

end SSA
