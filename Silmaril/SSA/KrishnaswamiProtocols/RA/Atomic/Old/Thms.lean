module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Old.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.Old

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Old.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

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
theorem Protocols.aSafe_old_base {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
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
              Protocols.ASafe semR app Q Sp D₂ V' (κ b) ((pm', p.1.2), p.2)) :
    Protocols.ASafe semR app Q Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) p :=
  Protocols.proof_aSafe_old_base hsup hV hb

/-- **The cells are a frame for an action of step 1.**  If the one action is RA-safe in step 1 from
the memory of the part, and the stage goes on safely from each exit of it, the node is RA-safe in
the stage.  The names known at an exit may be more than those of step 1: the memory has the
cells. -/
theorem Protocols.aSafe_old_of_rSafeD {Fml₀ : Type} [Nominal 𝔸 Fml₀] {semR₀ : RSem 𝔸 (Mem 𝔸) Fml₀}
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
        Protocols.ASafe semR app Q Sp D₂ V' (κ b) ((pm', p.1.2), p.2)) :
    Protocols.ASafe semR app Q Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) p :=
  Protocols.proof_aSafe_old_of_rSafeD h1 hsup hκ

/-- A node of an action of step 1 with nothing after it: each step leaves the frame, and the new
part is in the postcondition at the new view. -/
theorem Protocols.aSafe_old_op {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {B : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → VAssn 𝔸 Fam Fml} (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B₀ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B₀ (b, V') mm' → Disjoint B₀ D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ((pm', p.1.2), p.2) ∈ B b V') :
    Protocols.ASafe semR app (retPost B) Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) p :=
  Protocols.proof_aSafe_old_op hv hV hb

/-! ## The heap actions -/

section Heap

variable {s : Finset 𝔸}

/-- **`read`.**  From `l ↦ v`: the result is `v`, and the part is as it was.  The view does not
move: it is current for the location. -/
theorem Protocols.ATriple.read {l : 𝔸} {v : Val 𝔸} (hl : l ∈ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.read), l⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun x => vstar (vpure 𝔸 Fam Fml (x = v)) (ptsTo Fam Fml l v) :=
  Protocols.ATriple.proof_read hl

/-- **`write`.**  From `l ↦ v` to `l ↦ w`: the history is the one new entry, and the new view is
current for it. -/
theorem Protocols.ATriple.write {l : 𝔸} {v w : Val 𝔸} (hl : l ∈ s) (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.write), (l, w)⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun _ => ptsTo Fam Fml l w :=
  Protocols.ATriple.proof_write hl hw

/-- **`alloc`.**  The new location has the one entry, and the new view is current for it. -/
theorem Protocols.ATriple.alloc {v : Val 𝔸} (hv : supp (𝔸 := 𝔸) v ⊆ s) :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True)
      (Tree.node (⟨.inl (.inl SEOpD16.alloc), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun l => ptsTo Fam Fml l v :=
  Protocols.ATriple.proof_alloc hv

/-- **`free`.**  From `l ↦ v`: nothing is left. -/
theorem Protocols.ATriple.free {l : 𝔸} {v : Val 𝔸} (hl : l ∈ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml l v)
      (Tree.node (⟨.inl (.inl SEOpD16.free), l⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun _ => vpure 𝔸 Fam Fml True :=
  Protocols.ATriple.proof_free hl

end Heap

end Old

/-! ## (TR2) -/

section TR2

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

omit [Nominal 𝔸 X] in
/-- A tree with no atomic node is old for the family of the stage. -/
theorem NoAt.xOld_protocol {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (h : NoAt c) :
    XOld (Protocols.atFam semR app) c :=
  NoAt.proof_xOld_protocol h

/-- **(TR2).**  For a tree with no atomic node, RA-safety with the four clauses is RA-safety of
step 1, on the machine beside the cells.  A part may have cells: no clause of step 1 reads them. -/
theorem Protocols.aSafe_iff_of_noAt {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} (hc : NoAt c) :
    Protocols.ASafe semR app Q Sp D V c p ↔ RSafeD (machC 𝔸 Fam) semR Q Sp D V c p :=
  Protocols.proof_aSafe_iff_of_noAt hc

end TR2

end Atomic

end RAV

end SSA
