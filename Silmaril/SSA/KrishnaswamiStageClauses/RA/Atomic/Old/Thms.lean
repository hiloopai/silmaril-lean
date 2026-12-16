module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Old.Thms
public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Triple.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageClauses.RA.Atomic.Old

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Old.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA


open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.Protocols

open _root_.SSA.Std (SEOpD16)

section Old

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

/-- A node of an action of step 1 with nothing after it: each step leaves the frame, and the
result, the new view and the new part are in the postcondition, whatever names are known.  The
step may use that its new names are not names known. -/
theorem aSafe_old_opQ {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml (Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k))}
    (hv : supp (𝔸 := 𝔸) v ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B₀ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B₀ (b, V') mm' → Disjoint B₀ D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ∀ D₂, (b, V', ((pm', p.1.2), p.2)) ∈ Q D₂) :
    ASafe semR app Q Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) p :=
  proof_aSafe_old_opQ hv hV hb

/-- A node of an action of step 1 with nothing after it: each step leaves the frame, and the new
part is in the postcondition at the new view. -/
theorem aSafe_old_op_of_opQ {k : SEOpD16} {v : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)}
    {B : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) → VAssn 𝔸 Fam Fml} (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hb : ∀ gm mm : Mem 𝔸, Join p.1.1 gm mm →
      (RAV.mach 𝔸).step ⟨k, (v, V)⟩ mm ≠ none ∧
        ∀ (B₀ : Finset 𝔸) (b : Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k)) (V' : RA.View 𝔸) (mm' : Mem 𝔸),
          (RAV.mach 𝔸).ActStep ⟨k, (v, V)⟩ mm B₀ (b, V') mm' → Disjoint B₀ D →
          ∃ pm' : Mem 𝔸, Join pm' gm mm' ∧ ((pm', p.1.2), p.2) ∈ B b V') :
    ASafe semR app (retPost B) Sp D V
      (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) p :=
  proof_aSafe_old_op_of_opQ hv hV hb

/-! ## The heap actions -/

section Heap

variable {s : Finset 𝔸}

/-- **`alloc`, with what the step knows of the new location.**  The new location has the one
entry, the new view is current for it, and the location is not a name known. -/
theorem aSafe_alloc {v : Val 𝔸} (hv : supp (𝔸 := 𝔸) v ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    ASafe semR app (fun _ => {y | y.2.2 ∈ ptsTo Fam Fml y.1 v y.2.1 ∧ y.1 ∉ D}) Sp D V
      (Tree.node (⟨.inl (.inl SEOpD16.alloc), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret) emp :=
  proof_aSafe_alloc hv hV

/-- **`alloc`.**  The new location has the one entry, and the new view is current for it. -/
theorem ATriple.alloc_of_fresh {v : Val 𝔸} (hv : supp (𝔸 := 𝔸) v ⊆ s) :
    ATriple semR app s (vpure 𝔸 Fam Fml True)
      (Tree.node (⟨.inl (.inl SEOpD16.alloc), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun l => ptsTo Fam Fml l v := by
  rintro D V p hs hV ⟨-, rfl⟩
  exact RSafeX.conseq (aSafe_alloc (hv.trans hs) hV) (fun _ _ h => h.1) fun _ => subset_rfl

/-- **`flip`.**  Nothing is read, and nothing changes. -/
theorem ATriple.flip {u : PUnit} :
    ATriple semR app s (vpure 𝔸 Fam Fml True)
      (Tree.node (⟨.inl (.inl SEOpD16.flip), u⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) Tree.ret)
      fun _ => vpure 𝔸 Fam Fml True :=
  ATriple.proof_flip

end Heap

end Old

end Atomic.Protocols

end RAV

end SSA
