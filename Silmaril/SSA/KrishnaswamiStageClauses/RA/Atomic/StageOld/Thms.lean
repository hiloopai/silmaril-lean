module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOld.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOld

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOld.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

open _root_.SSA.Std (SEOpD16)

section Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}

/-- `l ↦ v` read in RA is the heap `l ↦ v` read in RA. -/
theorem mem_ptsTo_iff {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} :
    p ∈ ptsTo Fam Fml l v V ↔ p ∈ stdA Fam Fml {Heap.single l v} V :=
  proof_mem_ptsTo_iff

/-- The part with nothing is the empty heap read in RA. -/
theorem emp_mem_stdA (V : RA.View 𝔸) : (emp : APart 𝔸 Fam Fml) ∈ stdA Fam Fml {emp} V :=
  proof_emp_mem_stdA V

/-- The empty heap read in RA is the part with nothing. -/
theorem eq_emp_of_mem_stdA {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}
    (h : p ∈ stdA Fam Fml {emp} V) : p = emp :=
  proof_eq_emp_of_mem_stdA h

/-- **The actions of step 1, in the stage.**  From a memory over the precondition of the standard
specification, with no cell and no token, the action alone is RA-safe, and ends with a memory
over the postcondition.  The result of `alloc` is not a name known. -/
theorem aSafe_std (k : SEOpD16) {a : _root_.SSA.Ref.TyDen (_root_.SSA.Std.base 𝔸) (_root_.SSA.Std.sigD16.esrc k)}
    {g : _root_.SSA.Ref.TyDen (_root_.SSA.Std.base 𝔸) ((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).G} {D : Finset 𝔸} {V : RA.View 𝔸}
    {p : APart 𝔸 Fam Fml} (ha : supp (𝔸 := 𝔸) a ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hp : p ∈ stdA Fam Fml (((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).pre a g) V) :
    Protocols.ASafe semR app
      (fun _ => {y | y.2.2 ∈ stdA Fam Fml (((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).post a g y.1) y.2.1 ∧
        (k = SEOpD16.alloc → Disjoint (supp (𝔸 := 𝔸) y.1) D)})
      (fun _ => ∅) D V
      (Tree.node (⟨.inl (.inl k), a⟩ : (thrSigF 𝔸 Fml (_root_.SSA.RAV.Atomic.asig 𝔸)).Act) Tree.ret) p :=
  proof_aSafe_std k ha hV hp

end Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

/-! ## The tree of an action -/

/-- A node of an action with nothing after it, read with the ghost kinds, is the same node. -/
theorem inW_op (k : (_root_.SSA.RAV.Atomic.asig 𝔸).Kind) (a : (_root_.SSA.RAV.Atomic.asig 𝔸).Arg k) :
    inW Fam (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 T.Fml (_root_.SSA.RAV.Atomic.asig 𝔸)).Act) Tree.ret) =
      Tree.node (⟨.inl (.inl k), a⟩ : (thrSigF 𝔸 T.Fml (gsigW 𝔸 Fam)).Act) Tree.ret :=
  proof_inW_op k a

/-- The tree of an action, then `d`, is the node of the action, a tree with no ghost node,
then `d`. -/
theorem act_bind_inW (k : sig.EOp) (a : (interp 𝔸 Fam).ty (sig.esrc k)) {X : Type}
    (d : (interp 𝔸 Fam).ty (sig.etrg k) → T.Tr X) :
    Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).act k a)) d =
      Tree.bind (inW Fam (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 T.Fml (_root_.SSA.RAV.Atomic.asig 𝔸)).Act) Tree.ret))
        d :=
  proof_act_bind_inW k a d

/-! ## A step of the model beside a frame -/

/-- A view that is current for a memory is current for it with no cell. -/
theorem curC_mem {V : RA.View 𝔸} {m : Mem 𝔸} (h : Cur V m) :
    CurC V ((m, emp) : CMem 𝔸 Fam) :=
  proof_curC_mem h

/-- **A tree of the model, then a family of trees, in the relation of the stage.**  The tree has
no ghost node and is RA-safe from the part `r₁`, to `Q₁`.  The part of the thread is `r₁` and a
frame `r₂`.  What follows at a result is safe in the relation from each part of `Q₁` beside the
frame, at the view at the end, which is current for the frame. -/
theorem aPart_stepK {l : sig.LTy} {Post : Ref.PostL T l} {X : Type} [Nominal 𝔸 X]
    {c : Tree (thrSigF 𝔸 T.Fml (_root_.SSA.RAV.Atomic.asig 𝔸)).R X} {d : X → T.Tr ((interp 𝔸 Fam).lab l)}
    {Q₁ : RPostQ 𝔸 (CMem 𝔸 Fam) T.Fml X} {D : Finset 𝔸} {V : RA.View 𝔸}
    {q : LPart 𝔸 (CMem 𝔸 Fam) T.Fml} {r₁ r₂ : APart 𝔸 Fam T.Fml} {sd : Finset 𝔸}
    (hc : Protocols.ASafe ((erasure 𝔸 Fam).semUp T.sem) app Q₁ (fun _ => ∅) D V c r₁)
    (hj : Join r₁ r₂ q.1) (hcur : CurC V r₂.1) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hds : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hk : ∀ (D' : Finset 𝔸) (x : X) (V' : RA.View 𝔸) (p₁ p' : APart 𝔸 Fam T.Fml), D ⊆ D' →
      supp (𝔸 := 𝔸) x ⊆ D' → supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p₁) ∈ Q₁ D' → Join p₁ r₂ p' →
      CurC V' r₂.1 → supp (𝔸 := 𝔸) p' ⊆ D' →
      (aPart T app).safe Post D' (d x) (V', (p', q.2))) :
    (aPart T app).safe Post D (Tree.bind (inW Fam c) d) (V, q) :=
  proof_aPart_stepK hc hj hcur hqD hds hsd hk

/-! ## The clause -/

/-- **The clause of an action of step 1, for the relation of the stage.**  The part of the
precondition is a memory with no cell and no token; the action is RA-safe from it
(`aSafe_std`), beside the rest of the part of the thread.  The result of `alloc` is new. -/
theorem aPart_old (k : SEOpD16) : (aPart T app).OpAt (oldSpec 𝔸 Fam k) (k = SEOpD16.alloc) :=
  proof_aPart_old k

end RAV.Atomic

end SSA.Designated
