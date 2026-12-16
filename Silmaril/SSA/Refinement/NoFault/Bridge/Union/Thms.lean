module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms
import Silmaril.Proofs.SSA.Refinement.NoFault.Bridge.Union

/-!
# Union of units in an open pool

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§§1.6, 3.3 and `notes/concurrent/refinement.md` §4.12 (O1), revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`.

Independent proof of the union rule. The single-transition projection
adapts Krishnaswami's `split_sim` and `BStep.ids` in `SC/Thread/PoolBeside.lean`.
A fresh child belongs to the side of the thread that took the step.
-/

public section

universe u

namespace SSA.Refinement.NoFault

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : A → Finset A → Set (X × Part A W F)}
  {E : Pool.Env A W F X} {q : E.Q} {D : Finset A} {σ σ₁ σ₂ : Cfg A S W F X}
  {g₁ g₂ : Part A W F} {u u' : Finset A × Cfg A S W F X × E.Q}
  {v : Finset A × Cfg A S W F X × (Cfg A S W F X × Part A W F × E.Q)}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Reverse the roles of the two units. The shared table follows the primary unit. -/
theorem swap_split (h : Split σ σ₁ σ₂) :
    Split σ (σ₂.withTbl σ.toTbl) (σ₁.withTbl Tbl.nil) :=
  BridgeProofs.swap h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The official local fault belongs to one of the two units. Fit is unnecessary. -/
theorem lFault_split (h : Split σ σ₁ σ₂) :
    LFault M sem D σ ↔ LFault M sem D σ₁ ∨ LFault M sem D σ₂ :=
  BridgeProofs.split_fault h

omit [Nominal A X] in
/-- Restrict the invariant to a component with the rest in the environment.
The merged run can know fewer names, hence the monotone result posts. -/
theorem FreeQ.beside (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hq : ∀ i, Monotone (Q i)) (f : E.Q → Prop) (hj : JRel sem E u v)
    (h : FreeQ M sem Q E u) : FreeQ M sem Q (E.beside M sem f) v :=
  BridgeProofs.beside hw hm hq f hj h

omit [Nominal A X] in
/-- O1 for the siblings of a selected thread, by merging runs. -/
theorem Free.beside (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (f : E.Q → Prop) (hj : JRel sem E u v) (h : Free M sem E u) :
    Free M sem (E.beside M sem f) v :=
  (FreeQ.beside hw hm (fun _ => monotone_const) f hj (freeQ_univ.mpr h)).free

variable [MulAction (FinPerm A) E.Q] {f : E.Q → Prop}

/-- Project one transition with no fault **now**. The successor can fault. -/
theorem split_transition (hw : NomSepAlg.W1 A W) (hk : Known E u.1 u.2.1 u.2.2)
    (hf : ¬ LFault M sem u.1 u.2.1) (hj : JRel sem E u v) (eq : u.1 = v.1)
    (tr : (sys M sem E).tr u u') :
    ∃ v', (W3 M sem E).joined.tr v v' ∧ JRel sem E u' v' ∧ u'.1 = v'.1 :=
  BridgeProofs.split_transition hw hk hf hj eq tr

/-- A sufficient cover by arbitrary units. For each id choose a split
whose sibling excludes that id and whose primary unit satisfies the post. -/
theorem FreeQ.of_cover (hw : NomSepAlg.W1 A W) (hk : Known E u.1 u.2.1 u.2.2)
    (hc : ∀ i : A, ∃ v, JRel sem E u v ∧ u.1 = v.1 ∧
      i ∉ v.2.2.1.pool.dom ∪ v.2.2.1.out.dom ∧ FreeQ M sem Q (E.beside M sem f) v) :
    FreeQ M sem Q E u :=
  BridgeProofs.of_cover hw hk hc

/-- O1 union. Both primary units use the actual table and the actual sibling
as part of the observer. No monotonicity or action law is needed. -/
theorem FreeQ.union (hw : NomSepAlg.W1 A W) (hk : Known E D σ q) (hf : Fits sem σ (E.part q))
    (sp : Split σ σ₁ σ₂) (l : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (r : BigJoin ((σ₁.withTbl Tbl.nil).part (E.part q)) (σ₁.withTbl Tbl.nil).slots g₂)
    (hl : FreeQ M sem Q (E.beside M sem f) (D, σ₁, (σ₂, g₁, q)))
    (hr : FreeQ M sem Q (E.beside M sem f) (D, σ₂.withTbl σ.toTbl, (σ₁.withTbl Tbl.nil, g₂, q))) :
    FreeQ M sem Q E (D, σ, q) :=
  BridgeProofs.union hw hk hf sp l r hl hr

/-- The fault-only union rule without postconditions. -/
theorem Free.union (hw : NomSepAlg.W1 A W) (hk : Known E D σ q) (hf : Fits sem σ (E.part q))
    (sp : Split σ σ₁ σ₂) (l : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (r : BigJoin ((σ₁.withTbl Tbl.nil).part (E.part q)) (σ₁.withTbl Tbl.nil).slots g₂)
    (hl : Free M sem (E.beside M sem f) (D, σ₁, (σ₂, g₁, q)))
    (hr : Free M sem (E.beside M sem f) (D, σ₂.withTbl σ.toTbl, (σ₁.withTbl Tbl.nil, g₂, q))) :
    Free M sem E (D, σ, q) :=
  (FreeQ.union hw hk hf sp l r (freeQ_univ.mpr hl) (freeQ_univ.mpr hr)).free

end SSA.Refinement.NoFault
