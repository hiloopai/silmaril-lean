module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackShared.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

/-- The map that is `m₁` at the names of `P` and `m₂` elsewhere. -/
def FMap.pick {β : Type*} (P : Finset 𝔸) (m₁ m₂ : FMap 𝔸 β) : FMap 𝔸 β :=
  ⟨m₁.dom.filter (· ∈ P) ∪ m₂.dom.filter (· ∉ P), fun a => if a ∈ P then m₁.val a else m₂.val a,
    fun a => by
      by_cases ha : a ∈ P <;> simp [ha, m₁.hdom, m₂.hdom]⟩

/-- The part of a node that comes from the table or goes to it, and is named in its label. -/
def Lbl.gv : SSA.Pool.Lbl 𝔸 W Fml → Part 𝔸 W Fml
  | .stop _ p => p
  | .join _ p => p
  | .newlock _ _ r => r
  | .acquire _ r => r
  | .release _ r => r
  | .destroy _ r => r
  | _ => emp

/-- The node is on a lock. -/
def Lbl.isLk : SSA.Pool.Lbl 𝔸 W Fml → Bool
  | .newlock _ _ _ => true
  | .acquire _ _ => true
  | .release _ _ => true
  | .destroy _ _ => true
  | _ => false

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The node is on a lock. -/
def Lbl.TouchesLk : SSA.Pool.Lbl 𝔸 W Fml → Prop
  | .newlock _ _ _ => True
  | .acquire _ _ => True
  | .release _ _ => True
  | .destroy _ _ => True
  | _ => False

/-- What the node takes from the table. -/
def Lbl.takes : SSA.Pool.Lbl 𝔸 W Fml → Part 𝔸 W Fml
  | .join _ p => p
  | .acquire _ r => r
  | .destroy _ r => r
  | _ => emp

/-- The parts `a` and `b` have the same tokens at the name `m`. -/
def TokEq (m : 𝔸) (a b : Part 𝔸 W Fml) : Prop :=
  a.2.1.val m = b.2.1.val m ∧ a.2.2.1.val m = b.2.2.1.val m ∧ a.2.2.2.val m = b.2.2.2.val m

/-- A part whose cell at `n`, if any, is not held. -/
def CellFree (n : 𝔸) (y : Part 𝔸 W Fml) : Prop := ∀ c, y.2.2.1.val n = some c → c.held = false

end

-- Generate the equations once, in the module that owns the matches.
attribute [local simp] Lbl.gv Lbl.isLk Lbl.TouchesLk Lbl.takes

end SSA.V6807f849.SC.Pool
