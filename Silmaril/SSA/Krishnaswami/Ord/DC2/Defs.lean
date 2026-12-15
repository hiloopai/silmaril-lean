module

public import Silmaril.SSA.Krishnaswami.Ord.R3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/DC2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (DC2): unreachable blocks, and (R3) without reachability (ssa.md §4.4, §4.3)

The program `G∖U` of §4.4 is the same interfaces and the same blocks with a smaller set `keep'` of
blocks (`SSA/Ord/Dominance.lean`).  A tree `par'` on the blocks of `keep'` is the *restriction* of
a tree `par` on the blocks of `keep ⊇ keep'` when every block of `keep'` has the same parent in
both (`IsRestr`); so the parent of a block of `keep'` is in `keep'`, and the blocks removed are a
union of whole subtrees.

* `IsRestr.rooted`, `IsRestr.isDer`: the restriction of a dominance tree is a dominance tree, when
  no remaining block jumps to a removed block.
* `Der.rr_eqv_restrict`, `Der.reg_eqv_restrict`: `reg(D) ≈ reg(D')` when `D'` is the restriction
  of `D` and both are derivations.  The proof is the one of (DC2): induction on the tree, and at
  each block (Perm) and (DC1) (`lvl_dc1`, `Der.rr_eqv_lvl_sub`).
* `reachKeep`, `reachPar`: the reachable blocks and `D∖U`.  (DC2) is `Der.unreach_of_anc`,
  `isRestr_reachPar`, `Der.rooted_reachPar`, `Der.exists_der_reachPar`, `reach_reachKeep` and
  `Der.reg_eqv_reachPar`.
* `Der.reg_eqv_general`: (R3) without assuming that the blocks are reachable.

Two derivations over two sets of blocks are at nodes of two types.  They are compared at nodes
with the same label; `castN` moves a region along the equation between the labels.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-- A region at the node `m`, as a region at the equal node `m'`. -/
def castN {N Γ₀ K₀ : Ctx S} {m m' : Option (Lab N)} (h : m = m')
    (r : Rgn S (ent m ++ Γ₀) K₀) : Rgn S (ent m' ++ Γ₀) K₀ :=
  h ▸ r

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep keep' : Lab P.N → Prop}

/-! ## Restricting a tree to a subset of the blocks -/

/-- A block of `keep'` as a block of `keep`. -/
def kincl (hsub : ∀ b, keep' b → keep b) (b : P.KLab keep') : P.KLab keep :=
  ⟨b.1, hsub b.1 b.2⟩

/-- The tree `par'` on the blocks of `keep'` is the restriction of the tree `par` on the blocks of
`keep`: every block of `keep'` has the same parent in both.  This is `D∖U` of ssa.md §4.4, for
`keep'` the blocks of `keep` that are not in `U`. -/
def IsRestr (hsub : ∀ b, keep' b → keep b) (par : P.KLab keep → Option (P.KLab keep))
    (par' : P.KLab keep' → Option (P.KLab keep')) : Prop :=
  ∀ b, (par' b).map (kincl hsub) = par (kincl hsub b)

open Classical in
/-- The restriction of the tree `par` to the blocks of `keep'`.  It is a restriction
(`isRestr_restrictPar`) when the parent of a block of `keep'` is in `keep'`. -/
noncomputable def restrictPar (hsub : ∀ b, keep' b → keep b)
    (par : P.KLab keep → Option (P.KLab keep)) (b : P.KLab keep') : Option (P.KLab keep') :=
  (par (kincl hsub b)).bind fun p => if h : keep' p.1 then some ⟨p.1, h⟩ else none

/-! ## The reachable blocks -/

section Reach

variable (P keep) in
/-- The blocks of `keep` that are reachable from `main` in the program with the blocks of `keep`:
the blocks of `G∖U`, for `U` the unreachable blocks (ssa.md §4.4). -/
def reachKeep : Lab P.N → Prop :=
  fun b => ∃ h : keep b, (P.flowOn keep).Reach (some ⟨b, h⟩)

theorem reachKeep_sub : ∀ b, P.reachKeep keep b → keep b := fun _ h => h.1

/-- The tree `D∖U`, for `U` the unreachable blocks. -/
noncomputable def reachPar (par : P.KLab keep → Option (P.KLab keep)) :
    P.KLab (P.reachKeep keep) → Option (P.KLab (P.reachKeep keep)) :=
  restrictPar reachKeep_sub par

end Reach

end Iface

end SSA.Ord
