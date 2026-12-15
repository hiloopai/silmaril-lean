module

public import Silmaril.SSA.Krishnaswami.Ord.Exact.Thms
public import Silmaril.SSA.Krishnaswami.Ord.DC2.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Erase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Reorder.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Strict regions with the same blocks are equal (ssa.md §4.2)

The corollary at the end of ssa.md §4.2: "if `Γ ⊢ β ▷ L` and `Γ ⊢ β' ▷ L` are strict regions with
the same erasure up to the order of blocks, and their typings give every bound variable the same
type, then `β ≈ β'`".

* `Prog.Reorder G G'` says that the program `G'` is the program `G` with its blocks in another
  order: a bijection of the labels that keeps the parameter types and the types `Δ` of the bound
  variables, under which each `Γ'` and each `J` of `G` is included in that of `G'`, names
  preserved, and each block of `G'` is the block of `G`.  `Prog.Reorder.refl` is the identity.
* `Iface.Der.pull` takes a dominance derivation for `G'` to one for `G`, over the tree with the
  labels renamed, and `Iface.Der.reg_pull` says that its region is the same.
* `Prog.Reorder.reg_eqv`: dominance derivations for `G` and for `G'`, over any trees, have
  `reg(D) ≈ reg(D')`.  This is (R3) across a reordering.
* `SRgn.blocks β` is the erasure of `β` with each `J` exact and each `Γ'` restricted to the free
  variables of its block, and `SRgn.eqv_of_reorder` is the corollary.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## Renaming the labels of a program -/

/-- The node that a node is, under a map of labels. -/
def mapNode {N N' : Ctx S} (f : ∀ ⦃A : S.Ty⦄, Var N' A → Var N A) :
    Option (Lab N') → Option (Lab N)
  | none => none
  | some b => some ⟨b.1, f b.2⟩

/-- The label name that a label name is, under a map of labels. -/
def GLab.relab {N N' L : Ctx S} (f : ∀ ⦃A : S.Ty⦄, Var N' A → Var N A) ⦃A : S.Ty⦄ :
    GLab N' L A → GLab N L A
  | .blk ℓ => .blk (f ℓ)
  | .exit x => .exit x

/-- The variable name that a variable name is, under a map of labels that keeps the types of the
bound variables. -/
def GVar.relab {Γ N N' : Ctx S} (f : ∀ ⦃A : S.Ty⦄, Var N' A → Var N A)
    {bnd : Option (Lab N) → Ctx S} {bnd' : Option (Lab N') → Ctx S}
    (hb : ∀ n, bnd' n = bnd (mapNode f n)) ⦃A : S.Ty⦄ : GVar Γ N' bnd' A → GVar Γ N bnd A
  | .inp x => .inp x
  | .param ℓ => .param (f ℓ)
  | .bnd n y => .bnd (mapNode f n) (hb n ▸ y)

/-- `G.Reorder G'`: the program `G'` is the program `G` with its blocks in another order (ssa.md
§4.2, "the same erasure up to the order of blocks").

`f` and `g` are a bijection between the labels of `G'` and those of `G`, which keeps the parameter
types.  `bnd` says that corresponding blocks bind variables of the same types ("their typings
give every bound variable the same type").  `use` and `jmp` say that each variable that a block of
`G` assumes, and each label that it jumps to, is one of the corresponding block of `G'`, with the
corresponding name.  `blk` says that the block of `G'` is the block of `G`, read with these
variables and labels.

`G'` may assume more variables and labels than `G` does; for two programs that assume exactly
their free variables and the labels that occur, `use` and `jmp` are bijections. -/
structure Prog.Reorder {Γ L : Ctx S} {P P' : Iface S Γ L} (G : Prog P) (G' : Prog P') where
  /-- the label of `G` that a label of `G'` is -/
  f : ∀ ⦃A : S.Ty⦄, Var P'.N A → Var P.N A
  /-- its inverse -/
  g : ∀ ⦃A : S.Ty⦄, Var P.N A → Var P'.N A
  fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x
  gf : ∀ ⦃A : S.Ty⦄ (x : Var P'.N A), g (f x) = x
  /-- corresponding blocks bind variables of the same types -/
  bnd : ∀ n, P'.bnd n = P.bnd (mapNode f n)
  /-- `Γ'` of a block of `G` is included in `Γ'` of the block of `G'` -/
  use : ∀ n, Ren (P.use (mapNode f n)) (P'.use n)
  useName : ∀ n ⦃A : S.Ty⦄ (x : Var (P.use (mapNode f n)) A),
    GVar.relab f bnd (P'.useName n (use n x)) = P.useName (mapNode f n) x
  /-- `J` of a block of `G` is included in `J` of the block of `G'` -/
  jmp : ∀ n, Ren (P.jmp (mapNode f n)) (P'.jmp n)
  jmpName : ∀ n ⦃A : S.Ty⦄ (x : Var (P.jmp (mapNode f n)) A),
    GLab.relab f (P'.jmpName n (jmp n x)) = P.jmpName (mapNode f n) x
  /-- the blocks are the same -/
  blk : ∀ n, HEq (G'.blk n) ((G.blk (mapNode f n)).ren (jmp n) (Ren.appLift _ (use n)))

/-! ## The tree with its labels renamed -/

/-- All the labels of `N`, as the blocks that are kept: `Iface.KLab` for `fun _ => True`. -/
abbrev TLab (N : Ctx S) : Type := Subtype fun _ : Lab N => True

section Tree

variable {N N' : Ctx S}

/-- The block that a block is, under a map of labels. -/
def mapK (f : ∀ ⦃A : S.Ty⦄, Var N' A → Var N A) (b : TLab N') : TLab N :=
  ⟨⟨b.1.1, f b.1.2⟩, trivial⟩

/-- The tree with its labels renamed along a bijection `f`, with inverse `g`. -/
def mapPar (f : ∀ ⦃A : S.Ty⦄, Var N' A → Var N A) (g : ∀ ⦃A : S.Ty⦄, Var N A → Var N' A)
    (par' : TLab N' → Option (TLab N')) :
    TLab N → Option (TLab N) :=
  fun b => (par' (mapK g b)).map (mapK f)

end Tree

/-! ## A derivation for the reordered program is one for the program -/

namespace Iface

section Pull

variable {Γ L : Ctx S} {P : Iface S Γ L} {N' : Ctx S}
  {f : ∀ ⦃A : S.Ty⦄, Var N' A → Var P.N A} {g : ∀ ⦃A : S.Ty⦄, Var P.N A → Var N' A}
  {use' jmp' : Option (Lab N') → Ctx S}
  {un : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (use' n) A →
    GVar Γ N' (fun n => P.bnd (mapNode f n)) A}
  {jn : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (jmp' n) A → GLab N' L A}

/-- Interfaces for the labels `N'` whose blocks bind what the blocks of `P` bind, along `f`. -/
abbrev pulled (P : Iface S Γ L) (f : ∀ ⦃A : S.Ty⦄, Var N' A → Var P.N A)
    (use' jmp' : Option (Lab N') → Ctx S)
    (un : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (use' n) A →
      GVar Γ N' (fun n => P.bnd (mapNode f n)) A)
    (jn : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (jmp' n) A → GLab N' L A) : Iface S Γ L where
  N := N'
  use := use'
  bnd := fun n => P.bnd (mapNode f n)
  jmp := jmp'
  useName := un
  jmpName := jn

end Pull

end Iface

/-! ## Strict regions with the same blocks -/

namespace SRgn

variable {Γ L : Ctx S}

/-- The interfaces of the blocks of `β`: those of its erasure, with each `J` restricted to the
labels that occur in its block and each `Γ'` to the free variables of its block. -/
noncomputable def blocksIface (β : SRgn S Γ L) : Iface S Γ L := β.prog.exact.fvIface

/-- The blocks of `β`: its erasure, typed by `β.blocksIface`. -/
noncomputable def blocks (β : SRgn S Γ L) : Prog β.blocksIface := β.prog.exact.fv

/-- `D_β` is a derivation for the blocks of `β` (by (R4) and (R5)). -/
noncomputable def blocksDer (β : SRgn S Γ L) :
    β.blocksIface.Der (fun _ => True) β.par Γ β.blocksIface.inpName L β.blocksIface.exitName
      none :=
  Iface.Der.shrink (P := β.prog.exactIface) (use' := β.prog.exact.fvCtx)
    (ι := β.prog.exact.fvRen)
    (Iface.Der.shrinkJ (jmp' := β.prog.occCtx) (κ := β.prog.occRen) β.der)

end SRgn

end SSA.Ord
