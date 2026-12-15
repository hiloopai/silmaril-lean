module

public import Silmaril.SSA.Krishnaswami.Ord.R3.Thms
public import Silmaril.SSA.Krishnaswami.Ord.DeadLet.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Shrink.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/DC3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (DC3): dead instructions (ssa.md §4.4)

(DC3) says: in a block, `let x = v`, `let (x, y) = v` and `let x = p(v)` for a pure instruction `p`
can be removed when the variables they bind are not free later in the block and are not assumed
by a block below it in the tree; the tree stays a dominance tree, with the variables removed from
the `Δ` of the block, and `reg` stays the same up to `≈`.

Removing an instruction changes the `Δ` of its block, and so the type of the variable names of the
program.  So the statement is about two programs, and it is for any number of instructions
removed in any number of blocks at once; the statement of the notes is the case of one.

* `Blk.Dead σ θ β β'`: the block `β'` is the block `β` with some of its dead instructions removed.
  Each removed instruction is a `let`, a `let` of a pure instruction or a binary `let`, and the rest
  of the block after it does not use the variables it binds.  `σ` embeds the scope of `β'` in that of
  `β`, and `θ` embeds the `Δ` of `β'` in that of `β`.  `Blk.Dead.refl`: nothing need be removed;
  `Blk.Dead.head_let`, `head_pop`, `head_letpair`: one instruction at the head of a block.
* `Iface.thin P bnd' useName'` is `Σ` with the `Δ` of each block replaced by `bnd' n`.  Its variable
  names embed in those of `P` along `θ n : bnd' n → P.bnd n` (`GVar.map θ`).  That no block assumes
  a removed variable is the hypothesis that the name of every assumed variable is the image of a
  name `useName'` of the new program.
* `Iface.Der.exists_thin`: for a derivation of `Σ`, in any scope of the new program that has the
  variables of the scope of the derivation that were not removed, there is a derivation of the
  new interfaces over the same tree, and the two regions are `≈`.
* `Iface.Derives.thin` and `Iface.Der.reg_thin` are (DC3): the tree is still a dominance tree, and
  `reg(D) ≈ reg(D)` for the two programs.

The equations on regions that are used are `Rgn.let_dead` and `Rgn.letpair_dead`.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## The scope of a block with fewer bindings -/

section ExtThin

variable {Γ Γ' Δ Δ' : Ctx S}

/-- The embedding of the scope `Γ', Δ'` in `Γ, Δ`, given those of `Γ'` in `Γ` and of `Δ'` in `Δ`. -/
def extThin (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) : Ren (ext Γ' Δ') (ext Γ Δ) :=
  fun _ x =>
    match Var.extSplit Δ' x with
    | .inl x => Var.extL (σ x)
    | .inr y => Var.extR (θ y)

end ExtThin

/-! ## Blocks with dead instructions removed -/

/-- `Blk.Dead σ θ β β'`: the block `β'` is the block `β` without some of its instructions.  The scope
`Γ'` of `β'` embeds in the scope `Γ` of `β` by `σ`, and the variables `Δ'` that `β'` binds embed in those
of `β` by `θ`.

An instruction of `β` is kept (`let_`, `pop`, `eop`, `letpair`, and `end_` for the terminator) or
removed (`drop_let`, `drop_pop`, `drop_letpair`).  An instruction that is removed is `let x = v`,
`let x = p(v)` for a pure instruction `p`, or `let (x, y) = v`; that the variables it binds are not
free later in the block is: the rest of `β` is related to the rest of `β'`, whose scope does not have
them.  An effectful instruction cannot be removed. -/
inductive Blk.Dead {J : Ctx S} : {Γ Γ' Δ Δ' : Ctx S} → Ren Γ' Γ → Ren Δ' Δ → Blk S Γ Δ J →
    Blk S Γ' Δ' J → Prop
  | end_ {Γ Γ' : Ctx S} (σ : Ren Γ' Γ) (θ : Ren ([] : Ctx S) []) (τ' : Tmr S Γ' J) :
      Blk.Dead σ θ (.end_ (τ'.ren (Ren.id J) σ)) (.end_ τ')
  | let_ {Γ Γ' Δ Δ' : Ctx S} {A : S.Ty} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ} (v' : Val S Γ' A)
      {β : Blk S (A :: Γ) Δ J} {β' : Blk S (A :: Γ') Δ' J} :
      Blk.Dead σ.lift θ β β' → Blk.Dead σ θ.lift (.let_ (v'.ren σ) β) (.let_ v' β')
  | pop {Γ Γ' Δ Δ' : Ctx S} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ} (p : S.POp) (v' : Val S Γ' (S.psrc p))
      {β : Blk S (S.ptrg p :: Γ) Δ J} {β' : Blk S (S.ptrg p :: Γ') Δ' J} :
      Blk.Dead σ.lift θ β β' → Blk.Dead σ θ.lift (.pop p (v'.ren σ) β) (.pop p v' β')
  | eop {Γ Γ' Δ Δ' : Ctx S} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ} (f : S.EOp) (v' : Val S Γ' (S.esrc f))
      {β : Blk S (S.etrg f :: Γ) Δ J} {β' : Blk S (S.etrg f :: Γ') Δ' J} :
      Blk.Dead σ.lift θ β β' → Blk.Dead σ θ.lift (.eop f (v'.ren σ) β) (.eop f v' β')
  | letpair {Γ Γ' Δ Δ' : Ctx S} {A B : S.Ty} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ}
      (v' : Val S Γ' (.prod A B)) {β : Blk S (B :: A :: Γ) Δ J} {β' : Blk S (B :: A :: Γ') Δ' J} :
      Blk.Dead σ.lift.lift θ β β' →
      Blk.Dead σ θ.lift.lift (.letpair (v'.ren σ) β) (.letpair v' β')
  /-- remove `let x = v` -/
  | drop_let {Γ Γ' Δ Δ' : Ctx S} {A : S.Ty} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ} (v : Val S Γ A)
      {β : Blk S (A :: Γ) Δ J} {β' : Blk S Γ' Δ' J} :
      Blk.Dead (σ.comp Ren.wk) θ β β' → Blk.Dead σ (θ.comp Ren.wk) (.let_ v β) β'
  /-- remove `let x = p(v)`, for a pure instruction `p` -/
  | drop_pop {Γ Γ' Δ Δ' : Ctx S} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ} (p : S.POp) (v : Val S Γ (S.psrc p))
      {β : Blk S (S.ptrg p :: Γ) Δ J} {β' : Blk S Γ' Δ' J} :
      Blk.Dead (σ.comp Ren.wk) θ β β' → Blk.Dead σ (θ.comp Ren.wk) (.pop p v β) β'
  /-- remove `let (x, y) = v` -/
  | drop_letpair {Γ Γ' Δ Δ' : Ctx S} {A B : S.Ty} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ}
      (v : Val S Γ (.prod A B)) {β : Blk S (B :: A :: Γ) Δ J} {β' : Blk S Γ' Δ' J} :
      Blk.Dead (σ.comp (Ren.wk.comp Ren.wk)) θ β β' →
      Blk.Dead σ (θ.comp (Ren.wk.comp Ren.wk)) (.letpair v β) β'

/-! ## Names -/

section Names

variable {Γ N : Ctx S} {bnd bnd' : Option (Lab N) → Ctx S}

/-- The names of a program with fewer bound variables, as names of the program. -/
def GVar.map (θ : ∀ n, Ren (bnd' n) (bnd n)) {A : S.Ty} : GVar Γ N bnd' A → GVar Γ N bnd A
  | .inp x => .inp x
  | .param x => .param x
  | .bnd n y => .bnd n (θ n y)

end Names

namespace Iface

variable {Γ L : Ctx S}

/-- `Σ` with the bound variables `bnd' n` in place of `Δ = P.bnd n` at each node, and the names
`useName'` for the assumed variables.  The blocks, their parameters, `Γ'` and `J` are those of `P`. -/
abbrev thin (P : Iface S Γ L) (bnd' : P.Node → Ctx S)
    (useName' : ∀ (n : P.Node) ⦃A : S.Ty⦄, Var (P.use n) A → GVar Γ P.N bnd' A) : Iface S Γ L where
  N := P.N
  use := P.use
  bnd := bnd'
  jmp := P.jmp
  useName := useName'
  jmpName := P.jmpName

end Iface

end SSA.Ord
