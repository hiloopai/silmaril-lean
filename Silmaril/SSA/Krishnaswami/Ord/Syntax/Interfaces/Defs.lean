module

public import Silmaril.SSA.Krishnaswami.Lab.Record.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Graph.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Ordinary SSA: syntax, block typing and block interfaces (ssa.md §3.1, §3.2)

The syntax is intrinsically typed, as in `SSA/Iter/Syntax.lean` and `SSA/Lex/Syntax.lean`: a block
is its own typing derivation.

* `Val S Γ A` is `Γ ⊢ v : A`, `Tmr S Γ J` is `Γ ⊢ τ ▷ J`, and `Blk S Γ Δ J` is `Γ ⊢ β ⊣ Δ ▷ J`.
  Inside a block, variables and labels are de Bruijn indices into `Γ` and `J`.
* The variables `Δ` that a block binds are a telescope, oldest first, as the notes write it:
  the rule let gives `x : A, Δ`.  `ext Γ Δ` is the scope `Γ, Δ`.
* `Iface S Γ L` is the block interfaces `Σ` of a program with inputs `Γ` and exits `L`, and
  `Prog P` is a program `G` with `Σ ⊢ G`.

A block is typed on its own, so its scope `Γ'` and its labels `J` are contexts of its own.  What
relates one block to another is names.  A program-wide variable name (`Iface.GVar`) is an input,
the parameter of a block, or a variable in the `Δ` of a block; a program-wide label name
(`GLab`) is a block or an exit.  The interface gives each variable of `Γ'` and each label of
`J` its name (`Iface.useName`, `Iface.jmpName`).  Names are typed, and a bound variable is named
by its binder, so single assignment holds by construction, and so does the agreement of types
that the notes ask for.

`Iface.flow` is the `Flow` of `SSA/Ord/Graph.lean`: the sets `use`, `bound` and `J` of names, on
which the claims of §3.5 are stated.
-/

@[expose] public section

namespace SSA.Ord

variable {S : Sig}

/-! ## Values, terminators, blocks -/

/-- Values: `Val S Γ A` is `Γ ⊢ v : A`. -/
inductive Val (S : Sig) : Ctx S → S.Ty → Type
  | var {Γ : Ctx S} {A : S.Ty} : Var Γ A → Val S Γ A
  | unit {Γ : Ctx S} : Val S Γ .unit
  | pair {Γ : Ctx S} {A B : S.Ty} : Val S Γ A → Val S Γ B → Val S Γ (.prod A B)
  | inl {Γ : Ctx S} {A B : S.Ty} : Val S Γ A → Val S Γ (.sum A B)
  | inr {Γ : Ctx S} {A B : S.Ty} : Val S Γ B → Val S Γ (.sum A B)

/-- A value is a pure expression. -/
def Val.tm {Γ : Ctx S} {A : S.Ty} : Val S Γ A → Tm S .pure Γ A
  | .var x => .var x
  | .unit => .unit
  | .pair v w => .pair v.tm w.tm
  | .inl v => .inl v.tm
  | .inr v => .inr v.tm

/-- Rename the variables of a value. -/
def Val.ren {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) : Val S Γ A → Val S Δ A
  | .var x => .var (ρ x)
  | .unit => .unit
  | .pair v w => .pair (v.ren ρ) (w.ren ρ)
  | .inl v => .inl (v.ren ρ)
  | .inr v => .inr (v.ren ρ)

/-- Terminators: `Tmr S Γ J` is `Γ ⊢ τ ▷ J`.

In the notes `J` is exactly the set of labels that occur in `τ`.  Here `τ` is typed in a label
context `J` and need not jump to all of it; `Tmr.Occ` says which labels occur. -/
inductive Tmr (S : Sig) : Ctx S → Ctx S → Type
  /-- `br ℓ(v)` -/
  | br {Γ J : Ctx S} {A : S.Ty} : Var J A → Val S Γ A → Tmr S Γ J
  /-- `case v {ιl x. τ₁; ιr y. τ₂}` -/
  | case {Γ J : Ctx S} {A B : S.Ty} :
      Val S Γ (.sum A B) → Tmr S (A :: Γ) J → Tmr S (B :: Γ) J → Tmr S Γ J
  /-- `abort v` -/
  | abort {Γ J : Ctx S} : Val S Γ .zero → Tmr S Γ J

/-- The label `ℓ` occurs in the terminator. -/
def Tmr.Occ {J : Ctx S} {B : S.Ty} (ℓ : Var J B) : {Γ : Ctx S} → Tmr S Γ J → Prop
  | _, @Tmr.br _ _ _ A ℓ' _ => ∃ h : A = B, h ▸ ℓ' = ℓ
  | _, .case _ τ₁ τ₂ => Tmr.Occ ℓ τ₁ ∨ Tmr.Occ ℓ τ₂
  | _, .abort _ => False

/-- Rename the variables and the labels of a terminator. -/
def Tmr.ren {J K : Ctx S} (κ : Ren J K) : {Γ Δ : Ctx S} → Ren Γ Δ → Tmr S Γ J → Tmr S Δ K
  | _, _, ρ, .br ℓ v => .br (κ ℓ) (v.ren ρ)
  | _, _, ρ, .case v τ₁ τ₂ => .case (v.ren ρ) (τ₁.ren κ ρ.lift) (τ₂.ren κ ρ.lift)
  | _, _, ρ, .abort v => .abort (v.ren ρ)

/-- `ext Γ Δ` is the scope `Γ, Δ`, for a telescope `Δ` listed oldest first.  (A scope `Γ` is listed
newest first, as everywhere in this development.) -/
def ext : Ctx S → Ctx S → Ctx S
  | Γ, [] => Γ
  | Γ, A :: Δ => ext (A :: Γ) Δ

/-- Blocks: `Blk S Γ Δ J` is `Γ ⊢ β ⊣ Δ ▷ J`: in scope `Γ`, `β` binds `Δ` and jumps to the labels
`J`.  The constructors are the rules end, let, op and let₂; the rule op is `pop` for a pure
instruction and `eop` for an effectful one.  Variables bound by a case are local to their branch
and are not in `Δ`. -/
inductive Blk (S : Sig) : Ctx S → Ctx S → Ctx S → Type
  /-- `τ` -/
  | end_ {Γ J : Ctx S} : Tmr S Γ J → Blk S Γ [] J
  /-- `let x = v; β` -/
  | let_ {Γ Δ J : Ctx S} {A : S.Ty} : Val S Γ A → Blk S (A :: Γ) Δ J → Blk S Γ (A :: Δ) J
  /-- `let x = p(v); β`, for a pure instruction `p` -/
  | pop {Γ Δ J : Ctx S} (p : S.POp) :
      Val S Γ (S.psrc p) → Blk S (S.ptrg p :: Γ) Δ J → Blk S Γ (S.ptrg p :: Δ) J
  /-- `let x = f(v); β`, for an effectful instruction `f` -/
  | eop {Γ Δ J : Ctx S} (f : S.EOp) :
      Val S Γ (S.esrc f) → Blk S (S.etrg f :: Γ) Δ J → Blk S Γ (S.etrg f :: Δ) J
  /-- `let (x, y) = v; β` -/
  | letpair {Γ Δ J : Ctx S} {A B : S.Ty} :
      Val S Γ (.prod A B) → Blk S (B :: A :: Γ) Δ J → Blk S Γ (A :: B :: Δ) J

/-- The terminator of a block, in the scope `Γ, Δ` ("a block ends in its terminator, so all of
its bindings are made before it jumps"). -/
def Blk.tmr : {Γ Δ J : Ctx S} → Blk S Γ Δ J → Tmr S (ext Γ Δ) J
  | _, _, _, .end_ τ => τ
  | _, _, _, .let_ _ β => β.tmr
  | _, _, _, .pop _ _ β => β.tmr
  | _, _, _, .eop _ _ β => β.tmr
  | _, _, _, .letpair _ β => β.tmr

/-- The label `ℓ` occurs in the block. -/
def Blk.Occ {Γ Δ J : Ctx S} {B : S.Ty} (ℓ : Var J B) (β : Blk S Γ Δ J) : Prop := β.tmr.Occ ℓ

/-- `J` is exactly the set of labels that occur in the block. -/
def Blk.Exact {Γ Δ J : Ctx S} (β : Blk S Γ Δ J) : Prop := ∀ ⦃B : S.Ty⦄ (ℓ : Var J B), β.Occ ℓ

/-- Rename the free variables and the labels of a block. -/
def Blk.ren {J K : Ctx S} (κ : Ren J K) : {Γ Γ' Δ : Ctx S} → Ren Γ Γ' → Blk S Γ Δ J → Blk S Γ' Δ K
  | _, _, _, ρ, .end_ τ => .end_ (τ.ren κ ρ)
  | _, _, _, ρ, .let_ v β => .let_ (v.ren ρ) (β.ren κ ρ.lift)
  | _, _, _, ρ, .pop p v β => .pop p (v.ren ρ) (β.ren κ ρ.lift)
  | _, _, _, ρ, .eop f v β => .eop f (v.ren ρ) (β.ren κ ρ.lift)
  | _, _, _, ρ, .letpair v β => .letpair (v.ren ρ) (β.ren κ ρ.lift.lift)

/-! ## Variables of an extended scope -/

/-- A variable of `Γ` as a variable of `Γ, Δ`. -/
def Var.extL {A : S.Ty} : {Δ Γ : Ctx S} → Var Γ A → Var (ext Γ Δ) A
  | [], _, x => x
  | _ :: Δ, _, x => Var.extL (Δ := Δ) (.s x)

/-- A variable of the telescope `Δ` as a variable of `Γ, Δ`. -/
def Var.extR {A : S.Ty} : {Δ Γ : Ctx S} → Var Δ A → Var (ext Γ Δ) A
  | _ :: Δ, _, .z => Var.extL (Δ := Δ) .z
  | _ :: Δ, _, .s y => Var.extR (Δ := Δ) y

/-- One step of `Var.extSplit`. -/
def Var.extStep {A B : S.Ty} {Γ Δ : Ctx S} : Var (B :: Γ) A ⊕ Var Δ A → Var Γ A ⊕ Var (B :: Δ) A
  | .inl .z => .inr .z
  | .inl (.s x) => .inl x
  | .inr y => .inr (.s y)

/-- Every variable of `Γ, Δ` is a variable of `Γ` or a variable of `Δ`. -/
def Var.extSplit {A : S.Ty} : (Δ : Ctx S) → {Γ : Ctx S} → Var (ext Γ Δ) A → Var Γ A ⊕ Var Δ A
  | [], _, x => .inl x
  | B :: Δ, Γ, x => Var.extStep (Var.extSplit Δ (Γ := B :: Γ) x)

/-! ## Block interfaces -/

/-- The label of a block of a program whose blocks have the parameter types `N`: a parameter type
and a position in `N`. -/
abbrev Lab (N : Ctx S) : Type := (A : S.Ty) × Var N A

/-- The parameter of a node, as a scope: `x : A` for the block `ℓ(x : A)`, and nothing for `main`
(`none`). -/
def ent {N : Ctx S} : Option (Lab N) → Ctx S
  | none => []
  | some b => [b.1]

/-- Program-wide label names: a block or an exit, with its argument type. -/
inductive GLab (N L : Ctx S) : S.Ty → Type
  | blk {A : S.Ty} : Var N A → GLab N L A
  | exit {A : S.Ty} : Var L A → GLab N L A

/-- Program-wide variable names, for inputs `Γ`, blocks `N`, and blocks that bind `bnd`: an input,
the parameter of a block, or a variable bound in a block (`none` is `main`). -/
inductive GVar (Γ N : Ctx S) (bnd : Option (Lab N) → Ctx S) : S.Ty → Type
  | inp {A : S.Ty} : Var Γ A → GVar Γ N bnd A
  | param {A : S.Ty} : Var N A → GVar Γ N bnd A
  | bnd {A : S.Ty} (n : Option (Lab N)) : Var (bnd n) A → GVar Γ N bnd A

/-- The set of names of the variables (or labels) of a context, given the name of each. -/
def names {T : S.Ty → Type} {Γs : Ctx S} (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → T A) :
    Set ((A : S.Ty) × T A) :=
  {v | ∃ x : Var Γs v.1, ν x = v.2}

/-- Block interfaces `Σ`, for a program with inputs `Γ` and exits `L`.

The labels of the blocks are the positions of `N`, which lists their parameter types; a node is
an `Option (Lab N)`, with `none` for `main`.  The interface of the node `n` is
`(use n; x : A ⊣ bnd n ▷ jmp n)`, where `x : A` is `ent n`, together with the names of the
variables of `use n` and of the labels of `jmp n`. -/
structure Iface (S : Sig) (Γ L : Ctx S) where
  /-- the parameter types of the blocks -/
  N : Ctx S
  /-- `Γ'`: the variables the block assumes -/
  use : Option (Lab N) → Ctx S
  /-- `Δ`: the variables the block binds, oldest first -/
  bnd : Option (Lab N) → Ctx S
  /-- `J`: the labels the block jumps to -/
  jmp : Option (Lab N) → Ctx S
  /-- the names of the variables of `Γ'` -/
  useName : ∀ (n : Option (Lab N)) ⦃A : S.Ty⦄, Var (use n) A → GVar Γ N bnd A
  /-- the names of the labels of `J` -/
  jmpName : ∀ (n : Option (Lab N)) ⦃A : S.Ty⦄, Var (jmp n) A → GLab N L A

namespace Iface

variable {Γ L : Ctx S} (P : Iface S Γ L)

/-- The nodes: `main` and the labels of the blocks. -/
abbrev Node : Type := Option (Lab P.N)

/-- The variable names of the program. -/
abbrev VarName (A : S.Ty) : Type := GVar Γ P.N P.bnd A

/-- The label names of the program. -/
abbrev LabName (A : S.Ty) : Type := GLab P.N L A

/-- The name of the parameter of a block. -/
def entName : (n : P.Node) → ⦃A : S.Ty⦄ → Var (ent n) A → P.VarName A
  | some ⟨_, ℓ⟩, _, .z => .param ℓ

/-- The names of the scope `Γs, x : A, Δ` in which the children of `n` are checked, given the names
of `Γs`. -/
def scopeName (n : P.Node) {Γs : Ctx S} (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) ⦃A : S.Ty⦄ :
    Var (ext (ent n ++ Γs) (P.bnd n)) A → P.VarName A :=
  fun x =>
    match Var.extSplit (P.bnd n) x with
    | .inl x => Var.appCases (ent n) (motive := fun _ => P.VarName A) (fun e => P.entName n e)
        (fun x => ν x) x
    | .inr y => .bnd n y

end Iface

end SSA.Ord
