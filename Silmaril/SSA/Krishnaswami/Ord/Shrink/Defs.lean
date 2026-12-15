module

public import Silmaril.SSA.Krishnaswami.Ord.RegRel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Shrink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (R5): shrinking the interfaces (ssa.md §4.2)

(R5) says: if `Σ ⊢ G` and `Σ | Γ; K ⊢ D`, and `Σ⁻` is `Σ` with each assumed scope `Γ'` restricted to
the free variables of its block, then `Σ⁻ ⊢ G` and `Σ⁻ | Γ; K ⊢ D`.

Here a block is its own typing derivation, in the scope `Γ'` of its interface, so "the same block
in a smaller scope" is a second block, of which the first is a renaming.

* `Iface.shrink P use' ι` is `P` with the scopes `use' n` in place of `P.use n`, for maps
  `ι n : use' n → P.use n` that say which variable of `Γ'` each variable of the smaller scope is.
  The blocks, their parameters, `Δ` and `J` are those of `P`, and so are all the names.
* `Iface.Der.shrink` is the second half of (R5), for any such `use'` and `ι`: a derivation for `P`
  is a derivation for `P.shrink use' ι`, over the same tree, in the same scope and labels.
* `Iface.Der.reg_shrink`: for a program `G'` typed by the smaller interfaces of which `G` is the
  renaming along `ι`, the region of the shrunk derivation *is* the region of the derivation, not
  only `≈` to it.
* The first half of (R5) is `Blk.strengthen`, "a block typed in `Γ'` is typed in the restriction of
  `Γ'` to its free variables": a block is the renaming of a block typed in any scope that has its
  free variables (`Blk.FV`).  `Prog.fvIface G` is `Σ⁻`: its scope `Prog.fvCtx G n` lists the
  variables of `P.use n` that are free in the block of `n`, each once (`Prog.fvRen_inj`,
  `Prog.fvRen_range`), and `Prog.fv G` is `G` typed by it (`Prog.fv_blk`), in whose blocks every
  assumed variable is free (`Prog.fv_exact`).
* `Iface.Der.reg_fv` and `Iface.Derives.fv` are (R5) for `Σ⁻`.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## Interfaces with smaller assumed scopes -/

namespace Iface

variable {Γ L : Ctx S}

/-- `Σ` with the assumed scope `use' n` in place of `Γ' = P.use n` at each node; `ι n` says which
variable of `Γ'` each variable of `use' n` is, and gives it its name.  Nothing else changes. -/
abbrev shrink (P : Iface S Γ L) (use' : P.Node → Ctx S) (ι : ∀ n, Ren (use' n) (P.use n)) :
    Iface S Γ L where
  N := P.N
  use := use'
  bnd := P.bnd
  jmp := P.jmp
  useName n _ x := P.useName n (ι n x)
  jmpName := P.jmpName

end Iface

/-! ## Free variables -/

/-- The variable `x` occurs in the value. -/
def Val.FV {Γ : Ctx S} {B : S.Ty} (x : Var Γ B) : {A : S.Ty} → Val S Γ A → Prop
  | A, .var y => (⟨A, y⟩ : (A : S.Ty) × Var Γ A) = ⟨B, x⟩
  | _, .unit => False
  | _, .pair v w => v.FV x ∨ w.FV x
  | _, .inl v => v.FV x
  | _, .inr v => v.FV x

/-- The variable `x` is free in the terminator. -/
def Tmr.FV {J : Ctx S} {B : S.Ty} : {Γ : Ctx S} → Tmr S Γ J → Var Γ B → Prop
  | _, .br _ v, x => v.FV x
  | _, .case v τ₁ τ₂, x => v.FV x ∨ τ₁.FV (.s x) ∨ τ₂.FV (.s x)
  | _, .abort v, x => v.FV x

/-- The variable `x` is free in the block. -/
def Blk.FV {J : Ctx S} {B : S.Ty} : {Γ Δ : Ctx S} → Blk S Γ Δ J → Var Γ B → Prop
  | _, _, .end_ τ, x => τ.FV x
  | _, _, .let_ v β, x => v.FV x ∨ β.FV (.s x)
  | _, _, .pop _ v β, x => v.FV x ∨ β.FV (.s x)
  | _, _, .eop _ v β, x => v.FV x ∨ β.FV (.s x)
  | _, _, .letpair v β, x => v.FV x ∨ β.FV (.s (.s x))

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

theorem exists_fv (n : P.Node) :
    ∃ (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var (P.use n) A),
      (∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c') ∧
      (∀ ⦃A : S.Ty⦄ (c : Var C A), (G.blk n).FV (Var.appR (ent n) (ch c))) ∧
      (∀ ⦃A : S.Ty⦄ (x : Var (P.use n) A), (G.blk n).FV (Var.appR (ent n) x) →
        ∃ c : Var C A, ch c = x) :=
  exists_enum (P.use n) fun _ x => (G.blk n).FV (Var.appR (ent n) x)

/-- `Γ'` restricted to the free variables of the block: a scope that lists the variables of
`P.use n` that are free in the block of `n`, each once. -/
noncomputable def fvCtx (n : P.Node) : Ctx S := (G.exists_fv n).choose

/-- The variable of `Γ'` that a variable of the restricted scope is. -/
noncomputable def fvRen (n : P.Node) : Ren (G.fvCtx n) (P.use n) :=
  fun _ x => (G.exists_fv n).choose_spec.choose x

/-- `Σ⁻` (ssa.md §4.2, (R5)): `Σ` with each `Γ'` restricted to the free variables of its block. -/
noncomputable def fvIface : Iface S Γ L := P.shrink G.fvCtx G.fvRen

end Prog

end SSA.Ord
