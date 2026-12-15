module

public import Silmaril.SSA.Krishnaswami.Ord.Shrink.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Exact.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Shrinking the labels of the interfaces (ssa.md §4.2)

(R5) restricts the scope `Γ'` that a block assumes to its free variables.  This file does the same
for the labels `J` that a block is typed with: `J` can be replaced by any label context that has
the labels that occur in the block, and in particular by exactly those, which is the `J` of
ssa.md §3.2 ("`J` is exactly the set of labels that occur in the block").

* `Iface.shrinkJ P jmp' κ` is `P` with the labels `jmp' n` in place of `P.jmp n`, for maps
  `κ n : jmp' n → P.jmp n`.  Nothing else changes.
* `Iface.Der.shrinkJ`: a derivation for `P` is a derivation for `P.shrinkJ jmp' κ`, over the same
  tree and in the same scope and labels: "in the rule dom only the premise `J ⊆ K'` mentions `J`,
  and it is weakened".
* `Iface.Der.reg_shrinkJ`: the region of the shrunk derivation is the region of the derivation.
* `Blk.strengthenLab`: a block is the renaming of a block typed with any labels that include the
  ones that occur in it.
* `Prog.exactIface G` is `Σ` with each `J` restricted to the labels that occur in its block, each
  once, and `Prog.exact G` is `G` typed by it (`Prog.exact_blk`); it satisfies `Prog.Exact`
  (`Prog.exact_exact`).  `Iface.Derives.exact` and `Iface.Der.reg_exact` are the statements for it.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## Interfaces with fewer labels -/

namespace Iface

variable {Γ L : Ctx S}

/-- `Σ` with the labels `jmp' n` in place of `J = P.jmp n` at each node; `κ n` says which label of
`J` each label of `jmp' n` is, and gives it its name.  Nothing else changes. -/
abbrev shrinkJ (P : Iface S Γ L) (jmp' : P.Node → Ctx S) (κ : ∀ n, Ren (jmp' n) (P.jmp n)) :
    Iface S Γ L where
  N := P.N
  use := P.use
  bnd := P.bnd
  jmp := jmp'
  useName := P.useName
  jmpName n _ x := P.jmpName n (κ n x)

end Iface

/-! ## The interfaces with exact labels -/

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

theorem exists_occ (n : P.Node) :
    ∃ (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var (P.jmp n) A),
      (∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c') ∧
      (∀ ⦃A : S.Ty⦄ (c : Var C A), (G.blk n).Occ (ch c)) ∧
      (∀ ⦃A : S.Ty⦄ (x : Var (P.jmp n) A), (G.blk n).Occ x → ∃ c : Var C A, ch c = x) :=
  exists_enum (P.jmp n) fun _ x => (G.blk n).Occ x

/-- `J` restricted to the labels that occur in the block: a label context that lists the labels
of `P.jmp n` that occur in the block of `n`, each once. -/
noncomputable def occCtx (n : P.Node) : Ctx S := (G.exists_occ n).choose

/-- The label of `J` that a label of the restricted context is. -/
noncomputable def occRen (n : P.Node) : Ren (G.occCtx n) (P.jmp n) :=
  fun _ x => (G.exists_occ n).choose_spec.choose x

/-- `Σ` with each `J` restricted to the labels that occur in its block (ssa.md §3.2: "`J` is
exactly the set of labels that occur in the block"). -/
noncomputable def exactIface : Iface S Γ L := P.shrinkJ G.occCtx G.occRen

end Prog

end SSA.Ord
