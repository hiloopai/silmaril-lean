module

public import Silmaril.SSA.Krishnaswami.Ord.Erase.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Erase.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Erase.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace STree

variable {Γ L : Ctx S}

/-- `D_β` is a tree with root `main`. -/
theorem rooted (t : STree S Γ L) : Rooted t.par :=
  proof_rooted t

/-- The name that `env` gives to a variable bound by the block `x` is `.bnd x`. -/
theorem env_bn_pos (t : STree S Γ L) {A : S.Ty} (x : Var t.N A) {B : S.Ty}
    (y : Var (t.pos x).tree.bnd B) : t.env.bn (t.pos x) y = .bnd (some ⟨A, x⟩) y :=
  proof_env_bn_pos t x y

/-- The names of the scope in which the children of the block `x` are checked. -/
theorem scopeName_some (t : STree S Γ L) {A : S.Ty} (x : Var t.N A) :
    extName (t.pos x).tree.bnd (consName (t.env.pn (t.pos x)) ((t.pos x).vname t.env))
        (t.env.bn (t.pos x))
      = t.iface.scopeName (some ⟨A, x⟩) ((t.pos x).vname t.env) :=
  proof_scopeName_some t x

/-- The induction of the proof of (R4), ssa.md §4.2: for each block `ℓ(x : A)` of the erasure, the
rule dom applies in the lexical scope and label context of the block, with `Γ' = Γ` and `J = K'`,
and the region of the derivation is the strict region at the block. -/
theorem exists_der_at (t : STree S Γ L) {A : S.Ty} (x : Var t.N A) :
    t.Good ((t.pos x).info t.env) x :=
  proof_exists_der_at t x

/-- (R4), ssa.md §4.2, for a strict region in the form `e; (τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ)`: there is a
derivation `Σ | Γ; L ⊢ D_β` at `main`, and `reg(D_β) = β`. -/
theorem exists_der (t : STree S Γ L) :
    ∃ d : t.iface.Der (fun _ => True) t.par Γ t.iface.inpName L t.iface.exitName none,
      d.reg t.prog = t.rgn :=
  proof_exists_der t

end STree

namespace SRgn

variable {Γ L : Ctx S}

/-- `D_β` is a tree with root `main`. -/
theorem rooted (β : SRgn S Γ L) : Rooted β.par := β.tree.rooted

/-- (R4), ssa.md §4.2: there is a derivation `Σ | Γ; L ⊢ D_β`, and `reg(D_β) = β`. -/
theorem exists_der (β : SRgn S Γ L) :
    ∃ d : β.iface.Der (fun _ => True) β.par Γ β.iface.inpName L β.iface.exitName none,
      d.reg β.prog = β.rgn :=
  β.tree_rgn ▸ β.tree.exists_der

/-- The derivation `Σ | Γ; L ⊢ D_β` of the erasure of `β`. -/
noncomputable def der (β : SRgn S Γ L) :
    β.iface.Der (fun _ => True) β.par Γ β.iface.inpName L β.iface.exitName none :=
  β.exists_der.choose

/-- (R4), ssa.md §4.2: `reg(D_β) = β`.  The equality is an equality of regions, as in the notes.

Differences from ssa.md:

* The notes erase a strict region "with distinct bound variables and labels".  Here names are
  de Bruijn indices and the names of the program are given by binders (`GVar`, `GLab`), so no
  such hypothesis is needed, and single assignment holds by construction.
* In the notes `J` is the set of labels that occur in `τ`.  Here `J` is the whole label context
  `K'` in which `τ` is typed, which `Tmr` allows; so `Prog.Exact` is not claimed for the erasure.
  The premise `J ⊆ K'` of the rule dom is then the identity, as `Γ' ⊆ Γ` is.  `Prog.exact`
  (Exact.lean) restricts each `J` to the labels that occur, and `SRgn.blocks` (Reorder.lean) is the
  erasure so restricted.
* The derivation is obtained from `exists_der` by choice: the rule dom is applied at each block
  by well-founded induction on the tree, in `Prop`. -/
theorem reg_der (β : SRgn S Γ L) : β.der.reg β.prog = β.rgn :=
  β.exists_der.choose_spec

/-- The erasure of a strict region `Γ ⊢ β ▷ L`, named `main`: a well-formed program of ordinary
SSA (ssa.md §4.2). -/
noncomputable def erase (β : SRgn S Γ L) : WfProg S Γ L where
  iface := β.iface
  prog := β.prog
  par := β.par
  rooted := β.rooted
  der := β.der

/-- The erasure satisfies `Σ | Γ; L ⊢ D_β`. -/
theorem derives (β : SRgn S Γ L) : β.iface.Derives (fun _ => True) β.par :=
  ⟨β.rooted, ⟨β.der⟩⟩

/-- (R4), ssa.md §4.2, for `SRgn.erase`: `reg(D_β) = β`. -/
theorem reg_erase (β : SRgn S Γ L) : β.erase.der.reg β.erase.prog = β.rgn := β.reg_der

end SRgn

end SSA.Ord
