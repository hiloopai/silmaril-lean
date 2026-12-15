module

public import Silmaril.SSA.Krishnaswami.Ord.Dominance.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Dominance

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Dominance.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-- The labels of `N` that satisfy `q` can be listed as a context, each once. -/
theorem exists_enum : (N : Ctx S) → (q : ∀ ⦃A : S.Ty⦄, Var N A → Prop) →
    ∃ (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var N A),
      (∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c') ∧
      (∀ ⦃A : S.Ty⦄ (c : Var C A), q (ch c)) ∧
      (∀ ⦃A : S.Ty⦄ (x : Var N A), q x → ∃ c : Var C A, ch c = x) :=
  proof_exists_enum

namespace Iface

variable {Γ L : Ctx S} (P : Iface S Γ L)

/-- The names of the scope `Γ, x : A, Δ`: those of `Γ` and the variables that `n` binds. -/
theorem names_scopeName (n : P.Node) {Γs : Ctx S} (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) :
    names (P.scopeName n ν) = names ν ∪ P.flow.bound n :=
  proof_names_scopeName P n ν

/-- The names of `K'`: those of `K` and the labels of the children. -/
theorem names_labName {Ks : Ctx S} (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
    (κ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) :
    names (P.labName C ch κ) = names κ ∪ names fun _ c => (GLab.blk (ch c) : P.LabName _) :=
  proof_names_labName P C ch κ

variable (keep : Lab P.N → Prop)

variable (par : P.KLab keep → Option (P.KLab keep))

variable {P keep par}

/-- The labels of the children of `n`, as listed by `C`. -/
theorem names_children {n : Option (P.KLab keep)} {C : Ctx S}
    {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩)
    (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n)
    (hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2) :
    (names fun _ c => (GLab.blk (ch c) : P.LabName _)) = (P.flowOn keep).lab '' {c | par c = n} :=
  proof_names_children hk hpar hsurj

/-- A derivation is a derivation by the rule dom on sets of names. -/
theorem Der.scoped {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : (P.flowOn keep).Scoped par n (names νΓ) (names νK) :=
  Der.proof_scoped d

/-- Conversely, a tree that satisfies the description of §3.5 has a derivation. -/
theorem exists_der (h : (P.flowOn keep).IsDer par) :
    Nonempty (P.Der keep par Γ P.inpName L P.exitName none) :=
  proof_exists_der h

/-- §3.5: `Σ | Γ; L ⊢ D` holds exactly when `D` is a tree in which every block satisfies the scope
premise for `scope_D` and the jump premise for `K'_D`. -/
theorem derives_iff : P.Derives keep par ↔ (P.flowOn keep).IsDer par :=
  proof_derives_iff

/-! ## (D1) and (D2) -/

/-- (D1) Soundness.  If `Σ | Γ; L ⊢ D` then every path from `main` to a block passes through every
ancestor of that block in `D`. -/
theorem Derives.anc_mem_path (h : P.Derives keep par) {n a : Option (P.KLab keep)}
    {l : List (Option (P.KLab keep))} (hl : (P.flowOn keep).Path none n l) (ha : Anc par a n) :
    a ∈ l :=
  (derives_iff.1 h).anc_mem_path hl ha

/-- (D1): ancestors in `D` are dominators. -/
theorem Derives.dom (h : P.Derives keep par) {n a : Option (P.KLab keep)} (ha : Anc par a n) :
    (P.flowOn keep).Dom a n :=
  (derives_iff.1 h).anc_dom ha

/-- (D1): strict ancestors in `D` are strict dominators. -/
theorem Derives.sdom (h : P.Derives keep par) {n a : Option (P.KLab keep)} (ha : SAnc par a n) :
    (P.flowOn keep).SDom a n :=
  (derives_iff.1 h).sanc_sdom ha

/-- (D1): every variable a block uses is in `Γ` or is bound by a block that strictly dominates
it: it is an input, the parameter of a strict dominator, or in the `Δ` of a strict dominator. -/
theorem Derives.use_sdom (h : P.Derives keep par) (n : Option (P.KLab keep)) {A : S.Ty}
    (x : Var (P.use (n.map Subtype.val)) A) :
    (∃ y : Var Γ A, P.useName _ x = .inp y) ∨
      ∃ p : Option (P.KLab keep), (P.flowOn keep).SDom p n ∧
        ((∃ y : Var (P.bnd (p.map Subtype.val)) A, P.useName _ x = .bnd _ y) ∨
          ∃ e : Var (ent (p.map Subtype.val)) A, P.useName _ x = P.entName _ e) :=
  Derives.proof_use_sdom h n x

/-- (D2) The dominator tree is the best derivation.  Suppose every block is reachable.  If some
`D` is a derivation, then so is the dominator tree `T` of the control-flow graph, the tree in
which the parent of each block is its immediate dominator. -/
theorem Derives.domTree {D T : P.KLab keep → Option (P.KLab keep)}
    (hreach : ∀ b, (P.flowOn keep).Reach (some b)) (hD : P.Derives keep D)
    (hT : ∀ b, (P.flowOn keep).IsIdom (T b) b) : P.Derives keep T :=
  derives_iff.2 ((derives_iff.1 hD).domTree hreach hT)

/-- (D2): when every block is reachable the dominator tree exists, and it is a derivation if
there is any derivation. -/
theorem Derives.exists_domTree {D : P.KLab keep → Option (P.KLab keep)}
    (hreach : ∀ b, (P.flowOn keep).Reach (some b)) (hD : P.Derives keep D) :
    ∃ T : P.KLab keep → Option (P.KLab keep),
      (∀ b, (P.flowOn keep).IsIdom (T b) b) ∧ P.Derives keep T :=
  let ⟨T, hT⟩ := Flow.exists_domTree hreach
  ⟨T, hT, hD.domTree hreach hT⟩

/-- (D2): the strict ancestors of a block in the dominator tree are its strict dominators. -/
theorem sanc_domTree_iff {T : P.KLab keep → Option (P.KLab keep)}
    (hreach : ∀ b, (P.flowOn keep).Reach (some b)) (hT : ∀ b, (P.flowOn keep).IsIdom (T b) b)
    {a : Option (P.KLab keep)} {b : P.KLab keep} :
    SAnc T a (some b) ↔ (P.flowOn keep).SDom a (some b) :=
  Flow.sanc_domTree_iff hreach hT

end Iface

end SSA.Ord
