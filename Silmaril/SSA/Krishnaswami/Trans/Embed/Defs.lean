module

public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The two small calculi inside EEC† (notes §3, proofs.md §4.1)

* `EEC.ofCtx`, `EEC.ofLTy`, `EEC.ofCTy`: contexts, label types and the computation types of λ_lab
  as contexts and types of EEC†.  Data types are embedded by `EEC.ofTy` (`SSA/EEC/Syntax.lean`).
* `Var.emb`, `Tm.toVal`: a pure λ_iter term is an EEC† value with the same syntax (notes §3.1).
* `EEC.Cmp.ret`, `EEC.Cmp.letF`: the derived forms `F v` and `let F x = t; u` (notes §2.3).
* `Tm.E`: the call-by-value embedding `E⟦a⟧` of λ_iter into the direct fragment (notes §3.1).
* `LTm.toCmp`: label terms and regions of λ_lab are EEC† computations (notes §3.2).

Proposition 4.1 of proofs.md (`E` preserves typing: if `Γ ⊢ a : A` then `Γ | − ⊢ E⟦a⟧ : F A`) holds
by construction: `Tm.E` is a function between the intrinsically typed syntaxes.  The same is
true of the statement that the rules of λ_lab are instances of those of EEC† (notes §3.2), which
is the function `LTm.toCmp`.

Each definition has its defining clauses as `rfl` lemmas tagged `simp` (`Tm.E_var`, …,
`LTm.toCmp_slet`).  That the embeddings commute with renaming, with substitution of values and
with substitution for the stoup is in `SSA/Trans/EmbedSubst.lean`; what they denote in a model is
in `SSA/Trans/Fragments.lean`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace EEC

/-! ## Types and contexts -/

/-- A context of data types as a context of EEC†. -/
abbrev ofCtx (Γ : SSA.Ctx S) : Ctx S := Γ.map ofTy

/-- A label type of λ_lab as a label type of EEC†. -/
@[reducible]
def ofLTy {B : Type} : SSA.LTy B → LTy B
  | .arr A => .arr (ofTy A)
  | .prod L M => .with_ (ofLTy L) (ofLTy M)
  | .top => .top

/-- A computation type of λ_lab as a computation type of EEC†: a label type, or `R`. -/
@[reducible]
def ofCTy {B : Type} : SSA.CTy B → CTy B
  | .lab L => (ofLTy L).toC
  | .reg => .ans

@[simp] theorem ofCtx_nil : ofCtx ([] : SSA.Ctx S) = [] := rfl

@[simp] theorem ofCtx_cons (A : S.Ty) (Γ : SSA.Ctx S) : ofCtx (A :: Γ) = ofTy A :: ofCtx Γ := rfl

/-! ## Derived forms (notes §2.3) -/

/-- `F v := F v ⊗ ∗`. -/
abbrev Cmp.ret {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A) : Cmp S Γ none (.F A) :=
  .tens v .star

/-- `let F x = t; u := let F x ⊗ z = t; let ∗ = z; u`, for `u` with empty stoup. -/
abbrev Cmp.letF {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}
    (t : Cmp S Γ Δ (.F A)) (u : Cmp S (A :: Γ) none P) : Cmp S Γ Δ P :=
  .lettens t (.letstar .stoup u)

end EEC

open EEC (ofTy ofCtx ofLTy ofCTy)

/-! ## Values -/

/-- A variable of a context of data types is a variable of the embedded context. -/
def Var.emb : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → EEC.Var (ofCtx Γ) (ofTy A)
  | _, _, .z => .z
  | _, _, .s x => .s x.emb

namespace Tm

/-- `toVal`, with the effect as a hypothesis, so that the recursion is structural. -/
def toValAux : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → ε = .pure →
    EEC.Val S (ofCtx Γ) (ofTy A)
  | _, _, _, .var x, _ => .var x.emb
  | _, _, _, .pop p v, h => .pop p (v.toValAux h)
  | _, _, _, .let_ v w, h => .let_ (v.toValAux h) (w.toValAux h)
  | _, _, _, .unit, _ => .unit
  | _, _, _, .pair v w, h => .pair (v.toValAux h) (w.toValAux h)
  | _, _, _, .letpair v w, h => .letpair (v.toValAux h) (w.toValAux h)
  | _, _, _, .inl v, h => .inl (v.toValAux h)
  | _, _, _, .inr v, h => .inr (v.toValAux h)
  | _, _, _, .case v w₁ w₂, h => .case (v.toValAux h) (w₁.toValAux h) (w₂.toValAux h)
  | _, _, _, .abort v, h => .abort (v.toValAux h)

/-- A pure λ_iter term is an EEC† value with the same syntax (notes §3.1). -/
def toVal {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) : EEC.Val S (ofCtx Γ) (ofTy A) :=
  v.toValAux rfl

/-! ## The direct fragment: `E` (notes §3.1) -/

/-- The body of the loop in `E⟦iter a {ιr x : b}⟧`, given `E⟦b⟧`:
`z. let F x = z; let F w = E⟦b⟧; case w {ιl y. inl (F y); ιr x'. inr (F x')}`.
It has type `F B ⊕ F A` in stoup `z : F A`. -/
abbrev iterBody {Γ : EEC.Ctx S} {A B : EEC.VTy S.Base}
    (t : EEC.Cmp S (A :: Γ) none (.F (.sum B A))) :
    EEC.Cmp S Γ (some (.F A)) (.oplus (.F B) (.F A)) :=
  .letF .stoup (.letF t (.case (.var .z) (.inl (.ret (.var .z))) (.inr (.ret (.var .z)))))

/-- `E⟦a⟧`: the call-by-value embedding of λ_iter into the direct fragment of EEC† (notes §3.1).
That it lands in `Γ | − ⊢ E⟦a⟧ : F A` is Proposition 4.1 of proofs.md. -/
def E : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A →
    EEC.Cmp S (ofCtx Γ) none (.F (ofTy A))
  | _, _, _, .var x => .ret (.var x.emb)
  | _, _, _, .pop p a => .letF a.E (.ret (.pop p (.var .z)))
  | _, _, _, .eop f a => .letF a.E (.opd f (.var .z))
  | _, _, _, .let_ a b => .letF a.E b.E
  | _, _, _, .unit => .ret .unit
  | _, _, _, .pair a b => .letF a.E (.letF b.E.wk (.ret (.pair (.var (.s .z)) (.var .z))))
  | _, _, _, .letpair a c => .letF a.E (.letpair (.var .z) (c.E.ren EEC.Ren.wk.lift.lift))
  | _, _, _, .inl a => .letF a.E (.ret (.inl (.var .z)))
  | _, _, _, .inr a => .letF a.E (.ret (.inr (.var .z)))
  | _, _, _, .case a b c => .letF a.E (.case (.var .z) b.E.wk₁ c.E.wk₁)
  | _, _, _, .abort a => .letF a.E (.abort (.var .z))
  | _, _, _, .iter (A := A) (B := B) a b =>
      .iter (S₁ := .ret (ofTy A)) (S₂ := .ret (ofTy B)) a.E (iterBody b.E)

end Tm

/-! ## The label fragment (notes §3.2) -/

namespace LTm

/-- A label term `Γ | k : L ⊢ t : M` or a region `Γ | k : L ⊢ r : R` of λ_lab is an EEC†
computation with stoup `k : L` (notes §3.2).  The instruction `let x = f(v); r` is the derived
form `f(v; λx. r)`; every other term former is the EEC† term former of the same name. -/
def toCmp : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    EEC.Cmp S (ofCtx Γ) (some (ofLTy L).toC) (ofCTy P)
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst t.toCmp
  | _, _, _, .snd t => .snd t.toCmp
  | _, _, _, .pair t s => .pair t.toCmp s.toCmp
  | _, _, _, .top => .top
  | Γ, _, _, .lam (A := A) r => .lam (toCmp (Γ := A :: Γ) (P := .reg) r)
  | _, _, _, .fix (L' := L') (M := M) s t => .fix (L := ofLTy L') (M := ofLTy M) s.toCmp t.toCmp
  | _, _, _, .app t v => .app t.toCmp v.toVal
  | _, _, _, .let_ v r => .let_ v.toVal r.toCmp
  | _, _, _, .op f v r => .opl f v.toVal (.lam r.toCmp)
  | _, _, _, .letpair v r => .letpair v.toVal r.toCmp
  | _, _, _, .case v r₁ r₂ => .case v.toVal r₁.toCmp r₂.toCmp
  | _, _, _, .abort v => .abort v.toVal
  | _, _, _, .slet t u => .slet t.toCmp u.toCmp

end LTm

end SSA
