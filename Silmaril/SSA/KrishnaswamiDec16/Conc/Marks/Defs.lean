module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Subst.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms
public import Mathlib.Util.CompileInductive

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Marks.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Computational and ghost variables (notes/concurrent/ghost.md, "Variables"; decision 40)

A variable of a context is computational or ghost.  The context stays a list of types, and the
marks are beside it: so an assertion, a formula, a label type and an effect, which may use both
kinds of variable, are over the context as before, and only a value in a computation is over the
computational part.

* `Comp Γ`: a marking of `Γ`: for each entry, `c` (computational, `x : A`) or `g` (ghost,
  `‖y : A‖`).  `Comp.all Γ`: every variable computational.
* `c.ctx`: **`Γᶜ`**, the computational part.  `(c.c).ctx = A :: c.ctx` and `(c.g).ctx = c.ctx` hold
  by `rfl`.  `c.incl : Ren c.ctx Γ`: the inclusion of `Γᶜ` in `Γ`.
* `v.lg`: a value over `Γᶜ`, as a logical term over `Γ`.  It is `v.ren c.incl`.
* `MRen c d`: a renaming of marked contexts: a renaming of the contexts and one of their
  computational parts, which agree.  `MSubst c d`: a substitution of marked contexts: a logical
  term over `Δ` for each variable of `Γ`, and a value over `Δᶜ` for each computational one,
  which agree (theorems.md (S3)).  So a computational variable gets a value, and a ghost
  variable any logical term.  Their lifts under a binder of each kind (`liftC`, `liftG`), the
  weakenings (`wkC`, `wkG`), the exchange of two computational variables (`swap`), and for a
  substitution the two extensions: by a value for a computational variable (`consC`), by a
  logical term for a ghost one (`consG`); `MSubst.one v` and `MSubst.gone e` are `[v/x]` and
  `[e/y]`.
* `Tm.lg_ren`, `Tm.lg_subst`: `lg` commutes with a renaming and with a substitution.
* `Model.cenv c γ`: the computational part of an environment.  `Model.val_lg`: the value of
  `v.lg` at `γ` is that of `v` at the computational part of `γ`.  `Model.cenv_renEnv`,
  `Model.cenv_substEnv`: the computational part of a renamed and of a substituted environment.
-/

@[expose] public section

noncomputable section

namespace SSA

variable {S : Sig}

/-- A marking of a context: each variable is computational (`c`) or ghost (`g`). -/
inductive Comp : Ctx S → Type
  | nil : Comp ([] : Ctx S)
  /-- `Γ, x : A` -/
  | c {Γ : Ctx S} {A : S.Ty} : Comp Γ → Comp (A :: Γ)
  /-- `Γ, ‖y : A‖` -/
  | g {Γ : Ctx S} {A : S.Ty} : Comp Γ → Comp (A :: Γ)

namespace Comp

/-- `Γᶜ`: the context of the computational variables.  It is by the recursor, and not by
equations: so `(c.c).ctx` is `A :: c.ctx` also where `A` is not yet known to the elaborator. -/
@[reducible]
def ctx {Γ : Ctx S} (m : Comp Γ) : Ctx S :=
  Comp.rec (motive := fun _ _ => Ctx S) [] (fun {_} {A} _ ih => A :: ih) (fun _ ih => ih) m

/-- The inclusion of the computational variables. -/
def incl : {Γ : Ctx S} → (c : Comp Γ) → Ren c.ctx Γ
  | _, .nil => fun _ x => nomatch x
  | _, .c m => m.incl.lift
  | _, .g m => m.incl.comp Ren.wk

/-- The marking with every variable computational. -/
def all : (Γ : Ctx S) → Comp Γ
  | [] => .nil
  | _ :: Γ => (all Γ).c

variable {Γ : Ctx S} {A : S.Ty}

theorem ctx_c (c : Comp Γ) : (c.c (A := A)).ctx = A :: c.ctx := rfl

theorem ctx_g (c : Comp Γ) : (c.g (A := A)).ctx = c.ctx := rfl

theorem incl_c (c : Comp Γ) : (c.c (A := A)).incl = c.incl.lift := rfl

theorem incl_g (c : Comp Γ) : (c.g (A := A)).incl = c.incl.comp Ren.wk := rfl

theorem ctx_all : (Γ : Ctx S) → (all Γ).ctx = Γ
  | [] => rfl
  | A :: Γ => congrArg (A :: ·) (ctx_all Γ)

end Comp

/-- A value over the computational variables, as a logical term. -/
abbrev Tm.lg {ε : Eff} {Γ : Ctx S} {c : Comp Γ} {A : S.Ty} (v : Tm S ε c.ctx A) : Tm S ε Γ A :=
  v.ren c.incl

/-! ## Renamings -/

/-- A renaming of marked contexts: it takes a computational variable to a computational one. -/
structure MRen {Γ Δ : Ctx S} (c : Comp Γ) (d : Comp Δ) where
  /-- on all the variables -/
  all : Ren Γ Δ
  /-- on the computational variables -/
  val : Ren c.ctx d.ctx
  sq : ∀ ⦃A : S.Ty⦄ (x : Var c.ctx A), d.incl (val x) = all (c.incl x)

namespace MRen

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

/-- The two components agree, as renamings. -/
theorem sq' (ρ : MRen c d) : ρ.val.comp d.incl = c.incl.comp ρ.all := by
  funext A x
  exact ρ.sq x

/-- The identity. -/
def id (c : Comp Γ) : MRen c c := ⟨Ren.id Γ, Ren.id c.ctx, fun _ _ => rfl⟩

/-- Composition, in diagram order. -/
def comp (ρ : MRen c d) (ρ' : MRen d e) : MRen c e :=
  ⟨ρ.all.comp ρ'.all, ρ.val.comp ρ'.val, fun _ x => by
    show e.incl (ρ'.val (ρ.val x)) = ρ'.all (ρ.all (c.incl x))
    rw [ρ'.sq, ρ.sq]⟩

/-- Under a computational binder. -/
def liftC (ρ : MRen c d) : MRen (c.c (A := A)) (d.c (A := A)) :=
  ⟨ρ.all.lift, ρ.val.lift, fun _ x => by
    cases x with
    | z => rfl
    | s x => exact congrArg Var.s (ρ.sq x)⟩

/-- Under a ghost binder. -/
def liftG (ρ : MRen c d) : MRen (c.g (A := A)) (d.g (A := A)) :=
  ⟨ρ.all.lift, ρ.val, fun _ x => congrArg Var.s (ρ.sq x)⟩

/-- Weakening by a computational variable. -/
def wkC : MRen c (c.c (A := A)) := ⟨Ren.wk, Ren.wk, fun _ _ => rfl⟩

/-- Weakening by a ghost variable. -/
def wkG : MRen c (c.g (A := A)) := ⟨Ren.wk, Ren.id c.ctx, fun _ _ => rfl⟩

/-- The exchange of the two newest variables, both computational. -/
def swap : MRen ((c.c (A := A)).c (A := B)) ((c.c (A := B)).c (A := A)) :=
  ⟨fun _ x => match x with
      | .z => .s .z
      | .s .z => .z
      | .s (.s x) => .s (.s x),
    fun _ x => match x with
      | .z => .s .z
      | .s .z => .z
      | .s (.s x) => .s (.s x),
    fun _ x => by
      match x with
      | .z => rfl
      | .s .z => rfl
      | .s (.s x) => rfl⟩

@[simp] theorem wkG_val : (wkG (c := c) (A := A)).val = Ren.id c.ctx := rfl

end MRen

namespace Tm

variable {Γ Δ : Ctx S} {c : Comp Γ} {d : Comp Δ} {A B : S.Ty} {ε : Eff}

/-- **`lg` commutes with a renaming.** -/
theorem lg_ren (v : Tm S ε c.ctx A) (ρ : MRen c d) : (v.ren ρ.val).lg = v.lg.ren ρ.all := by
  rw [Tm.lg, Tm.lg, ren_ren, ren_ren, ρ.sq']

/-- A value under one more computational variable. -/
theorem lg_wkC (v : Tm S ε c.ctx A) : (v.wk (B := B)).lg (c := c.c (A := B)) = v.lg.wk :=
  lg_ren v MRen.wkC

/-- A value under one more ghost variable. -/
theorem lg_wkG (v : Tm S ε c.ctx A) : Tm.lg (c := c.g (A := B)) v = v.lg.wk := by
  have h := lg_ren v (MRen.wkG (c := c) (A := B))
  rwa [MRen.wkG_val, ren_id] at h

end Tm

/-! ## Substitutions -/

/-- A substitution of marked contexts (theorems.md (S3)): a logical term for each variable, and a
value over the computational variables for each computational one. -/
structure MSubst {Γ Δ : Ctx S} (c : Comp Γ) (d : Comp Δ) where
  /-- on all the variables: logical terms -/
  all : Subst Γ Δ
  /-- on the computational variables: values -/
  val : Subst c.ctx d.ctx
  sq : ∀ ⦃A : S.Ty⦄ (x : Var c.ctx A), (val x).lg = all (c.incl x)

namespace MSubst

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A B : S.Ty}

/-- The two components agree, as substitutions. -/
theorem sq' (σ : MSubst c d) : Subst.renR σ.val d.incl = Subst.renL c.incl σ.all := by
  funext A x
  exact σ.sq x

/-- The identity. -/
def id (c : Comp Γ) : MSubst c c := ⟨Subst.id Γ, Subst.id c.ctx, fun _ _ => rfl⟩

/-- A renaming, as a substitution. -/
def ofRen (ρ : MRen c d) : MSubst c d :=
  ⟨Subst.ofRen ρ.all, Subst.ofRen ρ.val, fun _ x => congrArg Tm.var (ρ.sq x)⟩

/-- Under a computational binder. -/
def liftC (σ : MSubst c d) : MSubst (c.c (A := A)) (d.c (A := A)) :=
  ⟨σ.all.lift, σ.val.lift, fun _ x => by
    cases x with
    | z => rfl
    | s x =>
      show ((σ.val x).wk).lg (c := d.c (A := A)) = (σ.all (c.incl x)).wk
      rw [Tm.lg_wkC, σ.sq]⟩

/-- Under a ghost binder. -/
def liftG (σ : MSubst c d) : MSubst (c.g (A := A)) (d.g (A := A)) :=
  ⟨σ.all.lift, σ.val, fun _ x => by
    show Tm.lg (c := d.g (A := A)) (σ.val x) = (σ.all (c.incl x)).wk
    rw [Tm.lg_wkG, σ.sq]⟩

/-- A value for a computational variable. -/
def consC (σ : MSubst c d) (v : Tm S .pure d.ctx A) : MSubst (c.c (A := A)) d :=
  ⟨σ.all.cons v.lg, σ.val.cons v, fun _ x => by
    cases x with
    | z => rfl
    | s x => exact σ.sq x⟩

/-- A logical term for a ghost variable. -/
def consG (σ : MSubst c d) (t : Tm S .pure Δ A) : MSubst (c.g (A := A)) d :=
  ⟨σ.all.cons t, σ.val, fun _ x => σ.sq x⟩

/-- Weakening by a computational variable. -/
def wkC : MSubst c (c.c (A := A)) := ofRen MRen.wkC

/-- Weakening by a ghost variable. -/
def wkG : MSubst c (c.g (A := A)) := ofRen MRen.wkG

/-- `[v/x]`, for a computational variable. -/
abbrev one (v : Tm S .pure c.ctx A) : MSubst (c.c (A := A)) c := (id c).consC v

/-- `[e/y]`, for a ghost variable. -/
abbrev gone (t : Tm S .pure Γ A) : MSubst (c.g (A := A)) c := (id c).consG t

end MSubst

namespace Tm

variable {Γ Δ : Ctx S} {c : Comp Γ} {d : Comp Δ} {A : S.Ty} {ε : Eff}

/-- **`lg` commutes with a substitution.** -/
theorem lg_subst (v : Tm S ε c.ctx A) (σ : MSubst c d) :
    (v.subst σ.val).lg = v.lg.subst σ.all := by
  rw [Tm.lg, Tm.lg, ren_subst, subst_ren, σ.sq']

end Tm

namespace MSubst

variable {Γ Δ Θ : Ctx S} {c : Comp Γ} {d : Comp Δ} {e : Comp Θ} {A : S.Ty}

/-- Composition, in diagram order. -/
def comp (σ : MSubst c d) (τ : MSubst d e) : MSubst c e :=
  ⟨σ.all.comp τ.all, σ.val.comp τ.val, fun _ x => by
    show ((σ.val x).subst τ.val).lg = (σ.all (c.incl x)).subst τ.all
    rw [Tm.lg_subst, σ.sq]⟩

end MSubst

/-! ## Environments -/

namespace Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]

namespace ModelD16

variable (I : ModelD16 𝔸 S W) {Γ Δ : Ctx S} {A : S.Ty}

/-- The computational part of an environment. -/
def cenv (c : Comp Γ) (γ : I.env Γ) : I.env c.ctx := I.renEnv c.incl γ

end ModelD16

end Ref

end SSA
