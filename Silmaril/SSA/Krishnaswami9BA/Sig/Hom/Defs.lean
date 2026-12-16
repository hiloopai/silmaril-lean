module

public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms
public import Silmaril.SSA.Krishnaswami9BA.Iter.Syntax.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Hom.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Morphisms of signatures, and the renaming of values along one
(notes/concurrent/model.md 5.14; plan decision 53)

A morphism of signatures maps base types, pure instructions and actions, and keeps the types of
arguments and results.  On terms it is a renaming: each instruction goes to its image, each type
to its image, and every former to itself.

* `Ty.map`, `LTy.map`, `CTy.map`: a map of base types, on types, label types and computation
  types.  `Ty.map_id`, `Ty.map_map` and the same for the other two.
* `Sig.Hom S S'`: **a morphism of signatures**.  `Sig.Hom.id`, `Sig.Hom.comp`.
* `Var.map`, `Tm.map`: the renaming of variables and of values and terms of λ_iter.
* `Ren.Over h ρ ρ'`, `Subst.Over h σ σ'`: a renaming, or a substitution, of the images that is
  the image of `ρ`, or of `σ`, at each variable.  `Subst.map h σ` is one (`Subst.map_over`).
* `Tm.map_ren`, `Tm.map_up`, `Tm.map_subst`: **the renaming along a morphism commutes with the
  renaming of variables, with subsumption and with substitution**; `Tm.map_wk`, `Tm.map_subst₁`,
  `Tm.map_subst₂`, `Tm.map_substTop`, `Tm.map_subst_pair` for the shapes of the rules.
* `VEqv.map`: **an equation between values goes along a morphism.**
-/

@[expose] public section

namespace SSA

/-! ## Types -/

/-- A map of base types, on types. -/
@[reducible]
def Ty.map {B B' : Type} (f : B → B') : Ty B → Ty B'
  | .base b => .base (f b)
  | .unit => .unit
  | .prod A C => .prod (A.map f) (C.map f)
  | .zero => .zero
  | .sum A C => .sum (A.map f) (C.map f)

/-- A map of base types, on label types. -/
@[reducible]
def LTy.map {B B' : Type} (f : B → B') : LTy B → LTy B'
  | .arr A => .arr (A.map f)
  | .prod L M => .prod (L.map f) (M.map f)
  | .top => .top

/-- A map of base types, on computation types. -/
@[reducible]
def CTy.map {B B' : Type} (f : B → B') : CTy B → CTy B'
  | .lab L => .lab (L.map f)
  | .reg => .reg

@[simp]
theorem Ty.map_id {B : Type} (A : Ty B) : A.map id = A := by
  induction A <;> simp_all [Ty.map]

theorem Ty.map_map {B B' B'' : Type} (f : B → B') (g : B' → B'') (A : Ty B) :
    (A.map f).map g = A.map (g ∘ f) := by
  induction A <;> simp_all [Ty.map]

@[simp]
theorem LTy.map_id {B : Type} (L : LTy B) : L.map id = L := by
  induction L <;> simp_all [LTy.map]

theorem LTy.map_map {B B' B'' : Type} (f : B → B') (g : B' → B'') (L : LTy B) :
    (L.map f).map g = L.map (g ∘ f) := by
  induction L <;> simp_all [LTy.map, Ty.map_map]

@[simp]
theorem CTy.map_id {B : Type} (P : CTy B) : P.map id = P := by
  cases P <;> simp [CTy.map]

theorem CTy.map_map {B B' B'' : Type} (f : B → B') (g : B' → B'') (P : CTy B) :
    (P.map f).map g = P.map (g ∘ f) := by
  cases P <;> simp [CTy.map, LTy.map_map]

/-! ## Morphisms of signatures -/

/-- **A morphism of signatures**: a map of base types, of pure instructions and of actions that
keeps the types of arguments and results. -/
structure Sig.Hom (S S' : Sig) where
  /-- on base types -/
  base : S.Base → S'.Base
  /-- on pure instructions -/
  pop : S.POp → S'.POp
  /-- on actions -/
  eop : S.EOp → S'.EOp
  psrc : ∀ p, S'.psrc (pop p) = (S.psrc p).map base
  ptrg : ∀ p, S'.ptrg (pop p) = (S.ptrg p).map base
  esrc : ∀ f, S'.esrc (eop f) = (S.esrc f).map base
  etrg : ∀ f, S'.etrg (eop f) = (S.etrg f).map base

namespace Sig.Hom

variable {S S' S'' : Sig}

/-- On types. -/
abbrev ty (h : Sig.Hom S S') : S.Ty → S'.Ty := Ty.map h.base

/-- On contexts. -/
abbrev ctx (h : Sig.Hom S S') : Ctx S → Ctx S' := List.map h.ty

/-- On label types. -/
abbrev lty (h : Sig.Hom S S') : S.LTy → S'.LTy := LTy.map h.base

/-- On computation types. -/
abbrev cty (h : Sig.Hom S S') : S.CTy → S'.CTy := CTy.map h.base

/-- The identity. -/
def id (S : Sig) : Sig.Hom S S where
  base := _root_.id
  pop := _root_.id
  eop := _root_.id
  psrc _ := (Ty.map_id _).symm
  ptrg _ := (Ty.map_id _).symm
  esrc _ := (Ty.map_id _).symm
  etrg _ := (Ty.map_id _).symm

/-- Composition, in diagram order. -/
def comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') : Sig.Hom S S'' where
  base := g.base ∘ h.base
  pop := g.pop ∘ h.pop
  eop := g.eop ∘ h.eop
  psrc p := by rw [Function.comp_apply, g.psrc, h.psrc, Ty.map_map]
  ptrg p := by rw [Function.comp_apply, g.ptrg, h.ptrg, Ty.map_map]
  esrc f := by rw [Function.comp_apply, g.esrc, h.esrc, Ty.map_map]
  etrg f := by rw [Function.comp_apply, g.etrg, h.etrg, Ty.map_map]

/-- The image of a designated action of choice. -/
def flip (h : Sig.Hom S S') (F : S.Flip) : S'.Flip where
  op := h.eop F.op
  src := (h.esrc F.op).trans (congrArg h.ty F.src)
  trg := (h.etrg F.op).trans (congrArg h.ty F.trg)

end Sig.Hom

variable {S S' : Sig}

/-! ## Variables and values -/

/-- The image of a variable. -/
def Var.map (h : Sig.Hom S S') : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → Var (h.ctx Γ) (h.ty A)
  | _, _, .z => .z
  | _, _, .s x => .s (x.map h)

theorem Tm.castTy_castTy {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (e : A = B) (e' : B = C)
    (v : Tm S ε Γ A) : Tm.castTy e' (Tm.castTy e v) = Tm.castTy (e.trans e') v := by
  subst e e'
  rfl

@[simp]
theorem Tm.castTy_rfl {ε : Eff} {Γ : Ctx S} {A : S.Ty} (v : Tm S ε Γ A) : Tm.castTy rfl v = v :=
  rfl

theorem Tm.up_castTy {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (e : A = B) (v : Tm S .pure Γ A) :
    (Tm.castTy e v).up (ε := ε) = Tm.castTy e v.up := by
  subst e
  rfl

/-- **The renaming of a term of λ_iter along a morphism.** -/
def Tm.map (h : Sig.Hom S S') : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A →
    Tm S' ε (h.ctx Γ) (h.ty A)
  | _, _, _, .var x => .var (x.map h)
  | _, _, _, .pop p a => Tm.castTy (h.ptrg p) (.pop (h.pop p) (Tm.castTy (h.psrc p).symm (a.map h)))
  | _, _, _, .eop f a => Tm.castTy (h.etrg f) (.eop (h.eop f) (Tm.castTy (h.esrc f).symm (a.map h)))
  | _, _, _, .let_ a b => .let_ (a.map h) (b.map h)
  | _, _, _, .unit => .unit
  | _, _, _, .pair a b => .pair (a.map h) (b.map h)
  | _, _, _, .letpair a c => .letpair (a.map h) (c.map h)
  | _, _, _, .inl a => .inl (a.map h)
  | _, _, _, .inr a => .inr (a.map h)
  | _, _, _, .case a b c => .case (a.map h) (b.map h) (c.map h)
  | _, _, _, .abort a => .abort (a.map h)
  | _, _, _, .iter a b => .iter (a.map h) (b.map h)

theorem Tm.map_castTy (h : Sig.Hom S S') {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (e : A = B)
    (v : Tm S ε Γ A) : (Tm.castTy e v).map h = Tm.castTy (congrArg h.ty e) (v.map h) := by
  subst e
  rfl

/-! ## Renamings and substitutions over a morphism -/

/-- `ρ'` is the image of `ρ` at each variable. -/
def Ren.Over (h : Sig.Hom S S') {Γ Δ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren (h.ctx Γ) (h.ctx Δ)) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), ρ' (x.map h) = (ρ x).map h

namespace Ren.Over

variable {h : Sig.Hom S S'} {Γ Δ : Ctx S}

theorem id : Ren.Over h (Ren.id Γ) (Ren.id (h.ctx Γ)) := fun _ _ => rfl

theorem wk {A : S.Ty} : Ren.Over h (Ren.wk (Γ := Γ) (A := A)) Ren.wk := fun _ _ => rfl

end Ren.Over

/-- `σ'` is the image of `σ` at each variable. -/
def Subst.Over (h : Sig.Hom S S') {Γ Δ : Ctx S} (σ : Subst Γ Δ) (σ' : Subst (h.ctx Γ) (h.ctx Δ)) :
    Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), σ' (x.map h) = (σ x).map h

/-- The image of a substitution: the substitution of the images that is the image at each
variable. -/
def Subst.map (h : Sig.Hom S S') : {Γ Δ : Ctx S} → Subst Γ Δ → Subst (h.ctx Γ) (h.ctx Δ)
  | [], _, _ => fun _ x => nomatch x
  | _ :: _, _, σ => fun _ x =>
    match x with
    | .z => (σ .z).map h
    | .s x => Subst.map h (fun _ y => σ (.s y)) x

end SSA
