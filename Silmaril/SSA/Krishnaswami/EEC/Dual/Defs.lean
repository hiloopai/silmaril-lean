module

public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Dual.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: the self-translation (notes §4.1, proofs.md §7.1 and §7.3)

The linear-use CPS duality of EEC†.

* Types: `VTy.dv` (`Aᵛ`) and `CTy.dc` (`Pᶜ`), with `Aᵛᵛ = A` and `Pᶜᶜ = P` (`VTy.dv_dv`,
  `CTy.dc_dc`).  Data types are fixed (`dv_ofTy`).  Returner types and label types are exchanged
  by `RTy.dl` and `LTy.dr`.
* Contexts and stoups: `Ctx.dv` and `Stoup.dc` (`Δᶜ` is `Pᶜ` for `z : P` and `R` for `−`).
* Terms: `Val.dv` (`vᵛ`) and `Cmp.dc` (`tᶜ`), with the clauses of proofs.md §7.1.  The terms are
  intrinsically typed, so the types of these two functions are Proposition 7.3:
  `Γ ⊢ v : A` gives `Γᵛ ⊢ vᵛ : Aᵛ`, and `Γ | Δ ⊢ t : Q` gives `Γᵛ | k : Qᶜ ⊢ tᶜ : Δᶜ`.

## Where the casts are

All the equations between types hold by `rfl` at each type constructor.  Three hold only
propositionally at a type *variable*, because both sides are stuck recursive functions:

* `dv_ofTy : (ofTy A)ᵛ = ofTy A`, needed for the three instruction formers `p v`, `f(v)`, `f(v; t)`;
* `RTy.dl_toC : S.dl.toC = S.toCᶜ` and `LTy.dr_toC : L.dr.toC = L.toCᶜ`, needed for iter and fix.

The term translation needs a cast along them in exactly five clauses.  The casts are isolated in
five term formers "at a propositionally equal type": `Val.popAt`, `Cmp.opdAt`, `Cmp.oplAt`,
`Cmp.iterAt`, `Cmp.fixAt` (section "Term formers at propositionally equal types").  Each takes
the equations as arguments, is the constructor when they are `rfl`, and commutes with renaming,
substitution and stoup substitution like the constructor; each lemma about them is proved by
`subst`.  The equations of `SSA/EEC/Eqv.lean` for iter and fix are restated for them at the end
of the file.  The general transports `Val.cast` and `Cmp.cast` are provided for statements such
as the involution (proofs.md §7.6), which compare terms across `Aᵛᵛ = A`.

## Renamings and substitutions

`Ren.dv` and `Subst.dv` translate renamings and substitutions variable by variable, so that
proofs.md §7.4(a) can be stated for simultaneous substitutions.  It is proved in
`SSA/EEC/DualSubst.lean`.
-/

@[expose] public section

namespace SSA

namespace EEC

/-! ## Types (notes §4.1) -/

mutual
/-- `Aᵛ`: the translation of a value type. -/
@[reducible]
def VTy.dv {B : Type} : VTy B → VTy B
  | .base X => .base X
  | .unit => .unit
  | .prod A A' => .prod A.dv A'.dv
  | .zero => .zero
  | .sum A A' => .sum A.dv A'.dv
  | .lolli P Q => .lolli Q.dc P.dc
/-- `Pᶜ`: the translation of a computation type. -/
@[reducible]
def CTy.dc {B : Type} : CTy B → CTy B
  | .ans => .one
  | .one => .ans
  | .tensor A P => .arr A.dv P.dc
  | .arr A P => .tensor A.dv P.dc
  | .with_ P Q => .oplus P.dc Q.dc
  | .top => .empty
  | .oplus P Q => .with_ P.dc Q.dc
  | .empty => .top
end

section TypeClauses

variable {B : Type}

@[simp] theorem VTy.dv_base (X : B) : (VTy.base X).dv = .base X := rfl

@[simp] theorem VTy.dv_unit : (VTy.unit : VTy B).dv = .unit := rfl

@[simp] theorem VTy.dv_prod (A A' : VTy B) : (VTy.prod A A').dv = .prod A.dv A'.dv := rfl

@[simp] theorem VTy.dv_zero : (VTy.zero : VTy B).dv = .zero := rfl

@[simp] theorem VTy.dv_sum (A A' : VTy B) : (VTy.sum A A').dv = .sum A.dv A'.dv := rfl

@[simp] theorem VTy.dv_lolli (P Q : CTy B) : (VTy.lolli P Q).dv = .lolli Q.dc P.dc := rfl

/-- `(U P)ᵛ = Pᶜ ⊸ R`: an instance of the clause for `⊸`. -/
theorem VTy.dv_U (P : CTy B) : (VTy.U P).dv = .lolli P.dc .ans := rfl

@[simp] theorem CTy.dc_ans : (CTy.ans : CTy B).dc = .one := rfl

@[simp] theorem CTy.dc_one : (CTy.one : CTy B).dc = .ans := rfl

@[simp] theorem CTy.dc_tensor (A : VTy B) (P : CTy B) : (CTy.tensor A P).dc = .arr A.dv P.dc := rfl

@[simp] theorem CTy.dc_arr (A : VTy B) (P : CTy B) : (CTy.arr A P).dc = .tensor A.dv P.dc := rfl

@[simp] theorem CTy.dc_with (P Q : CTy B) : (CTy.with_ P Q).dc = .oplus P.dc Q.dc := rfl

@[simp] theorem CTy.dc_top : (CTy.top : CTy B).dc = .empty := rfl

@[simp] theorem CTy.dc_oplus (P Q : CTy B) : (CTy.oplus P Q).dc = .with_ P.dc Q.dc := rfl

@[simp] theorem CTy.dc_empty : (CTy.empty : CTy B).dc = .top := rfl

/-- `(F A)ᶜ = Aᵛ ⇒ R`. -/
theorem CTy.dc_F (A : VTy B) : (CTy.F A).dc = .arr A.dv .ans := rfl

/-! ### Returner types and label types are exchanged -/

/-- The label type `Sᶜ` of a returner type: `(F A)ᶜ = Aᵛ ⇒ R`, `(S ⊕ S')ᶜ = Sᶜ & S'ᶜ`, `∅ᶜ = ⊤`. -/
@[reducible]
def RTy.dl : RTy B → LTy B
  | .ret A => .arr A.dv
  | .oplus S S' => .with_ S.dl S'.dl
  | .empty => .top

/-- The returner type `Lᶜ` of a label type: `(A ⇒ R)ᶜ = F Aᵛ`, `(L & M)ᶜ = Lᶜ ⊕ Mᶜ`, `⊤ᶜ = ∅`. -/
@[reducible]
def LTy.dr : LTy B → RTy B
  | .arr A => .ret A.dv
  | .with_ L M => .oplus L.dr M.dr
  | .top => .empty

end TypeClauses

/-! ## Contexts, stoups and variables -/

variable {S : Sig}

/-- `Γᵛ`: the translation of a context, type by type. -/
@[reducible]
def Ctx.dv : Ctx S → Ctx S
  | [] => []
  | A :: Γ => A.dv :: Ctx.dv Γ

/-- `Δᶜ`: the translation of a stoup is a computation type, `Pᶜ` for `z : P` and `R` for the
empty stoup (proofs.md §7.1). -/
@[reducible]
def Stoup.dc : Stoup S → CTy S.Base
  | none => .ans
  | some P => P.dc

/-- `xᵛ ≡ x`: the same de Bruijn index, in the translated context. -/
def Var.dv : {Γ : Ctx S} → {A : VTy S.Base} → Var Γ A → Var (Ctx.dv Γ) A.dv
  | _, _, .z => .z
  | _, _, .s x => .s x.dv

/-! ## Transport along equations between types

The general transports.  The term translation does not use them: it uses the five term formers
of the next section. -/

/-- Transport a value along equations between contexts and between types. -/
def Val.cast {Γ Γ' : Ctx S} {A A' : VTy S.Base} (hΓ : Γ = Γ') (hA : A = A') (v : Val S Γ A) :
    Val S Γ' A' :=
  match hΓ, hA, v with
  | rfl, rfl, v => v

/-- Transport a computation along equations between contexts, stoups and types. -/
def Cmp.cast {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (hP : P = P') (t : Cmp S Γ Δ P) : Cmp S Γ' Δ' P' :=
  match hΓ, hΔ, hP, t with
  | rfl, rfl, rfl, t => t

/-! ## Term formers at propositionally equal types

The three instruction formers at types `A`, `B` equal to the data types of the instruction, and
iter and fix at computation types equal to returner types and label types.  With `rfl` for the
equations they are the constructors. -/

/-- `p v` at types equal to the source and target of `p`. -/
def Val.popAt {Γ : Ctx S} (p : S.POp) {A B : VTy S.Base} (hA : ofTy (S.psrc p) = A)
    (hB : ofTy (S.ptrg p) = B) (v : Val S Γ A) : Val S Γ B :=
  match hA, hB, v with
  | rfl, rfl, v => .pop p v

/-- `f(v)` at types equal to the source and target of `f`. -/
def Cmp.opdAt {Γ : Ctx S} (f : S.EOp) {A B : VTy S.Base} (hA : ofTy (S.esrc f) = A)
    (hB : ofTy (S.etrg f) = B) (v : Val S Γ A) : Cmp S Γ none (.F B) :=
  match hA, hB, v with
  | rfl, rfl, v => .opd f v

/-- `f(v; t)` at types equal to the source and target of `f`. -/
def Cmp.oplAt {Γ : Ctx S} {Δ : Stoup S} (f : S.EOp) {A B : VTy S.Base}
    (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) (v : Val S Γ A)
    (t : Cmp S Γ Δ (.arr B .ans)) : Cmp S Γ Δ .ans :=
  match hA, hB, v, t with
  | rfl, rfl, v, t => .opl f v t

/-- `iter s (z. t)` at computation types equal to returner types. -/
def Cmp.iterAt {Γ : Ctx S} {Δ : Stoup S} {S₁ S₂ : RTy S.Base} {P₁ P₂ : CTy S.Base}
    (h₁ : S₁.toC = P₁) (h₂ : S₂.toC = P₂) (s : Cmp S Γ Δ P₁)
    (t : Cmp S Γ (some P₁) (.oplus P₂ P₁)) : Cmp S Γ Δ P₂ :=
  match h₁, h₂, s, t with
  | rfl, rfl, s, t => .iter s t

/-- `fix s (k. t)` at computation types equal to label types. -/
def Cmp.fixAt {Γ : Ctx S} {Δ : Stoup S} {L M : LTy S.Base} {P Q : CTy S.Base}
    (hL : L.toC = P) (hM : M.toC = Q) (s : Cmp S Γ Δ P)
    (t : Cmp S Γ (some (.with_ P Q)) Q) : Cmp S Γ Δ Q :=
  match hL, hM, s, t with
  | rfl, rfl, s, t => .fix s t

/-- `ρᵛ`: the translation of a renaming. -/
def Ren.dv : {Γ Γ' : Ctx S} → Ren Γ Γ' → Ren (Ctx.dv Γ) (Ctx.dv Γ')
  | [], _, _ => fun _ x => nomatch x
  | _ :: _, _, ρ => fun _ x =>
    match x with
    | .z => (ρ .z).dv
    | .s y => Ren.dv (fun _ z => ρ (.s z)) y

end EEC

end SSA
