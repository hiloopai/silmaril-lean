module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Version.Flat.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Typed
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Typed.Check

/-! # Typing survives versioning and name-resolution elaboration

**Elaboration** (`body_typed'`). Suppose the name map agrees with an SSA
bound context (`Agree`): every typed register resolves to a slot of its
type. Suppose also that label types agree with the label index. Then an RTL
body that passes `bodyTyped (labelJump lty)` elaborates to flat code with a
typed `Body` witness. Binders shadow (`agree_bind'`): the newest binding is
slot `0`, and older slots shift by one. This is exactly the de Bruijn lookup
of `bindName`.

**Versioning** (`body_version_typed'`). Suppose a source body passes
`bodyTyped (packJump lenv lty)`. Take any versioned context that holds each
register's type at its current version (`VAgree`). Then the versioned body,
read back as a body, passes `bodyTyped (labelJump lty)`. Its pieces:
- version updates (`vagree_set'`): a new binder `(x, d + 1)` becomes
  current for `x` and leaves other registers current. Freshness is not
  needed, because versions of different registers never collide;
- renamed operands keep their types;
- packed arguments (`packTyOf_pack'`): a jump to a destination with layout
  `ys` carries the argument and the packet of the current versions of `ys`.
  The packet has the packet type, provided every packed register is
  definitely initialized.

**Checked injections** (`opCheck_typed'`, `body_typedD'`,
`body_version_typedD'`). `bodyTypedD decl` checks each `let1 x o` against
the declared type `decl x`. A raw injection is typed by an expected sum
`A + B` and its payload; it is never synthesized.
- Elaboration emits the injection unannotated, and the SSA derivation
  supplies the other summand from the expected type.
- Versioned binders inherit their register's declaration,
  `(x, n) ↦ decl x`, so the check survives versioning.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (Body)

universe w

variable {V K : Type w} {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] [DecidableEq V]

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **Binders shadow.** -/
theorem agree_bind' {n : Nat} {names : Names V n} {γ : BoundCtx (Ty α) n} {Γ : TyCtx V α}
    (h : Agree names γ Γ) (x : V) (A : Ty α) : Agree (bindName names x) (γ.snoc A) (Γ.set x A) :=
  agree_bind h x A

/-- **Elaboration preserves inferable typing.** -/
theorem body_typed' {labels : Nat} (index : K → Option (Fin labels)) (L : Fin labels → Ty α)
    (lty : K → Option (Ty α)) (hL : ∀ ℓ A i, lty ℓ = some A → index ℓ = some i → L i = A) {n : Nat}
    (names : Names V n) (γ : BoundCtx (Ty α) n) (Γ : TyCtx V α) (β : CFG.Body V K Φ)
    {f : LambdaSSA.Flat Φ labels n} (h : Agree names γ Γ) (hβ : bodyTyped (labelJump lty) Γ β = true)
    (hf : body index names β = some f) : Nonempty (Body Φ L γ f) :=
  body_typed index L lty hL names γ Γ β h hβ hf

omit [HasTy Φ (Ty α)] [DecidableEq α] in
/-- **Version updates.** -/
theorem vagree_set' {cur : V → Nat} {Γ : TyCtx V α} {Γ' : TyCtx (V × Nat) α} (h : VAgree cur Γ Γ')
    (x : V) (n : Nat) (A : Ty α) : VAgree (Version.setv cur x n) (Γ.set x A) (Γ'.set (x, n) A) :=
  vagree_set h x n A

omit [HasTy Φ (Ty α)] [DecidableEq α] [DecidableEq V] in
/-- **Packed arguments.** -/
theorem packTyOf_pack' {cur : V → Nat} {Γ : TyCtx V α} {Γ' : TyCtx (V × Nat) α} (h : VAgree cur Γ Γ')
    (ys : List V) (P : Ty α) (hp : packTyOf Γ ys = some P) : valTy Γ' (Version.pack cur ys) = some P :=
  packTyOf_pack h ys P hp

/-- **Versioning preserves inferable typing.** -/
theorem body_version_typed' [DecidableEq K] (lenv : K → Option (List V)) (lty : K → Option (Ty α))
    (β : CFG.Body V K Φ) (live : List V) (cur : V → Nat) (d : Nat) (Γ : TyCtx V α) (Γ' : TyCtx (V × Nat) α)
    {b' : CFG.Body (V × Nat) K Φ} (h : VAgree cur Γ Γ') (hβ : bodyTyped (packJump lenv lty) Γ β = true)
    (hb : CFG.Body.ofRegion? (Version.version lenv live cur d β.toRegion) = some b') :
    bodyTyped (labelJump lty) Γ' b' = true :=
  body_version_typed lenv lty β live cur d Γ Γ' h hβ hb

omit [DecidableEq V] in
/-- **A checked operand elaborates to a derivation of the checked type.** -/
theorem opCheck_typed' {n : Nat} {names : Names V n} {γ : BoundCtx (Ty α) n} {Γ : TyCtx V α}
    (h : Agree names γ Γ) (o : Op V Φ) (e : Option (Ty α)) (A : Ty α) {t : LetCase.LocallyNameless.Tm Empty Φ n}
    (ho : opCheck Γ e o = some A) (ht : operand names o = some t) :
    Nonempty (LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) γ t A) :=
  opCheck_typed h o e A ho ht

/-- **Elaboration preserves checked typing**, for any declarations. -/
theorem body_typedD' {labels : Nat} (index : K → Option (Fin labels)) (L : Fin labels → Ty α)
    (lty : K → Option (Ty α)) (hL : ∀ ℓ A i, lty ℓ = some A → index ℓ = some i → L i = A)
    (decl : V → Option (Ty α)) {n : Nat} (names : Names V n) (γ : BoundCtx (Ty α) n) (Γ : TyCtx V α)
    (β : CFG.Body V K Φ) {f : LambdaSSA.Flat Φ labels n} (h : Agree names γ Γ)
    (hβ : bodyTypedD decl (labelJump lty) Γ β = true) (hf : body index names β = some f) :
    Nonempty (Body Φ L γ f) :=
  body_typedD index L lty hL decl names γ Γ β h hβ hf

/-- **Versioning preserves checked typing.** -/
theorem body_version_typedD' [DecidableEq K] (lenv : K → Option (List V)) (lty : K → Option (Ty α))
    (decl : V → Option (Ty α)) (β : CFG.Body V K Φ) (live : List V) (cur : V → Nat) (d : Nat)
    (Γ : TyCtx V α) (Γ' : TyCtx (V × Nat) α) {b' : CFG.Body (V × Nat) K Φ} (h : VAgree cur Γ Γ')
    (hβ : bodyTypedD decl (packJump lenv lty) Γ β = true)
    (hb : CFG.Body.ofRegion? (Version.version lenv live cur d β.toRegion) = some b') :
    bodyTypedD (fun p => decl p.1) (labelJump lty) Γ' b' = true :=
  body_version_typedD lty lenv decl β live cur d Γ Γ' h hβ hb

end Silmaril.Isotope.Bridge.NamedFlat
