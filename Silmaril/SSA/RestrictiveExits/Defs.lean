module

public import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Preconditions at arbitrary exits of Neel Krishnaswami’s λ_lab -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

abbrev Owned (T : ThrModel I) := LPart 𝔸 W T.Fml

/-- A family of admissible resources, indexed by an entry or exit value. -/
abbrev Family (T : ThrModel I) (X : Type) := X → Set (Owned T)

abbrev shape : S.CTy → S.LTy
  | .reg => .arr .unit
  | .lab k => k

/-- Union of all postfixed points. The body of a partial loop is monotone. -/
def greatest {X Y : Type} (f : (X → Set Y) → X → Set Y) : X → Set Y :=
  fun x => {y | ∃ M, M ≤ f M ∧ y ∈ M x}

variable (Sg : Specs I) (B : S.Ty)

/-- The action postcondition, with its residual frame, must feed the continuation.
For a fresh result one additional ghost value can name exclusions. -/
def residual (f : S.EOp) (a : I.ty (S.esrc f)) (g : I.ty (Sg.sp f).G) (z : I.ty B)
    (C : Family T (I.ty (S.etrg f))) : Set (Owned T) :=
  {d | ∀ x, (Sg.fresh f → Disjoint (supp (𝔸 := 𝔸) x) (supp z)) →
    ∀ w ∈ liftS ((Sg.sp f).post a g x), ∀ h, Join w d h → h ∈ C x}

def action (f : S.EOp) (a : I.ty (S.esrc f)) (C : Family T (I.ty (S.etrg f))) : Set (Owned T) :=
  {h | ∃ g z w d, w ∈ liftS ((Sg.sp f).pre a g) ∧ d ∈ residual Sg B f a g z C ∧ Join w d h}

/-- Backwards interpretation of real code. A region's input index is unit.
The last clause is an overapproximation used only in induction on typing. -/
def wp : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p → I.env Γ →
    Family T (I.lab l) → Family T (I.lab (shape p))
  | _, _, _, .stoup, _, Q => Q
  | _, _, _, .fst t, γ, Q => fun x => wp t γ Q (.inl x)
  | _, _, _, .snd t, γ, Q => fun x => wp t γ Q (.inr x)
  | _, _, _, .pair s t, γ, Q => Sum.elim (wp s γ Q) (wp t γ Q)
  | _, _, _, .top, _, _ => PEmpty.elim
  | _, _, _, .lam r, γ, Q => fun x => wp r (γ, x) Q ()
  | _, _, _, .fix s t, γ, Q => greatest fun M => wp t γ (Sum.elim (wp s γ Q) M)
  | _, _, _, .app t v, γ, Q => fun _ => wp t γ Q (I.val v γ)
  | _, _, _, .let_ v r, γ, Q => wp r (γ, I.val v γ) Q
  | _, _, _, .letpair v r, γ, Q => wp r ((γ, (I.val v γ).1), (I.val v γ).2) Q
  | _, _, _, .case v r s, γ, Q =>
    Sum.elim (fun x => wp r (γ, x) Q) (fun y => wp s (γ, y) Q) (I.val v γ)
  | _, _, _, .abort v, γ, _ => (I.val v γ).elim
  | _, _, _, .op f v r, γ, Q => fun _ =>
    action Sg B f (I.val v γ) (fun x => wp r (γ, x) Q ())
  | _, _, _, .slet t u, γ, Q => wp u γ (wp t γ Q)
  | _, _, _, _, _, _ => fun _ => Set.univ

end Silmaril.SSA.RestrictiveExits
