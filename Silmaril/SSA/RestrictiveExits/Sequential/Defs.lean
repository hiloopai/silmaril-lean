module

public import Silmaril.SSA.RestrictiveExits.Defs
public import Silmaril.SSA.Conservativity.Thms
public import Silmaril.SSA.BaseStructure.Thms

/-! Sequential S8 for Neel Krishnaswami's pinned assertion calculus.
Here the backwards calculation acts directly on machine resources. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

abbrev Family (W X : Type) := X → Set W

/-- Region assertion or refined input label of an ordinary SSA term. -/
abbrev Entry (I : Model 𝔸 S W) (Γ : Ctx S) : S.CTy → Type
  | .reg => Assn I Γ
  | .lab k => LTyR I Γ k

/-- Modes and grades belong to typings. Equations in the pin have neither. -/
def Typed (Sg : Specs I) (E : EffAlg I) (μ : Mode) (L : LTyR I Γ l) :
    {p : S.CTy} → LTm S Γ l p → Entry I Γ p → Prop
  | .reg, r, P => ∃ ε, Der Sg E (.reg μ L (embed I r) P ε)
  | .lab _, t, M => Der Sg E (.lab μ L (embed I t) M)

def equation (E : EffAlg I) (L : LTyR I Γ l) :
    {p : S.CTy} → LTm S Γ l p → LTm S Γ l p → Entry I Γ p → Judg I E
  | .reg, r, s, P => .eqReg L (embed I r) (embed I s) P
  | .lab _, t, u, M => .eqLab L (embed I t) (embed I u) M

variable (Sg : Specs I) (B : S.Ty)

/-- The action postcondition, with its residual frame, must feed the continuation.
For a fresh result one additional ghost value can name exclusions. -/
def residual (f : S.EOp) (a : I.ty (S.esrc f)) (g : I.ty (Sg.sp f).G) (z : I.ty B)
    (C : Family W (I.ty (S.etrg f))) : Set (W) :=
  {d | ∀ x, (Sg.fresh f → Disjoint (supp (𝔸 := 𝔸) x) (supp z)) →
    ∀ w ∈ ((Sg.sp f).post a g x), ∀ h, Join w d h → h ∈ C x}

def action (f : S.EOp) (a : I.ty (S.esrc f)) (C : Family W (I.ty (S.etrg f))) : Set (W) :=
  {h | ∃ g z w d, w ∈ ((Sg.sp f).pre a g) ∧ d ∈ residual Sg B f a g z C ∧ Join w d h}

/-- Backwards interpretation of real code. A region's input index is unit.
The last clause is an overapproximation used only in induction on typing. -/
def wp : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → RTm I Γ l p → I.env Γ →
    Family W (I.lab l) → Family W (I.lab (shape p))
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

def entries : {p : S.CTy} → Entry I Γ p → I.env Γ → Family W (I.lab (shape p))
  | .reg, P, γ => fun _ => P.sat γ
  | .lab _, M, γ => M.at γ

/-- Test only the first program against the requested refinement. Neither a
typing derivation nor annotations on an equational path are part of the test. -/
def Admits (L : LTyR I Γ l) (u : RTm I Γ l p)
    (P : Entry I Γ p) : Prop :=
  ∀ γ, entries (p := p) P γ ≤ wp Sg B u γ (L.at γ)

end Silmaril.SSA.RestrictiveExits.Sequential
