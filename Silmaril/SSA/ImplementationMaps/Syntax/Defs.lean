module

public import Silmaril.SSA.Krishnaswami.Ref.Subst.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms

/-!
# Implementations in Neel Krishnaswami's assertion calculus

New definitions for *ssa-v2*, notes/lab-assertions-theory.md §7.
See NOTICES/KrishnaswamiSSA. The ambient data sorts and erased label shapes are fixed.
-/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy} {A B : S.Ty}

/-- Supply the only free variable of an implementation. -/
def argument (v : Tm S .pure Γ A) : Subst [A] Γ :=
  Subst.cons (fun _ x => nomatch x) v

abbrev Body (I : Model 𝔸 S W) (f : S.EOp) :=
  RTm I [S.esrc f] (.arr (S.etrg f)) .reg

/-- Keeping a primitive unchanged also preserves its special rules, such as freshness. -/
def call {f : S.EOp} (b : Option (Body I f)) (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) l .reg) : RTm I Γ l .reg :=
  match b with
  | none => .op f v r
  | some t => .slet (.lam r) (t.subst (argument v))

/-- Substitution-compatible value and assertion translations, with action bodies in the
target language. A body has no free specification ghost and cannot capture the caller's label. -/
structure Syntax (I : Model 𝔸 S W) where
  value : ∀ {Γ A}, Tm S .pure Γ A → Tm S .pure Γ A
  assn : ∀ {Γ}, Assn I Γ → Assn I Γ
  body : (f : S.EOp) → Option (Body I f)
  value_var : ∀ {Γ A} (x : Var Γ A), value (.var x) = .var x
  value_ren : ∀ {Γ Δ A} (v : Tm S .pure Γ A) (ρ : Ren Γ Δ), value (v.ren ρ) = (value v).ren ρ
  value_subst : ∀ {Γ Δ A} (v : Tm S .pure Γ A) (σ : Subst Γ Δ),
    value (v.subst σ) = (value v).subst (fun _ x => value (σ x))
  assn_ren : ∀ {Γ Δ} (P : Assn I Γ) (ρ : Ren Γ Δ), assn (P.ren ρ) = (assn P).ren ρ
  assn_subst : ∀ {Γ Δ} (P : Assn I Γ) (σ : Subst Γ Δ),
    assn (P.substS σ) = (assn P).substS (fun _ x => value (σ x))

namespace Syntax

/-- Use the same predicates and values in both theories. -/
def actions (body : (f : S.EOp) → Option (Body I f)) : Syntax I where
  value := id
  assn := id
  body := body
  value_var _ := rfl
  value_ren _ _ := rfl
  value_subst _ _ := rfl
  assn_ren _ _ := rfl
  assn_subst _ _ := rfl

variable (F : Syntax I)

def sub (σ : Subst Γ Δ) : Subst Γ Δ := fun _ x => F.value (σ x)

def label : {l : S.LTy} → LTyR I Γ l → LTyR I Γ l
  | _, .arr A P φ => .arr A (F.assn P) φ
  | _, .prod L M => .prod (label L) (label M)
  | _, .top => .top

/-- Simultaneous, nonrecursive replacement of primitives in regions and label terms.
Recursive calls traverse the source only. -/
def term : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → RTm I Γ l p → RTm I Γ l p
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (term t)
  | _, _, _, .snd t => .snd (term t)
  | _, _, _, .pair t u => .pair (term t) (term u)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (term r)
  | _, _, _, .fix s t => .fix (term s) (term t)
  | _, _, _, .app t v => .app (term t) (F.value v)
  | _, _, _, .let_ v r => .let_ (F.value v) (term r)
  | _, _, _, .op f v r => call (F.body f) (F.value v) (term r)
  | _, _, _, .letpair v r => .letpair (F.value v) (term r)
  | _, _, _, .case v r s => .case (F.value v) (term r) (term s)
  | _, _, _, .abort v => .abort (F.value v)
  | _, _, _, .slet t u => .slet (term t) (term u)
  | _, _, _, .inhale A P r => .inhale A (F.assn P) (term r)
  | _, _, _, .exhale A P r => .exhale A (F.assn P) (term r)
  | _, _, _, .observe A P r => .observe A (F.assn P) (term r)
  | _, _, _, .new r => .new (term r)
  | _, _, _, .par r s t => .par (term r) (term s) (term t)

end Syntax

end SSA.Ref.ImplementationMaps
