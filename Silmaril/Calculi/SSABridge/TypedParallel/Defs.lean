module

public import Silmaril.Calculi.SSABridge.Parallel.Defs
public import Silmaril.SSA.Isotope.LetParIter.Institution.Defs
public import Silmaril.SSA.Isotope.LetParIter.Substitution.Defs

/-! # Typed compilation of Neel Krishnaswami's parallel regions

Emit a native expression together with its exact typing derivation. The
instruction signature determines which ghost operations are available.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Parallel

open Isotope.Institution (InstrSig)
open Isotope.LetParIter
open Isotope.LetParIter.Institution (Expr)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)

/-- The continuation is separate from the ghost instruction. -/
inductive Ghost : SSA.Ctx S → S.Ty → Type where
  | inhale {Γ A} (p : SSA.Ref.Assn I (A :: Γ)) : Ghost Γ A
  | exhale {Γ A} (p : SSA.Ref.Assn I (A :: Γ)) : Ghost Γ A
  | observe {Γ A} (p : SSA.Ref.Assn I (A :: Γ)) : Ghost Γ A
  | new {Γ} : Ghost Γ (.base I.loc)

/-- An instruction's tree, before it is bound to the continuation. -/
noncomputable def Ghost.tree : {Γ : SSA.Ctx S} → {A : S.Ty} →
    Ghost I Γ A → I.env Γ → I.T (I.ty A)
  | _, A, .inhale p, γ => I.inhale A (p.fam γ)
  | _, A, .exhale p, γ => I.exhale A (p.fam γ)
  | _, A, .observe p, γ => I.observe A (p.fam γ)
  | _, _, .new, _ => SSA.Tree.bind I.new (fun l => SSA.Tree.ret (I.ofName l))

abbrev Signature (S : SSA.Sig) := InstrSig (Ty S.Base) Bool
abbrev original (S : SSA.Sig) : Signature S := InstrSig.mk (Op S)

/-- A native expression over a translated context and result type. -/
abbrev Typed (Q : Signature S) (Γ : SSA.Ctx S) (A : S.Ty) :=
  Expr Q (.nil : Isotope.Ctx Empty _) (context Γ) (typeCode A)

/-- Supply ordinary instructions and any available model-specific ones. -/
structure Encoder (Q : Signature S) where
  base : ∀ {Γ A}, Typed (original S) Γ A → Typed Q Γ A
  ghost : ∀ {Γ A}, Ghost I Γ A → Option (Typed Q Γ A)

def ordinary : Encoder I (original S) := ⟨id, fun _ => none⟩

variable {I} {Q : Signature S} {Γ : SSA.Ctx S} {A : S.Ty}

def Encoder.value (E : Encoder I Q) (v : SSA.Tm S .pure Γ A) : Typed Q Γ A :=
  E.base ⟨_, parDerivation v⟩

def Encoder.action (E : Encoder I Q) (f : S.EOp) (v : SSA.Tm S .pure Γ (S.esrc f)) :
    Typed Q Γ (S.etrg f) :=
  E.base ⟨_, .op (f := Op.imp f) (parDerivation v)⟩

def bindLabel {B : S.Ty} (P : S.CTy) (a : Typed Q (P.ext Γ) A) (b : Typed Q (A :: Γ) B) :
    Typed Q (P.ext Γ) B :=
  match P with
  | .reg => .let₁ a b
  | .lab _ => ⟨_, .let₁ a.typing (Typing.underBinder b.typing)⟩

/-- Every intermediate type is retained in the native derivation. -/
def Encoder.emit (E : Encoder I Q) :
    {Γ : SSA.Ctx S} → {L : S.LTy} → {P : S.CTy} →
    SSA.Ref.RTm I Γ L P → Option (Typed Q (P.ext Γ) L.erase)
  | _, _, _, .stoup => some ⟨_, .bv (i := 0)⟩
  | _, _, _, .fst t => return ⟨_, Typing.instantiate (Typing.underBinder (← E.emit t).typing)
      (.inl (h := hasCase) (.bv (i := 0)))⟩
  | _, _, _, .snd t => return ⟨_, Typing.instantiate (Typing.underBinder (← E.emit t).typing)
      (.inr (h := hasCase) (.bv (i := 0)))⟩
  | _, _, _, .pair t u => return ⟨_, .case (h := hasCase) (.bv (i := 0))
      (Typing.underBinder (← E.emit t).typing) (Typing.underBinder (← E.emit u).typing)⟩
  | _, _, _, .top => some ⟨_, .abort (h := hasCase) (.bv (i := 0))⟩
  | Γ, _, _, .lam (A := A) t => E.emit (Γ := A :: Γ) (P := .reg) t
  | _, _, _, .fix s t => return ⟨_, .let₁ (.iter (h := rfl) (.bv (i := 0))
      (Typing.underBinder (← E.emit t).typing)) (Typing.underBinder (← E.emit s).typing)⟩
  | _, _, _, .app t v => return ⟨_, Typing.instantiate (← E.emit t).typing (E.value v).typing⟩
  | _, _, _, .let_ v r => return .let₁ (E.value v) (← E.emit r)
  | _, _, _, .op f v r => return .let₁ (E.action f v) (← E.emit r)
  | _, _, _, .letpair v r => return .let₂ (E.value v) (← E.emit r)
  | _, _, _, .case v r s => return .case (h := hasCase) (E.value v) (← E.emit r) (← E.emit s)
  | _, _, _, .abort v => some (.abort (h := hasCase) (E.value v))
  | _, _, P, .slet t u => return bindLabel P (← E.emit u) (← E.emit t)
  | _, _, _, .par r s t => return .let₂ (.par (← E.emit r) (← E.emit s)) (← E.emit t)
  | _, _, _, .inhale _ p r => return .let₁ (← E.ghost (.inhale p)) (← E.emit r)
  | _, _, _, .exhale _ p r => return .let₁ (← E.ghost (.exhale p)) (← E.emit r)
  | _, _, _, .observe _ p r => return .let₁ (← E.ghost (.observe p)) (← E.emit r)
  | _, _, _, .new r => return .let₁ (← E.ghost .new) (← E.emit r)

end Silmaril.Calculi.SSABridge.Parallel
