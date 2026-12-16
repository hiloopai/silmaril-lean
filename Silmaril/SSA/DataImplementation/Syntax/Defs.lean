module

public import Silmaril.SSA.DataImplementation.Values.Thms

/-! # Implementation maps on Krishnaswami's refined terms -/

@[expose] public section

namespace SSA.Ref.DataImplementation

open Nom
open ImplementationMaps (argument)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}

/-- A heap instruction is retained by name. Other primitives may be
implemented by regions with one argument and one return. There is no
run-time argument for the logical ghost of the contract. -/
inductive Call (J : Model 𝔸 T W) : T.Ty → T.Ty → Type
  | keep (f : T.EOp) : Call J (T.esrc f) (T.etrg f)
  | code {A B : T.Ty} (r : RTm J [A] (.arr B) .reg) : Call J A B

def Call.run {Γ : Ctx T} {l : T.LTy} : {A B : T.Ty} → Call J A B →
    Tm T .pure Γ A → RTm J (B :: Γ) l .reg → RTm J Γ l .reg
  | _, _, .keep f, v, r => .op f v r
  | _, _, .code t, v, r => .slet (.lam r) (t.subst (argument v))

/-- Transport only the type index of the bound location. -/
def newAt {Γ : Ctx T} {l : T.LTy} {A : T.Ty} (h : A = .base J.loc)
    (r : RTm J (A :: Γ) l .reg) : RTm J Γ l .reg :=
  .new (h ▸ r)

/-- Forcing a particular image of a heap action amounts to requiring
`Call.keep` at its target counterpart. The signature has no heap tag. -/
abbrev Calls (F : Image S T) (J : Model 𝔸 T W) :=
  ∀ f, Call J (F.ty (S.esrc f)) (F.ty (S.etrg f))

namespace Values

variable (V : Values F I J) {Γ : Ctx S}

/-- Reindex the interpreted predicate. The world and its separation
algebra are unchanged, including when a binder has a structured image. -/
def assn (P : Assn I Γ) : Assn J (F.ctx Γ) where
  sat γ := P.sat (V.env Γ γ)
  smul_mem π γ w h := by rw [V.env_smul]; exact P.smul_mem π _ w h

def label : {l : S.LTy} → LTyR I Γ l → LTyR J (F.ctx Γ) (F.lab l)
  | _, .arr A P φ => .arr (F.ty A) (V.assn P) φ
  | _, .prod L M => .prod (label L) (label M)
  | _, .top => .top

/-- Simultaneous translation, including both stoup judgments and the
three predicate binders. Inserted implementations are already target code. -/
def term (C : Calls F J) : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} →
    RTm I Γ l p → RTm J (F.ctx Γ) (F.lab l) (F.sort p)
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (term C t)
  | _, _, _, .snd t => .snd (term C t)
  | _, _, _, .pair t u => .pair (term C t) (term C u)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (term C r)
  | _, _, _, .fix s t => .fix (term C s) (term C t)
  | _, _, _, .app t v => .app (term C t) (F.value v)
  | _, _, _, .let_ v r => .let_ (F.value v) (term C r)
  | _, _, _, .op f v r => (C f).run (F.value v) (term C r)
  | _, _, _, .letpair v r => .letpair (F.value v) (term C r)
  | _, _, _, .case v r s => .case (F.value v) (term C r) (term C s)
  | _, _, _, .abort v => .abort (F.value v)
  | _, _, _, .slet t u => .slet (term C t) (term C u)
  | _, _, _, .inhale A P r => .inhale (F.ty A) (V.assn P) (term C r)
  | _, _, _, .exhale A P r => .exhale (F.ty A) (V.assn P) (term C r)
  | _, _, _, .observe A P r => .observe (F.ty A) (V.assn P) (term C r)
  | _, _, _, .new r => newAt V.loc (term C r)
  | _, _, _, .par r s t => .par (term C r) (term C s) (term C t)

end Values
end SSA.Ref.DataImplementation
