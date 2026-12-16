module

public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Thms
public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms

/-! # Neel Krishnaswami's sequential image (lab-assertions-par §§1.3, 10.12) -/

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

/-- Bind the exits in order using stoup substitution. The second body does
not see the first result, but the final continuation sees both. -/
def ordered {A B : S.Ty} (a : RTm I Γ (.arr A) .reg) (b : RTm I Γ (.arr B) .reg)
    (k : RTm I (B :: A :: Γ) l .reg) : RTm I Γ l .reg :=
  .slet (.lam (.slet (.lam k) b.wk)) a

/-- Eliminate every parallel join, including under lambdas and recursive labels. -/
def serial : {Γ : Ctx S} → {l : S.LTy} → {T : S.CTy} → RTm I Γ l T → RTm I Γ l T
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (serial t)
  | _, _, _, .snd t => .snd (serial t)
  | _, _, _, .pair t s => .pair (serial t) (serial s)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (serial r)
  | _, _, _, .fix s t => .fix (serial s) (serial t)
  | _, _, _, .app t v => .app (serial t) v
  | _, _, _, .let_ v r => .let_ v (serial r)
  | _, _, _, .op f v r => .op f v (serial r)
  | _, _, _, .letpair v r => .letpair v (serial r)
  | _, _, _, .case v r₁ r₂ => .case v (serial r₁) (serial r₂)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (serial t) (serial u)
  | _, _, _, .inhale A P r => .inhale A P (serial r)
  | _, _, _, .exhale A P r => .exhale A P (serial r)
  | _, _, _, .observe A P r => .observe A P (serial r)
  | _, _, _, .new r => .new (serial r)
  | _, _, _, .par r₁ r₂ r => ordered (serial r₁) (serial r₂) (serial r)

/-- Sequential image of the second layer. The child runs to completion at its
spawn site. An iteration uses a recursive label for the back edge. -/
def serialS : {Γ : Ctx S} → {l : S.LTy} → STm I Γ l → RTm I Γ l .reg
  | _, _, .lift r => serial r
  | _, _, .spawn e r => .slet (.lam (serialS r).wk) (serialS e)
  | _, _, .seq a b => .slet (.lam (serialS b)) (serialS a)
  | _, _, .par a b k => ordered (serialS a) (serialS b) (serialS k)
  | _, _, .case v a b => .case v (serialS a) (serialS b)
  | _, _, .iter v r => .app (.fix .stoup (.lam (serialS r))) v

/-- Syntactic exclusion of inhale. In particular no premise about the
termination of recursive labels is required. -/
def NoInhale : {Γ : Ctx S} → {l : S.LTy} → {T : S.CTy} → RTm I Γ l T → Prop
  | _, _, _, .stoup => True
  | _, _, _, .fst t => NoInhale t
  | _, _, _, .snd t => NoInhale t
  | _, _, _, .pair t s => NoInhale t ∧ NoInhale s
  | _, _, _, .top => True
  | _, _, _, .lam r => NoInhale r
  | _, _, _, .fix s t => NoInhale s ∧ NoInhale t
  | _, _, _, .app t _ => NoInhale t
  | _, _, _, .let_ _ r => NoInhale r
  | _, _, _, .op _ _ r => NoInhale r
  | _, _, _, .letpair _ r => NoInhale r
  | _, _, _, .case _ r₁ r₂ => NoInhale r₁ ∧ NoInhale r₂
  | _, _, _, .abort _ => True
  | _, _, _, .slet t u => NoInhale t ∧ NoInhale u
  | _, _, _, .inhale .. => False
  | _, _, _, .exhale _ _ r => NoInhale r
  | _, _, _, .observe _ _ r => NoInhale r
  | _, _, _, .new r => NoInhale r
  | _, _, _, .par r₁ r₂ r => NoInhale r₁ ∧ NoInhale r₂ ∧ NoInhale r

/-- Each base action that does not fault has an outcome. -/
def Progress (I : Model 𝔸 S W) : Prop :=
  ∀ a w O, I.mach.step a w = some O → O.Nonempty

/-- The first-layer fragment without parallel joins. -/
def Sequential : {Γ : Ctx S} → {l : S.LTy} → {T : S.CTy} → RTm I Γ l T → Prop
  | _, _, _, .stoup => True
  | _, _, _, .fst t => Sequential t
  | _, _, _, .snd t => Sequential t
  | _, _, _, .pair t s => Sequential t ∧ Sequential s
  | _, _, _, .top => True
  | _, _, _, .lam r => Sequential r
  | _, _, _, .fix s t => Sequential s ∧ Sequential t
  | _, _, _, .app t _ => Sequential t
  | _, _, _, .let_ _ r => Sequential r
  | _, _, _, .op _ _ r => Sequential r
  | _, _, _, .letpair _ r => Sequential r
  | _, _, _, .case _ r₁ r₂ => Sequential r₁ ∧ Sequential r₂
  | _, _, _, .abort _ => True
  | _, _, _, .slet t u => Sequential t ∧ Sequential u
  | _, _, _, .inhale _ _ r => Sequential r
  | _, _, _, .exhale _ _ r => Sequential r
  | _, _, _, .observe _ _ r => Sequential r
  | _, _, _, .new r => Sequential r
  | _, _, _, .par .. => False

end Silmaril.SSA.SpawnLaws
