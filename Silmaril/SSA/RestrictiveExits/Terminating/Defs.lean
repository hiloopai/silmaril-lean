module

public import Silmaril.SSA.RestrictiveExits.Contracts

/-! # Inductive preconditions for Neel Krishnaswami's threaded calculus

New Silmaril development for `ssa-v2`, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See
`NOTICES/KrishnaswamiSSA`. The action, residual, and entry families
are those of `RestrictiveExits.wp`. Only the fixed point changes.
-/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

/-- Intersection of all pre-fixed points. -/
def least {X Y : Type} (f : (X → Set Y) → X → Set Y) : X → Set Y :=
  fun x => {w | ∀ M, f M ≤ M → w ∈ M x}

variable (Sg : Specs I) (B : S.Ty)

/-- Inductive calculation for embedded real terms. At ghost and thread
constructors the unconstrained result is used only in induction over
typing derivations. It gives no termination guarantee there. -/
def twp : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p → I.env Γ →
    Family T (I.lab l) → Family T (I.lab (shape p))
  | _, _, _, .stoup, _, Q => Q
  | _, _, _, .fst t, γ, Q => fun x => twp t γ Q (.inl x)
  | _, _, _, .snd t, γ, Q => fun x => twp t γ Q (.inr x)
  | _, _, _, .pair s t, γ, Q => Sum.elim (twp s γ Q) (twp t γ Q)
  | _, _, _, .top, _, _ => PEmpty.elim
  | _, _, _, .lam r, γ, Q => fun x => twp r (γ, x) Q ()
  | _, _, _, .fix s t, γ, Q => least fun M => twp t γ (Sum.elim (twp s γ Q) M)
  | _, _, _, .app t v, γ, Q => fun _ => twp t γ Q (I.val v γ)
  | _, _, _, .let_ v r, γ, Q => twp r (γ, I.val v γ) Q
  | _, _, _, .letpair v r, γ, Q => twp r ((γ, (I.val v γ).1), (I.val v γ).2) Q
  | _, _, _, .case v r s, γ, Q =>
    Sum.elim (fun x => twp r (γ, x) Q) (fun y => twp s (γ, y) Q) (I.val v γ)
  | _, _, _, .abort v, γ, _ => (I.val v γ).elim
  | _, _, _, .op f v r, γ, Q => fun _ =>
    action Sg B f (I.val v γ) (fun x => twp r (γ, x) Q ())
  | _, _, _, .slet t u, γ, Q => twp u γ (twp t γ Q)
  | _, _, _, _, _, _ => fun _ => Set.univ


/-- All requested inputs lie in the inductively calculated domain.
The judgment ranges over real λ_lab code. -/
def Admitted (L : LTyR T.parts Γ l) (u : LTm S Γ l p) (M : Refinement T Γ p) : Prop :=
  ∀ γ, entries (p := p) M γ ≤ twp Sg B (u.emb T) γ (L.at γ)

/-- Inputs sufficient for at most n visits to this recursive body.
Nested loops inside one visit use their own inductive domains. -/
def stage (t : Lbl S Γ (.prod k m) m) (γ : I.env Γ) (K : LTyR T.parts Γ k) :
    ℕ → Family T (I.lab m)
  | 0 => fun _ => ∅
  | n + 1 => twp Sg B (t.emb T) γ (Sum.elim (K.at γ) (stage t γ K n))

end Silmaril.SSA.RestrictiveExits.Terminating
