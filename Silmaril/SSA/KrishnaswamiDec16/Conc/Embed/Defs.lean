module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

/-- **The embedding** of a term of λ_lab in the calculus with threads. -/
def LTm.embD16 (T : ThrModelD16 I) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    CTmD16 T Γ L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (t.embD16 T)
  | _, _, _, .snd t => .snd (t.embD16 T)
  | _, _, _, .pair t s => .pair (t.embD16 T) (s.embD16 T)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (r.embD16 T)
  | _, _, _, .fix s t => .fix (s.embD16 T) (t.embD16 T)
  | _, _, _, .app t v => .app (t.embD16 T) v
  | _, _, _, .let_ v r => .let_ v (r.embD16 T)
  | _, _, _, .op f v r => .op f v (r.embD16 T)
  | _, _, _, .letpair v r => .letpair v (r.embD16 T)
  | _, _, _, .case v r₁ r₂ => .case v (r₁.embD16 T) (r₂.embD16 T)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (t.embD16 T) (u.embD16 T)

namespace LTm

variable {T : ThrModelD16 I} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

theorem emb_renD16 (u : LTm S Γ L P) (ρ : Ren Γ Δ) : (u.ren ρ).embD16 T = (u.embD16 T).ren ρ := by
  induction u generalizing Δ <;> simp_all [LTm.embD16, LTm.ren, CTmD16.ren]

theorem emb_substD16 (u : LTm S Γ L P) (σ : Subst Γ Δ) : (u.subst σ).embD16 T = (u.embD16 T).subst σ := by
  induction u generalizing Δ <;> simp_all [LTm.embD16, LTm.subst, CTmD16.subst]

theorem emb_ssubstD16 (u : LTm S Γ L P) (θ : Lbl S Γ L₀ L) :
    (u.ssubst θ).embD16 T = (u.embD16 T).ssubst (θ.embD16 T) := by
  induction u generalizing L₀ <;> simp_all [LTm.embD16, LTm.ssubst, CTmD16.ssubst, emb_renD16]

end LTm

namespace Ref

variable {T : ThrModelD16 I}

/-- **The erasure `⌊r⌋` of (S1)**: the term of λ_lab without the ghost code of `r`.  It is defined
if `r` has no thread former and no variable bound by ghost code occurs in the erasure of the body
of that code. -/
def CTmD16.erase : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → Option (LTm S Γ l P)
  | _, _, _, .stoup => some .stoup
  | _, _, _, .fst t => t.erase.map .fst
  | _, _, _, .snd t => t.erase.map .snd
  | _, _, _, .pair t s => t.erase.bind fun t' => s.erase.map (.pair t')
  | _, _, _, .top => some .top
  | _, _, _, .lam r => r.erase.map .lam
  | _, _, _, .fix s t => s.erase.bind fun s' => t.erase.map (.fix s')
  | _, _, _, .app t v => t.erase.map fun t' => .app t' v
  | _, _, _, .let_ v r => r.erase.map (.let_ v)
  | _, _, _, .op f v r => r.erase.map (.op f v)
  | _, _, _, .letpair v r => r.erase.map (.letpair v)
  | _, _, _, .case v r₁ r₂ => r₁.erase.bind fun a => r₂.erase.map (.case v a)
  | _, _, _, .abort v => some (.abort v)
  | _, _, _, .slet t u => t.erase.bind fun t' => u.erase.map (.slet t')
  | _, _, _, .observe _ _ r => r.erase.bind fun u => u.pren PRen.str
  | _, _, _, .fork _ _ _ _ => none
  | _, _, _, .join _ _ => none
  | _, _, _, .detach _ _ => none
  | _, _, _, .newlock _ _ => none
  | _, _, _, .acquire _ _ => none
  | _, _, _, .release _ _ => none
  | _, _, _, .destroy _ _ => none

end Ref

end SSA
