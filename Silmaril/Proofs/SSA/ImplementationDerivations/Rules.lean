module

public import Silmaril.SSA.ImplementationDerivations.Defs
import Silmaril.Proofs.SSA.ImplementationDerivations.Calls
import Silmaril.Proofs.SSA.ImplementationDerivations.Laws

/-! Transport the generators of Krishnaswami's concurrent rules. -/

public section

namespace SSA.Ref.ImplementationDerivations.Proofs

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {B : Runtime I} {Γ Δ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable {E : CEffAlg T} {D : CEffAlg (B.threads T)}
  {F : Translation T B} {G : Effects B E D}
  {U : Specs I} {V : Specs B.model} {X : CAx T} {Y : CAx (B.threads T)}
  {L : LTyR T.parts Γ l} {P Z : CAssn T Γ} {b : Bool}

private theorem formula_assn (B : Runtime I) (P : FmlIn T Γ) :
    P.assn = (B.formula P).assn := rfl

set_option maxHeartbeats 800000 in
theorem preserve (H : Rules F G U V X Y) {j : CJudg T E} (h : CDer U E X j) :
    CDer V D Y (F.judgement G j) := by
  induction h
  case law law _ _ _ ih d d' => exact laws H law ih d d'
  case op v e _ _ _ _ ih =>
    simp only [Translation.judgement, Translation.term, G.seq, G.wk] at ih ⊢
    exact typed_call H.toActions v e ih
  case congOp v e _ _ _ _ ih => exact congr_call H.toActions v e ih
  case opFresh m _ _ _ _ v e _ _ _ fresh _ ih =>
    obtain ⟨hb, hf⟩ := H.fresh fresh
    obtain ⟨e', hp, hq, ha⟩ := H.kept hb v e
    simp only [Translation.judgement, Translation.term, G.seq, G.wk, hp, hq, ha, hb, call] at ih ⊢
    exact .opFresh m v e' hf ih
  case congOpFresh v e _ _ _ fresh _ ih =>
    obtain ⟨hb, hf⟩ := H.fresh fresh
    obtain ⟨e', hp, hq, _⟩ := H.kept hb v e
    simp only [Translation.judgement, Translation.term, hp, hq, hb, call] at ih ⊢
    exact .congOpFresh v e' hf ih
  all_goals simp only [Translation.judgement, Translation.term,
    CTm.wk, CTm.subst₁, F.ren, F.subst, F.ssubst,
    G.one, G.seq, G.wk, G.join, G.par, G.inhale, G.exhale, G.observe, G.new,
    G.fork, G.joinT, G.detach, G.newlock, G.acquire, G.acquire1, G.release, G.destroy,
    ← G.fx, formula_assn B, lockA, heldA, handle_eq B, cell_eq B, lift_subst B T] at *
  all_goals rule_by_tag SSA.Ref.CDer
  all_goals first | assumption | exact G.le ‹_› | exact (G.pred _ _).mpr ‹_› | simpa only [B.val T]

end SSA.Ref.ImplementationDerivations.Proofs
