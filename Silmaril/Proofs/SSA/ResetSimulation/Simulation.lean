module

public import Silmaril.SSA.ResetSimulation.Defs
import Silmaril.Proofs.SSA.ResetSimulation.Labels

public section

namespace SSA.ResetSimulation.Proofs

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode} {P Q : Assn I (A :: Γ)}

open ResourceLaws

private theorem sub_one (L : LTyR I Γ l) : SubD (L.set Fx.one) L := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ h => h) (Fx.one_le _)
  | prod _ _ h h' => exact .prod h h'

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := 𝔸) x = ∅)
  (cancel : Der Sg 𝓔 (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))

include g hq hA cancel

theorem cancel_cut {u : RTm I Γ l (.lab (.arr A))} (hu : Der Sg 𝓔 (.lab .part L u (rest P))) :
    Der Sg 𝓔 (.eqLab L (hv Q (remove Q u)) (remove Q u) (inv P Q)) := by
  have m := remove_typed g hq hA (Sg := Sg) (L := rest P) Der.stoup
  have v := remove_typed g hq hA hu
  have h := hv_of_typed g hq hA v
  have eq : (hv Q (remove Q .stoup)).ssubst u = hv Q (remove Q u) := hv_cut Q _ _
  have a := Der.stoupBetaLab (Der.sletLab hu (hv_of_typed g hq hA m)) (eq.symm ▸ h)
  have b := Der.stoupBetaLab (Der.sletLab hu m) v
  rw [eq] at a
  exact a.symmLab.transLab ((Der.congSletLab hu.reflLab cancel).transLab b)

variable {K : LTyR I Γ k} {s : RTm I Γ l (.lab k)}
  {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
  (ht : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) t (inv P Q)))
  (hqcut : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
  (cut : Der Sg 𝓔 (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)))
  (double : Der Sg 𝓔 (.lab .part (.prod K (rest P)) ((onBack Q t).ssubst (back Q)) (inv P Q)))
  (premise : Der Sg 𝓔 (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q)))

include ht hqcut cut double premise

theorem square :
    Der Sg 𝓔 (.eqLab (.prod K (rest P)) (t.ssubst (back Q)) (remove Q (shifted Q t)) (inv P Q)) := by
  have st := Der.stoup (m := .part) (L := .prod K (rest P)) (Sg := Sg) (𝓔 := 𝓔)
  have rem := remove_typed g hq hA st.snd
  have pr := Der.pair st.fst rem
  -- Postcompose the given equation with removal on the recursive exit.
  have e := Der.congSletLab pr.reflLab premise
  have a := Der.stoupBetaLab (Der.sletLab pr hqcut) double
  have h := hv_of_typed g hq hA double
  rw [← hv_cut] at h
  have b := Der.stoupBetaLab (Der.sletLab pr (hv_of_typed g hq hA hqcut)) h
  have d := a.symmLab.transLab (e.transLab b)
  rw [hv_cut] at d
  -- Project both arms of the cut pair and cancel just the reset before removal.
  have fst := Der.andBeta1 pr.fst st.fst
  have snd := Der.andBeta2 pr.snd rem
  have hm := hv_of_typed g hq hA pr.snd
  have es := hv_cong g hq pr.snd rem hm (hv_of_typed g hq hA rem) snd
  have pair := Der.congPair fst (es.transLab (cancel_cut g hq hA cancel st.snd))
  have reduce := Der.congSletLab pair ht.reflLab
  have expand : (onBack Q t).ssubst (back Q) =
      t.ssubst (.pair (.fst (back Q)) (hv Q (.snd (back Q)))) := by
    simp only [onBack, assoc, RTm.ssubst, hv_cut]
  have left := Der.stoupBetaLab (Der.sletLab (Der.pair pr.fst hm) ht) (expand ▸ double)
  have right := Der.stoupBetaLab (Der.sletLab pr ht) cut
  have eq : Der Sg 𝓔 (.eqLab (.prod K (rest P)) ((onBack Q t).ssubst (back Q))
      (t.ssubst (back Q)) (inv P Q)) := by
    rw [expand]
    exact left.symmLab.transLab (reduce.transLab right)
  have reset := hv_cong g hq double cut (hv_of_typed g hq hA double) (hv_of_typed g hq hA cut) eq
  exact eq.symmLab.transLab (d.transLab (reset.transLab (factor g hq hA cut).symmLab))

theorem fix_ignores
    (det : (𝓔.fx (Γ := A :: Γ) (𝓔.seq 𝓔.exhale 𝓔.one)).det)
    (hs : Der Sg 𝓔 (.lab .part L s K)) :
    Der Sg 𝓔 (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  have body := refill_typed g hA cut
  have shiftedLoop := Der.fix hs body
  have original := Der.fix hs ht
  have removed := remove_typed g hq hA shiftedLoop
  have eq := Der.fixSim (h := remove Q .stoup) (M := inv P Q) (M' := rest P)
    (φ := Fx.none) (φ' := Fx.none) (Or.inl det)
    (ht.narrowLab (sub_one _)) (body.narrowLab (sub_one _)) (simulator g hq)
    original removed (square g hq hA cancel ht hqcut cut double premise)
  have reset := hv_cong g hq original removed (hv_of_typed g hq hA original) (hv_of_typed g hq hA removed) eq
  exact eq.transLab ((cancel_cut g hq hA cancel shiftedLoop).symmLab.transLab reset.symmLab)

end SSA.ResetSimulation.Proofs
