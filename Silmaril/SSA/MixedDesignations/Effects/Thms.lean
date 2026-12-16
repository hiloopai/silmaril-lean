module

public import Silmaril.SSA.MixedDesignations.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffAlg.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EffAlg.Thms

@[expose] public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B W} {T : ThrModel I N}

theorem pack_substEnv {Δ : Ctx S} : ∀ {Γ : Ctx S} (σ : Subst Γ Δ) (δ : I.env Δ),
    (pack I).substEnv σ δ = I.substEnv σ δ
  | [], _, _ => rfl
  | _ :: _, σ, δ => Prod.ext (pack_substEnv (fun _ x => σ (.s x)) δ) (pack_val I (σ .z) δ)

theorem pack_subst {Γ Δ : Ctx S} (P : CAssn T Γ) (σ : Subst Γ Δ) :
    packPart (P.substS σ) = (packPart P).substS σ :=
  Guarded.Ref.Assn.ext fun δ => congrArg P.sat (pack_substEnv (I := T.parts) σ δ).symm

theorem pack_agree {Γ : Ctx S} {A : S.Ty} {v w : Tm S .pure Γ A} {P : CAssn T Γ}
    (h : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) :
    ∀ γ, ((packPart P).sat γ).Nonempty → (pack I).val v γ = (pack I).val w γ :=
  fun γ hγ => (pack_val I v γ).trans ((h γ hγ).trans (pack_val I w γ).symm)

/-- Keep the effects, predicates and generators. Test the order at
the same assertion. Substitution and pure equality commute with
packing, including at the thread and lock sorts. -/
def indexEffects (E : Guarded.Ref.CEffAlg (packThreads T)) : CEffAlg T :=
  { E with
    le := fun P => E.le (packPart P)
    pred_le := fun π P => E.pred_le π (packPart P)
    le_subst := fun σ _ _ _ h => by rw [pack_subst]; exact E.le_subst σ h
    le_refl := fun P => E.le_refl (packPart P)
    seq_assoc := fun P => E.seq_assoc (packPart P)
    seq_assoc' := fun P => E.seq_assoc' (packPart P)
    one_seq := fun P => E.one_seq (packPart P)
    one_seq' := fun P => E.one_seq' (packPart P)
    seq_one := fun P => E.seq_one (packPart P)
    seq_one' := fun P => E.seq_one' (packPart P)
    le_join_left := fun P => E.le_join_left (packPart P)
    le_join_right := fun P => E.le_join_right (packPart P)
    join_seq := fun P => E.join_seq (packPart P)
    seq_join := fun P => E.seq_join (packPart P)
    one_le := fun P => E.one_le (packPart P)
    star_unfold := fun P => E.star_unfold (packPart P)
    wk_bound := fun P => E.wk_bound (packPart P)
    par_assoc := fun P => E.par_assoc (packPart P)
    par_assoc' := fun P => E.par_assoc' (packPart P)
    par_comm := fun P => E.par_comm (packPart P)
    seq_le_par := fun P => E.seq_le_par (packPart P)
    acquire1_le := fun P => E.acquire1_le (packPart P)
    par_seq := fun P => E.par_seq (packPart P)
    act_le_any := fun P => E.act_le_any (packPart P)
    joinT_le_any := fun P => E.joinT_le_any (packPart P)
    detach_le_any := fun P => E.detach_le_any (packPart P)
    acquire_le_any := fun P => E.acquire_le_any (packPart P)
    acquire1_le_any := fun P => E.acquire1_le_any (packPart P)
    release_le_any := fun P => E.release_le_any (packPart P)
    destroy_le_any := fun P => E.destroy_le_any (packPart P)
    le_trans := fun h h' => E.le_trans h h'
    seq_mono := fun h h' => E.seq_mono h h'
    join_le := fun h h' => E.join_le h h'
    le_env := fun h h' => E.le_env h h'
    par_mono := fun h h' => E.par_mono h h'
    act_congr := fun P k v w h => E.act_congr (packPart P) k v w (pack_agree h)
    joinT_congr := fun P v w h => E.joinT_congr (packPart P) v w (pack_agree h)
    detach_congr := fun P v w h => E.detach_congr (packPart P) v w (pack_agree h)
    acquire_congr := fun P v w h => E.acquire_congr (packPart P) v w (pack_agree h)
    acquire1_congr := fun P v w h => E.acquire1_congr (packPart P) v w (pack_agree h)
    release_congr := fun P v w h => E.release_congr (packPart P) v w (pack_agree h)
    destroy_congr := fun P v w h => E.destroy_congr (packPart P) v w (pack_agree h) }

theorem indexEffects_le (E : Guarded.Ref.CEffAlg (packThreads T)) {Γ : Ctx S}
    (P : CAssn T Γ) (a b : E.E Γ) :
    (indexEffects E).le P a b ↔ E.le (packPart P) a b := Iff.rfl

theorem indexEffects_fx (E : Guarded.Ref.CEffAlg (packThreads T)) {Γ : Ctx S} (a : E.E Γ) :
    (indexEffects E).fx a = E.fx a := rfl

end Silmaril.SSA.MixedDesignations
