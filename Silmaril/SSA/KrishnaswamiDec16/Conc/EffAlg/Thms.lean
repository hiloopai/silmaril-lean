module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffAlg.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Flip.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffAlg.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- An effect algebra with `∥` and the thread generators (syntax.md 1.5), with (F1) to (F10).  The
first laws are the directions of (F5) and (F8) that soundness uses.  `pred` is the predicates that
have a meaning on segments, `ro`, `det` and `nb`; `exec` is beside them, with the same laws. -/
structure CEffAlgD16 (T : ThrModelD16 I) where
  /-- the effects over a context -/
  E : Ctx S → Type
  one : ∀ {Γ : Ctx S}, E Γ
  seq : ∀ {Γ : Ctx S}, E Γ → E Γ → E Γ
  join : ∀ {Γ : Ctx S}, E Γ → E Γ → E Γ
  star : ∀ {Γ : Ctx S}, E Γ → E Γ
  /-- `ε ∥ ε'` -/
  par : ∀ {Γ : Ctx S}, E Γ → E Γ → E Γ
  act : ∀ {Γ : Ctx S} (f : S.EOp), Tm S .pure Γ (S.esrc f) → E Γ
  observe : ∀ {Γ : Ctx S}, E Γ
  /-- `⟨fork⟩` -/
  fork : ∀ {Γ : Ctx S}, E Γ
  /-- `⟨join(v)⟩` -/
  joinT : ∀ {Γ : Ctx S}, Tm S .pure Γ (.base T.tid) → E Γ
  /-- `⟨detach(v)⟩` -/
  detach : ∀ {Γ : Ctx S}, Tm S .pure Γ (.base T.tid) → E Γ
  /-- `⟨newlock⟩` -/
  newlock : ∀ {Γ : Ctx S}, E Γ
  /-- `⟨acquire(v)⟩` -/
  acquire : ∀ {Γ : Ctx S}, Tm S .pure Γ (.base T.lck) → E Γ
  /-- `⟨acquire₁(v)⟩` -/
  acquire1 : ∀ {Γ : Ctx S}, Tm S .pure Γ (.base T.lck) → E Γ
  /-- `⟨release(v)⟩` -/
  release : ∀ {Γ : Ctx S}, Tm S .pure Γ (.base T.lck) → E Γ
  /-- `⟨destroy(v)⟩` -/
  destroy : ∀ {Γ : Ctx S}, Tm S .pure Γ (.base T.lck) → E Γ
  /-- weakening -/
  wk : ∀ {Γ : Ctx S} {A : S.Ty}, E Γ → E (A :: Γ)
  /-- `Γ ; P ⊢ ε ≤ ε'` -/
  le : ∀ {Γ : Ctx S}, CAssnD16 T Γ → E Γ → E Γ → Prop
  pred : ∀ {Γ : Ctx S}, Pred → E Γ → Prop
  pred_seq : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π (seq ε ε') → pred π ε ∧ pred π ε'
  pred_join : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π (join ε ε') → pred π ε ∧ pred π ε'
  pred_star : ∀ {Γ : Ctx S} (π : Pred) (ε : E Γ), pred π (star ε) → pred π ε
  /-- (F8): `π(ε ∥ ε')` gives `π(ε)` and `π(ε')` -/
  pred_par : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π (par ε ε') → pred π ε ∧ pred π ε'
  pred_wk : ∀ {Γ : Ctx S} {A : S.Ty} (π : Pred) (ε : E Γ), pred π ε → pred π (wk (A := A) ε)
  /-- (F5): a predicate is closed downwards -/
  pred_le : ∀ {Γ : Ctx S} (π : Pred) (P : CAssnD16 T Γ) (ε ε' : E Γ), le P ε ε' → pred π ε' →
    pred π ε
  ro_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), pred .ro (act f v) →
    I.ReadOnly f
  det_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), pred .det (act f v) →
    I.Deterministic f
  /-- (F8): `ro` and `det` hold of no thread generator -/
  pred_fork : ∀ {Γ : Ctx S} (π : Pred), pred π (fork (Γ := Γ)) → Fx.nbOnly.has π
  /-- (F8): no predicate holds of `⟨join(v)⟩` -/
  not_joinT : ∀ {Γ : Ctx S} (π : Pred) (v : Tm S .pure Γ (.base T.tid)), ¬ pred π (joinT v)
  pred_detach : ∀ {Γ : Ctx S} (π : Pred) (v : Tm S .pure Γ (.base T.tid)), pred π (detach v) →
    Fx.nbOnly.has π
  pred_newlock : ∀ {Γ : Ctx S} (π : Pred), pred π (newlock (Γ := Γ)) → Fx.nbOnly.has π
  /-- (F8): no predicate holds of `⟨acquire(v)⟩` -/
  not_acquire : ∀ {Γ : Ctx S} (π : Pred) (v : Tm S .pure Γ (.base T.lck)), ¬ pred π (acquire v)
  /-- (F8): no predicate holds of `⟨acquire₁(v)⟩` -/
  not_acquire1 : ∀ {Γ : Ctx S} (π : Pred) (v : Tm S .pure Γ (.base T.lck)),
    ¬ pred π (acquire1 v)
  pred_release : ∀ {Γ : Ctx S} (π : Pred) (v : Tm S .pure Γ (.base T.lck)), pred π (release v) →
    Fx.nbOnly.has π
  pred_destroy : ∀ {Γ : Ctx S} (π : Pred) (v : Tm S .pure Γ (.base T.lck)), pred π (destroy v) →
    Fx.nbOnly.has π
  /-- (F1): `≤` is reflexive -/
  le_refl : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε : E Γ), le P ε ε
  /-- (F1): `≤` is transitive -/
  le_trans : ∀ {Γ : Ctx S} {P : CAssnD16 T Γ} {ε ε' ε'' : E Γ}, le P ε ε' → le P ε' ε'' →
    le P ε ε''
  /-- `ε[σ]`: an effect is over a context, and a substitution acts on it -/
  subst : ∀ {Γ Δ : Ctx S}, Subst Γ Δ → E Γ → E Δ
  subst_id : ∀ {Γ : Ctx S} (ε : E Γ), subst (Subst.id Γ) ε = ε
  subst_subst : ∀ {Γ Δ Θ : Ctx S} (σ : Subst Γ Δ) (τ : Subst Δ Θ) (ε : E Γ),
    subst τ (subst σ ε) = subst (σ.comp τ) ε
  subst_one : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ one = one
  subst_seq : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (ε ε' : E Γ),
    subst σ (seq ε ε') = seq (subst σ ε) (subst σ ε')
  subst_join : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (ε ε' : E Γ),
    subst σ (join ε ε') = join (subst σ ε) (subst σ ε')
  subst_star : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (ε : E Γ), subst σ (star ε) = star (subst σ ε)
  subst_par : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (ε ε' : E Γ),
    subst σ (par ε ε') = par (subst σ ε) (subst σ ε')
  subst_act : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    subst σ (act f v) = act f (v.subst σ)
  subst_observe : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ observe = observe
  subst_fork : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ fork = fork
  subst_joinT : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (v : Tm S .pure Γ (.base T.tid)),
    subst σ (joinT v) = joinT (v.subst σ)
  subst_detach : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (v : Tm S .pure Γ (.base T.tid)),
    subst σ (detach v) = detach (v.subst σ)
  subst_newlock : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ newlock = newlock
  subst_acquire : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (v : Tm S .pure Γ (.base T.lck)),
    subst σ (acquire v) = acquire (v.subst σ)
  subst_acquire1 : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (v : Tm S .pure Γ (.base T.lck)),
    subst σ (acquire1 v) = acquire1 (v.subst σ)
  subst_release : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (v : Tm S .pure Γ (.base T.lck)),
    subst σ (release v) = release (v.subst σ)
  subst_destroy : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (v : Tm S .pure Γ (.base T.lck)),
    subst σ (destroy v) = destroy (v.subst σ)
  /-- weakening is the substitution that weakens -/
  wk_eq : ∀ {Γ : Ctx S} {A : S.Ty} (ε : E Γ), wk (A := A) ε = subst (Subst.ofRen Ren.wk) ε
  /-- (F1): `≤` is closed under weakening and substitution -/
  le_subst : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) {P : CAssnD16 T Γ} {ε ε' : E Γ}, le P ε ε' →
    le (P.substS σ) (subst σ ε) (subst σ ε')
  /-- (F2): `·` is associative -/
  seq_assoc : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' ε'' : E Γ),
    le P (seq ε (seq ε' ε'')) (seq (seq ε ε') ε'')
  seq_assoc' : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' ε'' : E Γ),
    le P (seq (seq ε ε') ε'') (seq ε (seq ε' ε''))
  /-- (F2): `1` is the unit of `·` -/
  one_seq : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε : E Γ), le P (seq one ε) ε
  one_seq' : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε : E Γ), le P ε (seq one ε)
  seq_one : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε : E Γ), le P (seq ε one) ε
  seq_one' : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε : E Γ), le P ε (seq ε one)
  /-- (F2): `·` is monotone -/
  seq_mono : ∀ {Γ : Ctx S} {P : CAssnD16 T Γ} {ε₁ ε₁' ε₂ ε₂' : E Γ}, le P ε₁ ε₁' → le P ε₂ ε₂' →
    le P (seq ε₁ ε₂) (seq ε₁' ε₂')
  /-- (F2): `∨` is the join -/
  le_join_left : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' : E Γ), le P ε (join ε ε')
  le_join_right : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' : E Γ), le P ε' (join ε ε')
  join_le : ∀ {Γ : Ctx S} {P : CAssnD16 T Γ} {ε ε' δ : E Γ}, le P ε δ → le P ε' δ →
    le P (join ε ε') δ
  /-- (F2): `·` distributes over `∨` -/
  join_seq : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' δ : E Γ),
    le P (seq (join ε ε') δ) (join (seq ε δ) (seq ε' δ))
  seq_join : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (δ ε ε' : E Γ),
    le P (seq δ (join ε ε')) (join (seq δ ε) (seq δ ε'))
  /-- (F2): `1 ≤ ε` -/
  one_le : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε : E Γ), le P one ε
  /-- (F3): `1 ∨ ε · ε* ≤ ε*` -/
  star_unfold : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε : E Γ),
    le P (join one (seq ε (star ε))) (star ε)
  /-- (F4): if `Γ ; P ⊢ v = w` then `Γ ; P ⊢ ⟨f(v)⟩ ≤ ⟨f(w)⟩` -/
  act_congr : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (f : S.EOp) (v w : Tm S .pure Γ (S.esrc f)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → le P (act f v) (act f w)
  /-- (F4), for the thread generators with an argument -/
  joinT_congr : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v w : Tm S .pure Γ (.base T.tid)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → le P (joinT v) (joinT w)
  detach_congr : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v w : Tm S .pure Γ (.base T.tid)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → le P (detach v) (detach w)
  acquire_congr : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → le P (acquire v) (acquire w)
  acquire1_congr : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      le P (acquire1 v) (acquire1 w)
  release_congr : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → le P (release v) (release w)
  destroy_congr : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → le P (destroy v) (destroy w)
  /-- (F5): `π(1)` -/
  pred_one : ∀ {Γ : Ctx S} (π : Pred), pred π (one (Γ := Γ))
  /-- (F5): `π(ε · ε')` if `π(ε)` and `π(ε')` -/
  pred_seq_mk : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π ε → pred π ε' → pred π (seq ε ε')
  /-- (F5): `π(ε ∨ ε')` if `π(ε)` and `π(ε')` -/
  pred_join_mk : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π ε → pred π ε' →
    pred π (join ε ε')
  /-- (F5): `π(ε*)` if `π(ε)` -/
  pred_star_mk : ∀ {Γ : Ctx S} (π : Pred) (ε : E Γ), pred π ε → pred π (star ε)
  /-- (F5): `π(ε[σ])` iff `π(ε)`: a predicate does not depend on the arguments of the
  generators -/
  pred_subst : ∀ {Γ Δ : Ctx S} (π : Pred) (σ : Subst Γ Δ) (ε : E Γ),
    pred π (subst σ ε) ↔ pred π ε
  /-- (F5), on generators: `ro` holds of `⟨observe⟩` -/
  ro_observe : ∀ {Γ : Ctx S}, pred .ro (observe (Γ := Γ))
  /-- (F5), on generators: `det` holds of `⟨observe⟩` -/
  det_observe : ∀ {Γ : Ctx S}, pred .det (observe (Γ := Γ))
  /-- (F5), on generators: `nb` holds of every generator -/
  nb_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), pred .nb (act f v)
  nb_observe : ∀ {Γ : Ctx S}, pred .nb (observe (Γ := Γ))
  /-- (F6): the order depends on the assertion only through the environments at which it holds of
  some state.  The order is kept under a frame and under a stronger assertion (`le_frame`,
  `le_conseq` below). -/
  le_env : ∀ {Γ : Ctx S} {P P' : CAssnD16 T Γ} {ε ε' : E Γ}, le P ε ε' →
    (∀ γ, (P'.sat γ).Nonempty → (P.sat γ).Nonempty) → le P' ε ε'
  /-- `exec(ε)`: no action of `ε` is for specification (notes/concurrent/ghost.md, "The
  operations").  It is an attribute of the actions, `exec (actAny f)`, and it has no meaning on
  segments: it is what erasure asks of a term. -/
  exec : ∀ {Γ : Ctx S}, E Γ → Prop
  /-- (F5), for `exec`: `exec(1)` -/
  exec_one : ∀ {Γ : Ctx S}, exec (one (Γ := Γ))
  /-- (F5), for `exec`: `exec(ε · ε')` iff `exec(ε)` and `exec(ε')` -/
  exec_seq : ∀ {Γ : Ctx S} (ε ε' : E Γ), exec (seq ε ε') ↔ exec ε ∧ exec ε'
  /-- (F5), for `exec`: `exec(ε ∨ ε')` iff `exec(ε)` and `exec(ε')` -/
  exec_join : ∀ {Γ : Ctx S} (ε ε' : E Γ), exec (join ε ε') ↔ exec ε ∧ exec ε'
  /-- (F5), for `exec`: `exec(ε*)` iff `exec(ε)` -/
  exec_star : ∀ {Γ : Ctx S} (ε : E Γ), exec (star ε) ↔ exec ε
  /-- (F8), for `exec`: `exec(ε ∥ ε')` iff `exec(ε)` and `exec(ε')` -/
  exec_par : ∀ {Γ : Ctx S} (ε ε' : E Γ), exec (par ε ε') ↔ exec ε ∧ exec ε'
  /-- (F5), for `exec`: it is closed downwards -/
  exec_le : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' : E Γ), le P ε ε' → exec ε' → exec ε
  /-- (F5), for `exec`: `exec(ε[σ])` iff `exec(ε)` -/
  exec_subst : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (ε : E Γ), exec (subst σ ε) ↔ exec ε
  /-- (F5), on generators: `exec` holds of `⟨observe⟩` -/
  exec_observe : ∀ {Γ : Ctx S}, exec (observe (Γ := Γ))
  /-- (F5), on generators: `exec` is false of `flip`, the action that is for specification -/
  not_exec_flip : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (S.esrc I.flip.op)), ¬ exec (act I.flip.op v)
  /-- (F8), on the thread generators: `exec` holds of every one -/
  exec_fork : ∀ {Γ : Ctx S}, exec (fork (Γ := Γ))
  exec_joinT : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.tid)), exec (joinT v)
  exec_detach : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.tid)), exec (detach v)
  exec_newlock : ∀ {Γ : Ctx S}, exec (newlock (Γ := Γ))
  exec_acquire : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), exec (acquire v)
  exec_acquire1 : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), exec (acquire1 v)
  exec_release : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), exec (release v)
  exec_destroy : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), exec (destroy v)
  /-- (F10): every effect over `Γ, x` is below a weakened effect with the same predicates -/
  wk_bound : ∀ {Γ : Ctx S} {A : S.Ty} (P : CAssnD16 T (A :: Γ)) (ε : E (A :: Γ)),
    ∃ ε' : E Γ, le P ε (wk ε') ∧ (∀ π, pred π ε' ↔ pred π ε) ∧ (exec ε' ↔ exec ε)
  /-- (F7): `∥` is associative -/
  par_assoc : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' ε'' : E Γ),
    le P (par ε (par ε' ε'')) (par (par ε ε') ε'')
  par_assoc' : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' ε'' : E Γ),
    le P (par (par ε ε') ε'') (par ε (par ε' ε''))
  /-- (F7): `∥` is commutative -/
  par_comm : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' : E Γ), le P (par ε ε') (par ε' ε)
  /-- (F7): `∥` is monotone -/
  par_mono : ∀ {Γ : Ctx S} {P : CAssnD16 T Γ} {ε₁ ε₁' ε₂ ε₂' : E Γ}, le P ε₁ ε₁' → le P ε₂ ε₂' →
    le P (par ε₁ ε₂) (par ε₁' ε₂')
  /-- (F7): `ε · ε' ≤ ε ∥ ε'` -/
  seq_le_par : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (ε ε' : E Γ), le P (seq ε ε') (par ε ε')
  /-- (F7): `⟨acquire₁(v)⟩ ≤ ⟨acquire(v)⟩` -/
  acquire1_le : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v : Tm S .pure Γ (.base T.lck)),
    le P (acquire1 v) (acquire v)
  /-- (F7): `ε_c ∥ (ε · δ) ≤ (ε_c ∥ ε) · δ` -/
  par_seq : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (εc ε δ : E Γ),
    le P (par εc (seq ε δ)) (seq (par εc ε) δ)
  /-- (F8): `π(ε ∥ ε')` if `π(ε)` and `π(ε')` -/
  pred_par_mk : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π ε → pred π ε' → pred π (par ε ε')
  /-- (F8), on the thread generators: `nb` holds of every one but `⟨join(v)⟩`, `⟨acquire(v)⟩` and
  `⟨acquire₁(v)⟩` -/
  nb_fork : ∀ {Γ : Ctx S}, pred .nb (fork (Γ := Γ))
  nb_detach : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.tid)), pred .nb (detach v)
  nb_newlock : ∀ {Γ : Ctx S}, pred .nb (newlock (Γ := Γ))
  nb_release : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), pred .nb (release v)
  nb_destroy : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), pred .nb (destroy v)
  /-- `⟨f(−)⟩`: the action `f` at any argument (syntax.md 1.5, the instance; 3.9, 3.12).  It is
  how `sub-effect` takes a variable out of an effect. -/
  actAny : ∀ {Γ : Ctx S}, S.EOp → E Γ
  /-- `⟨join(−)⟩` -/
  joinAny : ∀ {Γ : Ctx S}, E Γ
  /-- `⟨detach(−)⟩` -/
  detachAny : ∀ {Γ : Ctx S}, E Γ
  /-- `⟨acquire(−)⟩` -/
  acquireAny : ∀ {Γ : Ctx S}, E Γ
  /-- `⟨acquire₁(−)⟩` -/
  acquire1Any : ∀ {Γ : Ctx S}, E Γ
  /-- `⟨release(−)⟩` -/
  releaseAny : ∀ {Γ : Ctx S}, E Γ
  /-- `⟨destroy(−)⟩` -/
  destroyAny : ∀ {Γ : Ctx S}, E Γ
  /-- a generator at an argument is below the generator at any argument -/
  act_le_any : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    le P (act f v) (actAny f)
  joinT_le_any : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v : Tm S .pure Γ (.base T.tid)),
    le P (joinT v) joinAny
  detach_le_any : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v : Tm S .pure Γ (.base T.tid)),
    le P (detach v) detachAny
  acquire_le_any : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v : Tm S .pure Γ (.base T.lck)),
    le P (acquire v) acquireAny
  acquire1_le_any : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v : Tm S .pure Γ (.base T.lck)),
    le P (acquire1 v) acquire1Any
  release_le_any : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v : Tm S .pure Γ (.base T.lck)),
    le P (release v) releaseAny
  destroy_le_any : ∀ {Γ : Ctx S} (P : CAssnD16 T Γ) (v : Tm S .pure Γ (.base T.lck)),
    le P (destroy v) destroyAny
  /-- a generator at any argument has no variable -/
  subst_actAny : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ) (f : S.EOp), subst σ (actAny f) = actAny f
  subst_joinAny : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ joinAny = joinAny
  subst_detachAny : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ detachAny = detachAny
  subst_acquireAny : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ acquireAny = acquireAny
  subst_acquire1Any : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ acquire1Any = acquire1Any
  subst_releaseAny : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ releaseAny = releaseAny
  subst_destroyAny : ∀ {Γ Δ : Ctx S} (σ : Subst Γ Δ), subst σ destroyAny = destroyAny

variable {T : ThrModelD16 I}

namespace CEffAlgD16

variable (𝓔 : CEffAlgD16 T) {Γ : Ctx S}

/-- The meaning of an effect: its predicates. -/
def fx (ε : 𝓔.E Γ) : Fx := ⟨𝓔.pred .ro ε, 𝓔.pred .det ε, 𝓔.pred .nb ε⟩

theorem has_fx {π : Pred} {ε : 𝓔.E Γ} : (𝓔.fx ε).has π ↔ 𝓔.pred π ε := by
  cases π <;> exact Iff.rfl

theorem fx_seq (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.seq ε ε')) :=
  ⟨𝓔.pred_seq _ _ _, 𝓔.pred_seq _ _ _, 𝓔.pred_seq _ _ _⟩

theorem fx_join (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.join ε ε')) :=
  ⟨𝓔.pred_join _ _ _, 𝓔.pred_join _ _ _, 𝓔.pred_join _ _ _⟩

theorem fx_par (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.par ε ε')) :=
  ⟨𝓔.pred_par _ _ _, 𝓔.pred_par _ _ _, 𝓔.pred_par _ _ _⟩

theorem fx_wk {A : S.Ty} (ε : 𝓔.E Γ) : (𝓔.fx (𝓔.wk (A := A) ε)).le (𝓔.fx ε) :=
  ⟨𝓔.pred_wk _ _, 𝓔.pred_wk _ _, 𝓔.pred_wk _ _⟩

/-- `1` has every predicate. -/
theorem fx_one_le (φ : Fx) : (𝓔.fx (𝓔.one (Γ := Γ))).le φ :=
  ⟨fun _ => 𝓔.pred_one _, fun _ => 𝓔.pred_one _, fun _ => 𝓔.pred_one _⟩

theorem fx_le {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') : (𝓔.fx ε).le (𝓔.fx ε') :=
  ⟨𝓔.pred_le _ _ _ _ h, 𝓔.pred_le _ _ _ _ h, 𝓔.pred_le _ _ _ _ h⟩

/-- (F6): the order is kept under a stronger assertion. -/
theorem le_conseq {P P' : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') (hP : P'.Entails P) :
    𝓔.le P' ε ε' :=
  𝓔.le_env h fun γ ⟨_, hw⟩ => ⟨_, hP γ hw⟩

/-- (F6): the order is kept under a frame. -/
theorem le_frame {P : CAssnD16 T Γ} (F : CAssnD16 T Γ) {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le (P.star F) ε ε' :=
  𝓔.le_env h fun _ ⟨_, _, _, hp, _, _⟩ => ⟨_, hp⟩

/-- (F10), with the predicates as the meaning of the effect. -/
theorem wkBound {A : S.Ty} (P : CAssnD16 T (A :: Γ)) (ε : 𝓔.E (A :: Γ)) :
    ∃ ε' : 𝓔.E Γ, 𝓔.le P ε (𝓔.wk ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) := by
  obtain ⟨ε', hle, h, -⟩ := 𝓔.wk_bound P ε
  exact ⟨ε', hle, (h _).2, (h _).2, (h _).2⟩

/-- `exec` of a weakened effect. -/
theorem exec_wk {A : S.Ty} (ε : 𝓔.E Γ) : 𝓔.exec (𝓔.wk (A := A) ε) ↔ 𝓔.exec ε := by
  rw [𝓔.wk_eq]
  exact 𝓔.exec_subst _ ε

/-- `exec` of an action does not depend on its argument: it is an attribute of the action. -/
theorem exec_act_of_any {f : S.EOp} (h : 𝓔.exec (𝓔.actAny (Γ := Γ) f))
    (v : Tm S .pure Γ (S.esrc f)) : 𝓔.exec (𝓔.act f v) :=
  𝓔.exec_le .top _ _ (𝓔.act_le_any .top f v) h

/-- `flip` at any argument is for specification. -/
theorem not_exec_flipAny : ¬ 𝓔.exec (𝓔.actAny (Γ := Γ) I.flip.op) := fun h =>
  𝓔.not_exec_flip I.flip.unit (𝓔.exec_act_of_any h _)

/-- (F5), on generators: **`det` gives `nb`**.  `nb` holds of every generator (`nb_act`,
`nb_observe`, `nb_fork`, `nb_detach`, `nb_newlock`, `nb_release`, `nb_destroy`) but `⟨join(v)⟩`,
`⟨acquire(v)⟩` and `⟨acquire₁(v)⟩`, and of these `det` does not hold.  It is not a law of effects:
the rule `det` keeps its premise `nb(ε')`. -/
theorem nb_of_det_joinT (v : Tm S .pure Γ (.base T.tid)) (h : 𝓔.pred .det (𝓔.joinT v)) :
    𝓔.pred .nb (𝓔.joinT v) :=
  absurd h (𝓔.not_joinT .det v)

theorem nb_of_det_acquire (v : Tm S .pure Γ (.base T.lck)) (h : 𝓔.pred .det (𝓔.acquire v)) :
    𝓔.pred .nb (𝓔.acquire v) :=
  absurd h (𝓔.not_acquire .det v)

theorem nb_of_det_acquire1 (v : Tm S .pure Γ (.base T.lck))
    (h : 𝓔.pred .det (𝓔.acquire1 v)) : 𝓔.pred .nb (𝓔.acquire1 v) :=
  absurd h (𝓔.not_acquire1 .det v)

/-- The effect of a generator `g`, whose predicates are among those of `φ`, followed by a
continuation with the predicates of `δ` when it has those of `ε`. -/
theorem fx_gen {φ δ : Fx} (g ε : 𝓔.E Γ) (hg : ∀ π, 𝓔.pred π g → φ.has π)
    (hδ : ∀ π, 𝓔.pred π ε → δ.has π) : (φ.both δ).le (𝓔.fx (𝓔.seq g ε)) :=
  Fx.le_iff.2 fun π hπ =>
    Fx.has_both.2 ⟨hg π (𝓔.pred_seq _ _ _ (𝓔.has_fx.1 hπ)).1,
      hδ π (𝓔.pred_seq _ _ _ (𝓔.has_fx.1 hπ)).2⟩

/-- A predicate of `ε` holds of `ε` weakened. -/
theorem has_wk {A : S.Ty} {π : Pred} {ε : 𝓔.E Γ} (h : 𝓔.pred π ε) :
    (𝓔.fx (𝓔.wk (A := A) ε)).has π :=
  𝓔.has_fx.2 (𝓔.pred_wk π ε h)

end CEffAlgD16

/-- The generators of the model have the predicates on segments that the algebra gives them. -/
structure EffGensD16 (Es : EffSemD16 I) (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) : Prop where
  /-- an action, at a state of its precondition -/
  act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (π : Pred),
    𝓔.pred π (𝓔.act f v) → ∀ (a : I.ty (S.esrc f)) (b : I.ty (Sg.sp f).G),
    ∀ h ∈ (Sg.sp f).pre a b, ∀ D : Finset 𝔸, Supports (↑D : Set 𝔸) (I.act f a) → supp h ⊆ D →
      Es.Ψ π (I.ty (S.etrg f)) D (I.act f a) h
  /-- `observe` of a functional family, at a part of it -/
  observe : ∀ {Γ : Ctx S} (π : Pred), 𝓔.pred π (𝓔.observe (Γ := Γ)) → ∀ {A : S.Ty}
    (𝓟 : Fam 𝔸 (I.ty A) W), 𝓟.Functional → ∀ (a : I.ty A), ∀ h ∈ 𝓟.sat a, ∀ D : Finset 𝔸,
      Supports (↑D : Set 𝔸) (I.observe A 𝓟) → supp h ⊆ D → Es.Ψ π (I.ty A) D (I.observe A 𝓟) h

end Ref

end SSA
