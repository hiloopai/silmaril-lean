module

public import Silmaril.SSA.ConcurrentSyntax.Defs
import Silmaril.Proofs.SSA.ConcurrentSyntax.Erasure
import Silmaril.Proofs.SSA.ConcurrentSyntax.Products
import Silmaril.Proofs.SSA.ConcurrentSyntax.Labels
import Silmaril.Proofs.SSA.ConcurrentSyntax.SideConditions
import Silmaril.Proofs.SSA.ConcurrentSyntax.Ownership
import Silmaril.Proofs.SSA.ConcurrentSyntax.Commutation
import Silmaril.Proofs.SSA.ConcurrentSyntax.Inclusion
import Silmaril.Proofs.SSA.ConcurrentSyntax.Reflection
import Silmaril.Proofs.SSA.ConcurrentSyntax.Separation
import Silmaril.Proofs.SSA.ConcurrentSyntax.Paths
import Silmaril.Proofs.SSA.ConcurrentSyntax.Exhale

/-!
# Syntactic metatheory of the concurrent calculus

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

/-! ## S1. Erasure, visibility and substitution -/

section

variable {Ξ : Ctx S}

theorem value_pren_comp {A : S.Ty} {ε : Eff} (v : Tm S ε Γ A) (ρ : PRen Γ Δ) (τ : PRen Δ Ξ) :
    v.pren (thenRen ρ τ) = (v.pren ρ).bind (fun u => u.pren τ) :=
  Proofs.value_pren_comp v ρ τ

theorem label_pren_comp {l : S.LTy} {P : S.CTy} (t : LTm S Γ l P) (ρ : PRen Γ Δ) (τ : PRen Δ Ξ) :
    t.pren (thenRen ρ τ) = (t.pren ρ).bind (fun u => u.pren τ) :=
  Proofs.label_pren_comp t ρ τ

theorem visible_eq (t : CTm T Γ l P) (ρ : PRen Γ Δ) :
    visible t ρ = (t.erase.bind fun u => u.pren ρ).isSome :=
  Proofs.visible_eq t ρ

/-- Exact domain of the partial erasure. Says nothing about the resource precondition. -/
theorem erasable_iff (t : CTm T Γ l P) : erasable t = true ↔ ∃ u, t.erase = some u :=
  Proofs.erasable_iff t

theorem erase_subst {t : CTm T Γ l P} {v : LTm S Γ l P}
    (h : t.erase = some v) (σ : Subst Γ Δ) :
    (t.subst σ).erase = some (v.subst σ) :=
  Proofs.erase_subst h σ

theorem erase_ren {t : CTm T Γ l P} {v : LTm S Γ l P}
    (h : t.erase = some v) (ρ : Ren Γ Δ) :
    (t.ren ρ).erase = some (v.ren ρ) :=
  Proofs.erase_ren h ρ

theorem erase_wk {t : CTm T Γ l P} {v : LTm S Γ l P} (h : t.erase = some v) (A : S.Ty) :
    (t.wk (A := A)).erase = some v.wk :=
  Proofs.erase_wk h A

theorem erase_ssubst {t : CTm T Γ l P} {v : LTm S Γ l P}
    {s : CTm T Γ k (.lab l)} {w : Lbl S Γ k l}
    (h : t.erase = some v) (e : s.erase = some w) :
    (t.ssubst s).erase = some (v.ssubst w) :=
  Proofs.erase_ssubst h e

end

/-! ## S7. Product inversion and recovery of effects -/

section

/-- Product η contracts in either mode, preserving the exact refined type.
    The input may use all the rules, including equation-to-effect transfer. -/
theorem product_eta {k' : S.LTy} {t : CTm T Γ l (.lab (.prod k k'))} {μ : Mode}
    {M : LTyR T.parts Γ k} {N : LTyR T.parts Γ k'}
    (h : CDer Sg 𝓔 Ax (.lab μ L (.pair (.fst t) (.snd t)) (.prod M N))) :
    CDer Sg 𝓔 Ax (.lab μ L t (.prod M N)) ∧
    CDer Sg 𝓔 Ax (.eqLab false L (.pair (.fst t) (.snd t)) t (.prod M N)) :=
  Proofs.product_eta h

/-- Combine two typings that give the desired components separately. -/
theorem mix_product {μ : Mode} {k' : S.LTy} {t : CTm T Γ l (.lab (.prod k k'))}
    {M M' : LTyR T.parts Γ k} {N N' : LTyR T.parts Γ k'}
    (h : CDer Sg 𝓔 Ax (.lab μ L t (.prod M N')))
    (g : CDer Sg 𝓔 Ax (.lab μ L t (.prod M' N))) :
    CDer Sg 𝓔 Ax (.lab μ L t (.prod M N)) :=
  Proofs.mix_product h g

end

/-! ## S7. Label effects and compatible loop invariants -/

section

theorem dead_label (t : CTm T Γ l (.lab k)) :
    CDer Sg 𝓔 Ax (.lab .part L t (dead T Γ k)) :=
  Proofs.dead_label t

/-- With unrestricted eq-effect, a dead arrow can carry arbitrary predicates. -/
theorem dead_arrow {A : S.Ty} (t : CTm T Γ l (.lab (.arr A)))
    {Q : CAssn T (A :: Γ)} (hq : Q.Entails .bot) (φ : Fx) :
    CDer Sg 𝓔 Ax (.lab .part L t (.arr A Q φ)) :=
  Proofs.dead_arrow t hq φ

/-- Contract arrow η at any domain, including bottom. -/
theorem arrow_eta {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))} {Q : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A Q φ))) :
    CDer Sg 𝓔 Ax (.lab .part L t (.arr A Q φ)) ∧
    CDer Sg 𝓔 Ax (.eqLab false L (.lam (.app t.wk (.var .z))) t (.arr A Q φ)) :=
  Proofs.arrow_eta h

/-- (F9) contradicts the unguarded predicate monotonicity field of the pinned algebra. -/
theorem inhale_not_le_one (𝓔 : CEffAlg T) (Q : CAssn T Γ) : ¬ 𝓔.le Q 𝓔.inhale 𝓔.one :=
  Proofs.inhale_not_le_one 𝓔 Q

/-- With compatible invariants on the component blocks, neither composite
    typing of fix-naturality has to be supplied. -/
theorem fix_natural {m n : S.LTy} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {N : LTyR T.parts Γ n} {s : CTm T Γ l (.lab k)} {u : CTm T Γ k (.lab m)}
    {t : CTm T Γ (.prod m n) (.lab n)} (hs : CLaw.SubstClosed 𝓔 Ax)
    (a : CDer Sg 𝓔 Ax (.lab .part L s K))
    (b : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part K u M))
    (c : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part (.prod M N) t N)) :
    CDer Sg 𝓔 Ax (.eqLab false L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) N) :=
  Proofs.fix_natural hs a b c

/-- The same recursive invariant suffices at both copies of the feedback exit. -/
theorem fix_diagonal {m : S.LTy} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod (.prod k m) m) (.lab m)}
    (hs : CLaw.SubstClosed 𝓔 Ax) (a : CDer Sg 𝓔 Ax (.lab .part L s K))
    (b : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part (.prod (.prod K M) M) t M)) :
    CDer Sg 𝓔 Ax (.eqLab false L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) :=
  Proofs.fix_diagonal hs a b

variable {M N : LTyR T.parts Γ k}

theorem guarded_inhale (𝓔 : CEffAlg T) (Q : CAssn T Γ) :
    guardedLE 𝓔 Q 𝓔.inhale 𝓔.one ↔ Q.Entails .bot :=
  Proofs.guarded_inhale 𝓔 Q

/-- Subsumption with the guarded order is admissible for regions of either mode. -/
theorem guarded_effect {r : CTm T Γ l .reg} {Q : CAssn T Γ} {e f : 𝓔.E Γ} {μ : Mode}
    (hr : CDer Sg 𝓔 Ax (.reg μ L r Q e)) (h : guardedLE 𝓔 Q e f) :
    CDer Sg 𝓔 Ax (.reg μ L r Q f) :=
  Proofs.guarded_effect hr h

theorem live_forget (h : LiveSub M N) : SubD M (N.set Fx.none) :=
  Proofs.live_forget h

/-- Subsumption using the corrected semantic subtyping relation, in either mode. -/
theorem live_label {t : CTm T Γ l (.lab k)} {μ : Mode}
    (ht : CDer Sg 𝓔 Ax (.lab μ L t M)) (h : LiveSub M N) :
    CDer Sg 𝓔 Ax (.lab μ L t N) :=
  Proofs.live_label ht h

/-- In the presence of eq-effect, expansion need not represent all three
    predicates by a single effect of the algebra. -/
theorem arrow_expand {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))} {Q : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.lab .part L t (.arr A Q φ))) :
    CDer Sg 𝓔 Ax (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A Q φ)) ∧
    CDer Sg 𝓔 Ax (.eqLab false L (.lam (.app t.wk (.var .z))) t (.arr A Q φ)) :=
  Proofs.arrow_expand h

end

/-! ## S7. Global side conditions and local lock precision -/

section

theorem check_typing {μ : Mode} {r : CTm T Γ l .reg} {Q : CAssn T Γ} {ε : 𝓔.E Γ}
    (d : CDer Sg 𝓔 Ax (.reg μ L r Q ε)) (γ : I.env Γ) (hq : (Q.sat γ).Nonempty) :
    checks r γ :=
  Proofs.check_typing d γ hq

/-- Including precision in held ownership selects exactly one part of the
    current resource to return to the lock. No other lock needs to be precise. -/
theorem release_unique {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {m : WithTop ℕ} {O : Finset ℕ}
    {v : Tm S .pure Γ (.base T.lck)} {R : FmlIn T Γ} {F : CAssn T Γ}
    {γ : I.env Γ} {z : LPart 𝔸 W T.Fml}
    (h : z ∈ ((((Ref.obsA T Γ m O).star R.assn).star
      ((heldA q hq hq' v R).and (precision R))).star F).sat γ) :
    ∃! p, p ∈ T.sem (R.at γ) ∧ Sub p z.1 :=
  Proofs.release_unique h

/-- Release with locally precise held and unheld ownership is admissible in
    the pinned calculus. The total-mode no-held requirement is unchanged. -/
theorem release_precise {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {m : WithTop ℕ} {O : Finset ℕ}
    {v : Tm S .pure Γ (.base T.lck)} {R : FmlIn T Γ} {F : CAssn T Γ}
    {μ : Mode} {r : CTm T Γ l .reg} {ε : 𝓔.E Γ}
    (hn : μ = .tot → ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CDer Sg 𝓔 Ax (.reg μ L r (((Ref.obsA T Γ m (O.erase R.lv)).star
      ((lockA q hq hq' v R).and (precision R))).star F) ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.release v r) ((((Ref.obsA T Γ m O).star R.assn).star
      ((heldA q hq hq' v R).and (precision R))).star F) (𝓔.seq (𝓔.release v) ε)) :=
  Proofs.release_precise hn hr

/-- Acquisition transports the same local precision fact to held ownership. -/
theorem acquire_precise {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {m : WithTop ℕ} {O : Finset ℕ}
    {v : Tm S .pure Γ (.base T.lck)} {R : FmlIn T Γ} {F : CAssn T Γ}
    {μ : Mode} {r : CTm T Γ l .reg} {ε : 𝓔.E Γ}
    (hn : μ = .tot → Below R.lv m O)
    (hr : CDer Sg 𝓔 Ax (.reg μ L r ((((Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      ((heldA q hq hq' v R).and (precision R))).star F) ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.acquire v r) (((Ref.obsA T Γ m O).star
      ((lockA q hq hq' v R).and (precision R))).star F) (𝓔.seq (𝓔.acquire v) ε)) :=
  Proofs.acquire_precise hn hr

theorem product_expansion_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v : Tm S .pure [] (.prod (bit S) .unit))
      (r : CTm T [.prod (bit S) .unit] (.arr .unit) .reg),
      accepts Sg 𝓔 Ax .top (r.subst₁ v) ∧
      ¬ accepts Sg 𝓔 Ax .top (.letpair v (r.subst Subst.pair)) :=
  Proofs.product_expansion_fails Sg 𝓔 Ax

theorem sum_expansion_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v : Tm S .pure [] (.sum (bit S) .unit))
      (r : CTm T [.sum (bit S) .unit] (.arr .unit) .reg),
      accepts Sg 𝓔 Ax .top (r.subst₁ v) ∧ ¬ accepts Sg 𝓔 Ax .top (splitSum v r) :=
  Proofs.sum_expansion_fails Sg 𝓔 Ax

theorem sum_contraction_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v : Tm S .pure [bit S] (bit S))
      (r : CTm T [bit S, bit S] (.arr .unit) .reg) (Q : CAssn T [bit S]),
      accepts Sg 𝓔 Ax Q (splitSum v r) ∧ ¬ accepts Sg 𝓔 Ax Q (r.subst₁ v) :=
  Proofs.sum_contraction_fails Sg 𝓔 Ax

/-- Reintroducing a value binder can expose an observation to more
    environments than substitution does. -/
theorem let_expansion_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v : Tm S .pure [] (bit S)) (r : CTm T [bit S] (.arr .unit) .reg),
      accepts Sg 𝓔 Ax .top (r.subst₁ v) ∧ ¬ accepts Sg 𝓔 Ax .top (.let_ v r) :=
  Proofs.let_expansion_fails Sg 𝓔 Ax

/-- Equality at an inhabited precondition does not preserve typing.
    Here the distinguishing condition is functionality of an observation. -/
theorem local_rewrite_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    ∃ (v w : Tm S .pure [bit S] (bit S)) (r : CTm T [bit S, bit S] (.arr .unit) .reg)
      (Q : CAssn T [bit S]),
      (∃ γ, (Q.sat γ).Nonempty) ∧ (∀ γ, (Q.sat γ).Nonempty → I.val v γ = I.val w γ) ∧
      accepts Sg 𝓔 Ax Q (r.subst₁ v) ∧ ¬ accepts Sg 𝓔 Ax Q (r.subst₁ w) :=
  Proofs.local_rewrite_fails Sg 𝓔 Ax

end

/-! ## S7. Ownership at fork and lock creation -/

section

theorem fork_requires {μ : Mode} {P Q : FmlIn T Γ} {c : CTm T Γ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) l .reg} {F : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDer Sg 𝓔 Ax (.reg μ L (.fork P Q c r) F ε)) : F.Entails (P.assn.star .top) :=
  Proofs.fork_requires h

theorem newlock_requires {μ : Mode} {R : FmlIn T Γ}
    {r : CTm T (.base T.lck :: Γ) l .reg} {F : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDer Sg 𝓔 Ax (.reg μ L (.newlock R r) F ε)) : F.Entails (R.assn.star .top) :=
  Proofs.newlock_requires h

/-- Even with a precise transfer formula, the sequential side of fork-join
    can type on an empty heap that cannot supply the child with its cell. -/
theorem fork_join_expansion_fails (Sg : Specs (Std.model 𝔸)) (𝓔 : CEffAlg (Std.thr 𝔸))
    (Ax : CAx (Std.thr 𝔸)) :
    ∃ (P : FmlIn (Std.thr 𝔸) [.base .loc]) (c r : CTm (Std.thr 𝔸) [.base .loc] (.arr .unit) .reg),
      (∀ γ, Precise (Std.thr 𝔸).sem (P.at γ)) ∧
      accepts Sg 𝓔 Ax .emp (.slet (.lam r.wk) c) ∧
      ¬ accepts Sg 𝓔 Ax .emp (.fork P P c (.join (.var .z) r.wk)) :=
  Proofs.fork_join_expansion_fails Sg 𝓔 Ax

end

/-! ## S7. Moving fresh binders -/

section

variable {A : S.Ty} {ε : 𝓔.E Γ} {μ : Mode}

/-- Two immediately nested fresh binders commute, in either mode, at the same effect. -/
theorem swap_fresh {Q : CAssn T Γ} {r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv
      (.reg μ L.wk.wk r ((Q.wk.and Assn.fresh).wk.and Assn.fresh) (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.reg μ L (.new (.new (r.ren Ren.swap))) Q (𝓔.seq 𝓔.new (𝓔.seq 𝓔.new ε))) :=
  Proofs.swap_fresh hr

/-- Freshness with respect to the environment after a step implies freshness
    with respect to the environment before that step. -/
theorem move_fresh {Q : CAssn T (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L.wk.wk r
      ((Q.ren Ren.wk.lift).and Assn.fresh.wk) (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.reg μ L.wk (.new (r.ren Ren.swap)) Q (𝓔.wk (𝓔.seq 𝓔.new ε))) :=
  Proofs.move_fresh hr

theorem new_new {Q : CAssn T Γ} {r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv
      (.reg .part L.wk.wk r ((Q.wk.and Assn.fresh).wk.and Assn.fresh) (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.eqReg false L (.new (.new r)) (.new (.new (r.ren Ren.swap))) Q) :=
  Proofs.new_new hr

/-- Commute with an ordinary action using a witness and frame independent of the fresh name. -/
theorem new_action {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    {F : CAssn T Γ} {r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg}
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg .part L.wk.wk r
      ((((liftA T ((Sg.sp f).postAt v e)).star F.wk).ren Ren.wk.lift).and Assn.fresh.wk)
      (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.eqReg false L (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap)))
      ((liftA T ((Sg.sp f).preAt v e)).star F)) :=
  Proofs.new_action v e hr

/-- Commute with a functional observation using a witness and frame independent of the fresh name. -/
theorem new_observe {H : Assn I (A :: Γ)} (e : Tm S .pure Γ A)
    {F : CAssn T Γ} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hf : ∀ γ, (H.fam γ).Functional)
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg .part L.wk.wk r
      (((((liftA T (H.subst e)).star F).wk.and (Assn.eqTop e)).ren Ren.wk.lift).and Assn.fresh.wk)
      (𝓔.wk (𝓔.wk ε)))) :
    CDer Sg 𝓔 Ax (.eqReg false L (.new (.observe A (H.ren Ren.wk.lift) r))
      (.observe A H (.new (r.ren Ren.swap))) ((liftA T (H.subst e)).star F)) :=
  Proofs.new_observe e hf hr

end

/-! ## S8. Lifting λ_lab derivations -/

section

variable {D : CAssn T []}

theorem basic_leqv {t u : LTm S Γ l P} (h : BasicEq t u) : LEqv t u :=
  Proofs.basic_leqv h

theorem pure_within (F : S.EOp → Prop) {t : LTm S Γ l P} (h : t.Pure) : Within F t :=
  Proofs.pure_within F h

theorem within_all (F : S.EOp → Prop) (h : ∀ f, F f) (t : LTm S Γ l P) : Within F t :=
  Proofs.within_all F h t

theorem type_invariant (hE : 𝓔.WkBound) {t : LTm S Γ l P} (ht : Within (Preserves Sg D) t) :
    Typed Sg 𝓔 Ax D t :=
  Proofs.type_invariant hE ht

/-- Disabling the additional rule recovers exactly the pinned derivability relation. -/
theorem disabled_iff {j : CJudg T 𝓔} : Der Sg 𝓔 Ax false j ↔ CDer Sg 𝓔 Ax j :=
  Proofs.disabled_iff

/-- Lift every λ_lab rule except uniformity. Only actions in the endpoints must preserve the invariant. -/
theorem lift_basic (hE : 𝓔.WkBound)
    {t u : LTm S Γ l P} (ht : Within (Preserves Sg D) t) (hu : Within (Preserves Sg D) u)
    (h : BasicEq t u) : CDer Sg 𝓔 Ax (atInv 𝓔 D t u) :=
  Proofs.lift_basic hE ht hu h

/-- Include pure uniformity in the explicitly extended target calculus. -/
theorem lift_full (hE : 𝓔.WkBound)
    {t u : LTm S Γ l P} (ht : Within (Preserves Sg D) t) (hu : Within (Preserves Sg D) u)
    (h : LEqv t u) : Der Sg 𝓔 Ax true (atInv 𝓔 D t u) :=
  Proofs.lift_full hE ht hu h

theorem lift_region (hE : 𝓔.WkBound)
    {Q : CAssn T Γ} (hq : Q.Entails (inv D Γ)) (hl : SubD L (exits D Γ l))
    {r s : Reg S Γ l} (ht : Within (Preserves Sg D) r) (hu : Within (Preserves Sg D) s)
    (h : BasicEq r s) :
    CDer Sg 𝓔 Ax (.eqReg false L (r.emb T) (s.emb T) Q) :=
  Proofs.lift_region hE hq hl ht hu h

theorem lift_label (hE : 𝓔.WkBound)
    {M : LTyR T.parts Γ k} (hm : SubD (exits D Γ k) (M.set Fx.none))
    (hl : SubD L (exits D Γ l)) {t u : Lbl S Γ l k}
    (ht : Within (Preserves Sg D) t) (hu : Within (Preserves Sg D) u)
    (h : BasicEq t u) :
    CDer Sg 𝓔 Ax (.eqLab false L (t.emb T) (u.emb T) M) :=
  Proofs.lift_label hE hm hl ht hu h

/-- Empty-footprint specifications preserve every closed frame. -/
theorem preserves_emp (f : S.EOp)
    (h : ∀ (Γ : Ctx S) (v : Tm S .pure Γ (S.esrc f)),
      ∃ e : Tm S .pure Γ (Sg.sp f).G, (Sg.sp f).preAt v e = .emp ∧
        (Sg.sp f).postAt v e = .emp) (D : CAssn T []) : Preserves Sg D f :=
  Proofs.preserves_emp f h D

theorem lift_full_region (hE : 𝓔.WkBound)
    {Q : CAssn T Γ} (hq : Q.Entails (inv D Γ)) (hl : SubD L (exits D Γ l))
    {r s : Reg S Γ l} (ht : Within (Preserves Sg D) r) (hu : Within (Preserves Sg D) s)
    (h : LEqv r s) :
    Der Sg 𝓔 Ax true (.eqReg false L (r.emb T) (s.emb T) Q) :=
  Proofs.lift_full_region hE hq hl ht hu h

theorem lift_full_label (hE : 𝓔.WkBound)
    {M : LTyR T.parts Γ k} (hm : SubD (exits D Γ k) (M.set Fx.none))
    (hl : SubD L (exits D Γ l)) {t u : Lbl S Γ l k}
    (ht : Within (Preserves Sg D) t) (hu : Within (Preserves Sg D) u) (h : LEqv t u) :
    Der Sg 𝓔 Ax true (.eqLab false L (t.emb T) (u.emb T) M) :=
  Proofs.lift_full_label hE hm hl ht hu h

end

/-! ## S9. Reflection through a total syntactic projection -/

section

/-- Reflect structural proofs even through intermediate terms that cannot be erased. -/
theorem reflect_region {r s : Reg S Γ l} {Q : CAssn T Γ} {b : Bool}
    (h : CDerOn Sg 𝓔 Ax structural (.eqReg b L (r.emb T) (s.emb T) Q)) : LEqv r s :=
  Proofs.reflect_region h

theorem reflect_label {t u : Lbl S Γ l k} {M : LTyR T.parts Γ k} {b : Bool}
    (h : CDerOn Sg 𝓔 Ax structural (.eqLab b L (t.emb T) (u.emb T) M)) : LEqv t u :=
  Proofs.reflect_label h

end

/-! ## S9. Separation by the relational model -/

section

theorem numeral_injective {m n : Nat} (h : LEqv (numeralJump m) (numeralJump n)) : m = n :=
  Proofs.numeral_injective h

theorem numeral_rewrite (Sg : Specs collapsed) (𝓔 : CEffAlg collapsedThreads)
    (Ax : CAx collapsedThreads) (m n : Nat) :
    CDerOn Sg 𝓔 Ax jumpRule (.eqReg false (.arr _ .top Fx.one)
      ((numeralJump m).emb collapsedThreads) ((numeralJump n).emb collapsedThreads) .top) :=
  Proofs.numeral_rewrite Sg 𝓔 Ax m n

/-- The converse to lifting fails at top with valid action specifications and no custom equations. -/
theorem nonconservative :
    ∃ (Sg : Specs collapsed) (𝓔 : CEffAlg collapsedThreads),
      (∀ f, (Sg.sp f).Valid (Sg.fresh f)) ∧
      CDerOn Sg 𝓔 (fun _ _ _ _ => False) jumpRule (.eqReg false (.arr _ .top Fx.one)
        ((numeralJump 0).emb collapsedThreads) ((numeralJump 1).emb collapsedThreads) .top) ∧
      ¬ LEqv (numeralJump 0) (numeralJump 1) :=
  Proofs.nonconservative

end

/-! ## S8 and S12. Typed paths and contextual ghost cancellation -/

section

variable {μ : Mode} {Q : CAssn T Γ} {r s : CTm T Γ l .reg} {ε : 𝓔.E Γ}

theorem subst_id (t : CTm T Γ l P) : t.subst (Subst.id Γ) = t :=
  Proofs.subst_id t

theorem cancel_chain (hF : 𝓔.LeEnv) (h : Relation.ReflTransGen (Cancel Q) r s)
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L r Q ε)) :
    CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L s Q ε) ∧
    CDerOn Sg 𝓔 Ax CRule.NoRoInv (.eqReg false L r s Q) :=
  Proofs.cancel_chain hF h hr

theorem cancel_erasure (h : Relation.ReflTransGen (Cancel Q) r s)
    {u : Reg S Γ l} (e : s.erase = some u) : r.erase = some u :=
  Proofs.cancel_erasure h e

/-- Cancel a chain of ghost prefixes with the original mode and effect. -/
theorem erase_prefix (hF : 𝓔.LeEnv) {u : Reg S Γ l}
    (h : Relation.ReflTransGen (Cancel Q) r (u.emb T))
    (hr : CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L r Q ε)) :
    r.erase = some u ∧ CDerOn Sg 𝓔 Ax CRule.NoRoInv (.reg μ L (u.emb T) Q ε) ∧
      CDerOn Sg 𝓔 Ax CRule.NoRoInv (.eqReg false L r (u.emb T) Q) :=
  Proofs.erase_prefix hF h hr

variable {G : Goal T Γ P} {x : CTm T Γ l P} {b : Bool}

/-- Compose equations at an arbitrary fixed refinement if each intermediate has a typing there. -/
theorem typed_path {t u : Vertex Sg 𝓔 Ax L G}
    (h : Relation.EqvGen (fun x y : Vertex Sg 𝓔 Ax L G => RealStep x.val y.val) t u) :
    CEq Sg 𝓔 Ax b (G.equation L (t.val.emb T) (u.val.emb T)) :=
  Proofs.typed_path h

/-- Cancel in typed contexts, concluding a refined equation for the computed erasure. -/
theorem erase_contexts (hF : 𝓔.LeEnv) (hs : CLaw.SubstClosed 𝓔 Ax) {u : LTm S Γ l P}
    (hx : G.typed Sg 𝓔 Ax L x)
    (path : Relation.ReflTransGen (GhostStep Sg 𝓔 Ax L G) x (u.emb T)) :
    x.erase = some u ∧ CEq Sg 𝓔 Ax false (G.equation L x (u.emb T)) :=
  Proofs.erase_contexts hF hs hx path

end

/-! ## S12. A transfer of ownership that cannot be erased -/

section

variable {Q : CAssn T Γ}

/-- Every typing of a direct jump, even using equation-to-effect transfer,
    entails the instantiated exit assertion. -/
theorem direct_jump {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {μ : Mode} {v : Tm S .pure Γ A} {ε : 𝓔.E Γ}
    (h : CDer Sg 𝓔 Ax (.reg μ (.arr A P φ) (.app .stoup v) Q ε)) :
    Q.Entails (P.subst v) :=
  Proofs.direct_jump h

/-- Exhale a heap cell and jump to an exit that requires the empty resource.
    The ghost result is unused. Even total typing of the original gives neither
    partial typing nor a refined equation for its syntactically valid erasure. -/
theorem exhale_separates (a : 𝔸) (Sg : Specs (Std.model 𝔸)) (𝓔 : CEffAlg (Std.thr 𝔸))
    (Ax : CAx (Std.thr 𝔸)) :
    ∃ (H : Assn (Std.model 𝔸) [.unit, .base .loc])
      (U : CAssn (Std.thr 𝔸) [.base .loc]),
      let r := CTm.exhale (T := Std.thr 𝔸) .unit H (.app .stoup .unit)
      let u : Reg Std.sig [.base .loc] (.arr .unit) := .app .stoup .unit
      let K : LTyR (Std.thr 𝔸).parts [.base .loc] (.arr .unit) := .arr _ .emp Fx.one
      (U.sat (PUnit.unit, a)).Nonempty ∧ r.erase = some u ∧
      CDer Sg 𝓔 Ax (.reg .tot K r U (𝓔.seq 𝓔.exhale 𝓔.one)) ∧
      (∀ μ ε, ¬ CDer Sg 𝓔 Ax (.reg μ K (u.emb _) U ε)) ∧
      (∀ b, ¬ CDer Sg 𝓔 Ax (.eqReg b K r (u.emb _) U)) :=
  Proofs.exhale_separates a Sg 𝓔 Ax

end

end SSA.ConcurrentSyntax
