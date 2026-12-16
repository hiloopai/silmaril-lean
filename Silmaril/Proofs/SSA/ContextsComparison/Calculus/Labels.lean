module

public import Silmaril.SSA.ContextsComparison.Derived.Thms
public import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Deriving the label rules of Neel Krishnaswami’s concurrent §4.11 -/

public section

namespace SSA.ContextsComparison.Calculus.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k m : S.LTy} {L : LTyR T.parts Γ l} {b : Bool}
  {A B : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}

local notation "D" => CDer Sg 𝓔 Ax

private theorem prod_ext {M : LTyR T.parts Γ k} {N : LTyR T.parts Γ m}
    {t s : CTm T Γ l (.lab (.prod k m))}
    (ht : D (.lab .part L t (.prod M N))) (hs : D (.lab .part L s (.prod M N)))
    (fst : D (.eqLab b L (.fst t) (.fst s) M)) (snd : D (.eqLab b L (.snd t) (.snd s) N)) :
    D (.eqLab b L t s (.prod M N)) := by
  exact .transLab (.symmLab (.andEta (.pair .part (.fst .part ht) (.snd .part ht)) ht))
    (.transLab (.congPair fst snd) (.andEta (.pair .part (.fst .part hs) (.snd .part hs)) hs))

private theorem top_ext {t s : CTm T Γ l (.lab .top)}
    (ht : D (.lab .part L t .top)) (hs : D (.lab .part L s .top)) :
    D (.eqLab b L t s .top) :=
  .transLab (.topEta ht (.top .part)) (.symmLab (.topEta hs (.top .part)))

variable (cl : CLaw.SubstClosed 𝓔 Ax)
include cl

theorem jump {t : CTm T Γ l (.lab (.arr A))} (ht : D (.lab .part L t (.arr A P φ))) :
    D (.reg .part L.wk (.app t.wk (.var .z)) P 𝓔.inhale) := by
  have h : φ.le (𝓔.fx (𝓔.inhale (Γ := A :: Γ))) :=
    ⟨fun p => (𝓔.not_inhale .ro p).elim, fun p => (𝓔.not_inhale .det p).elim,
      fun p => (𝓔.not_inhale .nb p).elim⟩
  refine .conseq .part (.app .part (ht.wk_lab cl A) (.var .z) h) ?_
  rintro ⟨γ, x⟩ w hw
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hw

theorem apply_eq {t u : CTm T Γ l (.lab (.arr A))}
    (h : D (.eqLab b L t u (.arr A P φ))) :
    D (.eqReg b L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P) := by
  refine .eqConseq (.congApp (h.wk_eqLab cl A) (.var .z)) ?_
  rintro ⟨γ, x⟩ w hw
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hw

/-- Neither η typing has to be supplied. Weaken both effects before
using η and restore the annotation on the equation. -/
theorem extensional {t u : CTm T Γ l (.lab (.arr A))} {ψ δ : Fx}
    (ht : D (.lab .part L t (.arr A P ψ))) (hu : D (.lab .part L u (.arr A P δ)))
    (eq : D (.eqReg b L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P)) :
    D (.eqLab b L t u (.arr A P φ)) := by
  have ht' := CDer.lam (L := L) .part (jump cl ht)
  have hu' := CDer.lam (L := L) .part (jump cl hu)
  have e := Derived.extensional (.subLab .part ht (.set_none _)) (.subLab .part hu (.set_none _))
    (.subLab .part ht' (.set_none _)) (.subLab .part hu' (.set_none _)) eq
  exact .effLab e rfl rfl

/-- The meet uses region disjunction at each arrow. Endpoint typings
at the meet can be obtained with CDer.meet. -/
theorem meet {M N : LTyR T.parts Γ k} {t u : CTm T Γ l (.lab k)}
    (ht : D (.lab .part L t (M.meet N))) (hu : D (.lab .part L u (M.meet N)))
    (e : D (.eqLab b L t u M)) (f : D (.eqLab b L t u N)) :
    D (.eqLab b L t u (M.meet N)) := by
  induction M with
  | top => cases N; exact top_ext ht hu
  | arr A P φ => cases N; exact extensional cl ht hu (.eqOr (apply_eq cl e) (apply_eq cl f))
  | prod M M' ih ih' =>
    cases N
    exact prod_ext ht hu
      (ih (.fst .part ht) (.fst .part hu) (.congFst e) (.congFst f))
      (ih' (.snd .part ht) (.snd .part hu) (.congSnd e) (.congSnd f))

/-- Exchange the fresh argument and the existential witness. The terms
and stoup are weakenings, so neither can depend on the witness. -/
theorem exists_label {M : LTyR T.parts (B :: Γ) k} {t u : CTm T Γ l (.lab k)}
    (ht : D (.lab .part L t M.ex)) (hu : D (.lab .part L u M.ex))
    (e : D (.eqLab b L.wk t.wk u.wk M)) :
    D (.eqLab b L t u M.ex) := by
  induction M with
  | top => exact top_ext ht hu
  | prod M N ih ih' =>
    exact prod_ext ht hu
      (ih (.fst .part ht) (.fst .part hu) (.congFst e))
      (ih' (.snd .part ht) (.snd .part hu) (.congSnd e))
  | arr A P φ =>
    let σ : Subst Γ (A :: Γ) := Subst.ofRen Ren.wk
    have h := e.subst cl (σ.lift (A := B))
    change D (.eqLab b (L.wk.substS σ.lift) (t.wk.subst σ.lift) (u.wk.subst σ.lift)
      ((LTyR.arr A P φ).substS σ.lift)) at h
    rw [LTyR.substS_wk, CTm.subst_wk, CTm.subst_wk, LTyR.substS_arr] at h
    have hL : L.substS σ = L.wk := by rw [LTyR.wk_eq_ren, ← LTyR.substS_ofRen]
    rw [hL, ← CTm.wk_eq_subst t, ← CTm.wk_eq_subst u] at h
    apply extensional cl ht hu
    apply CDer.eqEx
    refine .eqConseq (.congApp h (.var (.s .z))) ?_
    rintro ⟨⟨γ, x⟩, y⟩ w hw
    simpa only [Assn.subst, Assn.map, Assn.substS, Model.val, Model.var, Model.substEnv_lift',
      σ, Model.substEnv_ofRen, Model.renEnv_wk] using hw

omit cl in
private theorem dead_sub {N : LTyR T.parts Γ m} (h : ∀ γ x, N.at γ x = ∅) :
    SubD (ConcurrentSyntax.dead T Γ m) (N.set Fx.none) := by
  induction N with
  | top => exact .top
  | prod M N ih ih' => exact .prod (ih fun γ x => h γ (.inl x)) (ih' fun γ x => h γ (.inr x))
  | arr A P φ =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨γ, x⟩ w hw
    change w ∈ (LTyR.arr A P φ).at γ x at hw
    rwa [h γ x] at hw

private theorem eq_dead (t u : CTm T Γ l (.lab m)) :
    D (.eqLab b L t u (ConcurrentSyntax.dead T Γ m)) := by
  induction m with
  | top => exact top_ext (ConcurrentSyntax.dead_label t) (ConcurrentSyntax.dead_label u)
  | arr _ => exact extensional cl (ConcurrentSyntax.dead_label t) (ConcurrentSyntax.dead_label u) .eqBot
  | prod _ _ ih ih' =>
    exact prod_ext (ConcurrentSyntax.dead_label t) (ConcurrentSyntax.dead_label u)
      (ih (.fst t) (.fst u)) (ih' (.snd t) (.snd u))

/-- With an empty entry domain every pair of labels is equated.
Their bodies need no typing premises. -/
theorem empty_labels {N : LTyR T.parts Γ m} (h : ∀ γ x, N.at γ x = ∅)
    (t u : CTm T Γ l (.lab m)) : D (.eqLab b L t u N) := by
  exact .effLab (.eqSubLab (eq_dead cl t u) (dead_sub h)) rfl (LTyR.set_set N Fx.none Fx.none)

/-- Replace an unreachable block of arbitrary shape beside a typed
live label. This gives a derivation at either equation flag. -/
theorem dead_block {M : LTyR T.parts Γ k} {N : LTyR T.parts Γ m} {P : CAssn T Γ}
    {r : CTm T Γ (.prod k m) .reg} {t : CTm T Γ l (.lab k)} {ε : 𝓔.E Γ}
    (hr : D (.reg .part (.prod M N) r P ε)) (ht : D (.lab .part L t M))
    (h : ∀ γ x, N.at γ x = ∅) (u v : CTm T Γ l (.lab m)) :
    D (.eqReg b L (.slet (.pair t u) r) (.slet (.pair t v) r) P) := by
  exact .congSletReg (.congPair (.reflLab ht) (empty_labels cl h u v)) (.reflReg hr)

end SSA.ContextsComparison.Calculus.Proofs
