module

public import Silmaril.SSA.BasePreservation.ExitGuard.Defs

/-! A partial identity on a record of exits. The sum observation adapts the
observable cover in Silmaril's `BaseRecordEquality.Meet`. On a rejected
footprint the label loops. It needs no partial correctness assumption there. -/

public section

namespace SSA.BasePreservation.ExitGuard.Proofs
open Ref SSA.Std SepAlg Escape CallDomain

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
  {U V : Assn (model N) (A :: Γ)} {φ : Fx}

variable {S : Specs (model N)}
local notation "E" => HeapTypicality.effects N

private abbrev Tag : sig.Ty := .sum .unit .unit

private def mark (X Y : Assn (model N) Γ) : Assn (model N) (Tag :: Γ) where
  sat δ := match δ.2 with
    | .inl _ => X.sat δ.1
    | .inr _ => Y.sat δ.1
  smul_mem := by
    rintro π ⟨γ, a | a⟩ w hw
    · exact X.smul_mem π γ w hw
    · exact Y.smul_mem π γ w hw

private theorem functional (h : Separates U V) :
    ∀ γ, ((mark U (except V U)).fam γ).Functional := by
  rintro γ w a x b y (i | i) (j | j) hi hj p q
  · rfl
  · exact (q.2 (h γ x y a b w p q.1 hi hj)).elim
  · exact (p.2 (h γ y x b a w q p.1 hj hi)).elim
  · rfl

private def spin : RTm (model N) Γ l .reg := .app (.fix .top (.snd .stoup)) .unit

private theorem spin_type (L : LTyR (model N) Γ l) (P : Assn (model N) Γ) (φ : Fx) :
    Der S E (.reg .part L spin P φ) :=
  .conseq (.app (.fix (M := .arr .unit .top .one) .top (.snd .stoup)) .unit (Fx.one_le _))
    (fun _ _ _ => trivial)

private def route (x : Var Γ A) (v : Tm sig .pure Γ Tag) : RTm (model N) Γ (.arr A) .reg :=
  .case v (.app .stoup (.var (.s x))) spin

private theorem route_type (x : Var Γ A) (v : Tm sig .pure Γ Tag) (P : Assn (model N) Γ)
    (h : ∀ γ w, w ∈ P.sat γ → (model N).val v γ = .inl () → w ∈ U.sat (γ, (model N).var x γ)) :
    Der S E (.reg .part (.arr A U φ) (route x v) P φ) := by
  refine .subEffectReg (.case (𝓔 := E) (ε := φ) (ε' := φ) ?_ (spin_type _ _ φ)) ?_
  · refine .conseq (.app .stoup (.var (.s x)) (Fx.le_refl _)) ?_
    rintro ⟨γ, a⟩ w ⟨hw, e⟩
    change w ∈ U.sat (γ, (model N).val (.var (.s x)) (γ, a))
    rw [Model.val_var]
    exact h γ w hw e
  · exact ⟨fun a => ⟨a, a⟩, fun a => ⟨a, a⟩, fun a => ⟨a, a⟩⟩

private noncomputable def test (U V : Assn (model N) (A :: Γ)) : RTm (model N) (A :: Γ) (.arr A) .reg :=
  .observe Tag (mark U (except V U)) (route (.s .z) (.var .z))

private theorem test_at (h : Separates U V) (e : Tm sig .pure (A :: Γ) Tag) :
    Der S E (.reg .part (LTyR.arr A U φ).wk (test U V) ((mark U (except V U)).subst e) φ) := by
  let M := mark U (except V U)
  have d : Der S E (.reg .part (LTyR.arr A U φ).wk.wk (route (.s .z) (.var .z))
      (((M.subst e).star .emp).wk.and (Assn.eqTop e)) φ) := by
    apply route_type
    rw [Std.star_emp]
    rintro ⟨⟨γ, a⟩, b⟩ w ⟨hw, hb⟩ hi
    change b = (model N).val e (γ, a) at hb
    rw [Model.val_var] at hi
    change b = .inl () at hi
    change w ∈ M.sat ((γ, a), (model N).val e (γ, a)) at hw
    rw [← hb, hi] at hw
    exact hw
  have t := Der.observe (𝓔 := E) (ε := φ) e (functional h) d
  rw [Std.star_emp] at t
  exact .subEffectReg t ⟨fun a => ⟨trivial, a⟩, fun a => ⟨trivial, a⟩, fun a => ⟨trivial, a⟩⟩

private theorem arrow (h : Separates U V) :
    ∃ t, Der S E (.lab .part (.arr A U φ) t (.arr A V φ)) ∧
      Der S E (.eqLab (.arr A U φ) t .stoup (.arr A U φ)) := by
  let K := LTyR.arr A U φ
  have yes : U.Entails ((mark U (except V U)).subst (.inl .unit)) := by
    intro γ w hw
    change w ∈ (mark U (except V U)).sat (γ, (model N).val (.inl .unit) γ)
    simp only [Model.val]
    exact hw
  have no : (except V U).Entails ((mark U (except V U)).subst (.inr .unit)) := by
    intro γ w hw
    change w ∈ (mark U (except V U)).sat (γ, (model N).val (.inr .unit) γ)
    simp only [Model.val]
    exact hw
  have d : Der S E (.reg .part K.wk (test U V) U φ) := .conseq (test_at h (.inl .unit)) yes
  have b : Der S E (.reg .part K.wk (test U V) (except V U) φ) :=
    .conseq (test_at h (.inr .unit)) no
  refine ⟨.lam (test U V), .lam (𝓔 := E) (ε := φ) (.conseq (.or d b) ?_), ?_⟩
  · intro γ w hw
    by_cases hu : w ∈ U.sat γ
    · exact .inl hu
    · exact .inr ⟨hw, hu⟩
  · have jump : Der S E (.reg .part K.wk (.app .stoup (.var .z)) U φ) :=
      .conseq (.app .stoup (.var .z) (Fx.le_refl _)) (by
        rintro ⟨γ, a⟩ w hw
        change w ∈ U.sat (γ, (model N).val (.var .z) (γ, a))
        rw [Model.val_var]
        exact hw)
    have via : Der S E (.reg .part K.wk (route .z (.inl .unit)) U φ) :=
      route_type _ _ _ (fun _ _ a _ => a)
    have obs : Der S E (.eqReg K.wk (test U V) (route .z (.inl .unit)) U) := by
      have sr : (route (N := N) (.s (.z : Var (A :: Γ) A)) (.var .z)).subst₁ (.inl .unit) =
          route .z (.inl .unit) := by
        simp [route, spin, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.id,
          Subst.lift, Tm.wk, Tm.ren, Ren.wk]
      rw [← sr] at via ⊢
      exact .observeLaw (.inl .unit) _ (functional h) (fun γ w a => ⟨w, emp, yes γ a, trivial, join_emp w⟩) d via
    have ret : Der S E (.eqReg K.wk (route .z (.inl .unit)) (.app .stoup (.var .z)) U) := by
      have sj : (RTm.exit (I := model N) (.var (.s (.z : Var (A :: Γ) A)))).subst₁ .unit =
          RTm.app .stoup (.var .z) := by
        simp [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.id]
      rw [← sj] at jump ⊢
      exact .sumBetaL via jump
    exact .transLab (.congLam (.transReg obs ret)) (.arrEta (t := .stoup) (.lam jump) .stoup)

theorem adapter {K L : LTyR (model N) Γ l} (h : Restricts K L) :
    ∃ t, Der S E (.lab .part K t L) ∧ Der S E (.eqLab K t .stoup K) := by
  induction K with
  | top => cases L; exact ⟨.stoup, .stoup, .reflLab .stoup⟩
  | arr A U φ =>
    cases L
    obtain ⟨rfl, _, e⟩ := h
    exact arrow e
  | prod X Y ih ik =>
    cases L with
    | prod _ _ =>
      obtain ⟨t, a, e⟩ := ih h.1
      obtain ⟨u, b, f⟩ := ik h.2
      have p : Der S E (.lab .part (.prod X Y) (.fst .stoup) X) := .fst .stoup
      have q : Der S E (.lab .part (.prod X Y) (.snd .stoup) Y) := .snd .stoup
      refine ⟨_, .pair (.sletLab p a) (.sletLab q b), .transLab (.congPair ?_ ?_) (.andEta (.pair p q) .stoup)⟩
      · exact .transLab (.congSletLab p.reflLab e) (.stoupBetaLab (.sletLab p .stoup) p)
      · exact .transLab (.congSletLab q.reflLab f) (.stoupBetaLab (.sletLab q .stoup) q)

end SSA.BasePreservation.ExitGuard.Proofs
