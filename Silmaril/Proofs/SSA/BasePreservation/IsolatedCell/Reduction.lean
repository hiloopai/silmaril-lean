module

public import Silmaril.Proofs.SSA.BasePreservation.IsolatedCell.Effect

/-! Split the exact producer precondition according to the shape of its
fresh output. Restore the original exhale in the syntax before joining
the two comparisons. -/

public section
noncomputable section
namespace SSA.BasePreservation.IsolatedCell.Proofs
open Ref SSA.Std BaseStructure Standard Escape SepAlg Parameters ProtectedNames ProducerTest

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {p : Code N Γ}

private def slice (p : Code N Γ) (T : Assn (model N) Γ) : Code N Γ :=
  { p with
    P := p.P.and T
    ε := .nbOnly
    nb := trivial
    exactPre := fun γ _ h _ k => p.exactPre γ h.1 k.1 }

private theorem restrict (T : Assn (model N) Γ) (d : Proven (trial p)) :
    Proven (trial (slice p T)) :=
  .conseq d (fun _ _ h => ⟨h.1.1, h.2⟩)

private theorem restore {P T : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
    {r : RTm (model N) Γ (.arr A) .reg} (h : T.Entails P) (hp : HeapTypicality.Exact P)
    (e : Proven (.eqReg (.arr A .top .one) r (RTm.specTm T Q) T)) :
    Proven (.eqReg (.arr A .top .one) r (RTm.specTm P Q) T) := by
  have d := (Endpoints.region (fun _ _ _ _ k => k) e).2
  have hd (γ : (model N).env Γ) : ((P.wk (A := .unit)).fam γ).Determinate := by
    intro w a x b y u v i j hx hy
    obtain rfl := hp γ hx hy
    exact ⟨rfl, join_cancel i j⟩
  exact e.transReg (CallDomain.loosen (v := .unit) (X := P.wk) (V := T.wk) (fun γ => h γ.1) hd
    (fun γ _ x _ y => hp γ (h γ x) (h γ y)) (fun _ w k => ⟨w, emp, k, trivial, join_emp w⟩) d).2

private theorem combine (σ : Subst Γ Δ) (T : Assn (model N) Γ)
    (a : Proven (subst (heapSubst N) (ProducerTest.equation (slice p T)) σ))
    (b : Proven (subst (heapSubst N) (ProducerTest.equation (slice p (CallDomain.except .top T))) σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  rw [specialized] at a b ⊢
  have hp : HeapTypicality.Exact (p.P.substS σ) := fun _ => p.exactPre _
  have x := restore (T := (slice p T).P.substS σ) (fun _ _ h => h.1) hp a
  have y := restore (T := (slice p (CallDomain.except .top T)).P.substS σ) (fun _ _ h => h.1) hp b
  refine .conseqEq (.orEq x y) ?_
  intro δ w k
  by_cases h : w ∈ (T.substS σ).sat δ
  · exact .inl ⟨k, h⟩
  · exact .inr ⟨k, trivial, h⟩

private def test (p : Code N Γ) : Assn (model N) Γ :=
  .pure (Hidden p.Q) (fun π _ => hidden_move π)

private theorem join_tests (T : Assn (model N) Γ) (d : Proven (trial p))
    (a : Proven (ProducerTest.fresh (slice p T)))
    (b : Proven (ProducerTest.fresh (slice p (CallDomain.except .top T)))) : Proven (ProducerTest.fresh p) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Addr))
  have lifted (U : Assn (model N) Γ) (k : Proven (ProducerTest.fresh (slice p U))) :
      Proven (subst (heapSubst N) (ProducerTest.equation (slice p U)) σ) :=
    (wk_subst (ProducerTest.equation (slice p U)) Addr).symm ▸ (fresh_iff (p := slice p U) (original (restrict U d))).mpr k
  have f := combine σ T (lifted _ a) (lifted _ b)
  let q : Code N Γ := { p with ε := .nbOnly, nb := trivial }
  exact (fresh_iff (p := q) (original d)).mp (wk_subst (ProducerTest.equation p) Addr ▸ f)

theorem trial_edited {v : RTm (model N) Γ (.arr p.A) .reg} (d : Proven (trial p))
    (e : ChangeExits.Edit p.c v) (h : Check false v) (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ) :
    Proven (ProducerTest.fresh p) := by
  let q : Code N Γ := { p with ε := .nbOnly, nb := trivial }
  have b : Proven (wk Addr q.typing) := trial_iff.mp d
  apply (fresh_iff (p := q) (original d)).mp
  rw [← wk_subst] at b ⊢
  exact edited (p := q) _ e h ok b

private theorem escaping (T : Assn (model N) Γ) (esc : Escaping p)
    (f : ¬ Proven (ProducerTest.fresh (slice p T))) : Escaping (slice p T) := by
  constructor
  · by_contra empty
    exact f (.conseqEq (.botEq _ _) (fun δ w k => empty ⟨δ.1, w, k.1⟩))
  · exact fun γ ⟨w, k⟩ => esc.2 γ ⟨w, k.1⟩

variable {j : Site.J N}

theorem failure (d : Proven j) (bad : ¬ Proven (wk A j)) :
    ∃ (Γ : Ctx sig) (p : Code N Γ), Escaping p ∧ Remaining p ∧ Proven (trial p) ∧
      Proven (ProducerTest.equation p) ∧ ¬ Proven (ProducerTest.fresh p) := by
  obtain ⟨Γ, p, esc, ht, _, no, fail⟩ := ProtectedNames.failure d bad
  have nh v (e : ChangeExits.Edit p.c v) (h : Check true v) := no v e (.inl h)
  let x := slice p (test p)
  by_cases k : Proven (ProducerTest.fresh x)
  · let y := slice p (CallDomain.except .top (test p))
    have t : Proven (trial y) := restrict _ ht
    have f : ¬ Proven (ProducerTest.fresh y) := fun h => fail (join_tests (test p) ht k h)
    have ok : ∀ γ, (y.P.sat γ).Nonempty → ¬ Hidden y.Q γ := fun _ ⟨_, u⟩ => u.2.2
    have remain : Remaining y := ⟨nh, .inr ⟨ok, fun _ e h => f (trial_edited t e h ok)⟩⟩
    exact ⟨Γ, y, escaping _ esc f, remain, t, before (p := y) (original t), f⟩
  · have t : Proven (trial x) := restrict _ ht
    have remain : Remaining x := ⟨nh, .inl (fun _ ⟨_, u⟩ => u.2)⟩
    exact ⟨Γ, x, escaping _ esc k, remain, t, before (p := x) (original t), k⟩

theorem residual_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ∀ Γ (p : Code N Γ), Escaping p → Remaining p → Proven (trial p) → Proven (ProducerTest.fresh p) := by
  constructor
  · intro all Γ p _ _ d
    let q : Code N Γ := { p with ε := .nbOnly, nb := trivial }
    have e := before (p := q) (original d)
    exact (fresh_iff (p := q) (original d)).mp (all _ Addr e)
  · intro accept j A d
    by_contra bad
    obtain ⟨Γ, p, esc, h, t, _, no⟩ := failure d bad
    exact no (accept Γ p esc h t)

end SSA.BasePreservation.IsolatedCell.Proofs
