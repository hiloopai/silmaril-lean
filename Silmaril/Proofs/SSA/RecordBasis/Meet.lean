module

public import Silmaril.Proofs.SSA.RecordBasis.Minimal
import Silmaril.SSA.BasePreservation.AddressTest.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Recombine finitely many parts of the original equation. Components
are predicates of the oracle. There is no family of derivations
indexed by heaps or by components. -/

public section

namespace SSA.RecordBasis.Proofs

open Ref Nom SSA.Std SepAlg BaseRuleRepair BaseRecordEquality RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    {s v : RTm (model N) Γ l (.lab k)}
    {A : sig.Ty} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P Q R T : Assn (model N) (A :: Γ)}

local notation "D" => Der (specs N) (HeapTypicality.effects N)

theorem typed (d : D (.eqLab L s v M)) :
    TypedEquation (specs N) (HeapTypicality.effects N) L s v M := by
  obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  exact ⟨a, b, d⟩

theorem restrict (d : EqAt L t u P) (h : Q.Entails P) : EqAt L t u Q :=
  d.subEq (.arr h (Fx.le_none _))

theorem project (d : EqAt L t u P) (e : EqAt L t u Q) (h : ObservableCover P Q) :
    EqAt L t u (P.or Q) :=
  (meet_covered (M := .arr A P .none) (N := .arr A Q .none) h (typed d) (typed e)).equation.effEqLab rfl rfl

-- A cut closed along common-frame edges is observable. Its uses
-- below never require observing the potentially incompatible colors.
theorem cut {B : Assn (model N) (A :: Γ)}
    (stable : ∀ γ p q, p ∈ B.sat γ → q ∈ R.sat γ → Compatible p q → q ∈ B.sat γ)
    (a : EqAt L t u B) (b : EqAt L t u (diff R B)) : EqAt L t u R := by
  have h : ObservableCover B (diff R B) :=
    ⟨B, diff R B, fun _ _ z => z, fun _ _ z => z, fun _ _ z => z,
      fun γ p q _ _ _ hp hq j k => hq.2 (stable γ p q hp hq.1 ⟨_, _, _, j, k⟩)⟩
  apply restrict (project a b h)
  intro γ w hw
  by_cases yes : w ∈ B.sat γ
  · exact .inl yes
  · exact .inr ⟨hw, yes⟩

theorem spread_stable (R T : Assn (model N) Γ) (γ : (model N).env Γ) (p q : Heap N)
    (hp : p ∈ (spread R T).sat γ) (hq : q ∈ R.sat γ) (c : Compatible p q) :
    q ∈ (spread R T).sat γ := by
  obtain ⟨a, x, b, path⟩ := hp
  exact ⟨hq, x, b, path.tail ⟨a, hq, c⟩⟩

private theorem jump (d : EqAt L t u P) (h : P.Entails (known N Γ A)) :
    D (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := A))
  let T := (P.substS σ.lift).and P.wk
  have sub : SubD ((LTyR.arr (I := model N) A P .none).substS σ) (.arr A T .none) := by
    rw [LTyR.substS_arr]
    exact .arr (fun _ _ z => z.1) (Fx.le_none _)
  have eq := BasePreservation.AddressTest.point_eqLab d sub (by
    rintro ⟨γ, x⟩ y ⟨w, hw⟩
    rw [show σ = Subst.ofRen Ren.wk from rfl, Model.substEnv_ofRen, Model.renEnv_wk, supp_prod]
    exact Finset.union_subset (Finset.Subset.refl _) (h (γ, x) hw.2))
  simp only [σ, LTyR.substS_ofRen, ← LTyR.wk_eq_ren, BaseStructure.subst_ofRen] at eq
  apply Der.conseqEq (Der.congApp (v := .var .z) eq (fun _ => rfl))
  rintro ⟨γ, x⟩ w hx
  refine ⟨?_, hx⟩
  change w ∈ P.sat ((model N).substEnv σ.lift ((γ, x), (model N).val (.var .z) (γ, x)))
  rw [Model.val_var, Model.substEnv_lift, show σ = Subst.ofRen Ren.wk from rfl,
    Model.substEnv_ofRen, Model.renEnv_wk]
  exact hx

private theorem supported (d : EqAt L t u P) (e : EqAt L t u Q)
    (hp : P.Entails (known N Γ A)) (hq : Q.Entails (known N Γ A)) :
    EqAt L t u (P.or Q) := by
  have j := (jump d hp).orEq (jump e hq)
  obtain ⟨a, b⟩ := BasePreservation.Endpoints.region (fun _ _ _ _ h => h) j
  have i := arrow_ext ((typed d).left.meet (typed e).left) ((typed d).right.meet (typed e).right) a b j
  exact i.effEqLab rfl rfl

theorem partition (R P : Assn (model N) Γ) : (R.and P).or (diff R P) = R := by
  apply Assn.ext
  intro γ
  ext w
  change (_ ∧ w ∈ P.sat γ ∨ _ ∧ w ∉ P.sat γ) ↔ w ∈ R.sat γ
  tauto

theorem divide (d : EqAt L t u P) (e : EqAt L t u Q) (h : R.Entails (P.or Q)) :
    EqAt L t u (R.and P) ∧ EqAt L t u (diff R P) :=
  ⟨restrict d (fun _ _ z => z.2), restrict e (fun γ _ z => (h γ z.1).resolve_left z.2)⟩

-- The visible-input cut varies only with the environment and argument.
private theorem known_case (d : EqAt L t u P) (e : EqAt L t u Q) :
    EqAt L t u (diff (basis (P.or Q)) (unknown P Q)) := by
  let T := diff (basis (P.or Q)) (unknown P Q)
  have visible : T.Entails (known N Γ A) := by
    intro γ w hw
    by_contra h
    exact hw.2 ⟨hw.1, h⟩
  obtain ⟨a, b⟩ := divide (R := T) d e (fun _ _ z => z.1.1)
  simpa only [partition] using supported a b (fun γ _ z => visible γ z.1) (fun γ _ z => visible γ z.1)

-- Outside mixed components the two colors have no common extension.
private theorem separate_case (d : EqAt L t u P) (e : EqAt L t u Q) :
    EqAt L t u (diff (unknown P Q) (mixed P Q)) := by
  let T := diff (unknown P Q) (mixed P Q)
  obtain ⟨a, b⟩ := divide (R := T) d e (fun _ _ z => z.1.1.1)
  have f : ObservableCover (T.and P) (diff T P) := by
    refine ⟨_, _, fun _ _ z => z, fun _ _ z => z, fun _ _ z => z, ?_⟩
    intro γ p q f g w hp hq j k
    exact hp.1.2 ⟨hp.1.1, p, ⟨⟨hp.1.1, hp.2⟩, q, ⟨hq.1.1, hq.2⟩, w, f, g, j, k⟩, .refl⟩
  simpa only [partition] using project a b f

-- The two branches can still overlap after framing. Instead of observing
-- a branch, recover the argument at a unit entry.
private theorem recover_case (d : EqAt L t u P) (e : EqAt L t u Q) :
    EqAt L t u (diff (mixed P Q) (core P Q)) := by
  let T := diff (mixed P Q) (core P Q)
  obtain ⟨a, b⟩ := divide (R := T) d e (fun _ _ z => z.1.1.1.1)
  have f : Recoverable ((LTyR.arr A (T.and P) .none).meet (.arr A (diff T P) .none)) := by
    change ∀ γ, (((T.and P).or (diff T P)).fam γ).Functional
    rw [partition]
    rintro γ _ _ _ _ _ x y j k hx hy
    by_contra ne
    exact hx.2 ⟨hx.1, _, ⟨hx.1, _, Ne.symm ne, _, hy.1, _, _, _, j, k⟩, .refl⟩
  have h := meet_recoverable (BaseStructure.heapSubst N) (ε := Fx.one) trivial f (typed a) (typed b)
  have i : EqAt L t u ((T.and P).or (diff T P)) := h.equation.effEqLab rfl rfl
  rwa [partition] at i

theorem meet_core_iff (d : EqAt L t u P) (e : EqAt L t u Q) :
    EqAt L t u (P.or Q) ↔ EqAt L t u (core P Q) := by
  refine ⟨fun h => restrict h (fun _ _ z => z.1.1.1.1), fun h => ?_⟩
  have m : EqAt L t u (mixed P Q) := cut (spread_stable _ _) h (recover_case d e)
  have v : EqAt L t u (unknown P Q) := cut (spread_stable _ _) m (separate_case d e)
  have i : EqAt L t u (basis (P.or Q)) := cut (B := unknown P Q) (fun _ _ _ p q _ => ⟨q, p.2⟩) v (known_case d e)
  have x := (typed d).left.meet (typed e).left
  have y := (typed d).right.meet (typed e).right
  exact of_framed (x.subLab (.arr (fun _ _ z => z) (Fx.le_none _)))
    (y.subLab (.arr (fun _ _ z => z) (Fx.le_none _))) i (fun γ a => basis_covers (P.or Q) (γ, a))

end SSA.RecordBasis.Proofs
