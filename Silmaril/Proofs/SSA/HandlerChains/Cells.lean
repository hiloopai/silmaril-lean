module

public import Silmaril.SSA.HandlerChains.Thms
public import Silmaril.SSA.HandlerChains.Examples.Defs

/-! # Two original transitive comparisons using different guards

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Cells.Proofs
open SSA.Std Ref BaseStructure SepAlg RecordDerivations
open RecordBasis.Example (Loc)
local notation "inputCell" => SSA.RecordBasis.Example.cell
local notation "I" => model ℕ
local notation "St" => specs ℕ

private theorem functional {Γ : Ctx sig} (U : Assn I (.unit :: Γ)) : ∀ γ, (U.fam γ).Functional :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem noPrivate : NoPrivate offered :=
  .of_noChoice ⟨fun _ _ _ _ _ h k => h.trans k.symm, functional _⟩

variable {Γ : Ctx sig} {l : sig.LTy} {r : RTm (model ℕ) Γ l .reg}
    {B : Assn (model ℕ) Γ} {L : LTyR (model ℕ) Γ l}

private theorem consume_unit (r : RTm I Γ l .reg) : (r.wk (A := .unit)).subst₁ .unit = r := by
  unfold RTm.subst₁
  rw [wk_eq_subst, subst_subst, Subst.wk_comp_cons, RuleCorrespondence.subst_identity]

private theorem erase (h : D St (.reg .part L r B Fx.none)) :
    D St (.eqReg L (guard B r) r B) := by
  let U := B.wk (A := .unit)
  have w := weaken_nameFree (heapSubst ℕ) h .unit supp_punit
  have en : B.Entails ((U.subst .unit).star .emp) :=
    fun _ t b => ⟨t, emp, b, rfl, join_emp t⟩
  have v : D St (.reg .part L (guard B r) B (Fx.one.both .none)) := by
    refine (Der.observe (P := U) (F := .emp) .unit (functional _) (.conseq w ?_)).conseq en
    rintro δ t ⟨⟨p, _, hp, rfl, j⟩, _⟩
    obtain rfl := join_func j (join_emp p)
    exact hp
  have back := consume_unit r
  have e := Der.observeLaw (P := U) .unit r.wk (functional _) (fun _ t b => ⟨t, emp, b, trivial, join_emp t⟩)
    v (back.symm ▸ h)
  rwa [back] at e

private theorem beta (h : D St (.reg .part L r B Fx.none)) :
    D St (.eqReg L (.let_ .unit r.wk) r B) := by
  have t := weaken_nameFree (heapSubst ℕ) h .unit supp_punit
  have d : D St (.reg .part L (.let_ .unit r.wk) B Fx.none) :=
    .let_ (.conseq t (fun _ _ p => p.1))
  have e := Der.letBeta d ((consume_unit r).symm ▸ h)
  rwa [consume_unit] at e

private theorem relay_typed {P Q : In} (h : P.Entails Q) :
    D St (.reg .part (port Q).wk relay P Fx.none) :=
  .conseq (.app .stoup (.var .z) (Fx.le_none _)) (by
    rintro ⟨γ, x⟩ t ht
    change t ∈ Q.sat (γ, (model ℕ).val (.var .z) (γ, x))
    rw [Model.val_var]; exact h (γ, x) ht)

private theorem done_typed (Q : Assn I [.unit]) :
    D St (.reg .part Out.wk leave Q Fx.none) :=
  .conseq (.app .stoup .unit (Fx.le_none _)) (fun _ _ _ => trivial)

private theorem put_typed {P : In} {T : Assn I [.unit]}
    (b : ∀ γ x t w, t ∈ P.sat (γ, x) → Join t (Heap.single x (.num 8)) w → w ∈ T.sat (γ, ())) :
    D St (.reg .part (port T).wk put P Fx.none) := by
  have e : D St (.reg .part (port T).wk.wk (leave (Γ := [.unit, Loc]))
      (offered.star P.wk) Fx.none) := by
    refine .conseq (.app .stoup .unit (Fx.le_none _)) ?_
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨_, t, rfl, a, j⟩
    exact b γ x t w a (join_comm j)
  exact (Der.inhale e).subEffectReg (Fx.le_none _)

/-- The synthesized first interface is exactly the admitted input,
with neither auxiliary color added. -/
theorem least_relay (P : In) : least relay P = P := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  constructor
  · intro h
    exact h P (ValidReg.typ ((standard ℕ).valid (relay_typed (fun _ _ b => b))))
  · intro hw R h
    have run : (model ℕ).M.Exits (relay.den (γ, x)) w ∅ x w := by
      simp only [relay, RTm.den, Model.val_var]
      exact .ret _ _
    obtain ⟨h', jn, hv⟩ := (h (γ, x)).exits ((port R).wk.supports_post (γ, x)) hw
      (join_emp w) run (Finset.disjoint_empty_left _)
    obtain rfl := join_func jn (join_emp h')
    exact hv

theorem least_put (P : In) : least put P = deposited P := by
  apply Assn.ext
  rintro ⟨γ, ⟨⟩⟩
  ext w
  constructor
  · intro h
    have v : D St (.reg .part (port (deposited P)).wk put P Fx.none) :=
      put_typed (fun _ x t _ ht j => ⟨x, t, ht, j⟩)
    exact h _ (ValidReg.typ ((standard ℕ).valid v))
  · rintro ⟨a, t, ht, j⟩ R h
    have step := noPrivate.acquire (γ := (γ, a)) (x := ()) (r := leave) rfl j
    have run := Machine.Exits.step step (Machine.Exits.ret () w)
    rw [Finset.empty_union] at run
    obtain ⟨h', jn, hv⟩ := (h (γ, a)).exits (((port R).wk (A := Loc)).supports_post (γ, a)) ht
      (join_emp t) run (Finset.disjoint_empty_left _)
    obtain rfl := join_func jn (join_emp h')
    exact hv

private theorem includes {i : ℕ} (h : i = 0 ∨ i = 1) (n : ℕ) :
    (interface i n).Entails (colors n) := by
  rcases h with rfl | rfl
  · exact fun _ _ e => Or.imp_left Or.inl e
  · exact fun _ _ e => Or.imp_left Or.inr e

private theorem arrow {A : sig.Ty} {R : Assn I (A :: Γ)} {f g : RTm I (A :: Γ) l .reg}
    (d : D St (.eqReg L.wk f g R)) : Outer StageRule (.eqLab L (.lam f) (.lam g) (port R)) :=
  .step (.congLam (.eqReg d)) trivial

/-- The first interface also admits a singleton containing 2. -/
theorem start {i : ℕ} (h : i = 0 ∨ i = 1) : Proof i left (middle i) := by
  let T : Assn I [.unit] := .top
  have f := (erase (relay_typed (Q := interface i 2) (P := inputCell i) (fun _ _ p => Or.inl p))).symmReg
  have g := (erase (put_typed (P := colors 2) (T := T) (fun _ _ _ _ _ _ => trivial))).conseqEq (includes h 2)
  have z := (done_typed T).reflReg
  exact .step (.congSletLab (.step (.congSletLab (arrow z) (arrow g)) trivial) (arrow f)) trivial

/-- The final interface instead admits 3. Inhale preserves the input cell. -/
theorem finish {i : ℕ} (h : i = 0 ∨ i = 1) : Proof i (middle i) right := by
  let T : Assn I [.unit] := (colors 3).star .top
  have u := relay_typed (Q := interface i 3) (P := inputCell i) (fun _ _ p => Or.inl p)
  have f := (erase u).transReg (beta u).symmReg
  have g := (put_typed (P := interface i 3) (T := T)
    (fun γ x t _ p j => ⟨t, _, includes h 3 (γ, x) p, trivial, j⟩)).reflReg
  have z := (erase (done_typed T)).symmReg
  exact .step (.congSletLab (.step (.congSletLab (arrow z) (arrow g)) trivial) (arrow f)) trivial

theorem side {i : ℕ} (h : i = 0 ∨ i = 1) : Proof i left right :=
  .step (.transLab (start h) (finish h)) trivial

theorem via_plain {i : ℕ} (h : i = 0 ∨ i = 1) : Proof i plain left := by
  let T : Assn I [.unit] := .top
  have f := (relay_typed (P := inputCell i) (Q := interface i 2) (fun _ _ p => Or.inl p)).reflReg
  have g := (erase (put_typed (P := colors 2) (T := T) (fun _ _ _ _ _ _ => trivial))).conseqEq (includes h 2)
  have z := (done_typed T).reflReg
  exact .step (.congSletLab (.step (.congSletLab (arrow z) (arrow g.symmReg)) trivial) (arrow f)) trivial

end SSA.HandlerChains.Cells.Proofs
