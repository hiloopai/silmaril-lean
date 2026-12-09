module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Prefix.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Valid

/-! # Proofs: tests on request replies

`rep l ≡ once l` is derived by `request_branch_known`, then case and `let` beta
on the known injection. The separations are read from runs of test models, in
which a request may reply with any atom code.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBranchExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreTest
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreGenExample (Lv N)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (tTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => N) (a₀ := ()))
local notation "Ref" => Refinement TEff.pure Γ₀ Q Δ₁
local notation "M" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit ⊕ Unit) (P := TP (fun _ => Lv))
  (src := tsrc () (fun _ => N)) (trg := ttrg (fun _ => N))

/-- **The repeated test after a further request is redundant**, derivably. Both
requests stay. -/
theorem rep_proof (l : Lv) : Equiv TEff.pure Γ₀ Δ₁ (rep l) (once l) N := by
  have dM : Derivation Sig Γ₀ ((Δ₁.snoc N).snoc .unit) (repL l) N :=
    .let₁ (.op (f := r l) (.bv (ι := 1)))
      (.case (.op (f := tst) (.bv (ι := 2))) (.bv (ι := 1)) (.bv (ι := 3)))
  have hM := dM.toHasType
  have hN : HasType Sig Γ₀ ((Δ₁.snoc N).snoc .unit) (.bv 1) N := .bv
  have known := request_branch_known (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N)
    (a₀ := ()) () l rfl (a := .bv 0) .bv hM hN
  refine known.trans ?_
  have hu : HasType Sig Γ₀ ((((Δ₁.snoc N).snoc .unit).snoc N)) (.bv 1) .unit := .bv
  have hl : HasType Sig Γ₀ ((((Δ₁.snoc N).snoc .unit).snoc N).snoc .unit) (.bv 1) N := .bv
  have hr : HasType Sig Γ₀ ((((Δ₁.snoc N).snoc .unit).snoc N).snoc .unit) (.bv 3) N := .bv
  have beta : Equiv TEff.pure Γ₀ (((Δ₁.snoc N).snoc .unit).snoc N)
      (.case (.inl (.bv 1)) (.bv 1) (.bv 3)) (.bv 0) N :=
    (Equiv.caseBetaL hu hl hr).trans (Equiv.letBeta .bv hu hl)
  exact .let₁ (.refl (.op (f := r l) .bv))
    (.case (.refl (.op (f := tst) .bv)) (.let₁ (.refl (.op (f := r l) .bv)) beta) (.refl .bv))

/-! ## Runs -/

theorem trun_let (δ : Code Sig → Bool) {n : Nat} {β : BoundCtx (Ty Unit) n} {a : Tm Empty Sig n}
    {b : Tm Empty Sig (n + 1)} {A B : Ty Unit} (da : Derivation Sig Γ₀ β a A)
    (db : Derivation Sig Γ₀ (β.snoc A) b B) (ρ : BoundEnv (CVal Unit Sig) β) :
    trun δ (.let₁ da db) ρ = (trun δ da ρ >>= fun x => trun δ db (ρ.snoc x)) :=
  rfl

theorem trun_let_req (δ : Code Sig → Bool) {n : Nat} {β : BoundCtx (Ty Unit) n} (l : Lv)
    {e : Tm Empty Sig n} {b : Tm Empty Sig (n + 1)} {B : Ty Unit}
    (dx : Derivation Sig Γ₀ β e (instrSrc (τ := Ty Unit) (r l)))
    (db : Derivation Sig Γ₀ (β.snoc (instrTrg (τ := Ty Unit) (r l))) b B)
    (ρ : BoundEnv (CVal Unit Sig) β) {c : Code Sig} (hc : trun δ dx ρ = pure c) :
    trun δ (.let₁ (.op (f := r l) dx) db) ρ =
      (Isotope.Semantics.InstructionModel.eval M (r l) c >>= fun x => trun δ db (ρ.snoc x)) := by
  change ((trun δ dx ρ >>= _) >>= _) = _
  rw [hc, pure_bind]
  rfl

theorem case_test (δ : Code Sig → Bool) {n : Nat} {β : BoundCtx (Ty Unit) n} {e : Tm Empty Sig n}
    {l r : Tm Empty Sig (n + 1)} {A : Ty Unit}
    (dx : Derivation Sig Γ₀ β e (instrSrc (τ := Ty Unit) tst))
    (dl : Derivation Sig Γ₀ (β.snoc .unit) l A) (dr : Derivation Sig Γ₀ (β.snoc .unit) r A)
    (ρ : BoundEnv (CVal Unit Sig) β) {c : Code Sig} (hc : trun δ dx ρ = pure c) :
    trun δ (.case (.op (f := tst) dx) dl dr) ρ =
      if δ c then trun δ dl (ρ.snoc PUnit.unit) else trun δ dr (ρ.snoc PUnit.unit) := by
  unfold trun at hc ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hc, pure_bind]
  change (testModel δ).eval tst c >>= _ = _
  rw [PreTestProofs.tag_eval_test]
  cases δ c
  · simp only [pure_bind]; rfl
  · simp only [pure_bind]; rfl

/-- A request may complete with any reply, logging one exchange. -/
theorem req_ok (l : Lv) (x y : Code Sig) :
    (Except.ok y, FreeMonoid.of (⟨r l, x, y⟩ : CEvent Unit Sig)) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (r l) x) :=
  mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inr ⟨y, rfl, rfl⟩)⟩

theorem req_err (l : Lv) (x : Code Sig) :
    (Except.error ⟨r l, x⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (r l) x) :=
  mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- A completed request logs its own exchange, with its reply. -/
theorem req_ok_inv {l : Lv} {x y : Code Sig} {u : FreeMonoid (CEvent Unit Sig)}
    (h : (Except.ok y, u) ∈ Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (r l) x)) :
    ∃ p : Lv, u = FreeMonoid.of (⟨r p, x, y⟩ : CEvent Unit Sig) := by
  obtain ⟨p, _, hp⟩ := mem_oeval.mp h
  rcases mem_pending.mp hp with ⟨hc, _⟩ | ⟨z, hz, hw⟩
  · cases hc
  · obtain rfl := Except.ok.inj hz
    exact ⟨p, hw⟩

theorem of_mul_inj {e e' : CEvent Unit Sig} {w w' : FreeMonoid (CEvent Unit Sig)}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

theorem reply_eq {p q : Lv} {x x' y y' : Code Sig}
    (h : (⟨r p, x, y⟩ : CEvent Unit Sig) = ⟨r q, x', y'⟩) : y = y' :=
  eq_of_heq (CEvent.mk.inj h).2.2

/-! ## Separations -/

theorem Δ₁_atomic : Atomic Δ₁ := fun i => ⟨(), by fin_cases i; rfl⟩

/-- `once l` completes its first request with any reply `y` and then sends the
second request on `y`, when `test(y)` is `inl`. -/
theorem once_mem (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δ₁) (y : Code Sig) :
    (Except.error ⟨r l, y⟩, FreeMonoid.of (⟨r l, ρ 0, y⟩ : CEvent Unit Sig) * 1) ∈
      Tagged.outcomes (trun (fun _ => true) (dOnce l) ρ) := by
  erw [trun_let_req _ l (.bv (ι := 0)) _ ρ (c := ρ 0) rfl, Tagged.mem_bind]
  refine .inr ⟨y, _, 1, req_ok l (ρ 0) y, ?_, rfl⟩
  erw [case_test (fun _ => true) (.bv (ι := 0)) _ _ (ρ.snoc (A := instrTrg (τ := Ty Unit) (r l)) y) (c := y)
    (by exact rfl)]
  simp only [ite_true]
  erw [trun_let_req _ l (.bv (ι := 1)) _
    ((ρ.snoc (A := instrTrg (τ := Ty Unit) (r l)) y).snoc (A := Ty.unit) PUnit.unit) (c := y) (by exact rfl),
    Tagged.mem_bind]
  exact .inl ⟨_, rfl, req_err l y⟩

/-- **Neither request is dropped**: `once l ⋢ dropT l`, the term without the
second request. -/
theorem once_drop_proof (l : Lv) : ¬ Ref (once l) (dropT l) N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δ₁_atomic
  have hm := PreTest.trun_le_of_refinement (fun _ => true) (dOnce l) (dDrop l) h ρ
    (once_mem l ρ (Code.input 1))
  erw [trun_let_req _ l (.bv (ι := 0)) _ ρ (c := ρ 0) rfl, Tagged.mem_bind] at hm
  rcases hm with ⟨c, hc, hmem⟩ | ⟨x, u, v, hx, hv, huv⟩
  · have := (oeval_error hmem).1
    simp at this
  · erw [case_test (fun _ => true) (.bv (ι := 0)) _ _ (ρ.snoc (A := instrTrg (τ := Ty Unit) (r l)) x) (c := x)
      (by exact rfl)] at hv
    simp only [ite_true] at hv
    cases (mem_pure.mp hv).1

/-- The test model answering `inl` only at the code `input 7`. -/
def δ₇ : Code Sig → Bool
  | .input 7 => true
  | _ => false

/-- `diff l` tests the new reply `y`: at `δ₇`, with replies `x = input 7` and
`y = input 8`, it returns `x`. -/
theorem diff_mem (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δ₁) :
    (Except.ok (Code.input 7 : Code Sig),
      FreeMonoid.of (⟨r l, ρ 0, Code.input 7⟩ : CEvent Unit Sig) *
        (FreeMonoid.of (⟨r l, Code.input 7, Code.input 8⟩ : CEvent Unit Sig) * 1)) ∈
      Tagged.outcomes (trun δ₇ (dDiff l) ρ) := by
  erw [trun_let_req _ l (.bv (ι := 0)) _ ρ (c := ρ 0) rfl, Tagged.mem_bind]
  refine .inr ⟨Code.input 7, _, _, req_ok l (ρ 0) _, ?_, rfl⟩
  erw [case_test δ₇ (.bv (ι := 0)) _ _ (ρ.snoc (A := instrTrg (τ := Ty Unit) (r l)) (Code.input 7))
    (c := Code.input 7) (by exact rfl)]
  simp only [δ₇, ite_true]
  erw [trun_let_req _ l (.bv (ι := 1)) _
    ((ρ.snoc (A := instrTrg (τ := Ty Unit) (r l)) (Code.input 7)).snoc (A := Ty.unit) PUnit.unit) (c := Code.input 7)
    (by exact rfl), Tagged.mem_bind]
  refine .inr ⟨Code.input 8, _, 1, req_ok l _ _, ?_, rfl⟩
  erw [case_test δ₇ (.bv (ι := 0)) _ _
    (((ρ.snoc (A := instrTrg (τ := Ty Unit) (r l)) (Code.input 7)).snoc (A := Ty.unit) PUnit.unit).snoc
      (A := instrTrg (τ := Ty Unit) (r l)) (Code.input 8)) (c := Code.input 8) (by exact rfl)]
  exact mem_pure.mpr ⟨rfl, rfl⟩

/-- **A test on a different reply is not resolved by the first test**:
`diff l ⋢ once l`. -/
theorem diff_once_proof (l : Lv) : ¬ Ref (diff l) (once l) N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δ₁_atomic
  have hm := PreTest.trun_le_of_refinement δ₇ (dDiff l) (dOnce l) h ρ (diff_mem l ρ)
  erw [trun_let_req _ l (.bv (ι := 0)) _ ρ (c := ρ 0) rfl, Tagged.mem_bind] at hm
  rcases hm with ⟨c, hc, _⟩ | ⟨x, u, v, hx, hv, huv⟩
  · cases hc
  · obtain ⟨p, rfl⟩ := req_ok_inv hx
    obtain ⟨e1, rfl⟩ := of_mul_inj huv
    obtain rfl := (reply_eq e1).symm
    erw [case_test δ₇ (.bv (ι := 0)) _ _ (ρ.snoc (A := instrTrg (τ := Ty Unit) (r l)) (Code.input 7))
      (c := Code.input 7) (by exact rfl)] at hv
    simp only [δ₇, ite_true] at hv
    erw [trun_let_req _ l (.bv (ι := 1)) _
    ((ρ.snoc (A := instrTrg (τ := Ty Unit) (r l)) (Code.input 7)).snoc (A := Ty.unit) PUnit.unit) (c := Code.input 7)
    (by exact rfl), Tagged.mem_bind] at hv
    rcases hv with ⟨c, hc, _⟩ | ⟨y, u', v', hy, hp, huv'⟩
    · cases hc
    · obtain ⟨q, rfl⟩ := req_ok_inv hy
      obtain ⟨hr, hw⟩ := mem_pure.mp hp
      obtain rfl := Except.ok.inj hr
      subst hw
      have e2 := reply_eq (of_mul_inj huv').1
      cases e2

/-! ## Readback through the request -/

/-- The body of `once l`, over `a, x`. -/
abbrev onceBody (l : Lv) : Tm Empty Sig 2 :=
  .case (.op tst (.bv 0)) (.let₁ (.op (r l) (.bv 1)) (.bv 0)) (.bv 1)

abbrev dOnceBody (l : Lv) : Derivation Sig Γ₀ (Δ₁.snoc N) (onceBody l) N :=
  .case (.op (f := tst) (.bv (ι := 0))) (.let₁ (.op (f := r l) (.bv (ι := 1))) (.bv (ι := 0)))
    (.bv (ι := 1))

theorem args_onceBody (l : Lv) : TArgs [(0 : Fin 2)] (onceBody l) := by
  simp [TArgs, dAbs, testOp, TFree, isTest, posProj, PreEnum.fstT]

theorem onceBody_mono {l l' : Lv} (h : l ≤ l') :
    Refinement TEff.pure Γ₀ Q (Δ₁.snoc N) (onceBody l) (onceBody l') N := by
  have ha : HasType Sig Γ₀ ((Δ₁.snoc N).snoc .unit) (.op (r l) (.bv 1)) N := .op .bv
  have ha' : HasType Sig Γ₀ ((Δ₁.snoc N).snoc .unit) (.op (r l') (.bv 1)) N := .op .bv
  exact .case (Refinement.refl (.op (f := tst) .bv))
    (.let₁ (.primitive (Or.inl ⟨(), l, l', .bv 1, h, rfl, rfl⟩) ha ha') (Refinement.refl .bv))
    (Refinement.refl .bv)

/-- **Readback through the request**: `once l ⊑ once l'` exactly when `l ≤ l'`,
by `prefix_iff`; the body tests the reply `x`. -/
theorem once_iff_proof (l l' : Lv) : Ref (once l) (once l') N ↔ l ≤ l' := by
  rw [PreTest.prefix_iff Δ₁_atomic () l l' 0 rfl rfl [0] (by decide)
    (fun j _ => by fin_cases j <;> rfl) (args_onceBody l) (args_onceBody l') (dOnceBody l)
    (dOnceBody l')]
  exact ⟨And.left, fun h => ⟨h, onceBody_mono h⟩⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBranchExample
