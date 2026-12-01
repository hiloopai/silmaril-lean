module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Normalize
public import Silmaril.Semantics.NondeterministicTrace.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs

/-! # Head separation in the code model

Input atoms are codes `Code.input k` with distinct tags below a bound `N`.
Each reply shape is tested with fresh tags `N`, `N + 1`, and so on: they are
outside the existing tags, and every application code `Code.app f x` differs
from every input code by its constructor.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PureAtomProofs (free_typed free_pure crun_free crun_var eval_effectful encode_injective
  codeEnv_var)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Atoms

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- Distinct atom slots of the same sort carry distinct codes. -/
def CSeparated (ρ : BoundEnv (CVal α Φ) Δ) : Prop :=
  ∀ (i j : Fin n) (a : α) (hi : Δ.get i = .base a) (hj : Δ.get j = .base a),
    cast (congrArg (CVal α Φ) hi) (ρ i) = cast (congrArg (CVal α Φ) hj) (ρ j) → i = j

/-- Every atom slot carries an input code with a tag below `N`. -/
def CBounded (ρ : BoundEnv (CVal α Φ) Δ) (N : Nat) : Prop :=
  ∀ (i : Fin n) (a : α) (hi : Δ.get i = .base a),
    ∃ k < N, cast (congrArg (CVal α Φ) hi) (ρ i) = (Code.input k : Code Φ)

omit [HasTy Φ (Ty α)] in
theorem codeEnv_separated (h : Atomic Δ) : CSeparated (codeEnv (Φ := Φ) h) :=
  fun i j _ hi hj e =>
    Fin.ext (Code.input.inj (by rwa [codeEnv_var h i hi, codeEnv_var h j hj] at e))

omit [HasTy Φ (Ty α)] in
theorem codeEnv_bounded (h : Atomic Δ) : CBounded (codeEnv (Φ := Φ) h) n :=
  fun i _ hi => ⟨i.val, i.isLt, codeEnv_var h i hi⟩

/-- In a separated input environment, evaluation of symbolic values is injective. -/
theorem eval_injective_of {ρ : BoundEnv (CVal α Φ) Δ} (sep : CSeparated ρ) {N : Nat}
    (bnd : CBounded ρ N) {A : Ty α} :
    Function.Injective (Free.eval (pe := pe) ρ : Free Φ pe Δ A → CVal α Φ A) := by
  intro v
  induction v with
  | var i a h =>
    intro w hw
    cases w with
    | var j _ h' =>
      obtain rfl := sep i j a h h' hw
      rfl
    | app f hf _ _ q x =>
      obtain ⟨k, _, hk⟩ := bnd i a h
      have hc : (Code.input k : Code Φ) = Code.app f (pathTag q (encode (x.eval ρ))) :=
        hk.symm.trans hw
      cases hc
  | unit => intro w _; cases w; rfl
  | pair a b iha ihb =>
    intro w hw
    cases w with
    | pair c d =>
      obtain ⟨h1, h2⟩ := Prod.mk.inj hw
      rw [iha h1, ihb h2]
  | inl a ih =>
    intro w hw
    cases w with
    | inl c => rw [ih (Sum.inl.inj hw)]
    | inr _ => cases hw
  | inr b ih =>
    intro w hw
    cases w with
    | inl _ => cases hw
    | inr d => rw [ih (Sum.inr.inj hw)]
  | app f hf _ a p x ih =>
    intro w hw
    cases w with
    | var j _ h' =>
      obtain ⟨k, _, hk⟩ := bnd j a h'
      have hc : Code.app f (pathTag p (encode (x.eval ρ))) = (Code.input k : Code Φ) :=
        hw.trans hk
      cases hc
    | app g hg _ _ q y =>
      have hc : Code.app f (pathTag p (encode (x.eval ρ))) =
          Code.app g (pathTag q (encode (y.eval ρ))) := hw
      obtain ⟨rfl, hxy⟩ := Code.app.inj hc
      obtain ⟨rfl, hcode⟩ := PureAtomProofs.pathTag_inj p q hxy
      cases ih (encode_injective _ _ hcode)
      rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- The number of fresh atom slots of a shape. -/
@[expose] def shapeSize {R : Ty α} : Shape R → Nat
  | .atom _ => 1
  | .unit => 0
  | .pair s₁ s₂ => shapeSize s₂ + shapeSize s₁
  | .inl s => shapeSize s
  | .inr s => shapeSize s

/-- Give the fresh atom slots of a shape the input tags `N`, `N + 1`, and so on. -/
@[expose] def Shape.cfreshEnv {R : Ty α} : (s : Shape R) → {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    BoundEnv (CVal α Φ) Δ → Nat → BoundEnv (CVal α Φ) (s.extend Δ).2
  | .atom a, _, _, ρ, N => ρ.snoc (show CVal α Φ (.base a) from Code.input N)
  | .unit, _, _, ρ, _ => ρ
  | .pair s₁ s₂, _, _, ρ, N => Shape.cfreshEnv s₁ (Shape.cfreshEnv s₂ ρ N) (N + shapeSize s₂)
  | .inl s, _, _, ρ, N => Shape.cfreshEnv s ρ N
  | .inr s, _, _, ρ, N => Shape.cfreshEnv s ρ N

omit [HasTy Φ (Ty α)] in
theorem Shape.cfreshEnv_agree {R : Ty α} (s : Shape R) :
    ∀ {n : Nat} {Δ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Φ) Δ) (N : Nat) (i : Fin n),
      HEq (Shape.cfreshEnv s ρ N ((s.weaken Δ).toFun i)) (ρ i) := by
  induction s with
  | atom => exact fun _ _ _ => HEq.rfl
  | unit => exact fun _ _ _ => HEq.rfl
  | pair s₁ s₂ ih₁ ih₂ => exact fun ρ N i => (ih₁ _ _ _).trans (ih₂ ρ N i)
  | inl _ ih => exact ih
  | inr _ ih => exact ih

omit [HasTy Φ (Ty α)] in
private theorem cast_base {a b : α} (h : Ty.base a = Ty.base b) (x : Code Φ) :
    (cast (congrArg (CVal α Φ) h) (show CVal α Φ (.base a) from x) : Code Φ) = x := by
  cases h
  rfl

omit [HasTy Φ (Ty α)] in
theorem Shape.cfreshEnv_separated {R : Ty α} (s : Shape R) {n : Nat} {Δ : BoundCtx (Ty α) n}
    {ρ : BoundEnv (CVal α Φ) Δ} {N : Nat} (sep : CSeparated ρ) (bnd : CBounded ρ N) :
    CSeparated (Shape.cfreshEnv s ρ N) ∧ CBounded (Shape.cfreshEnv s ρ N) (N + shapeSize s) := by
  induction s generalizing n N with
  | atom a =>
    refine ⟨fun i j b hi hj e => ?_, fun i b hi => ?_⟩
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          obtain ⟨k, small, hk⟩ := bnd j b hj
          change (cast (congrArg (CVal α Φ) hi) (show CVal α Φ (.base a) from Code.input N) :
            Code Φ) = cast (congrArg (CVal α Φ) hj) (ρ j) at e
          rw [cast_base (a := a) hi, hk] at e
          have := Code.input.inj e
          omega
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          obtain ⟨k, small, hk⟩ := bnd i b hi
          change (cast (congrArg (CVal α Φ) hi) (ρ i) : Code Φ) =
            cast (congrArg (CVal α Φ) hj) (show CVal α Φ (.base a) from Code.input N) at e
          rw [cast_base (a := a) hj, hk] at e
          have := Code.input.inj e
          omega
        | succ j => exact congrArg Fin.succ (sep i j b hi hj e)
    · cases i using Fin.cases with
      | zero =>
        refine ⟨N, by simp only [shapeSize]; omega, ?_⟩
        exact cast_base (a := a) hi _
      | succ i =>
        obtain ⟨k, small, hk⟩ := bnd i b hi
        exact ⟨k, by simp only [shapeSize]; omega, hk⟩
  | unit => exact ⟨sep, bnd⟩
  | pair s₁ s₂ ih₁ ih₂ =>
    obtain ⟨sep₂, bnd₂⟩ := ih₂ sep bnd
    obtain ⟨sep₁, bnd₁⟩ := ih₁ sep₂ bnd₂
    refine ⟨sep₁, ?_⟩
    change CBounded _ (N + (shapeSize s₂ + shapeSize s₁))
    rw [← Nat.add_assoc]
    exact bnd₁
  | inl _ ih => exact ih sep bnd
  | inr _ ih => exact ih sep bnd

end Atoms

section Rename

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem extend_agreement [HasTy Φ (Ty α)] {n m : Nat} {β : BoundCtx (Ty α) n}
    {δ : BoundCtx (Ty α) m} (ren : BoundCtx.Renaming β δ) {src : BoundEnv (CVal α Φ) β}
    {tgt : BoundEnv (CVal α Φ) δ}
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) {A : Ty α} (a : CVal α Φ A) :
    ∀ i, HEq ((tgt.snoc a) ((ren.up A).toFun i)) ((src.snoc a) i) :=
  Fin.cases HEq.rfl (fun i => agree i)

/-- Renaming reads the environment through the index map. -/
theorem crun_rename {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (src : BoundEnv (CVal α Φ) β) (tgt : BoundEnv (CVal α Φ) δ)
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) :
    crun pe (d.rename ren) tgt = crun pe d src := by
  induction d generalizing m with
  | fv | unit => rfl
  | @bv n β i =>
    rw [Derivation.rename]
    have typed : δ.get (ren.toFun i) = β.get i := ren.typed i
    have interpret : ∀ {B} (h : δ.get (ren.toFun i) = B),
        crun pe (h ▸ (.bv : Derivation Φ Γ₀ δ (.bv (ren.toFun i)) _) :
          Derivation Φ Γ₀ δ (.bv (ren.toFun i)) B) tgt =
        pure (cast (congrArg (CVal α Φ) h) (tgt (ren.toFun i))) := by
      intro B h
      cases h
      rfl
    exact (interpret typed).trans (congrArg pure (eq_of_heq ((cast_heq _ _).trans (agree i))))
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [crun] at ih ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, ih ren src tgt agree]
  | pair _ _ left right =>
    simp only [crun] at left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, left ren src tgt agree,
      right ren src tgt agree]
  | let₁ _ _ producer body =>
    simp only [crun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement ren agree value)
  | let₂ _ _ producer body =>
    simp only [crun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement _ (extend_agreement ren agree _) _)
  | case _ _ _ scrutinee left right =>
    simp only [crun] at scrutinee left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, scrutinee ren src tgt agree]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Φ) _ _ value with
    | inl a => exact left _ _ _ (extend_agreement ren agree a)
    | inr b => exact right _ _ _ (extend_agreement ren agree b)

theorem crun_symbol {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (a : Symbol Δ A) (ρ : BoundEnv (CVal α Φ) Δ) :
    crun pe (a.derivation (Φ := Φ)) ρ = pure ((Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ) := by
  induction a with
  | var i _ h => exact crun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (crun pe a.derivation ρ >>= fun x => crun pe b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (crun pe a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (crun pe a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

theorem crun_of_abortEquiv (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv pe Γ₀ β t u A) (ρ : BoundEnv (CVal α Φ) β) : crun pe d ρ = crun pe e ρ :=
  PureAtomProofs.crun_of_validAt hpa (Stop.Pure.validAt_of_abortEquiv d e h) ρ

/-- Running a shape's opening at its fresh environment runs the body at the
shape's value. -/
theorem crun_open (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    {R D : Ty α} (s : Shape R)
    {body : Tm Empty Φ (n + 1)} (dk : Derivation Φ Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (CVal α Φ) Δ) (N : Nat) :
    crun pe dopen (Shape.cfreshEnv s ρ N) = crun pe dk (ρ.snoc
      ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Δ)).eval (Shape.cfreshEnv s ρ N))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have spure : LocallyNameless.Pure pe ((s.symbol Δ).term : Tm Empty Φ _) := by
    have := free_pure (Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Δ))
    rwa [ofSymbol_term] at this
  have beta := Equiv.letBeta spure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [crun_of_abortEquiv hpa dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (crun pe (s.symbol Δ).derivation (Shape.cfreshEnv s ρ N) >>= fun y =>
    crun pe (dk.rename ((s.weaken Δ).up R)) ((Shape.cfreshEnv s ρ N).snoc y)) = _
  rw [crun_symbol, pure_bind]
  exact crun_rename dk _ _ _ (extend_agreement _ (Shape.cfreshEnv_agree s ρ N) _)

end Rename

section Head

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem mem_pending {f : Φ} {x : CVal α Φ (instrSrc (τ := Ty α) f)}
    {r : Except (CCall α Φ) (CVal α Φ (instrTrg (τ := Ty α) f))} {w : FreeMonoid (CEvent α Φ)} :
    (r, w) ∈ Tagged.outcomes (pending f x) ↔
      (r = .error ⟨f, x⟩ ∧ w = 1) ∨ ∃ y, r = .ok y ∧ w = FreeMonoid.of ⟨f, x, y⟩ := by
  change (r, w) ∈ insert _ _ ↔ _
  rw [Set.mem_insert_iff, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨y, hy⟩)
    · exact .inl h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
      exact .inr ⟨y, rfl, rfl⟩
  · rintro (h | ⟨y, rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨y, rfl⟩

theorem mem_pure {X : Type} {x : X} {r : Except (CCall α Φ) X} {w : FreeMonoid (CEvent α Φ)} :
    (r, w) ∈ Tagged.outcomes (pure x : CObs α Φ X) ↔ r = .ok x ∧ w = 1 := by
  change (r, w) = (.ok x, 1) ↔ _
  exact Prod.ext_iff

private theorem of_mul_ne_one (e : CEvent α Φ) (w : FreeMonoid (CEvent α Φ)) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

private theorem of_mul_inj {e e' : CEvent α Φ} {w w' : FreeMonoid (CEvent α Φ)}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

theorem request_log_one {X : Type} {f : Φ} {x : CVal α Φ (instrSrc (τ := Ty α) f)}
    {k : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ X} {r : Except (CCall α Φ) X} :
    (r, 1) ∈ Tagged.outcomes (pending f x >>= k) ↔ r = .error ⟨f, x⟩ := by
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨y, u, v, hy, _, huv⟩)
    · rcases mem_pending.mp hc with ⟨hc, _⟩ | ⟨_, hc, _⟩
      · rw [Except.error.inj hc]
      · cases hc
    · rcases mem_pending.mp hy with ⟨hy, _⟩ | ⟨_, _, rfl⟩
      · cases hy
      · exact (of_mul_ne_one _ _ huv).elim
  · rintro rfl
    exact .inl ⟨_, rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

theorem request_mem_reply {X : Type} {f : Φ} {x : CVal α Φ (instrSrc (τ := Ty α) f)}
    {k : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ X} (y : CVal α Φ (instrTrg (τ := Ty α) f))
    {r : Except (CCall α Φ) X} {w : FreeMonoid (CEvent α Φ)} :
    (r, FreeMonoid.of ⟨f, x, y⟩ * w) ∈ Tagged.outcomes (pending f x >>= k) ↔
      (r, w) ∈ Tagged.outcomes (k y) := by
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨z, u, v, hz, hv, huv⟩)
    · rcases mem_pending.mp hc with ⟨_, hw⟩ | ⟨_, hc, _⟩
      · exact (of_mul_ne_one _ _ hw).elim
      · cases hc
    · rcases mem_pending.mp hz with ⟨hz', _⟩ | ⟨z', hz', rfl⟩
      · cases hz'
      · obtain ⟨events, rfl⟩ := of_mul_inj huv
        obtain rfl : z = z' := Except.ok.inj hz'
        have : z = y := eq_of_heq (CEvent.mk.inj events).2.2
        subst this
        exact hv
  · intro h
    exact .inr ⟨y, _, w, mem_pending.mpr (.inr ⟨y, rfl, rfl⟩), h, rfl⟩

/-- A request head runs its pending request first. -/
theorem request_crun {A : Ty α} {b : Tm Empty Φ (n + 1)} {f : Φ} (hf : ¬ IsPure pe f)
    (a : Free Φ pe Δ (instrSrc (τ := Ty α) f))
    (d : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) b A) (ρ : BoundEnv (CVal α Φ) Δ) :
    crun pe (.let₁ (.op (f := f) a.derivation) d) ρ =
      (pending f (a.eval ρ) >>= fun x => crun pe d (ρ.snoc x)) := by
  change ((crun pe a.derivation ρ >>= (codeModel pe).eval f) >>= _) = _
  rw [crun_free, pure_bind, eval_effectful hf]
  rfl

/-- An effectful call on a symbolic value is a pending request. -/
theorem op_crun {f : Φ} (hf : ¬ IsPure pe f) (a : Free Φ pe Δ (instrSrc (τ := Ty α) f))
    (ρ : BoundEnv (CVal α Φ) Δ) :
    crun pe (.op (f := f) a.derivation) ρ = pending f (a.eval ρ) := by
  change (crun pe a.derivation ρ >>= (codeModel pe).eval f) = _
  rw [crun_free, pure_bind, eval_effectful hf]

private theorem ret_ne_request {ρ : BoundEnv (CVal α Φ) Δ} {A : Ty α} (v : Free Φ pe Δ A)
    {f : Φ} {hf : ¬ IsPure pe f} {arg : Free Φ pe Δ (instrSrc (τ := Ty α) f)}
    {k : Tm Empty Φ (n + 1)} {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) k A}
    {next : (s : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s.extend Δ).1}
    (p : ∀ s, PHead Φ pe (s.extend Δ).2 A (next s))
    (replay : ∀ s, AbortEquiv pe Γ₀ (s.extend Δ).2 (s.open Δ k) (next s) A) :
    crun pe (PHead.ret v).typing ρ ≠
      crun pe (PHead.request f hf arg dk next p replay).typing ρ := by
  intro eq
  have obs : (Except.ok (v.eval ρ), (1 : FreeMonoid (CEvent α Φ))) ∈
      Tagged.outcomes (crun pe (PHead.ret v).typing ρ) := by
    rw [PHead.typing, crun_free]
    exact mem_pure.mpr ⟨rfl, rfl⟩
  rw [eq] at obs
  change _ ∈ Tagged.outcomes (crun pe (.let₁ (.op (f := f) arg.derivation) dk) ρ) at obs
  rw [request_crun hf] at obs
  cases request_log_one.mp obs

/-- Equal runs of a common request agree after every reply. -/
theorem request_cancel {ρ : BoundEnv (CVal α Φ) Δ} {A : Ty α} {f : Φ} (hf : ¬ IsPure pe f)
    {a : Free Φ pe Δ (instrSrc (τ := Ty α) f)}
    {k l : Tm Empty Φ (n + 1)} {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) k A}
    {dl : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) l A}
    (eq : crun pe (.let₁ (.op (f := f) a.derivation) dk) ρ =
      crun pe (.let₁ (.op (f := f) a.derivation) dl) ρ)
    (y : CVal α Φ (instrTrg (τ := Ty α) f)) :
    crun pe dk (ρ.snoc y) = crun pe dl (ρ.snoc y) := by
  rw [request_crun hf, request_crun hf] at eq
  apply Tagged.outcomes_injective
  ext ⟨r, w⟩
  rw [← request_mem_reply (k := fun y => crun pe dk (ρ.snoc y)) y,
    ← request_mem_reply (k := fun y => crun pe dl (ρ.snoc y)) y, eq]

/-- Reflect equal code-model runs of heads in a separated input environment.
Each reply shape is tested with fresh input tags for its atoms. -/
theorem PHead.reflect (hpa : PureProduct (α := α) (Φ := Φ) pe) {A : Ty α} {t u : Tm Empty Φ n}
    (p : PHead Φ pe Δ A t) (q : PHead Φ pe Δ A u)
    (ρ : BoundEnv (CVal α Φ) Δ) (sep : CSeparated ρ) (N : Nat) (bnd : CBounded ρ N)
    (eq : crun pe p.typing ρ = crun pe q.typing ρ) :
    AbortEquiv pe Γ₀ Δ t u A := by
  induction p generalizing N with
  | ret a =>
    cases q with
    | ret b =>
      simp only [PHead.typing, crun_free] at eq
      have h : (Except.ok (a.eval ρ), (1 : FreeMonoid (CEvent α Φ))) ∈
          Tagged.outcomes (pure (a.eval ρ) : CObs α Φ (CVal α Φ _)) := mem_pure.mpr ⟨rfl, rfl⟩
      rw [eq] at h
      obtain ⟨equal, _⟩ := mem_pure.mp h
      obtain rfl := eval_injective_of sep bnd (Except.ok.inj equal)
      exact Refinement.refl (free_typed a)
    | request _ _ _ _ _ heads replay => exact (ret_ne_request a heads replay eq).elim
  | request f hf a dk next p hp ih =>
    cases q with
    | ret b => exact (ret_ne_request b p hp eq.symm).elim
    | request g hg b dl next' q hq =>
      have mine : (Except.error ⟨f, a.eval ρ⟩, (1 : FreeMonoid (CEvent α Φ))) ∈
          Tagged.outcomes (crun pe (.let₁ (.op (f := f) a.derivation) dk) ρ) := by
        rw [request_crun hf]
        exact request_log_one.mpr rfl
      change _ ∈ Tagged.outcomes (crun pe (PHead.request f hf a dk next p hp).typing ρ) at mine
      rw [eq] at mine
      change _ ∈ Tagged.outcomes (crun pe (.let₁ (.op (f := g) b.derivation) dl) ρ) at mine
      rw [request_crun hg] at mine
      have calls := Except.error.inj (request_log_one.mp mine)
      obtain ⟨rfl, args⟩ := CCall.mk.inj calls
      obtain rfl := eval_injective_of sep bnd (eq_of_heq args)
      apply Refinement.let₁ (Refinement.refl (.op (free_typed a)))
      apply shape_ext_at _ dk.toHasType dl.toHasType
      intro s
      obtain ⟨sep', bnd'⟩ := Shape.cfreshEnv_separated s sep bnd
      obtain ⟨dko⟩ := Derivation.ofHasType (s.open_typed dk.toHasType)
      obtain ⟨dlo⟩ := Derivation.ofHasType (s.open_typed dl.toHasType)
      have conts := request_cancel hf eq
        ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol _)).eval (Shape.cfreshEnv s ρ N))
      have runs : crun pe (p s).typing (Shape.cfreshEnv s ρ N) =
          crun pe (q s).typing (Shape.cfreshEnv s ρ N) :=
        (crun_of_abortEquiv hpa dko (p s).typing (hp s) _).symm.trans
          ((crun_open hpa s dk dko ρ N).trans (conts.trans ((crun_open hpa s dl dlo ρ N).symm.trans
            (crun_of_abortEquiv hpa dlo (q s).typing (hq s) _))))
      exact (hp s).trans ((ih s (q s) _ sep' (N + shapeSize s) bnd' runs).trans
        (AbortEquiv.symm (hq s)))

end Head

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs
