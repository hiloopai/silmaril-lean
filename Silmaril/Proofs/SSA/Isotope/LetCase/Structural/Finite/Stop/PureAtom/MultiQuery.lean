module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General

/-! # Simultaneous pinning of a finite list of fixed pure queries

At an environment whose atom slots carry distinct codes, distinct fixed
queries have distinct keys, so one admissible choice can answer each of them
with an arbitrary value. Equal queries share one key and one answer.
Separated reflection (`MixedProofs.abortEquiv_of_crun_separated`) needs only
such environments.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQueryProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open MixedProofs (cpullEnv)
open SumPayloadProofs (pinChoice leftChoice)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Symbols

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem eval_rename {m : Nat} {Δ' : BoundCtx (Ty α) m} (ren : BoundCtx.Renaming Δ Δ')
    {A : Ty α} (a : Symbol Δ A) (ρ : BoundEnv (CVal α Φ) Δ') :
    (Free.ofSymbol (Φ := Φ) (pe := pe) (a.rename ren)).eval ρ =
      (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval (cpullEnv ren ρ) := by
  induction a with
  | var i a h =>
    simp only [Symbol.rename, Free.ofSymbol, Free.eval, cpullEnv, cast_cast]
  | unit => rfl
  | pair a b iha ihb =>
    simp only [Symbol.rename, Free.ofSymbol, Free.eval, iha, ihb]
  | inl a ih =>
    simp only [Symbol.rename, Free.ofSymbol, Free.eval, ih]
  | inr a ih =>
    simp only [Symbol.rename, Free.ofSymbol, Free.eval, ih]

/-- At a separated environment, distinct symbolic values have distinct
values. -/
theorem symbol_eval_injective {ρ : BoundEnv (CVal α Φ) Δ} (sep : Separated ρ) {A : Ty α} :
    Function.Injective fun a : Symbol Δ A => (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ := by
  intro a
  induction a with
  | var i a h =>
    intro b hb
    cases b with
    | var j _ h' =>
      obtain rfl := sep i j a a h h' hb
      rfl
  | unit => intro b _; cases b; rfl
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
    | inr c => cases hw
  | inr a ih =>
    intro w hw
    cases w with
    | inl c => cases hw
    | inr c => rw [ih (Sum.inr.inj hw)]

/-- At a separated environment, queries with equal keys are equal. -/
theorem query_eq_of_key {ρ : BoundEnv (CVal α Φ) Δ} (sep : Separated ρ) :
    ∀ q₁ q₂ : Query Φ Δ, q₁.op = q₂.op →
      encode ((Free.ofSymbol (Φ := Φ) (pe := pe) q₁.arg).eval ρ) =
        encode ((Free.ofSymbol (Φ := Φ) (pe := pe) q₂.arg).eval ρ) → q₁ = q₂
  | ⟨f, a⟩, ⟨g, b⟩, hf, hc => by
    simp only at hf
    subst hf
    have := symbol_eval_injective (pe := pe) sep (PureAtomProofs.encode_injective _ _ hc)
    subst this
    rfl

end Symbols

section Answers

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem id_injective {m : Nat} (Γ : BoundCtx (Ty α) m) :
    Function.Injective (BoundCtx.Renaming.id Γ).toFun := fun _ _ h => h

omit [HasEff Φ ε] in
theorem answerWeaken_injective : {k : Nat} → (q : Fin k → Query Φ Δ) →
    Function.Injective (answerWeaken Δ q).toFun
  | 0, _ => id_injective Δ
  | _ + 1, q => (Fin.succ_injective _).comp (answerWeaken_injective (fun i => q i.castSucc))

omit [HasEff Φ ε] in
theorem pull_answerEnv (ρ : BoundEnv (CVal α Φ) Δ) : {k : Nat} → (q : Fin k → Query Φ Δ) →
    (v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (q i).op)) →
      cpullEnv (answerWeaken Δ q) (answerEnv ρ q v) = ρ
  | 0, _, _ => funext fun _ => cast_eq _ _
  | _ + 1, q, v => funext fun i =>
      congrFun (pull_answerEnv ρ (fun i => q i.castSucc) (fun i => v i.castSucc)) i

omit [HasEff Φ ε] in
theorem answerEnv_surjective : {k : Nat} → (q : Fin k → Query Φ Δ) →
    (ρ' : BoundEnv (CVal α Φ) (answerCtx Δ q)) →
      ∃ ρ v, ρ' = answerEnv ρ q v
  | 0, _, ρ' => ⟨ρ', fun i => i.elim0, rfl⟩
  | k + 1, q, ρ' => by
    obtain ⟨ρ, v, hv⟩ := answerEnv_surjective (fun i : Fin k => q i.castSucc)
      (fun i => ρ' i.succ)
    refine ⟨ρ, Fin.lastCases (motive := fun i => CVal α Φ (instrTrg (τ := Ty α) (q i).op))
      (ρ' 0) v, ?_⟩
    refine funext (Fin.cases ?_ (fun i => ?_))
    · change ρ' 0 = Fin.lastCases (motive := fun i => CVal α Φ (instrTrg (τ := Ty α) (q i).op))
        (ρ' 0) v (Fin.last k)
      rw [Fin.lastCases_last]
    · change ρ' i.succ = answerEnv ρ (fun i : Fin k => q i.castSucc)
        (fun j => Fin.lastCases (motive := fun i => CVal α Φ (instrTrg (τ := Ty α) (q i).op))
          (ρ' 0) v j.castSucc) i
      simp only [Fin.lastCases_castSucc]
      exact congrFun hv i

/-- Binding the queries runs the body at the answers. -/
theorem mrun_bind {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}
    (ρ : BoundEnv (CVal α Φ) Δ) : {k : Nat} → (q : Fin k → Query Φ Δ) →
    (v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (q i).op)) →
    (∀ i, M.eval (q i).op ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ) = pure (v i)) →
    {body : Tm Empty Φ (n + k)} → {D : Ty α} → (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) →
      mrun M (bindDerivation q d) ρ = mrun M d (answerEnv ρ q v)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, q, v, hv, _, _, d => by
    let q' := fun i : Fin k => q i.castSucc
    let w := answerWeaken Δ q'
    let env := answerEnv ρ q' (fun i => v i.castSucc)
    have hx : mrun M (.op ((q (Fin.last k)).arg.rename w).derivation :
        Derivation Φ Γ₀ (answerCtx Δ q') _ _) env = pure (v (Fin.last k)) := by
      change (mrun M ((q (Fin.last k)).arg.rename w).derivation env >>=
        M.eval (q (Fin.last k)).op) = _
      rw [SumPayloadProofs.mrun_symbol (pe := pe), eval_rename, pull_answerEnv]
      erw [pure_bind]
      exact hv (Fin.last k)
    refine (mrun_bind ρ q' (fun i => v i.castSucc) (fun i => hv i.castSucc) _).trans ?_
    simp only [mrun, LocallyNameless.Derivation.denote] at hx ⊢
    rw [hx, pure_bind]
    rfl

/-- Congruence of binding the same queries. -/
theorem bind_congr : {k : Nat} → (q : Fin k → Query Φ Δ) → {body body' : Tm Empty Φ (n + k)} →
    {D : Ty α} → AbortEquiv pe Γ₀ (answerCtx Δ q) body body' D →
      AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q body') D
  | 0, _, _, _, _, h => h
  | k + 1, q, _, _, _, h => bind_congr (fun i : Fin k => q i.castSucc)
      (.let₁ (Refinement.refl (.op ((q (Fin.last k)).arg.rename
        (answerWeaken Δ (fun i : Fin k => q i.castSucc))).derivation :
          Derivation Φ Γ₀ _ _ _).toHasType) h)

end Answers

section Pins

/-- Pin each of finitely many keys to its answer. A later pin overrides an
earlier one at an equal key. -/
noncomputable def pinAll (dflt : Choice α Φ) : {k : Nat} → (f : Fin k → Φ) → (c : Fin k → Code Φ) →
    ((i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (f i))) → Choice α Φ
  | 0, _, _, _ => dflt
  | k + 1, f, c, v => pinChoice (pinAll dflt (fun i : Fin k => f i.castSucc)
      (fun i => c i.castSucc) (fun i => v i.castSucc)) (f (Fin.last k)) (c (Fin.last k))
      (v (Fin.last k))

omit [HasEff Φ ε] in
/-- Distinct keys receive their own answers. -/
theorem pinAll_spec (dflt : Choice α Φ) : {k : Nat} → (f : Fin k → Φ) → (c : Fin k → Code Φ) →
    (v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (f i))) →
    (∀ i j, f i = f j → c i = c j → i = j) → ∀ i, pinAll dflt f c v (f i) (c i) = some (v i)
  | 0, _, _, _, _, i => i.elim0
  | k + 1, f, c, v, hinj, i => by
    cases i using Fin.lastCases with
    | last => exact SumPayloadProofs.pinChoice_self _ _ _ _
    | cast i =>
      simp only [pinAll]
      rw [SumPayloadProofs.pinChoice_other]
      · exact pinAll_spec dflt (fun i : Fin k => f i.castSucc) (fun i => c i.castSucc)
          (fun i => v i.castSucc)
          (fun a b hf hc => Fin.castSucc_injective _ (hinj _ _ hf hc)) i
      · rintro ⟨hf, hc⟩
        exact absurd (hinj _ _ hf hc) (Fin.castSucc_ne_last i)

theorem pinAll_total {dflt : Choice α Φ} (htot : ∀ g, IsPure pe g → ∀ c, ∃ V, dflt g c = some V) :
    {k : Nat} → (f : Fin k → Φ) → (c : Fin k → Code Φ) →
    (v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (f i))) →
      ∀ g, IsPure pe g → ∀ x, ∃ V, pinAll dflt f c v g x = some V
  | 0, _, _, _ => htot
  | _ + 1, f, c, v => SumPayloadProofs.pinChoice_total
      (pinAll_total htot (fun i => f i.castSucc) (fun i => c i.castSucc) (fun i => v i.castSucc))
      _ _ _

end Pins

section Reflect

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- Product-calling terms agreeing in some choice model at every separated
environment are natively equal. -/
theorem branch_reflect_sep {m : Nat} {Γ : BoundCtx (Ty α) m} {t u : Tm Empty Φ m} {D : Ty α}
    (d : Derivation Φ Γ₀ Γ t D) (e : Derivation Φ Γ₀ Γ u D)
    (ht : ProdCalls (α := α) pe t) (hu : ProdCalls (α := α) pe u)
    (h : ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → ∃ ch : Choice α Φ,
      mrun (choiceModel pe ch) d ρ = mrun (choiceModel pe ch) e ρ) :
    AbortEquiv pe Γ₀ Γ t u D := by
  let : HasEff Φ RTag := restrictEff (α := α) pe
  have hres := ProdCallsProofs.restrict_isPure (α := α) (Φ := Φ) (pe := pe)
  refine ProdCallsProofs.abortEquiv_mono (p₁ := RTag.pure) (fun g hg => ((hres g).mp hg).1)
    (MixedProofs.abortEquiv_of_crun_separated (fun g hg => ((hres g).mp hg).2) d e
      (fun ρ hρ => ?_))
  obtain ⟨ch, hch⟩ := h ρ hρ
  rwa [SumPayloadProofs.mrun_choice (ch := ch) hres d ht,
    SumPayloadProofs.mrun_choice (ch := ch) hres e hu] at hch

/-- **Simultaneous pinning.** At an input where the bound queries have
pairwise distinct keys, one admissible choice answers them with any given
values, so validity equates the bodies at those answers. -/
theorem pinned_runs (hps : PureSum (α := α) (Φ := Φ) pe) {k : Nat}
    (q : Fin k → Query Φ Δ) (hpure : ∀ i, IsPure pe (q i).op)
    (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    {body body' : Tm Empty Φ (n + k)} {D : Ty α}
    {d : Derivation Φ Γ₀ (answerCtx Δ q) body D} {d' : Derivation Φ Γ₀ (answerCtx Δ q) body' D}
    (h : ValidAt pe (bindDerivation q d) (bindDerivation q d'))
    (ρ : BoundEnv (CVal α Φ) Δ)
    (hkeys : ∀ i j, (q i).op = (q j).op →
      encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ) =
        encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (q j).arg).eval ρ) → i = j)
    (v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (q i).op)) :
    ∃ ch : Choice α Φ, mrun (choiceModel pe ch) d (answerEnv ρ q v) =
      mrun (choiceModel pe ch) d' (answerEnv ρ q v) := by
  let c : Fin k → Code Φ := fun i => encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ)
  let ch := pinAll leftChoice (fun i => (q i).op) c v
  have hv : ∀ i, (choiceModel pe ch).eval (q i).op
      ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ) = pure (v i) :=
    fun i => SumPayloadProofs.eval_choice_sum (hpure i) (hT i) _
      (pinAll_spec leftChoice (fun i => (q i).op) c v hkeys i)
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel pe ch)
    (SumPayloadProofs.choice_pure (fun g hg _ =>
      pinAll_total (SumPayloadProofs.leftChoice_total hps) _ _ _ g hg)) h ρ
  rw [mrun_bind ρ q v hv d, mrun_bind ρ q v hv d'] at run
  exact ⟨ch, run⟩

/-- **Reflection for a list of distinct fixed queries.** Distinct fixed
declared-pure queries with non-product results, bound in the same order on
both sides and followed by product-calling bodies, are valid-equal only if
natively equal. Only separated inputs are used, where distinct queries have
distinct keys; inputs at which they alias are never assumed to separate
them. -/
theorem queries_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {k : Nat}
    (q : Fin k → Query Φ Δ) (hpure : ∀ i, IsPure pe (q i).op)
    (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op)) (hdist : Function.Injective q)
    {body body' : Tm Empty Φ (n + k)} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q) body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (bindDerivation q d) (bindDerivation q d')) :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q body') D := by
  refine bind_congr q (branch_reflect_sep d d' hb hb' (fun ρ' hsep => ?_))
  obtain ⟨ρ, v, rfl⟩ := answerEnv_surjective q ρ'
  have sepρ : Separated ρ := by
    have := MixedProofs.separated_pull _ (answerWeaken_injective q) hsep
    rwa [pull_answerEnv] at this
  exact pinned_runs hps q hpure hT h ρ
    (fun i j hf hc => hdist (query_eq_of_key (pe := pe) sepρ (q i) (q j) hf hc)) v

theorem queries_iff (hps : PureSum (α := α) (Φ := Φ) pe) {k : Nat}
    (q : Fin k → Query Φ Δ) (hpure : ∀ i, IsPure pe (q i).op)
    (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op)) (hdist : Function.Injective q)
    {body body' : Tm Empty Φ (n + k)} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q) body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q body') D ↔
      ValidAt pe (bindDerivation q d) (bindDerivation q d') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, queries_reflect hps q hpure hT hdist d d' hb hb'⟩

end Reflect

section Native

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

def swapRen (Δ : BoundCtx (Ty α) n) (A B : Ty α) :
    BoundCtx.Renaming ((Δ.snoc A).snoc B) ((Δ.snoc B).snoc A) :=
  ⟨swapTwo n, Fin.cases rfl (Fin.cases rfl (fun _ => rfl))⟩

def mergeRen (Δ : BoundCtx (Ty α) n) (A : Ty α) :
    BoundCtx.Renaming ((Δ.snoc A).snoc A) (Δ.snoc A) :=
  ⟨mergeTwo n, Fin.cases rfl (fun _ => rfl)⟩

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem lift_instantiate (a b : Tm Empty Φ n) :
    Tm.bsubst (Fin.cases a Tm.bv) (b.rename Fin.succ) = b := by
  rw [Tm.bsubst_rename]
  exact Tm.bsubst_id b

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Two nested instantiations as one substitution. -/
private theorem instantiate_two (k : Tm Empty Φ (n + 2)) (a b : Tm Empty Φ n) :
    Tm.instantiate (Tm.instantiate k (b.rename Fin.succ)) a =
      k.bsubst (Fin.cases b (Fin.cases a Tm.bv)) := by
  unfold Tm.instantiate
  rw [Tm.bsubst_comp]
  refine Tm.bsubst_congr (fun i => ?_) k
  cases i using Fin.cases with
  | zero => exact lift_instantiate a b
  | succ i => rfl

/-- Evaluate two pure bindings at once. -/
theorem let_let_beta {a b : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {A B D : Ty α}
    (pa : Pure pe a) (pb : Pure pe b) (ta : HasType Φ Γ₀ Δ a A) (tb : HasType Φ Γ₀ Δ b B)
    (tk : HasType Φ Γ₀ ((Δ.snoc A).snoc B) k D) :
    Equiv pe Γ₀ Δ (.let₁ a (.let₁ (b.rename Fin.succ) k))
      (k.bsubst (Fin.cases b (Fin.cases a Tm.bv))) D := by
  have tb' : HasType Φ Γ₀ (Δ.snoc A) (b.rename Fin.succ) B := tb.rename (BoundCtx.Renaming.succ Δ A)
  have inner := Equiv.letBeta (pb.rename Fin.succ) tb' tk
  have outer := Equiv.letBeta pa ta (tk.instantiate tb')
  rw [instantiate_two] at outer
  exact (Equiv.let₁ (.refl ta) inner).trans outer

/-- **Native interchange.** Two independent pure bindings commute. -/
theorem let_swap {a b : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {A B D : Ty α}
    (pa : Pure pe a) (pb : Pure pe b) (ta : HasType Φ Γ₀ Δ a A) (tb : HasType Φ Γ₀ Δ b B)
    (tk : HasType Φ Γ₀ ((Δ.snoc A).snoc B) k D) :
    Equiv pe Γ₀ Δ (.let₁ a (.let₁ (b.rename Fin.succ) k))
      (.let₁ b (.let₁ (a.rename Fin.succ) (k.rename (swapTwo n)))) D := by
  have left := let_let_beta pa pb ta tb tk
  have right : Equiv pe Γ₀ Δ (.let₁ b (.let₁ (a.rename Fin.succ) (k.rename (swapTwo n))))
      ((k.rename (swapTwo n)).bsubst (Fin.cases a (Fin.cases b Tm.bv))) D :=
    let_let_beta pb pa tb ta (tk.rename (swapRen Δ A B))
  have same : (k.rename (swapTwo n)).bsubst (Fin.cases a (Fin.cases b Tm.bv)) =
      k.bsubst (Fin.cases b (Fin.cases a Tm.bv)) := by
    rw [Tm.bsubst_rename]
    refine Tm.bsubst_congr (fun i => ?_) k
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [same] at right
  exact left.trans right.symm

/-- **Native sharing.** A repeated pure binding is the first one. -/
theorem let_dup {a : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {A D : Ty α}
    (pa : Pure pe a) (ta : HasType Φ Γ₀ Δ a A) (tk : HasType Φ Γ₀ ((Δ.snoc A).snoc A) k D) :
    Equiv pe Γ₀ Δ (.let₁ a (.let₁ (a.rename Fin.succ) k))
      (.let₁ a (k.rename (mergeTwo n))) D := by
  have left := let_let_beta pa pa ta ta tk
  have right : Equiv pe Γ₀ Δ (.let₁ a (k.rename (mergeTwo n)))
      (Tm.instantiate (k.rename (mergeTwo n)) a) D :=
    Equiv.letBeta pa ta (tk.rename (mergeRen Δ A))
  have same : Tm.instantiate (k.rename (mergeTwo n)) a =
      k.bsubst (Fin.cases a (Fin.cases a Tm.bv)) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_rename]
    refine Tm.bsubst_congr (fun i => ?_) k
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [same] at right
  exact left.trans right.symm

end Native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQueryProofs
