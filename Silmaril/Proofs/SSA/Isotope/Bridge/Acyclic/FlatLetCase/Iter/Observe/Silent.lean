module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms

/-! # Proofs: inlining rows into the entry -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType bsubst_pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

section Loop

variable {n exits : Nat} (B : Fin n → ITm Empty Φ 1)

/-- The loop continuation at depth `m + 1`. -/
def loopK (m : Nat) : ITm Empty Φ (m + 1) := .iter (.bv 0) (caseTree (m := m + 1) n B)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem rename_loopK {m k : Nat} (ρ : Fin (m + 1) → Fin (k + 1)) (h : ρ 0 = 0) :
    ITm.rename ρ (loopK B m) = loopK B k := by
  simp only [loopK, ITm.rename, h]
  rw [rename_caseTree n B (ITm.up ρ) rfl]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_loopK {m : Nat} : ITm.underBinder (loopK B m) = loopK B (m + 1) :=
  rename_loopK B _ rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_case_loop {m : Nat} :
    ITm.underBinder (.case (.bv 0) (.bv 0) (loopK B (m + 1)) : ITm Empty Φ (m + 1)) =
      (.case (.bv 0) (.bv 0) (loopK B (m + 2)) : ITm Empty Φ (m + 2)) := by
  simp only [ITm.underBinder, ITm.rename]
  rw [rename_loopK B _ rfl]
  rfl

variable {D : Fin exits → Ty α} {R : Fin n → Ty α}
  (hB : ∀ k, HasType Φ (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (B k)
    (flatTy R D))

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)

include hB in
omit [HasEff Φ ε] in
theorem loopK_hasType {m : Nat} {γ : BoundCtx (Ty α) m} : HasType Φ Γ₀ (γ.snoc S) (loopK B m) PB :=
  .iter .bv (caseTree_hasType n R B hB)

include hB in
/-- Push a binding out of the loop's entry case. -/
theorem case_let_loop {m : Nat} {γ : BoundCtx (Ty α) m} {A : Ty α} {a : ITm Empty Φ m} {X : ITm Empty Φ (m + 1)}
    (ha : HasType Φ Γ₀ γ a A) (hX : HasType Φ Γ₀ (γ.snoc A) X (flatTy R D)) :
    Equiv pe Γ₀ γ (.case (.let₁ a X) (.bv 0) (loopK B m))
      (.let₁ a (.case X (.bv 0) (loopK B (m + 1)))) PB := by
  have hK := loopK_hasType B hB (γ := γ)
  have hK₁ := loopK_hasType B hB (γ := γ.snoc A)
  have e₁ := Equiv.bindCase (pureEff := pe) (.let₁ ha hX) (.bv (ι := 0)) hK
  rw [show ITm.underBinder (.bv 0 : ITm Empty Φ (m + 1)) = .bv 0 from rfl, underBinder_loopK] at e₁
  have hc : HasType Φ Γ₀ (γ.snoc (flatTy R D)) (.case (.bv 0) (.bv 0) (loopK B (m + 1)) : ITm Empty Φ (m + 1)) PB :=
    .case .bv .bv (loopK_hasType B hB)
  have e₂ := Equiv.bindLet (pureEff := pe) ha hX hc
  rw [underBinder_case_loop] at e₂
  have e₃ := Equiv.bindCase (pureEff := pe) hX (.bv (ι := 0)) hK₁
  rw [show ITm.underBinder (.bv 0 : ITm Empty Φ (m + 2)) = .bv 0 from rfl, underBinder_loopK] at e₃
  exact e₁.trans (e₂.trans (.let₁ (.refl ha) e₃.symm))

include hB in
/-- Push a pair binding out of the loop's entry case. -/
theorem case_let₂_loop {m : Nat} {γ : BoundCtx (Ty α) m} {A A' : Ty α} {a : ITm Empty Φ m}
    {X : ITm Empty Φ (m + 2)} (ha : HasType Φ Γ₀ γ a (Silmaril.product A A'))
    (hX : HasType Φ Γ₀ ((γ.snoc A).snoc A') X (flatTy R D)) :
    Equiv pe Γ₀ γ (.case (.let₂ a X) (.bv 0) (loopK B m))
      (.let₂ a (.case X (.bv 0) (loopK B (m + 2)))) PB := by
  have hK := loopK_hasType B hB (γ := γ)
  have hK₂ := loopK_hasType B hB (γ := (γ.snoc A).snoc A')
  have e₁ := Equiv.bindCase (pureEff := pe) (.let₂ ha hX) (.bv (ι := 0)) hK
  rw [show ITm.underBinder (.bv 0 : ITm Empty Φ (m + 1)) = .bv 0 from rfl, underBinder_loopK] at e₁
  have hc : HasType Φ Γ₀ (γ.snoc (flatTy R D)) (.case (.bv 0) (.bv 0) (loopK B (m + 1)) : ITm Empty Φ (m + 1)) PB :=
    .case .bv .bv (loopK_hasType B hB)
  have e₂ := Equiv.bindLetPair (pureEff := pe) ha hX hc
  rw [underBinder_case_loop, underBinder_case_loop] at e₂
  have e₃ := Equiv.bindCase (pureEff := pe) hX (.bv (ι := 0)) hK₂
  rw [show ITm.underBinder (.bv 0 : ITm Empty Φ (m + 3)) = .bv 0 from rfl, underBinder_loopK] at e₃
  exact e₁.trans (e₂.trans (.let₂ (.refl ha) e₃.symm))

include hB in
/-- Distribute the loop's entry case over a case. -/
theorem case_case_loop {m : Nat} {γ : BoundCtx (Ty α) m} {A A' : Ty α} {e : ITm Empty Φ m}
    {l r : ITm Empty Φ (m + 1)} (he : HasType Φ Γ₀ γ e (Silmaril.coprod A A'))
    (hl : HasType Φ Γ₀ (γ.snoc A) l (flatTy R D)) (hr : HasType Φ Γ₀ (γ.snoc A') r (flatTy R D)) :
    Equiv pe Γ₀ γ (.case (.case e l r) (.bv 0) (loopK B m))
      (.case e (.case l (.bv 0) (loopK B (m + 1))) (.case r (.bv 0) (loopK B (m + 1)))) PB := by
  have e₁ := case_case (pe := pe) he hl hr (.bv (ι := 0)) (loopK_hasType B hB)
  rwa [show ITm.underBinder (.bv 0 : ITm Empty Φ (m + 1)) = .bv 0 from rfl, underBinder_loopK] at e₁

include hB in
/-- **One unfolding at a jump**: entering the loop at row `j` runs row `j` once. -/
theorem case_jump_loop {m : Nat} {γ : BoundCtx (Ty α) m} (j : Fin n) {v : ITm Empty Φ m}
    (hv : HasType Φ Γ₀ γ v (R j)) :
    Equiv pe Γ₀ γ (.case (.inr (Positional.Iter.inj j.val v)) (.bv 0) (loopK B m))
      (.case (.let₁ v (pl (.bv 0) (B j))) (.bv 0) (loopK B m)) PB := by
  have hx := inj_hasType n R j hv
  have hT := caseTree_hasType n R B hB (β := γ)
  have e₁ := Equiv.caseBetaR (pureEff := pe) (A := PB) hx (.bv (ι := 0)) (loopK_hasType B hB)
  have e₂ := Equiv.iterBind (pureEff := pe) hx hT
  rw [underBinder_caseTree] at e₂
  have e₃ := Equiv.fixpoint (pureEff := pe) hx hT
  rw [underBinder_caseTree, underBinder_caseTree] at e₃
  have e₄ := case_let_loop (pe := pe) B hB hx hT
  have e₅ := let_inj_caseTree (pe := pe) n R B hB j hv
  have e₆ : Equiv pe Γ₀ γ (.case (.let₁ (Positional.Iter.inj j.val v) (caseTree n B)) (.bv 0) (loopK B m))
      (.case (.let₁ v (pl (.bv 0) (B j))) (.bv 0) (loopK B m)) PB :=
    .case e₅ (.refl .bv) (.refl (loopK_hasType B hB))
  exact e₁.trans (e₂.symm.trans (e₃.trans (e₄.symm.trans e₆)))

end Loop

section Inline

variable {n exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} {g : FiniteCFG Φ n exits 0}

local notation "PB" => packedExitType (List.ofFn D)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem flatTm_newest {m : Nat} (K : Flat Φ (n + exits) 1) :
    flatTm (K.bsubst fun _ => (.bv 0 : LetCase.LocallyNameless.Tm Empty Φ (m + 1))) = pl (.bv 0) (flatTm K) := by
  rw [← flatTm_bsubst']
  rfl

/-- **Inlining row `j` at the entry's jumps** leaves the compiled loop
entry natively unchanged, at every depth. -/
theorem inlineRow_equiv (w : Witness g BoundCtx.nil R D) (j : Fin n) :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m}, Body Φ (append R D) γ f →
      Equiv pe Γ₀ γ (.case (flatTm f) (.bv 0) (loopK (fun k => flatTm (g.block k)) m))
        (.case (flatTm (Flat.inlineRow j (g.block j) f)) (.bv 0) (loopK (fun k => flatTm (g.block k)) m)) PB := by
  have hB := fun k => flatTm_hasType' (w.block k)
  intro m γ f wf
  induction wf with
  | @br k δ i a =>
    by_cases h : i.val = j.val
    · have hroute : flatTm (.br i a.1 : Flat Φ (n + exits) k) =
          .inr (Positional.Iter.inj j.val (Morphism.CaseIter.embed a.1)) := by
        simp [flatTm, routeTm, h]
      have hj : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (R j) := by
        have e : append R D i = R j := by
          rw [show i = Fin.castAdd exits j from Fin.ext h, SSA.FiniteSum.append_left]
        rw [← e]
        exact Morphism.CaseIter.embed_hasType a.2.toHasType
      simp only [Flat.inlineRow, h, ↓reduceIte]
      rw [hroute]
      show Equiv _ _ _ _ (.case (.let₁ _ (flatTm (Flat.bsubst _ (g.block j)))) _ _) _
      rw [flatTm_newest]
      exact case_jump_loop (pe := pe) _ hB j hj
    · simp only [Flat.inlineRow, h, ↓reduceIte]
      exact .refl (.case (flatTm_hasType' (Body.br (L := append R D) (γ := δ) i a)) .bv (loopK_hasType _ hB))
  | @let₁ k δ A a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) A := Morphism.CaseIter.embed_hasType a.2.toHasType
    have e₁ := case_let_loop (pe := pe) _ hB ha (flatTm_hasType' tail)
    have e₂ := case_let_loop (pe := pe) _ hB ha (flatTm_hasType' (Body.inlineRow (w.block j) tail))
    exact e₁.trans ((Equiv.let₁ (.refl ha) ih).trans e₂.symm)
  | @let₂ k δ A A' a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (Silmaril.product A A') :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have e₁ := case_let₂_loop (pe := pe) _ hB ha (flatTm_hasType' tail)
    have e₂ := case_let₂_loop (pe := pe) _ hB ha (flatTm_hasType' (Body.inlineRow (w.block j) tail))
    exact e₁.trans ((Equiv.let₂ (.refl ha) ih).trans e₂.symm)
  | @case k δ A A' e l r left right ihl ihr =>
    have he : HasType Φ Γ₀ δ (Morphism.CaseIter.embed e.1) (Silmaril.coprod A A') :=
      Morphism.CaseIter.embed_hasType e.2.toHasType
    have e₁ := case_case_loop (pe := pe) _ hB he (flatTm_hasType' left) (flatTm_hasType' right)
    have e₂ := case_case_loop (pe := pe) _ hB he (flatTm_hasType' (Body.inlineRow (w.block j) left))
      (flatTm_hasType' (Body.inlineRow (w.block j) right))
    exact e₁.trans ((Equiv.case (.refl he) ihl ihr).trans e₂.symm)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem graphTm_loopK (g : FiniteCFG Φ n exits 0) (R : Fin n → Ty α) :
    graphTm g R = .case (flatTm g.entry) (.bv 0) (loopK (fun k => flatTm (g.block k)) 0) := by
  simp only [graphTm, loopK]
  rw [dispatchG_caseTree n R (fun k => flatTm (g.block k)) (graphCode g R) (fun i h k => rfl) 1]

/-- **Inlining a row into the entry is a derivable equivalence.** -/
theorem inlineEntry_equiv (w : Witness g BoundCtx.nil R D) (j : Fin n) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.inlineEntry j) R) PB := by
  rw [graphTm_loopK, graphTm_loopK]
  exact inlineRow_equiv w j w.entry

theorem inlineEntries_equiv : ∀ {g : FiniteCFG Φ n exits 0} (_w : Witness g BoundCtx.nil R D) (js : List (Fin n)),
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm (g.inlineEntries js) R) PB
  | _, w, [] => .refl w.graphD.toHasType
  | _, w, j :: js => (inlineEntry_equiv w j).trans (inlineEntries_equiv (w.inlineEntry j) js)

end Inline

section Rank

variable {n exits : Nat}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem targets_bsubst : ∀ {m k : Nat} (σ : Fin m → LetCase.LocallyNameless.Tm Empty Φ k)
    (f : Flat Φ (n + exits) m), targets (f.bsubst σ) = targets f
  | _, _, _, .br _ _ => rfl
  | _, _, σ, .let₁ _ b => targets_bsubst _ b
  | _, _, σ, .let₂ _ b => targets_bsubst _ b
  | _, _, σ, .case _ l r => by simp only [Flat.bsubst, targets, targets_bsubst _ l, targets_bsubst _ r]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem targets_br_mem {m : Nat} {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ m} {t : Fin n}
    (h : t ∈ targets (.br i a : Flat Φ (n + exits) m)) : i.val = t.val := by
  simp only [targets] at h
  induction i using Fin.addCases with
  | left i => simp only [Fin.addCases_left, List.mem_singleton] at h; subst h; rfl
  | right i => simp at h

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Targets after entry inlining**: old targets other than `j`, or targets of `K`. -/
theorem targets_inlineRow (j : Fin n) (K : Flat Φ (n + exits) 1) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m) (t : Fin n), t ∈ targets (Flat.inlineRow j K f) →
      (t ∈ targets f ∧ t ≠ j) ∨ t ∈ targets K
  | _, .br i a, t, h => by
    by_cases hi : i.val = j.val
    · simp only [Flat.inlineRow, hi, ↓reduceIte, targets, targets_bsubst] at h
      exact .inr h
    · simp only [Flat.inlineRow, hi, ↓reduceIte] at h
      refine .inl ⟨h, fun e => hi ?_⟩
      rw [targets_br_mem h, e]
  | _, .let₁ _ b, t, h => targets_inlineRow j K b t h
  | _, .let₂ _ b, t, h => targets_inlineRow j K b t h
  | _, .case _ l r, t, h => by
    simp only [Flat.inlineRow, targets, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases targets_inlineRow j K l t h with ⟨h₁, h₂⟩ | h₁
      · exact .inl ⟨.inl h₁, h₂⟩
      · exact .inr h₁
    · rcases targets_inlineRow j K r t h with ⟨h₁, h₂⟩ | h₁
      · exact .inl ⟨.inr h₁, h₂⟩
      · exact .inr h₁

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- The invariant of ranked entry inlining. -/
theorem inlineEntries_noSilent_aux {g : FiniteCFG Φ n exits 0} {r : Fin n → Nat} (hr : SilentRank g r) :
    ∀ (L : List (Fin n)), RanksDown r L → (∀ j ∈ L, Silent g j) →
      (∀ s, Silent g s → s ∉ L → ∀ t ∈ L, r t < r s) →
      ∀ (e : Flat Φ (n + exits) 0), (∀ t ∈ targets e, Silent g t → t ∈ L) →
        ∀ t ∈ targets ((⟨e, g.block⟩ : FiniteCFG Φ n exits 0).inlineEntries L).entry, ¬ Silent g t
  | [], _, _, _, e, he, t, ht, hs => by simpa using he t ht hs
  | j :: L, hd, hsil, hproc, e, he, t, ht, hs => by
    have hd' : RanksDown r L := (List.pairwise_cons.mp hd).2
    have hjL : ∀ t ∈ L, r t < r j := (List.pairwise_cons.mp hd).1
    refine inlineEntries_noSilent_aux hr L hd' (fun x hx => hsil x (List.mem_cons_of_mem _ hx))
      (fun s hs hsL t htL => ?_) (Flat.inlineRow j (g.block j) e) (fun t ht hs => ?_) t ht hs
    · by_cases hsj : s = j
      · subst hsj
        exact hjL t htL
      · exact hproc s hs (by simp [hsj, hsL]) t (List.mem_cons_of_mem _ htL)
    · rcases targets_inlineRow j (g.block j) e t ht with ⟨h₁, h₂⟩ | h₁
      · simpa [h₂] using he t h₁ hs
      · have hrt := hr j (hsil j (by simp)) t h₁ hs
        by_cases htL : t ∈ j :: L
        · simp only [List.mem_cons] at htL
          rcases htL with rfl | htL
          · exact absurd hrt (lt_irrefl _)
          · exact htL
        · exact absurd (hproc t hs htL j (by simp)) (not_lt.mpr hrt.le)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Ranked inlining clears silent targets from the entry.** Inline every
silent row once, in strictly decreasing rank. Then the entry jumps to no
silent row. -/
theorem inlineEntries_noSilent {g : FiniteCFG Φ n exits 0} {r : Fin n → Nat} (hr : SilentRank g r)
    (L : List (Fin n)) (hd : RanksDown r L) (hsil : ∀ j ∈ L, Silent g j) (hall : ∀ s, Silent g s → s ∈ L) :
    ∀ t ∈ targets (g.inlineEntries L).entry, ¬ Silent g t :=
  inlineEntries_noSilent_aux hr L hd hsil (fun s hs hsL => absurd (hall s hs) hsL) g.entry
    (fun t _ hs => hall t hs)

end Rank

section Embed

variable {n n₂ exits : Nat} {D : Fin exits → Ty α} {R : Fin n → Ty α} {R₂ : Fin n₂ → Ty α}
  {g : FiniteCFG Φ n exits 0} {g₂ : FiniteCFG Φ n₂ exits 0}

local notation "PB" => packedExitType (List.ofFn D)
local notation "S" => packedExitType (List.ofFn R)
local notation "S₂" => packedExitType (List.ofFn R₂)

/-- The uniformity square of a row embedding, at any context. -/
theorem embed_square (σ : Fin n → Fin n₂) (hσ : ∀ k, R₂ (σ k) = R k) (w : Witness g BoundCtx.nil R D)
    (w₂ : Witness g₂ BoundCtx.nil R₂ D) (hblock : ∀ k, g₂.block (σ k) = (g.block k).reindex σ)
    {m : Nat} {β : BoundCtx (Ty α) m} :
    Equiv pe Γ₀ (β.snoc S)
      (.case (caseTree (m := m) n fun k => flatTm (g.block k)) (.inl (.bv 0))
        (.inr (ITm.underBinder (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0)))))
      (ITm.instantiate (ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)))
        (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0))) (flatTy R₂ D) := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB₂ := fun k => flatTm_hasType' (w₂.block k)
  have hb := caseTree_hasType (β := β) n R _ hB
  have hb₂₀ := caseTree_hasType (β := BoundCtx.nil) (m := 0) n₂ R₂ _ hB₂
  have hBh : ∀ k, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Positional.Iter.inj (σ k).val (.bv 0)) S₂ :=
    fun k => inj_hasType n₂ R₂ (σ k) (by rw [hσ]; exact .bv)
  have hh : HasType Φ Γ₀ (β.snoc S) (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0)) S₂ :=
    caseTree_hasType n R _ hBh
  have hp : Pure pe (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0 : ITm Empty Φ 1)) :=
    permTm_pure n _
  have hl : HasType Φ Γ₀ ((β.snoc S).snoc PB) (.inl (.bv 0) : ITm Empty Φ (m + 2)) (flatTy R₂ D) := .inl .bv
  have hr : HasType Φ Γ₀ ((β.snoc S).snoc S)
      (.inr (ITm.underBinder (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0))))
      (flatTy R₂ D) := .inr hh.underBinder
  have eL₁ := Equiv.bindCase (pureEff := pe) hb hl hr
  have hpost : (ITm.case (.bv 0) (ITm.underBinder (.inl (.bv 0) : ITm Empty Φ (m + 2)))
      (ITm.underBinder (.inr (ITm.underBinder
        (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0 : ITm Empty Φ 1))))) :
        ITm Empty Φ (m + 2)) = pl (.bv 0) (postMap (Φ := Φ) σ) := by
    rw [pl_postMap]
    show ITm.case _ _ (.inr (ITm.underBinder (ITm.underBinder (caseTree n _)))) = _
    rw [underBinder_caseTree, underBinder_caseTree]
    rfl
  rw [hpost] at eL₁
  have eL₂ := let_caseTree (pe := pe) (postMap_hasType σ R R₂ hσ) n R _ hB (β := β)
  have eL₃ := caseTree_congr (pe := pe) (β := β) n R _ _
    (fun k => reindex_equiv (pe := pe) σ R R₂ hσ (w.block k))
  have hub : ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)) =
      pl (.bv 0 : ITm Empty Φ (m + 2)) (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)) := by
    rw [underBinder_caseTree, pl_caseTree]
  have eR₁ := Equiv.letBeta (pureEff := pe) hp hh (pl_hasType (.bv (ι := 0)) hb₂₀)
  have hinst : ITm.instantiate (pl (.bv 0 : ITm Empty Φ (m + 2))
      (caseTree (m := 0) n₂ fun k => flatTm (g₂.block k)))
      (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0 : ITm Empty Φ 1)) =
      ITm.instantiate (ITm.underBinder (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)))
        (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0 : ITm Empty Φ 1)) := by rw [hub]
  rw [hinst] at eR₁
  have eR₂ := let_caseTree (pe := pe) hb₂₀ n R _ hBh (β := β)
  have eR₃ := caseTree_congr (pe := pe) (β := β) n R _
    (fun k => flatTm ((g.block k).reindex σ)) (fun k => by
      have e₁ := let_inj_caseTree (pe := pe) n₂ R₂ _ hB₂ (σ k)
        (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (v := .bv 0) (by rw [hσ]; exact .bv)
      rw [← pl_caseTree (m := 1)] at e₁
      have hbk : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)).snoc (R k))
          (pl (.bv 0) (flatTm (g₂.block (σ k)))) (flatTy R₂ D) := by
        have hk := hB₂ (σ k)
        rw [hσ] at hk
        exact pl_hasType .bv hk
      have e₂ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0)) hbk
      have hi₂ : ITm.instantiate (pl (.bv 0 : ITm Empty Φ 2) (flatTm (g₂.block (σ k)))) (.bv 0) =
          flatTm ((g.block k).reindex σ) := by
        simp only [ITm.instantiate, bsubst_pl]
        rw [show (ITm.bsubst (Fin.cases (.bv 0) fun i => .bv i) (.bv 0 : ITm Empty Φ 2) : ITm Empty Φ 1) = .bv 0 from rfl,
          LetIter.LocallyNameless.Regroup.pl_bv_zero, hblock]
      rw [hi₂] at e₂
      exact e₁.trans e₂)
  exact eL₁.trans (eL₂.trans (eL₃.trans (eR₃.symm.trans (eR₂.symm.trans eR₁))))

/-- **Adding rows that the graph never reaches is a derivable equivalence.**
`g` embeds into `g₂` along `σ`: row `σ k` of `g₂` is row `k` of `g`, its
jumps reindexed, and so is the entry. Other rows of `g₂` are arbitrary.
Uniformity runs along the state map `injTm σ`. -/
theorem embed_equiv (σ : Fin n → Fin n₂) (hσ : ∀ k, R₂ (σ k) = R k) (w : Witness g BoundCtx.nil R D)
    (w₂ : Witness g₂ BoundCtx.nil R₂ D) (hblock : ∀ k, g₂.block (σ k) = (g.block k).reindex σ)
    (hentry : g₂.entry = g.entry.reindex σ) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R) (graphTm g₂ R₂) PB := by
  have hB := fun k => flatTm_hasType' (w.block k)
  have hB₂ := fun k => flatTm_hasType' (w₂.block k)
  have hF := flatTm_hasType' w.entry
  have hBh : ∀ k, HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Positional.Iter.inj (σ k).val (.bv 0)) S₂ :=
    fun k => inj_hasType n₂ R₂ (σ k) (by rw [hσ]; exact .bv)
  have hH : ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (β.snoc S) (caseTree (m := m) n fun k => Positional.Iter.inj (σ k).val (.bv 0)) S₂ :=
    caseTree_hasType n R _ hBh
  have hC₂ : ∀ {m : Nat} {β : BoundCtx (Ty α) m},
      HasType Φ Γ₀ (β.snoc S₂) (caseTree (m := m) n₂ fun k => flatTm (g₂.block k)) (flatTy R₂ D) :=
    caseTree_hasType n₂ R₂ _ hB₂
  -- the small side
  have U := Equiv.uniformity (pureEff := pe) (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S)
    (.bv (ι := 0)) hH (permTm_pure n _) (caseTree_hasType n R _ hB) hC₂
    (embed_square (pe := pe) σ hσ w w₂ hblock (m := 1))
  have eβ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 1)) (.bv (ι := 0))
    (hH (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc S))
  rw [show ITm.instantiate (caseTree (m := 1) n fun k => Positional.Iter.inj (σ k).val (.bv 0 : ITm Empty Φ 1))
      (.bv 0) = caseTree (m := 0) n fun k => Positional.Iter.inj (σ k).val (.bv 0 : ITm Empty Φ 1) from
      bsubst_caseTree n _ _ rfl] at eβ
  have eS : Equiv pe Γ₀ BoundCtx.nil (graphTm g R)
      (.case (flatTm g.entry) (.bv 0) (.iter (caseTree (m := 0) n fun k => Positional.Iter.inj (σ k).val (.bv 0))
        (caseTree (m := 1) n₂ fun k => flatTm (g₂.block k)))) PB := by
    rw [graphTm_loopK]
    exact .case (.refl hF) (.refl .bv) (U.trans (.iter eβ (.refl hC₂)))
  have eB := Equiv.bindCase (pureEff := pe) hF (.bv (ι := 0)) (.iter hH hC₂)
  have hu : ITm.underBinder (.iter (caseTree (m := 0) n fun k => Positional.Iter.inj (σ k).val (.bv 0))
      (caseTree (m := 1) n₂ fun k => flatTm (g₂.block k)) : ITm Empty Φ 1) =
      .iter (caseTree (m := 1) n fun k => Positional.Iter.inj (σ k).val (.bv 0))
        (caseTree (m := 2) n₂ fun k => flatTm (g₂.block k)) := by
    simp only [ITm.underBinder, ITm.rename]
    rw [rename_caseTree n _ _ rfl, rename_caseTree n₂ _ _ rfl]
  rw [show ITm.underBinder (.bv 0 : ITm Empty Φ 1) = .bv 0 from rfl, hu] at eB
  -- the big side
  have eE := reindex_equiv (pe := pe) σ R R₂ hσ w.entry
  rw [← hentry] at eE
  have e₁ : Equiv pe Γ₀ BoundCtx.nil (graphTm g₂ R₂)
      (.case (.let₁ (flatTm g.entry) (pl (.bv 0) (postMap (Φ := Φ) σ))) (.bv 0)
        (loopK (fun k => flatTm (g₂.block k)) 0)) PB := by
    rw [graphTm_loopK]
    exact .case eE.symm (.refl .bv) (.refl (loopK_hasType _ hB₂))
  have e₂ := case_let_loop (pe := pe) _ hB₂ hF (pl_hasType
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0) (flatTy R D))
    (postMap_hasType (D := D) σ R R₂ hσ))
  rw [pl_postMap] at e₂ e₁
  have e₃ := case_case_loop (pe := pe) _ hB₂ (A := PB) (A' := S)
    (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)) (.bv 0) (flatTy R D))
    (.inl (.bv (ι := 0)) : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)).snoc PB)
      (.inl (.bv 0)) (flatTy R₂ D))
    (.inr (hH (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D))))
  have e₄ : Equiv pe Γ₀ ((BoundCtx.nil.snoc (flatTy R D)).snoc PB)
      (.case (.inl (.bv 0)) (.bv 0) (loopK (fun k => flatTm (g₂.block k)) 2)) (.bv 0) PB :=
    (Equiv.caseBetaL (.bv (ι := 0)) .bv (loopK_hasType _ hB₂)).trans (Equiv.letEta .bv)
  have e₅ : Equiv pe Γ₀ ((BoundCtx.nil.snoc (flatTy R D)).snoc S)
      (.case (.inr (caseTree (m := 1) n fun k => Positional.Iter.inj (σ k).val (.bv 0))) (.bv 0)
        (loopK (fun k => flatTm (g₂.block k)) 2))
      (.iter (caseTree (m := 1) n fun k => Positional.Iter.inj (σ k).val (.bv 0))
        (caseTree (m := 2) n₂ fun k => flatTm (g₂.block k))) PB := by
    have c₁ := Equiv.caseBetaR (pureEff := pe) (A := PB) hH
      (.bv (ι := 0) : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)).snoc S).snoc PB)
        (.bv 0) PB) (loopK_hasType _ hB₂)
    have c₂ := Equiv.iterBind (pureEff := pe) (hH (β := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (flatTy R D)))
      (hC₂ (m := 2))
    rw [underBinder_caseTree] at c₂
    unfold loopK at c₁
    exact c₁.trans c₂.symm
  exact eS.trans (eB.trans ((Equiv.let₁ (.refl hF) (Equiv.case (.refl .bv) e₄ e₅).symm).trans
    ((Equiv.let₁ (.refl hF) e₃.symm).trans (e₂.symm.trans e₁.symm))))

end Embed

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
