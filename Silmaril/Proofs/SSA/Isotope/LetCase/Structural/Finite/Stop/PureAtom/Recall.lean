module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase

/-! # Recalling a pure key after a request

Under `case e of inl x ⇒ …`, a later test of the same pure key `e`,
weakened across the reply binder of an intervening request, is natively its
`inl` branch. The branch reuses the payload `x` through a typed contraction.
The request, its argument, the dropped `inr` branch and the outer `inr`
branch are untouched. The `inr` case is symmetric.

The equality is stated for the enclosing case, the path-closing context
that binds the key. It is not a statement about the open leaf.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RecallProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open TreePruneProofs (contract instantiate_contract)
open DeepSegProofs (Lawful)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Term

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {f g : Φ} {A B C : Ty α}

/-- The request with the later test reading a hole slot. -/
private noncomputable def holeReq (g : Φ) (a : Tm Empty Φ (n + 1)) (X : Fin (n + 3) → Fin (n + 4))
    (t u : Tm Empty Φ (n + 3)) : Tm Empty Φ (n + 2) :=
  .let₁ (.op g (a.rename Fin.succ)) (.case (.bv 1) (t.rename X) (u.rename X))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem holeReq_inst (g : Φ) (a : Tm Empty Φ (n + 1)) {X : Fin (n + 3) → Fin (n + 4)}
    (hX0 : X 0 = 0) (hX1 : X 1 = 1) (hXs : ∀ j : Fin (n + 1), X j.succ.succ = j.succ.succ.succ)
    (t u : Tm Empty Φ (n + 3)) (z : Tm Empty Φ (n + 1)) :
    Tm.instantiate (holeReq g a X t u) z = .let₁ (.op g a) (.case z.lift t u) := by
  have hsub : ∀ s : Tm Empty Φ (n + 3),
      Tm.bsubst (Tm.upSub (Tm.upSub (Fin.cases z Tm.bv))) (s.rename X) = s := by
    intro s
    rw [Tm.bsubst_rename]
    refine (Tm.bsubst_congr (fun i => ?_) s).trans (Tm.bsubst_id s)
    show Tm.upSub (Tm.upSub (Fin.cases z Tm.bv)) (X i) = Tm.bv i
    cases i using Fin.cases with
    | zero => rw [hX0]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [show (Fin.succ (0 : Fin (n + 2))) = 1 from rfl, hX1]; rfl
      | succ j => rw [hXs j]; rfl
  have ha : Tm.bsubst (Fin.cases z Tm.bv) (a.rename Fin.succ) = a := by
    rw [Tm.bsubst_rename]
    exact (Tm.bsubst_congr (fun _ => rfl) a).trans (Tm.bsubst_id a)
  unfold holeReq Tm.instantiate
  simp only [Tm.bsubst_let₁, Tm.bsubst_op, Tm.bsubst_case, Tm.bsubst_bv, ha, hsub]
  rfl

/-- **A recalled key after a request, on the `inl` side.** -/
theorem recall_left (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (a : Symbol (Γ.snoc A) (instrSrc (τ := Ty α) g))
    {t u : Tm Empty Φ (n + 3)} {v : Tm Empty Φ (n + 1)}
    (tt : HasType Φ Γ₀ (((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)).snoc A) t C)
    (tu : HasType Φ Γ₀ (((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)).snoc B) u C)
    (tv : HasType Φ Γ₀ (Γ.snoc B) v C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) (.let₁ (.op g a.term)
        (.case (.op f ((arg.term.rename Fin.succ).rename Fin.succ)) t u)) v)
      (.case (.op f arg.term) (.let₁ (.op g a.term) (t.rename (contract (Γ := (Γ.snoc A).snoc (instrTrg (τ := Ty α) g)) (X := A) 1 rfl).toFun)) v) C := by
  let R := instrTrg (τ := Ty α) g
  let W := BoundCtx.Renaming.succ (Γ.snoc A) (.coprod A B)
  let XA := (W.up R).up A
  let XB := (W.up R).up B
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have ta : HasType Φ Γ₀ (Γ.snoc A) (.op g a.term) R :=
    (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ _ _ _).toHasType
  have tL : HasType Φ Γ₀ ((Γ.snoc A).snoc (.coprod A B)) (holeReq g a.term XA.toFun t u) C :=
    .let₁ (ta.rename W) (.case .bv (tt.rename XA) (tu.rename XB))
  have C1 := AdaptiveMixedProofs.collapse_hole_left pe' te tL tv
  rw [holeReq_inst g a.term (X := XA.toFun) rfl rfl (fun _ => rfl) t u,
    holeReq_inst g a.term (X := XA.toFun) rfl rfl (fun _ => rfl) t u] at C1
  refine C1.trans (Equiv.case (.refl te) (Equiv.let₁ (.refl ta) ?_) (.refl tv))
  have tj : HasType Φ Γ₀ ((Γ.snoc A).snoc R) (.bv 1) A := .bv
  rw [← instantiate_contract t 1 rfl]
  exact (Equiv.caseBetaL tj tt tu).trans (Equiv.letBeta .bv tj tt)

/-- **A recalled key after a request, on the `inr` side.** -/
theorem recall_right (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (a : Symbol (Γ.snoc B) (instrSrc (τ := Ty α) g))
    {t u : Tm Empty Φ (n + 3)} {l : Tm Empty Φ (n + 1)}
    (tl : HasType Φ Γ₀ (Γ.snoc A) l C)
    (tt : HasType Φ Γ₀ (((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)).snoc A) t C)
    (tu : HasType Φ Γ₀ (((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)).snoc B) u C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) l (.let₁ (.op g a.term)
        (.case (.op f ((arg.term.rename Fin.succ).rename Fin.succ)) t u)))
      (.case (.op f arg.term) l (.let₁ (.op g a.term)
        (u.rename (contract (Γ := (Γ.snoc B).snoc (instrTrg (τ := Ty α) g)) (X := B) 1 rfl).toFun)))
      C := by
  let R := instrTrg (τ := Ty α) g
  let W := BoundCtx.Renaming.succ (Γ.snoc B) (.coprod A B)
  let XA := (W.up R).up A
  let XB := (W.up R).up B
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have ta : HasType Φ Γ₀ (Γ.snoc B) (.op g a.term) R :=
    (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ _ _ _).toHasType
  have tL : HasType Φ Γ₀ ((Γ.snoc B).snoc (.coprod A B)) (holeReq g a.term XA.toFun t u) C :=
    .let₁ (ta.rename W) (.case .bv (tt.rename XA) (tu.rename XB))
  have C1 := AdaptiveMixedProofs.collapse_hole_right pe' te tl tL
  rw [holeReq_inst g a.term (X := XA.toFun) rfl rfl (fun _ => rfl) t u,
    holeReq_inst g a.term (X := XA.toFun) rfl rfl (fun _ => rfl) t u] at C1
  refine C1.trans (Equiv.case (.refl te) (.refl tl) (Equiv.let₁ (.refl ta) ?_))
  have tj : HasType Φ Γ₀ ((Γ.snoc B).snoc R) (.bv 1) B := .bv
  rw [← instantiate_contract u 1 rfl]
  exact (Equiv.caseBetaR tj tt tu).trans (Equiv.letBeta .bv tj tu)

end Term

section Step

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {f g : Φ} {A B C : Ty α} {K : LeafKit Φ C}
  {KO : {m : Nat} → {Δ : BoundCtx (Ty α) (m + 1)} → Query Φ Δ → Prop}

omit [HasEff Φ ε] in
private theorem key_term {X R : Ty α} (arg : Symbol Γ (instrSrc (τ := Ty α) f)) :
    ((((arg.rename (BoundCtx.Renaming.succ Γ X)).rename
        (BoundCtx.Renaming.succ (Γ.snoc X) R)).rename
          (BoundCtx.Renaming.id ((Γ.snoc X).snoc R))).term : Tm Empty Φ (n + 2)) =
      (arg.term.rename Fin.succ).rename Fin.succ := by
  rw [TwoSegProofs.symbol_rename_id, Symbol.rename_term, Symbol.rename_term]
  rfl

/-- **A request step recalls a key of the enclosing case, `inl` side.** Its
next segment starts by testing the key again, weakened across the reply.
It is natively the step whose next segment is the kept `inl` subtree, its
residuals renamed by the contraction onto the earlier payload. -/
theorem step_recall_left (hK : Lawful K) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Γ (instrSrc (τ := Ty α) f))
    (a : Symbol (Γ.snoc A) (instrSrc (τ := Ty α) g))
    (l : TestTree Φ ((Γ.snoc A).snoc (instrTrg (τ := Ty α) g))
      (((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)).snoc A))
    (r : TestTree Φ ((Γ.snoc A).snoc (instrTrg (τ := Ty α) g))
      (((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)).snoc B))
    (Fl : l.LFill K) (Fr : r.LFill K) {v : Tm Empty Φ (n + 1)} (tv : HasType Φ Γ₀ (Γ.snoc B) v C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) ((stepKit pe KO K).term ⟨g, a,
        .node ⟨f, (arg.rename (BoundCtx.Renaming.succ Γ A)).rename
          (BoundCtx.Renaming.succ (Γ.snoc A) (instrTrg (τ := Ty α) g))⟩ htrg l r, (Fl, Fr)⟩) v)
      (.case (.op f arg.term) ((stepKit pe KO K).term ⟨g, a,
        l.mapKeys (BoundCtx.Renaming.id _),
        l.mapLF K (BoundCtx.Renaming.id _) (contract (Γ := (Γ.snoc A).snoc (instrTrg (τ := Ty α) g))
          (X := A) 1 rfl) Fl⟩) v) C := by
  let Δ₂ := (Γ.snoc A).snoc (instrTrg (τ := Ty α) g)
  have hm := DeepSegProofs.mapLF_term K hK (BoundCtx.Renaming.id Δ₂) l
    ((BoundCtx.Renaming.id Δ₂).comp (BoundCtx.Renaming.succ Δ₂ A)) (BoundCtx.Renaming.id Δ₂)
    (contract (Γ := Δ₂) (X := A) 1 rfl) (fun _ => rfl) Fl
  change Equiv pe Γ₀ Γ (.case _ (.let₁ (.op g a.term) (.case (.op f
      ((((arg.rename (BoundCtx.Renaming.succ Γ A)).rename (BoundCtx.Renaming.succ (Γ.snoc A) _)).rename
        (BoundCtx.Renaming.id Δ₂)).term))
      (l.term ((BoundCtx.Renaming.id Δ₂).comp (BoundCtx.Renaming.succ Δ₂ A)) (l.toFillL K Fl))
      (r.term ((BoundCtx.Renaming.id Δ₂).comp (BoundCtx.Renaming.succ Δ₂ B)) (r.toFillL K Fr)))) v)
    (.case _ (.let₁ (.op g a.term) ((l.mapKeys (BoundCtx.Renaming.id Δ₂)).term (BoundCtx.Renaming.id Δ₂)
      ((l.mapKeys (BoundCtx.Renaming.id Δ₂)).toFillL K
        (l.mapLF K (BoundCtx.Renaming.id Δ₂) (contract (Γ := Δ₂) (X := A) 1 rfl) Fl)))) v) C
  rw [hm, key_term]
  exact recall_left hf htrg arg a (l.derivation _ (l.toFillL K Fl)).toHasType
    (r.derivation _ (r.toFillL K Fr)).toHasType tv

/-- **A request step recalls a key of the enclosing case, `inr` side.** -/
theorem step_recall_right (hK : Lawful K) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Γ (instrSrc (τ := Ty α) f))
    (a : Symbol (Γ.snoc B) (instrSrc (τ := Ty α) g))
    (l : TestTree Φ ((Γ.snoc B).snoc (instrTrg (τ := Ty α) g))
      (((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)).snoc A))
    (r : TestTree Φ ((Γ.snoc B).snoc (instrTrg (τ := Ty α) g))
      (((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)).snoc B))
    (Fl : l.LFill K) (Fr : r.LFill K) {w : Tm Empty Φ (n + 1)} (tw : HasType Φ Γ₀ (Γ.snoc A) w C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) w ((stepKit pe KO K).term ⟨g, a,
        .node ⟨f, (arg.rename (BoundCtx.Renaming.succ Γ B)).rename
          (BoundCtx.Renaming.succ (Γ.snoc B) (instrTrg (τ := Ty α) g))⟩ htrg l r, (Fl, Fr)⟩))
      (.case (.op f arg.term) w ((stepKit pe KO K).term ⟨g, a,
        r.mapKeys (BoundCtx.Renaming.id _),
        r.mapLF K (BoundCtx.Renaming.id _) (contract (Γ := (Γ.snoc B).snoc (instrTrg (τ := Ty α) g))
          (X := B) 1 rfl) Fr⟩)) C := by
  let Δ₂ := (Γ.snoc B).snoc (instrTrg (τ := Ty α) g)
  have hm := DeepSegProofs.mapLF_term K hK (BoundCtx.Renaming.id Δ₂) r
    ((BoundCtx.Renaming.id Δ₂).comp (BoundCtx.Renaming.succ Δ₂ B)) (BoundCtx.Renaming.id Δ₂)
    (contract (Γ := Δ₂) (X := B) 1 rfl) (fun _ => rfl) Fr
  change Equiv pe Γ₀ Γ (.case _ w (.let₁ (.op g a.term) (.case (.op f
      ((((arg.rename (BoundCtx.Renaming.succ Γ B)).rename (BoundCtx.Renaming.succ (Γ.snoc B) _)).rename
        (BoundCtx.Renaming.id Δ₂)).term))
      (l.term ((BoundCtx.Renaming.id Δ₂).comp (BoundCtx.Renaming.succ Δ₂ A)) (l.toFillL K Fl))
      (r.term ((BoundCtx.Renaming.id Δ₂).comp (BoundCtx.Renaming.succ Δ₂ B)) (r.toFillL K Fr)))))
    (.case _ w (.let₁ (.op g a.term) ((r.mapKeys (BoundCtx.Renaming.id Δ₂)).term (BoundCtx.Renaming.id Δ₂)
      ((r.mapKeys (BoundCtx.Renaming.id Δ₂)).toFillL K
        (r.mapLF K (BoundCtx.Renaming.id Δ₂) (contract (Γ := Δ₂) (X := B) 1 rfl) Fr))))) C
  rw [hm, key_term]
  exact recall_right hf htrg arg a tw (l.derivation _ (l.toFillL K Fl)).toHasType
    (r.derivation _ (r.toFillL K Fr)).toHasType

/-- The specialized step stays `ok`: the kept subtree's tests and keys are
among the original ones, and its residuals are renamed lawfully. -/
theorem step_recall_ok_left (hK : Lawful K) {Γ' : BoundCtx (Ty α) n} (g : Φ)
    (a : Symbol Γ' (instrSrc (τ := Ty α) g)) (k : Query Φ (Γ'.snoc (instrTrg (τ := Ty α) g)))
    (htrg : instrTrg (τ := Ty α) k.op = .coprod A B)
    (l : TestTree Φ (Γ'.snoc (instrTrg (τ := Ty α) g)) ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc A))
    (r : TestTree Φ (Γ'.snoc (instrTrg (τ := Ty α) g)) ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc B))
    (Fl : l.LFill K) (Fr : r.LFill K)
    (V : BoundCtx.Renaming ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc A) (Γ'.snoc (instrTrg (τ := Ty α) g)))
    (h : (stepKit pe KO K).ok (⟨g, a, .node k htrg l r, (Fl, Fr)⟩ : ReqStep K Γ')) :
    (stepKit pe KO K).ok
      (⟨g, a, l.mapKeys (BoundCtx.Renaming.id _), l.mapLF K (BoundCtx.Renaming.id _) V Fl⟩ :
        ReqStep K Γ') := by
  refine ⟨h.1, DeepSegProofs.mapKeys_pure _ l h.2.1.2.1, fun q hq => ?_,
    DeepSegProofs.mapLF_ok K hK _ l V Fl h.2.2.2.1⟩
  change q ∈ (l.mapKeys (BoundCtx.Renaming.id _)).keys at hq
  rw [DeepSegProofs.mapKeys_keys] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [TwoSegProofs.query_rename_id]
  exact h.2.2.1 q₀ (List.mem_cons_of_mem _ (List.mem_append_left _ hq₀))

theorem step_recall_ok_right (hK : Lawful K) {Γ' : BoundCtx (Ty α) n} (g : Φ)
    (a : Symbol Γ' (instrSrc (τ := Ty α) g)) (k : Query Φ (Γ'.snoc (instrTrg (τ := Ty α) g)))
    (htrg : instrTrg (τ := Ty α) k.op = .coprod A B)
    (l : TestTree Φ (Γ'.snoc (instrTrg (τ := Ty α) g)) ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc A))
    (r : TestTree Φ (Γ'.snoc (instrTrg (τ := Ty α) g)) ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc B))
    (Fl : l.LFill K) (Fr : r.LFill K)
    (V : BoundCtx.Renaming ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc B) (Γ'.snoc (instrTrg (τ := Ty α) g)))
    (h : (stepKit pe KO K).ok (⟨g, a, .node k htrg l r, (Fl, Fr)⟩ : ReqStep K Γ')) :
    (stepKit pe KO K).ok
      (⟨g, a, r.mapKeys (BoundCtx.Renaming.id _), r.mapLF K (BoundCtx.Renaming.id _) V Fr⟩ :
        ReqStep K Γ') := by
  refine ⟨h.1, DeepSegProofs.mapKeys_pure _ r h.2.1.2.2, fun q hq => ?_,
    DeepSegProofs.mapLF_ok K hK _ r V Fr h.2.2.2.2⟩
  change q ∈ (r.mapKeys (BoundCtx.Renaming.id _)).keys at hq
  rw [DeepSegProofs.mapKeys_keys] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [TwoSegProofs.query_rename_id]
  exact h.2.2.1 q₀ (List.mem_cons_of_mem _ (List.mem_append_right _ hq₀))

end Step

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RecallProofs
