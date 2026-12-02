module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind

/-! # Compiling source terms with compound pure payloads

Each source node compiles to one `DispTree` node; nothing is supplied by the
caller beyond typing and witnesses for the shape openings.
- `test_of`: `case f(s) of inl x ⇒ l | inr y ⇒ r` is natively the test whose
  children are the trees of `l` and `r` at every shape opening: each branch
  is its dispatch (`disp_eta`), and the dispatches are exchanged shape by
  shape (`disp_congr`).
- `pure_test`: `let q = f(s) in k` is natively the same test with children
  the trees of `k` at every shape of the whole result: `k` is its dispatch
  on `q`, which is a `case` on `q`; sum eta (`sum_eta`) moves the call into
  a `case` on the key, and the inner `case` reduces on the known injection.
- `graft`: sequencing, as `ShapeTreeProofs.graft`, with the two pure forms
  above in place of the atom-summand ones.
- `compile` and `dispSrc_iff`: completeness for `DispSrc` terms through
  `DispTree.disp_iff`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispSrcProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open DispTreeProofs (typed der rename fillRename term_rename opsOK_rename retOK_rename)
open ShapeTreeProofs (symShape symRen inst_symbol open_let rename_up_id rename_up_succ open_rename
  abort_seq dead_ctx pure_reuse case_slot_inl case_slot_inr)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- Trees for every shape opening of a continuation. -/
@[expose] def Opens (pe : ε) {m : Nat} (Γ : BoundCtx (Ty α) m) (A C : Ty α) (k : Tm Empty Φ (m + 1)) : Prop :=
  ∀ sh : Shape A, ∃ T : DispTree Φ (sh.extend Γ).2, ∃ F : T.Fill C,
    AbortEquiv pe Γ₀ (sh.extend Γ).2 (sh.open Γ k) (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F

/-- A compiled tree for a term. -/
@[expose] def Compiles (pe : ε) {n : Nat} (Γ : BoundCtx (Ty α) n) (C : Ty α) (t : Tm Empty Φ n) : Prop :=
  ∃ T : DispTree Φ Γ, ∃ F : T.Fill C, AbortEquiv pe Γ₀ Γ t (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F

section Nodes

/-- **A pure test on a compound sum.** -/
theorem test_of {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (s : Free Φ pe Γ (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (hf : IsPure pe f)
    {l r : Tm Empty Φ (n + 1)} (hl : HasType Φ Γ₀ (Γ.snoc A) l C) (hr : HasType Φ Γ₀ (Γ.snoc B) r C)
    (Kl : Opens pe Γ A C l) (Kr : Opens pe Γ B C r) : Compiles pe Γ C (.case (.op f s.term) l r) := by
  choose Tl Fl El ol rl using Kl
  choose Tr Fr Er or_ rr using Kr
  exact ⟨.test f s.term (PureAtomProofs.free_typed s) htrg Tl Tr, (Fl, Fr),
    Refinement.case (Refinement.refl (opDerivation htrg s.derivation).toHasType)
      ((ShapeDispProofs.disp_eta _ hl).trans (ShapeDispProofs.disp_congr _ El))
      ((ShapeDispProofs.disp_eta _ hr).trans (ShapeDispProofs.disp_congr _ Er)),
    ⟨hf, ⟨s, rfl⟩, ol, or_⟩, rl, rr⟩

/-- **A bound compound pure result is a test.** -/
theorem pure_test {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (s : Free Φ pe Γ (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (hf : IsPure pe f)
    {k : Tm Empty Φ (n + 1)} (hk : HasType Φ Γ₀ (Γ.snoc (.coprod A B)) k C)
    (KT : Opens pe Γ (.coprod A B) C k) : Compiles pe Γ C (.let₁ (.op f s.term) k) := by
  choose T F E o r using KT
  have ho : HasType Φ Γ₀ Γ (.op f s.term) (.coprod A B) := (opDerivation htrg s.derivation).toHasType
  have hDA : HasType Φ Γ₀ (Γ.snoc A) (Shape.disp A Γ (fun sh => (T (.inl sh)).term (F (.inl sh)))) C :=
    ShapeDispProofs.disp_typed A (fun sh => typed _ _)
  have hDB : HasType Φ Γ₀ (Γ.snoc B) (Shape.disp B Γ (fun sh => (T (.inr sh)).term (F (.inr sh)))) C :=
    ShapeDispProofs.disp_typed B (fun sh => typed _ _)
  have hD : Shape.disp (.coprod A B) Γ (fun sh => (T sh).term (F sh)) =
      .case (.bv 0) (Tm.underBinder (Shape.disp A Γ (fun sh => (T (.inl sh)).term (F (.inl sh)))))
        (Tm.underBinder (Shape.disp B Γ (fun sh => (T (.inr sh)).term (F (.inr sh))))) := rfl
  have hX : HasType Φ Γ₀ (Γ.snoc (.coprod A B))
      (.case (.bv 0) (Tm.underBinder (Shape.disp A Γ (fun sh => (T (.inl sh)).term (F (.inl sh)))))
        (Tm.underBinder (Shape.disp B Γ (fun sh => (T (.inr sh)).term (F (.inr sh)))))) C :=
    .case .bv hDA.underBinder hDB.underBinder
  have N₁ : AbortEquiv pe Γ₀ Γ (.let₁ (.op f s.term) k)
      (.let₁ (.op f s.term) (Shape.disp (.coprod A B) Γ (fun sh => (T sh).term (F sh)))) C :=
    Refinement.let₁ (Refinement.refl ho) ((ShapeDispProofs.disp_eta _ hk).trans (ShapeDispProofs.disp_congr _ E))
  rw [hD] at N₁
  have N₂ := FreeReqProofs.sum_etaT (pe := pe) f (PureAtomProofs.free_typed s) htrg (by rw [htrg]; exact hX)
  have N₃ : Equiv pe Γ₀ Γ _ (.case (.op f s.term) (Shape.disp A Γ (fun sh => (T (.inl sh)).term (F (.inl sh))))
      (Shape.disp B Γ (fun sh => (T (.inr sh)).term (F (.inr sh))))) C :=
    Equiv.case (.refl ho) (case_slot_inl hDA hDB) (case_slot_inr hDA hDB)
  exact ⟨.test f s.term (PureAtomProofs.free_typed s) htrg (fun sh => T (.inl sh)) (fun sh => T (.inr sh)),
    (fun sh => F (.inl sh), fun sh => F (.inr sh)), N₁.trans (.equiv (N₂.trans N₃)),
    ⟨hf, ⟨s, rfl⟩, fun _ => o _, fun _ => o _⟩, fun _ => r _, fun _ => r _⟩

/-- A call at its declared product result type. -/
theorem op_typedP {n : Nat} {Γ : BoundCtx (Ty α) n} {f : Φ} {a : Tm Empty Φ n} {T : Ty α}
    (htrg : instrTrg (τ := Ty α) f = T) (ha : HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) f)) :
    HasType Φ Γ₀ Γ (.op f a) T :=
  htrg ▸ (.op ha : HasType Φ Γ₀ Γ (.op f a) (instrTrg (τ := Ty α) f))

/-- **Destructuring a product-valued pure call** reads its projections:
the call is its canonical value (`SplitProofs.call_equiv`), a pair of
projections, and the pair is taken apart by `pairBeta` and `letBeta`. -/
theorem let₂_call {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} (f : Φ) (hf : IsPure pe f)
    (prod : ProdTy (instrTrg (τ := Ty α) f)) (htrg : instrTrg (τ := Ty α) f = .product A B)
    (v : Free Φ pe Γ (instrSrc (τ := Ty α) f)) {k : Tm Empty Φ (n + 2)}
    (hk : HasType Φ Γ₀ ((Γ.snoc A).snoc B) k C) :
    Equiv pe Γ₀ Γ (.let₂ (.op f v.term) k)
      (k.bsubst (Fin.cases (htrg ▸ Free.call f hf prod v).unpair.2.term
        (Fin.cases (htrg ▸ Free.call f hf prod v).unpair.1.term Tm.bv))) C := by
  let c : Free Φ pe Γ (.product A B) := htrg ▸ Free.call f hf prod v
  have h := SplitProofs.call_equiv f hf prod v (PureAtomProofs.free_pure v) (PureAtomProofs.free_typed v)
  have h' : Equiv pe Γ₀ Γ (.op f v.term) c.term (instrTrg (τ := Ty α) f) := by
    rw [PureAtomProofs.term_cast htrg (Free.call f hf prod v)]
    exact h
  have E₁ : Equiv pe Γ₀ Γ (.op f v.term) c.term (.product A B) := by
    rw [htrg] at h'
    exact h'
  have hcp : c.term = .pair c.unpair.1.term c.unpair.2.term := by
    rw [PureAtomProofs.Free.eq_pair c]
    rfl
  rw [hcp] at E₁
  have ha := PureAtomProofs.free_typed c.unpair.1
  have hb := PureAtomProofs.free_typed c.unpair.2
  have inner := Equiv.letBeta (PureAtomProofs.free_pure c.unpair.2).lift hb.lift hk
  have outer := Equiv.letBeta (PureAtomProofs.free_pure c.unpair.1) ha inner.hasType.2
  have openBoth : Tm.instantiate (Tm.instantiate k c.unpair.2.term.lift) c.unpair.1.term =
      k.bsubst (Fin.cases c.unpair.2.term (Fin.cases c.unpair.1.term Tm.bv)) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_comp]
    apply Tm.bsubst_congr
    intro i
    refine Fin.cases ?_ (Fin.cases rfl (fun j => rfl)) i
    simp only [Fin.cases_zero, Tm.lift, Tm.bsubst_rename]
    exact Tm.bsubst_id _
  rw [openBoth] at outer
  exact (Equiv.let₂ E₁ (.refl hk)).trans
    ((Equiv.pairBeta ha hb hk).trans ((Equiv.let₁ (.refl ha) inner).trans outer))

/-- **A dead context.** -/
theorem dead_tree {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) (hi : Γ.get i = .empty)
    {t : Tm Empty Φ n} (ht : HasType Φ Γ₀ Γ t C) : Compiles pe Γ C t := by
  have hx : HasType Φ Γ₀ Γ (.bv i) .empty := hi ▸ .bv
  let D : Derivation Φ Γ₀ Γ (.abort (.bv i)) C := Classical.choice (Derivation.ofHasType (.abort hx))
  refine ⟨.leaf, ⟨0, Fin.elim0, .abort (.bv i), D⟩, ?_, trivial, .abort .bv, trivial⟩
  exact DeadReplyProofs.dead_collapse (dead_ctx i hi) (Classical.choice (Derivation.ofHasType ht)) D

end Nodes

section Graft

theorem comp_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → {m : Tm Empty Φ n} →
    DispComp pe Γ A m → HasType Φ Γ₀ Γ m A := by
  intro n Γ A m h
  induction h with
  | ret v => exact v.derivation.toHasType
  | case f s htrg _ hl hr _ _ _ _ => exact .case (opDerivation htrg s.derivation).toHasType hl hr
  | req g a _ hk _ _ => exact .let₁ (.op (PureAtomProofs.free_typed a)) hk
  | beta _ ha hb _ _ => exact .let₁ ha hb
  | caseInl ha hl hr _ _ => exact .case (.inl ha) hl hr
  | caseInr hb hl hr _ _ => exact .case (.inr hb) hl hr
  | pairLet ha hb hk _ _ => exact .let₂ (.pair ha hb) hk
  | bind _ hk _ ih _ => exact .let₁ ih hk
  | op g a _ => exact .op (PureAtomProofs.free_typed a)
  | pureBind f s htrg _ hk _ _ => exact .let₁ (opDerivation htrg s.derivation).toHasType hk
  | pureReuse f s _ hK _ _ =>
    exact .let₁ (ControlLeavesProofs.reqTyped f s) (hK.instantiate (ControlLeavesProofs.reqTyped f s).lift)
  | pureLet₂ f _ _ htrg v hk _ _ => exact .let₂ (op_typedP htrg (PureAtomProofs.free_typed v)) hk
  | abort _ ih => exact .abort ih
  | dead _ _ ht => exact ht

/-- Continuation openings carried into a `let`. -/
theorem opens_let {R A : Ty α} {n m : Nat} {Γ' : BoundCtx (Ty α) n} {Γ : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') (km : Tm Empty Φ (n + 1)) (k : Tm Empty Φ (m + 1))
    (h : ∀ sh : Shape R, Compiles pe (sh.extend Γ').2 C
      (.let₁ (sh.open Γ' km) (k.rename ((W.comp (sh.weaken Γ')).up A).toFun))) :
    Opens pe Γ' R C (.let₁ km (Tm.underBinder (k.rename (W.up A).toFun))) := fun sh => by
  obtain ⟨T, F, E, o, r⟩ := h sh
  exact ⟨T, F, by rw [open_let]; exact E, o, r⟩

/-- **Grafting a continuation onto a returning computation.** -/
theorem graft : {n : Nat} → {Γ' : BoundCtx (Ty α) n} → {A : Ty α} → {mt : Tm Empty Φ n} →
    DispComp pe Γ' A mt → ∀ {m : Nat} {Γ : BoundCtx (Ty α) m} (W : BoundCtx.Renaming Γ Γ')
      (k : Tm Empty Φ (m + 1)), HasType Φ Γ₀ (Γ.snoc A) k C → Opens pe Γ A C k →
        Compiles pe Γ' C (.let₁ mt (k.rename (W.up A).toFun)) := by
  intro n Γ' A mt h
  induction h with
  | @ret n Γ' A v =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    obtain ⟨T, F, E, o, r⟩ := KT (symShape v)
    have E' := MixedProofs.abortEquiv_rename_at E (symRen v W)
    rw [← inst_symbol, ← term_rename] at E'
    have N : AbortEquiv pe Γ₀ Γ' _ _ C :=
      .equiv (Equiv.letBeta (Bool.BoolProofs.symbol_pure v) v.derivation.toHasType hK)
    exact ⟨rename T (symRen v W), fillRename T _ F, N.trans E', opsOK_rename T _ o, retOK_rename T _ F r⟩
  | @case n Γ' A f s A₁ B₁ htrg l r hf hl hr _ _ ihl ihr =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    have ho : HasType Φ Γ₀ Γ' (.op f s.term) (.coprod A₁ B₁) := (opDerivation htrg s.derivation).toHasType
    have N : AbortEquiv pe Γ₀ Γ' (.let₁ (.case (.op f s.term) l r) (k.rename (W.up A).toFun))
        (.case (.op f s.term) (.let₁ l (Tm.underBinder (k.rename (W.up A).toFun)))
          (.let₁ r (Tm.underBinder (k.rename (W.up A).toFun)))) C :=
      .equiv (Equiv.bindLetCase ho hl hr hK)
    obtain ⟨T, F, E, o, r'⟩ := test_of f s htrg hf (.let₁ hl hK.underBinder) (.let₁ hr hK.underBinder)
      (opens_let W l k (fun sh => ihl sh (W.comp (sh.weaken Γ')) k hk KT))
      (opens_let W r k (fun sh => ihr sh (W.comp (sh.weaken Γ')) k hk KT))
    exact ⟨T, F, N.trans E, o, r'⟩
  | @req n Γ' A g a km hg hkm hsh ih =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    have each := opens_let W km k (fun sh => ih sh (W.comp (sh.weaken Γ')) k hk KT)
    choose T F E o r using each
    have hX : HasType Φ Γ₀ (Γ'.snoc (instrTrg (τ := Ty α) g))
        (.let₁ km (Tm.underBinder (k.rename (W.up A).toFun))) C := .let₁ hkm hK.underBinder
    have N : AbortEquiv pe Γ₀ Γ' _ _ C :=
      .equiv (Equiv.bindLet (.op (PureAtomProofs.free_typed a)) hkm hK)
    exact ⟨.req g a.term (PureAtomProofs.free_typed a) T, F, N.trans (FreeReqProofs.request_congrT
      (PureAtomProofs.free_typed a)
      ((ShapeDispProofs.disp_eta _ hX).trans (ShapeDispProofs.disp_congr _ E))), ⟨hg, ⟨a, rfl⟩, o⟩, r⟩
  | beta hp ha hb _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (Equiv.letBeta hp ha hb) (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | caseInl ha hl hr _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (Equiv.caseBetaL ha hl hr) (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | caseInr hb hl hr _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (Equiv.caseBetaR hb hl hr) (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | pairLet ha hb hk' _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (Equiv.pairBeta ha hb hk') (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | @bind n Γ' A A₁ m₁ k₁ h₁ hk₁ hsh ih₁ ihsh =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    have hk' : HasType Φ Γ₀ (Γ'.snoc A₁) (.let₁ k₁ (Tm.underBinder (k.rename (W.up A).toFun))) C :=
      .let₁ hk₁ hK.underBinder
    obtain ⟨T, F, E, o, r⟩ := ih₁ (BoundCtx.Renaming.id Γ') _ hk'
      (opens_let W k₁ k (fun sh => ihsh sh (W.comp (sh.weaken Γ')) k hk KT))
    rw [rename_up_id] at E
    have N : AbortEquiv pe Γ₀ Γ' _ _ C := .equiv (Equiv.bindLet (comp_typed h₁) hk₁ hK)
    exact ⟨T, F, N.trans E, o, r⟩
  | @op n Γ' g a hg =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc (instrTrg (τ := Ty α) g)) (k.rename (W.up _).toFun) C := hk.rename (W.up _)
    have each : ∀ sh : Shape (instrTrg (τ := Ty α) g), ∃ T : DispTree Φ (sh.extend Γ').2, ∃ F : T.Fill C,
        AbortEquiv pe Γ₀ (sh.extend Γ').2 (sh.open Γ' (k.rename (W.up _).toFun)) (T.term F) C ∧
          T.OpsOK pe ∧ T.RetOK pe F := fun sh => by
      obtain ⟨T, F, E, o, r⟩ := KT sh
      have E' := MixedProofs.abortEquiv_rename_at E (sh.extendRen W)
      rw [← open_rename, ← term_rename] at E'
      exact ⟨rename T (sh.extendRen W), fillRename T _ F, E', opsOK_rename T _ o, retOK_rename T _ F r⟩
    choose T F E o r using each
    exact ⟨.req g a.term (PureAtomProofs.free_typed a) T, F, FreeReqProofs.request_congrT
      (PureAtomProofs.free_typed a)
      ((ShapeDispProofs.disp_eta _ hK).trans (ShapeDispProofs.disp_congr _ E)), ⟨hg, ⟨a, rfl⟩, o⟩, r⟩
  | @pureBind n Γ' A f s A₁ B₁ htrg km hf hkm hsh ihsh =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    have hk' : HasType Φ Γ₀ (Γ'.snoc (.coprod A₁ B₁)) (.let₁ km (Tm.underBinder (k.rename (W.up A).toFun))) C :=
      .let₁ hkm hK.underBinder
    obtain ⟨T, F, E, o, r⟩ := pure_test f s htrg hf hk'
      (opens_let W km k (fun sh => ihsh sh (W.comp (sh.weaken Γ')) k hk KT))
    have ho : HasType Φ Γ₀ Γ' (.op f s.term) (.coprod A₁ B₁) := (opDerivation htrg s.derivation).toHasType
    have N : AbortEquiv pe Γ₀ Γ' _ _ C := .equiv (Equiv.bindLet ho hkm hK)
    exact ⟨T, F, N.trans E, o, r⟩
  | @pureReuse n Γ' A f s K hf hK _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ Γ' _ _ C :=
      .equiv (Equiv.let₁ (pure_reuse f s hf hK) (.refl (hk.rename (W.up A))))
    exact ⟨T, F, N.trans E, o, r⟩
  | pureLet₂ f hf prod htrg v hk' _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (let₂_call f hf prod htrg v hk') (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | @abort n Γ' A m₁ h₁ ih₁ =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    have hm₁ := comp_typed h₁
    let k' : Tm Empty Φ (n + 1) := .let₁ (.abort (.bv 0)) (Tm.underBinder (k.rename (W.up A).toFun))
    have hk' : HasType Φ Γ₀ (Γ'.snoc .empty) k' C := .let₁ (.abort .bv) hK.underBinder
    obtain ⟨T, F, E, o, r⟩ := ih₁ (BoundCtx.Renaming.id Γ') k' hk' (fun sh => nomatch sh)
    rw [rename_up_id] at E
    have N₁ : AbortEquiv pe Γ₀ Γ' (.let₁ (.abort m₁) (k.rename (W.up A).toFun))
        (.let₁ (.let₁ m₁ (.abort (.bv 0))) (k.rename (W.up A).toFun)) C :=
      Refinement.let₁ (abort_seq hm₁) (Refinement.refl hK)
    have hab : HasType Φ Γ₀ (Γ'.snoc .empty) (.abort (.bv 0)) A :=
      .abort (.bv : HasType Φ Γ₀ (Γ'.snoc .empty) (.bv 0) _)
    have N₂ : AbortEquiv pe Γ₀ Γ' _ _ C := .equiv (Equiv.bindLet hm₁ hab hK)
    exact ⟨T, F, N₁.trans (N₂.trans E), o, r⟩
  | dead i hi ht =>
    intro m Γ W k hk KT
    exact dead_tree i hi (.let₁ ht (hk.rename (W.up _)))

end Graft

section Source

/-- **Compilation.** A `DispSrc` witness is natively, up to repair, a
uniformly dispatched shape tree with pure tests, effectful requests and
returns. -/
theorem compile : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {C : Ty α} → {t : Tm Empty Φ n} →
    DispSrc pe Γ C t → Compiles pe Γ C t := by
  intro n Γ C t h
  induction h with
  | ret ht hp hc =>
    exact ⟨.leaf, ⟨0, Fin.elim0, _, Classical.choice (Derivation.ofHasType ht)⟩, Refinement.refl ht,
      trivial, hp, hc⟩
  | case f s htrg hf hl hr _ _ ihl ihr => exact test_of f s htrg hf hl hr ihl ihr
  | req g a hg hk _ ih =>
    choose T F E o r using ih
    exact ⟨.req g a.term (PureAtomProofs.free_typed a) T, F, FreeReqProofs.request_congrT
      (PureAtomProofs.free_typed a)
      ((ShapeDispProofs.disp_eta _ hk).trans (ShapeDispProofs.disp_congr _ E)), ⟨hg, ⟨a, rfl⟩, o⟩, r⟩
  | beta hp ha hb _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.letBeta hp ha hb)
    exact ⟨T, F, N.trans E, o, r⟩
  | caseInl ha hl hr _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.caseBetaL ha hl hr)
    exact ⟨T, F, N.trans E, o, r⟩
  | caseInr hb hl hr _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.caseBetaR hb hl hr)
    exact ⟨T, F, N.trans E, o, r⟩
  | pairLet ha hb hk _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.pairBeta ha hb hk)
    exact ⟨T, F, N.trans E, o, r⟩
  | @bind n Γ C A m k hm hk _ ih =>
    obtain ⟨T, F, E, o, r⟩ := graft hm (BoundCtx.Renaming.id Γ) k hk ih
    rw [rename_up_id] at E
    exact ⟨T, F, E, o, r⟩
  | pureBind f s htrg hf hk _ ih => exact pure_test f s htrg hf hk ih
  | pureReuse f s hf hK _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (pure_reuse f s hf hK)
    exact ⟨T, F, N.trans E, o, r⟩
  | pureLet₂ f hf prod htrg v hk _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (let₂_call f hf prod htrg v hk)
    exact ⟨T, F, N.trans E, o, r⟩
  | unbeta hp he hk _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.letBeta hp he hk).symm
    exact ⟨T, F, N.trans E, o, r⟩
  | @abort n Γ C m hm =>
    obtain ⟨T, F, E, o, r⟩ := graft hm (BoundCtx.Renaming.id Γ) (.abort (.bv 0)) (.abort .bv)
      (fun sh => nomatch sh)
    rw [rename_up_id] at E
    exact ⟨T, F, (abort_seq (comp_typed hm)).trans E, o, r⟩
  | dead i hi ht => exact dead_tree i hi ht

/-- **Completeness for source terms with compound pure payloads.** -/
theorem dispSrc_iff (hps : PureSum (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : DispSrc pe Δ C t) (hu : DispSrc pe Δ C u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨T, F, Et, oT, rT⟩ := compile ht
  obtain ⟨U, G, Eu, oU, rU⟩ := compile hu
  have valid : ValidAt pe (der T F) (der U G) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv (der T F) e₁ Et.symm) h)
      (validAt_of_abortEquiv e₂ (der U G) Eu)
  have core := (DispTreeProofs.disp_iff (ShapeTreeProofs.pureInhabited_of_pureSum hps) T U F G oT oU rT rU (der T F) (der U G)).mpr valid
  exact Et.trans (core.trans Eu.symm)

end Source

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispSrcProofs
