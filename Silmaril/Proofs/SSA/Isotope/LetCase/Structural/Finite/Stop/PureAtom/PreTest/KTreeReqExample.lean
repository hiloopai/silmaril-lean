module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReplyExample

/-! # Proofs: generator keys before and after a generic request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreProd (PrSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Δa Γp shp shu Δa_atomic)
open MixedProofs (mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa
local notation "RefC" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)
local notation "OM" => PreProd.ocodeModel (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool ⊕ Unit) (P := TP (fun _ => Lv))
  (src := tsrc () (fun _ => N)) (trg := ttrg rtrg)

/-! ## The repeated key after the nested reply -/

/-- The key `g(a)` renamed along the pair reply's weakening is `g(a)` over
`y, z, a`. -/
theorem ga_weaken_proof : ga.rename (shp.weaken Δa) = ga' := rfl

theorem var_ne : (Free.var (Φ := Sig) (pe := false) (Δ := Γp) 0 () rfl) ≠ Free.var 2 () rfl := by
  intro h
  injection h with hi
  exact absurd (congrArg Fin.val hi) (by decide)

/-- `g(y)` is a different symbolic key from `g(a)`. -/
theorem gy_ne : gy ≠ ga' := by
  intro h
  simp only [Free.app.injEq] at h
  have hv := eq_of_heq h.2.2
  injection hv with hi
  exact absurd (congrArg Fin.val hi) (by decide)

/-- **The repeated `g(a)` after the nested reply shares the outer answer**,
derivably (pruning through the request's built body); the distinct key `g(y)`
stays. -/
theorem dup_equiv_proof (l m : Lv) : Equiv TEff.pure Γ₀ Δa (tDup l m).term (tOne l m).term N := by
  have h := KTree.test_prune ga (reqR l (.test ga' (.test gy (sZ m) retY) retY)) retA
  have hp : (reqR l (.test ga' (.test gy (sZ m) retY) retY)).prune ga true =
      reqR l (.test gy (sZ m) retY) := by
    simp only [KTree.prune]
    congr 1
    funext σ
    match σ with
    | .inl (.pair (.atom ()) (.atom ())) =>
      change KTree.prune ga' true (.test ga' (.test gy (sZ m) retY) retY) = .test gy (sZ m) retY
      simp only [KTree.prune, ite_true]
      rw [ite_eq_right gy_ne]
    | .inr .unit => rfl
  have hq : (retA : KT Δa).prune ga false = retA := rfl
  rw [hp, hq] at h
  exact h

/-! ## A distinct reply key is not identified -/

theorem retY_run (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Γp) :
    trun δ (retY : KT Γp).termDer ρ = pure (cast rfl (ρ 0)) :=
  PreTestProofs.trun_var δ 0 rfl ρ

/-- A pure leaf is never a request leaf. -/
theorem retY_not_sZ (δ : Code Sig → Bool) (m : Lv) (ρ : BoundEnv (CVal Unit Sig) Γp) :
    ¬ Tagged.outcomes (trun δ (retY : KT Γp).termDer ρ) ⊆
      Tagged.outcomes (trun δ (sZ m).termDer ρ) := fun h => by
  have hm := h (show (Except.ok (cast rfl (ρ 0)), (1 : FreeMonoid (CEvent Unit Sig))) ∈
    Tagged.outcomes (trun δ (retY : KT Γp).termDer ρ) by rw [retY_run]; exact mem_pure.mpr ⟨rfl, rfl⟩)
  change _ ∈ Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim false m : Sig))
    (Free.var (Φ := Sig) (pe := false) (Δ := Γp) 1 () rfl).derivation) (varDerivation 0 rfl)) ρ) at hm
  rw [PreTestProofs.trun_requestF] at hm
  exact PreTestProofs.ok_not_req (G := Unit) (gsrc := fun _ => N)
    (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
    (trg := rtrg) (a₀ := ()) hm

/-- **A changed reachable branch is rejected**: after the reply, testing the
fresh key `g(y)` is not testing `g(a)`. The test model answers `inl` exactly at
the code `g(input 0)` of `g(a)`; at the canonical fresh reply, `g(y)` has the
code `g(input 2)`, kept apart by the fresh atom. -/
theorem one_swap_not_proof (l l' m m' : Lv) : ¬ Ref (tOne l m).term (tSwap l' m').term N := fun h => by
  let δ : Code Sig → Bool := fun c => match c with
    | .app _ (.input 0) => true
    | _ => false
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := trun_le_of_refinement δ (tOne l m).termDer (tSwap l' m').termDer h ρ
  rw [KTree.trun_test, KTree.trun_test] at hs
  have hδ : δ (ga.eval ρ) = true := rfl
  rw [hδ] at hs
  simp only [ite_true] at hs
  have hc := PreTestProofs.cancel_reqK δ true l l' va _ _ ρ 1 hs shp
  change Tagged.outcomes (trun δ (KTree.test gy (sZ m) retY).termDer _) ⊆
    Tagged.outcomes (trun δ (KTree.test ga' (sZ m') retY).termDer _) at hc
  rw [KTree.trun_test, KTree.trun_test] at hc
  have h1 : δ (gy.eval (MixedProofs.Shape.cfreshEnv shp ρ 1)) = false := rfl
  have h2 : δ (ga'.eval (MixedProofs.Shape.cfreshEnv shp ρ 1)) = true := rfl
  rw [h1, h2] at hc
  simp only [ite_true, Bool.false_eq_true, ite_false] at hc
  exact retY_not_sZ δ m' _ hc

/-! ## Request outcomes at this signature -/

theorem bind_mono_label {k : Bool} {l l' : Lv} (hl : l ≤ l') (c : CVal Unit Sig N) {B : Type}
    (F G : CVal Unit Sig (rtrg k) → CObs Unit Sig B)
    (hFG : ∀ y, Tagged.outcomes (F y) ⊆ Tagged.outcomes (G y)) :
    Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l : Sig) c >>= F) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l' : Sig) c >>= G) := by
  rintro ⟨x, w⟩ hm
  rcases Tagged.mem_bind.mp hm with ⟨t, ht, hmem⟩ | ⟨y, u, v, hy, hv, huv⟩
  · exact Tagged.mem_bind.mpr
      (.inl ⟨t, ht, PreProdProofs.oeval_mono (k := Sum.inl k) (p := l) (q := l') hl c hmem⟩)
  · exact Tagged.mem_bind.mpr
      (.inr ⟨y, u, v, PreProdProofs.oeval_mono (k := Sum.inl k) (p := l) (q := l') hl c hy,
        hFG y hv, huv⟩)

theorem tag_le {k : Bool} {l l' : Lv} {c c' : CVal Unit Sig N} {B : Type}
    {F : CVal Unit Sig (rtrg k) → CObs Unit Sig B}
    (h : (Except.error ⟨(TSig.eprim k l : Sig), c⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l' : Sig) c' >>= F)) :
    l ≤ l' :=
  (PreTestProofs.tag_same (G := Unit) (gsrc := fun _ => N) (gtrg := fun _ => PreProd.PTy.atom ())
    (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()) h).1

theorem own_tag {k : Bool} (l : Lv) (c : CVal Unit Sig N) {B : Type}
    (F : CVal Unit Sig (rtrg k) → CObs Unit Sig B) :
    (Except.error ⟨(TSig.eprim k l : Sig), c⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l : Sig) c >>= F) :=
  Tagged.mem_bind.mpr (.inl ⟨_, rfl, PreProdProofs.mem_oeval.mpr ⟨l, le_rfl,
    MixedProofs.mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩)

theorem trun_reqR (δ : Code Sig → Bool) (l : Lv) (next : (s : Shape R) → KT (s.extend Δa).2)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (KTree.req true l va next).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim true l : Sig) (va.eval ρ) >>= fun x =>
        trun δ (elimDer R (Δa.snoc R) 0 rfl (fun s => (next s).termDer.rename (BTree.contRen s)))
          (ρ.snoc x)) :=
  PreTestProofs.trun_requestF δ true l va _ ρ

theorem trun_sZ (δ : Code Sig → Bool) (m : Lv) (ρ : BoundEnv (CVal Unit Sig) Γp) :
    trun δ (sZ m).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim false m : Sig)
        ((Free.var (Φ := Sig) (pe := false) (Δ := Γp) 1 () rfl).eval ρ) >>= fun w =>
        trun δ (varDerivation (Φ := Sig) (Δ := Γp.snoc N) 0 rfl) (ρ.snoc w)) :=
  PreTestProofs.trun_requestF δ false m _ _ ρ

theorem sZ_ref {m m' : Lv} (hm : m ≤ m') : RefC Γp (sZ m).term (sZ m').term N := by
  have hv : HasType Sig Γ₀ Γp (Free.var (Φ := Sig) (pe := false) (Δ := Γp) 1 () rfl).term N :=
    (Free.var (Φ := Sig) (pe := false) (Δ := Γp) 1 () rfl).derivation.toHasType
  have hp := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim false m : Sig)) hv
  have hq := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim false m' : Sig)) hv
  exact Refinement.let₁ (.primitive (Or.inl ⟨false, m, m', _, hm, rfl, rfl⟩) hp hq)
    (Refinement.refl .bv)

/-- The runs of a request are monotone in its label and its continuations. -/
theorem runs_monoK {l l' : Lv} (hl : l ≤ l') {next next' : (s : Shape R) → KT (s.extend Δa).2}
    (h : ∀ σ, RefC (σ.extend Δa).2 (next σ).term (next' σ).term N) (δ : Code Sig → Bool)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    Tagged.outcomes (trun δ (KTree.req true l va next).termDer ρ) ⊆
      Tagged.outcomes (trun δ (KTree.req true l' va next').termDer ρ) := by
  rw [trun_reqR, trun_reqR]
  exact bind_mono_label hl _ _ _ fun x =>
    PreTest.trun_le_of_refinement δ _ _ (PreTestProofs.elimAt_refine R _ 0 rfl (fun σ =>
      PreProdProofs.refine_rename_at PreTestProofs.test_renameStable (h σ) (BTree.contRen σ))) _

/-! ## Keyed tests before and after the request, by the readback iff -/

theorem sZ_tl (m : Lv) : (sZ m).TLeaves := ⟨⟨rfl, trivial⟩, trivial⟩

theorem contK_tl {pc : KT Γp} (h : pc.TLeaves) : ∀ σ : Shape R, (contK pc σ).TLeaves
  | .inl (.pair (.atom _) (.atom _)) => h
  | .inr .unit => trivial

theorem tOne_tl (l m : Lv) : (tOne l m).TLeaves :=
  ⟨contK_tl ⟨sZ_tl m, trivial⟩, trivial⟩

theorem inner_ref {m m' : Lv} (hm : m ≤ m') :
    ∀ σ : Shape R, RefC (σ.extend Δa).2 (contK (.test gy (sZ m) retY) σ).term
      (contK (.test gy (sZ m') retY) σ).term N
  | .inl (.pair (.atom _) (.atom _)) =>
    Refinement.case (Refinement.refl (PreTestProofs.keyTest_typed gy))
      (PreProdProofs.refine_rename_at PreTestProofs.test_renameStable (sZ_ref hm)
        (BoundCtx.Renaming.succ Γp .unit))
      (Refinement.refl HasType.bv)
  | .inr .unit => Refinement.refl HasType.bv

/-- **Keyed tests before and after a generic request**: `g(a)` before the
request and `g(y)` on the nested reply's component, by `ktree_iff`. -/
theorem one_iff_proof (l l' m m' : Lv) :
    Ref (tOne l m).term (tOne l' m').term N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) (tOne l m).termDer
      (tOne l' m').termDer h ρ
    rw [KTree.trun_test, KTree.trun_test] at hs
    simp only [ite_true] at hs
    have hs' := hs
    rw [trun_reqR, trun_reqR] at hs'
    refine ⟨tag_le (hs' (own_tag l _ _)), ?_⟩
    have hc := PreTestProofs.cancel_reqK (fun _ => true) true l l' va _ _ ρ 1 hs shp
    change Tagged.outcomes (trun _ (KTree.test gy (sZ m) retY).termDer _) ⊆
      Tagged.outcomes (trun _ (KTree.test gy (sZ m') retY).termDer _) at hc
    rw [KTree.trun_test, KTree.trun_test] at hc
    simp only [ite_true] at hc
    rw [trun_sZ, trun_sZ] at hc
    exact tag_le (hc (own_tag m _ _))
  · rintro ⟨hl, hm⟩
    refine (ktree_iff Δa_atomic (tOne l m) (tOne l' m') (tOne_tl l m) (tOne_tl l' m')).mpr
      (fun δ => ?_)
    rw [KTree.trun_test, KTree.trun_test]
    split_ifs
    · exact runs_monoK hl (inner_ref hm) δ _
    · exact fun _ h => h

/-! ## An opaque comparison -/

theorem aliasA_equiv {t : Tm Empty Sig 1} (d : Derivation Sig Γ₀ Δa t N) :
    Equiv TEff.pure Γ₀ Δa (.let₁ (.bv 0) (t.rename toAliasA.toFun)) t N := by
  have e := Equiv.letBeta (pureEff := TEff.pure) .bv (.bv (ι := 0) (β := Δa))
    (d.toHasType.rename toAliasA)
  have h : (t.rename toAliasA.toFun).instantiate (.bv 0) = t := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    conv_rhs => rw [← Tm.bsubst_id t]
    apply Tm.bsubst_congr
    intro i
    fin_cases i
    rfl
  rw [h] at e
  exact e

theorem trun_leafQ (δ : Code Sig → Bool) (l m : Lv) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (leafQ l m).termDer ρ = trun δ (reqQ l m).termDer ρ :=
  PreTestProofs.trun_of_abortEquiv δ _ _ (.equiv (aliasA_equiv (reqQ l m).termDer)) ρ

theorem tfree_elimAt : ∀ (X : Ty Unit) {m : Nat} (Δ : BoundCtx (Ty Unit) m) (i : Fin m)
    (k : (s : Shape X) → Tm Empty Sig (s.elimCtx Δ).1), (∀ s, TFree (k s)) →
    TFree (elimAt X Δ i k)
  | .base a, _, _, _, _, h => h (.atom a)
  | .unit, _, _, _, _, h => h .unit
  | .empty, _, _, _, _, _ => trivial
  | .coprod A B, _, _, _, _, h =>
    ⟨trivial, tfree_elimAt A _ 0 _ (fun s => h (.inl s)), tfree_elimAt B _ 0 _ (fun s => h (.inr s))⟩
  | .product A B, _, _, _, _, h =>
    ⟨trivial, tfree_elimAt B _ 0 _ (fun s₂ => tfree_elimAt A _ _ _ (fun s₁ => h (.pair s₁ s₂)))⟩

theorem reqQ_tfree (l m : Lv) : TFree (reqQ l m).term :=
  ⟨⟨rfl, PreTestProofs.free_tfree va⟩, tfree_elimAt _ _ 0 _ (fun σ =>
    PreTestProofs.tfree_rename _ _ (match σ with
      | .inl (.pair (.atom _) (.atom _)) => (⟨⟨rfl, trivial⟩, trivial⟩ : TFree (sZ m).term)
      | .inr .unit => (trivial : TFree (retA : KT Δa).term)))⟩

theorem tTop_tl (l m : Lv) : (tTop l m).TLeaves := ⟨contK_tl (sZ_tl m), contK_tl (sZ_tl m)⟩

theorem leafQ_tl (l m : Lv) : (leafQ l m).TLeaves :=
  ⟨trivial, PreTestProofs.tfree_rename _ _ (reqQ_tfree l m)⟩

theorem cont_ref {m m' : Lv} (hm : m ≤ m') :
    ∀ σ : Shape R, RefC (σ.extend Δa).2 (contK (sZ m) σ).term (contK (sZ m') σ).term N
  | .inl (.pair (.atom _) (.atom _)) => sZ_ref hm
  | .inr .unit => Refinement.refl HasType.bv

/-- **A keyed tree against an opaque leaf, by the readback iff**: a test of
`g(a)` before the request (both branches the same request) against the opaque
leaf that makes the request behind a pure alias. The readback splits on
`g(a)`, then exposes the opaque leaf's request head against the request. -/
theorem top_opaque_iff_proof (l l' m m' : Lv) :
    Ref (tTop l m).term (leafQ l' m').term N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) (tTop l m).termDer
      (leafQ l' m').termDer h ρ
    rw [KTree.trun_test, trun_leafQ] at hs
    simp only [ite_true] at hs
    have hs' := hs
    rw [trun_reqR, trun_reqR] at hs'
    refine ⟨tag_le (hs' (own_tag l _ _)), ?_⟩
    have hc := PreTestProofs.cancel_reqK (fun _ => true) true l l' va _ _ ρ 1 hs shp
    change Tagged.outcomes (trun _ (sZ m).termDer _) ⊆ Tagged.outcomes (trun _ (sZ m').termDer _) at hc
    rw [trun_sZ, trun_sZ] at hc
    exact tag_le (hc (own_tag m _ _))
  · rintro ⟨hl, hm⟩
    refine (ktree_iff Δa_atomic (tTop l m) (leafQ l' m') (tTop_tl l m) (leafQ_tl l' m')).mpr
      (fun δ => ?_)
    rw [KTree.trun_test, trun_leafQ, ite_self]
    exact runs_monoK hl (cont_ref hm) δ _

/-! ## Two exits of the same payload type, packed -/

/-- The live exit's label: at the test answer `inl`, the request `s_hi(a)`'s
pending tag must occur on the right, whose request is `s_lo(a)`. -/
theorem exitT_label_not_proof : ¬ Ref (exitT .hi) (exitT .lo) exitTy := fun h => by
  have hs := trun_le_of_refinement (fun _ => true) (dExitT .hi) (dExitT .lo) h (codeEnv Δa_atomic)
  simp only [trun, Derivation.denote, testModel_test, pure_bind, ite_true] at hs
  change Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim false Lv.hi : Sig)
      ((codeEnv Δa_atomic) 0) >>= fun a => pure (Sum.inl a)) ⊆
    Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim false Lv.lo : Sig)
      ((codeEnv Δa_atomic) 0) >>= fun a => pure (Sum.inl a)) at hs
  have hle : Lv.hi ≤ Lv.lo := tag_le (k := false) (hs (own_tag (k := false) Lv.hi _ _))
  exact Bool.false_ne_true hle

/-- Swapped exits: at the test answer `inr`, the left returns `a` at exit `1`
and the right at exit `0`. -/
theorem exitT_exitS_not_proof (l l' : Lv) : ¬ Ref (exitT l) (exitS l') exitTy := fun h => by
  have hs := trun_le_of_refinement (fun _ => false) (dExitT l) (dExitS l') h (codeEnv Δa_atomic)
  simp only [trun, Derivation.denote, testModel_test, pure_bind, Bool.false_eq_true, ite_false] at hs
  have hm := hs rfl
  cases hm

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample
