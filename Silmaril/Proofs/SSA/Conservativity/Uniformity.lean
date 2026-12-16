module

public import Silmaril.SSA.Conservativity.Uniformity
import Silmaril.Proofs.SSA.Conservativity.Choice
import Silmaril.Proofs.SSA.Conservativity.Typing
import Silmaril.Proofs.SSA.Conservativity.TestRules

/-! The singleton cycle is marked. Its embedding into a pair of
recursive entries has no finite return and is unmarked. -/

public section
namespace SSA.Conservativity.Uniformity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg
open Choice (sig)

theorem free : FreePre specs := fun _ _ => ⟨.unit, fun _ => rfl⟩

theorem machine :
    model.mach.Equivariant ∧ model.mach.NoInvent ∧
    (∀ a, model.mach.LocalAct a) ∧ NomSepAlg.W1 ℕ PUnit ∧ NomSepAlg.W2 ℕ PUnit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro π ⟨f, v⟩ w
    show some _ = some _
    congr 1
    ext z
    constructor
    · rintro (rfl|rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨_, rfl|rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro ⟨f,v⟩ w O h z hz
    obtain rfl := Option.some.inj h
    rcases hz with rfl|rfl <;>
      show supp (𝔸 := ℕ) (Res.mk (𝔸 := ℕ) ∅ ((_, w) : (PUnit ⊕ PUnit) × PUnit)) ⊆ _ ∪ supp w <;>
      rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, Std.supp_choice, Finset.empty_union] <;>
      exact Finset.subset_union_right
  · rintro ⟨f,v⟩
    exact model.sched.localAct
  · intro a b c _
    simp only [Std.supp_punit, Finset.union_empty]
  · exact fun _ _ _ _ _ _ _ _ _ _ => ⟨.unit, trivial⟩

theorem valid (f : sig.EOp) : (specs.sp f).Valid (specs.fresh f) := by
  intro x y u _ g w hj
  refine ⟨_, rfl, Set.nonempty_iff_ne_empty.mp ⟨_, Or.inl rfl⟩, ?_⟩
  have hs (a : PUnit ⊕ PUnit) : supp (𝔸 := ℕ) (a,u) = ∅ := by
    rw [supp_prod, Std.supp_choice, Std.supp_punit, Finset.union_empty]
  rintro z (rfl|rfl) <;>
    refine ⟨∅, _, u, w, rfl, Finset.disjoint_empty_left _, hj, rfl, ?_, False.elim⟩ <;>
    rw [hs] <;> exact Finset.empty_subset _

theorem effects : Nonempty (CEffAlg threads) := ⟨Conservativity.Proofs.effects threads⟩

theorem equal_lab : LEqv one two :=
  .app_congr (LEqv.fix_dead .top body (.snd (.snd .stoup))).symm (.refl _)

-- Instantiate the proposed single rule over equations of the pinned system.
-- The square is product β, so it needs no uniformity premise of its own.
theorem enabled (E : CEffAlg threads) (P : CAssn threads []) :
    ConcurrentSyntax.Der specs E noAx true
      (.eqReg false .top (one.emb threads) (two.emb threads) P) := by
  let a : sig.LTy := .arr .unit
  let A := plain threads [] a
  let B := LTyR.prod A A
  let s : Lbl sig [] .top .top := .top
  let h : Lbl sig [] (.prod a a) a := .fst .stoup
  let t : Lbl sig [] (.prod .top (.prod a a)) (.prod a a) :=
    .pair (LTm.dropR body) (.snd (.snd .stoup))
  have ty {l k : sig.LTy} (u : Lbl sig [] l k) := Conservativity.Proofs.type_lab
    (𝓔 := E) (Ax := noAx) free u
  have sq : CDer specs E noAx (.eqLab false (.prod .top B)
      ((body.emb threads).ssubst (.pair (.fst .stoup) ((h.emb threads).ssubst (.snd .stoup))))
      ((h.emb threads).ssubst (t.emb threads)) A) := by
    have x := CDer.symmLab (b := false)
      (CDer.andBeta1 (ty (.fst t)) (ty (LTm.dropR (N := a) body)))
    simpa only [A, B, plain, h, t, LTm.emb, CTm.ssubst, LTm.dropR, LTm.emb_ssubst] using x
  have loops : ConcurrentSyntax.Der specs E noAx true (.eqLab false .top
      (.fix (s.emb threads) (body.emb threads))
      ((h.emb threads).ssubst (.fix (s.emb threads) (t.emb threads))) A) :=
    .unif rfl (.fst .stoup) (ty s) (ty body) (ty t) (ty h) (ty (.fst (.fix s t))) (.pinned sq)
  have eq : ConcurrentSyntax.Der specs E noAx true
      (.eqReg false .top (one.emb threads) (two.emb threads) .top) :=
    .step (.congApp loops .unit) (fun _ => id)
  exact .step (.eqConseq eq (fun _ _ _ => trivial)) (fun _ => id)

theorem jumps (E : CEffAlg threads) :
    CDerOn specs E noAx Choice.jumpRules ((plainEq threads Choice.computed Choice.literal).judg false) :=
  Conservativity.Proofs.jumps specs E noAx (by intro γ; simp [Model.val, model])

theorem typed (E : CEffAlg threads) :
    ∃ ε, CDer specs E noAx (.reg .part .top (one.emb threads) .top ε) ∧
         CDer specs E noAx (.reg .part .top (two.emb threads) .top ε) := by
  obtain ⟨a, ha⟩ := Conservativity.Proofs.type_reg (𝓔 := E) (Ax := noAx) free one .top
  obtain ⟨b, hb⟩ := Conservativity.Proofs.type_reg (𝓔 := E) (Ax := noAx) free two .top
  exact ⟨E.join a b, .subEffectReg _ ha (E.le_join_left _ _ _),
    .subEffectReg _ hb (E.le_join_right _ _ _)⟩

private theorem not_readonly (f : sig.EOp) : ¬ model.ReadOnly f := by
  intro h
  obtain ⟨b,hb⟩ := h .unit .unit _ rfl
  let left : PUnit ⊕ PUnit := .inl .unit
  let right : PUnit ⊕ PUnit := .inr .unit
  have eq (x : PUnit ⊕ PUnit) (p : x = left ∨ x = right) :
      Res.mk (𝔸 := ℕ) ∅ (x,PUnit.unit) = Res.mk ∅ (b,PUnit.unit) := by
    apply Set.mem_singleton_iff.mp
    apply (Set.ext_iff.mp hb _).mp
    cases p with
    | inl h => exact .inl (h ▸ rfl)
    | inr h => exact .inr (h ▸ rfl)
  obtain ⟨π, he, _⟩ := Res.exists_perm_of_mk_eq
    ((eq left (.inl rfl)).trans (eq right (.inr rfl)).symm) ∅ (by simp) (by simp)
  exact Sum.inl_ne_inr (congrArg Prod.fst he)

open Counter Answer

private def o : (f : sig.EOp) → model.ty (sig.etrg f) := fun _ => .inl .unit

private theorem first : test o (one.emb threads) .unit () = mark := by
  simp only [one, body, LTm.emb, test, Model.val]
  rw [iter, ite_eq_left (show Subsingleton (model.lab (.arr .unit)) from inferInstanceAs (Subsingleton PUnit))]
  rfl

private theorem second : test o (two.emb threads) .unit () = loop := by
  let F : (PUnit ⊕ PUnit) → Answer (PEmpty ⊕ (PUnit ⊕ PUnit)) :=
    Sum.elim (fun _ => out true (.inr (.inl .unit))) (fun a => ret (.inr (.inr a)))
  have never (n : ℕ) : approx F n (.inl .unit) = loop := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change add true (approx F n (.inl .unit)) = loop
      rw [ih]; rfl
  have ne : ¬ Subsingleton (PUnit ⊕ PUnit) :=
    fun h => Sum.inl_ne_inr (h.elim (.inl .unit) (.inr .unit))
  have e : iter F (.inl .unit) = loop := by
    rw [iter, ite_eq_right ne]
    obtain ⟨n, hn⟩ := reached F (.inl .unit)
    exact hn.symm.trans (never n)
  simp only [two, LTm.dropR, LTm.emb, LTm.emb_ssubst, test, test_ssubst, body, Model.val]
  change (iter F (.inl .unit)).thenDo _ = _
  rw [e]; rfl

theorem equation_iff (E : CEffAlg threads) (P : CAssn threads []) :
    CDer specs E noAx (.eqReg false .top (one.emb threads) (two.emb threads) P) ↔
      P.Entails .bot := by
  constructor
  · intro d γ w hw
    let : Subsingleton (model.base model.loc) := inferInstanceAs (Subsingleton PUnit)
    have h := test_rules (o := o) (Sg := specs) (𝓔 := E) (Ax := noAx)
      (fun _ _ _ _ => rfl) (fun _ => id)
      (fun f v u => not_readonly f (E.ro_act f v u)) (fun _ _ _ _ => id) d
    have e := (h rfl .unit w hw).2
    rw [first, second] at e
    cases e
  · exact fun h => .eqConseq .eqBot h

theorem separate (E : CEffAlg threads) :
    ¬ CDer specs E noAx (.eqReg false .top (one.emb threads) (two.emb threads) .top) := by
  let w := (inferInstance : NomSepAlg ℕ (LPart ℕ PUnit threads.Fml)).emp
  intro h
  have hu := (equation_iff E .top).mp h
  exact hu .unit (show w ∈ Set.univ from trivial)

end SSA.Conservativity.Uniformity.Proofs
