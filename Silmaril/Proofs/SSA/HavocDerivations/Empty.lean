module

public import Silmaril.SSA.HavocDerivations.Response.Thms

/-! # A footprint that owns no cells can be erased around any action -/

public section

namespace SSA.HavocDerivations.Proofs

open ContextsComparison
open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {s : CTm (thr 𝔸) Γ k .reg} {ε : Fx}

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

theorem emp_precise (γ : (model 𝔸).env Γ) :
    ((Assn.emp : Assn (model 𝔸) (.unit :: Γ)).fam γ).Determinate := by
  rintro _ _ _ _ _ ⟨⟩ ⟨⟩ j j' rfl rfl
  exact ⟨rfl, SepAlg.join_cancel j j'⟩

private theorem ex_type (h : D (.reg .part L s F ε)) :
    D (.reg .part L (.exhale .unit .emp s.wk) F Fx.none) := by
  have o := CDer.exhale (𝓔 := eff 𝔸) (L := L) (F := F) (ε := ε) .part .unit emp_precise
    (.conseq .part (h.wk_reg closed .unit) fun _ _ ha => ha.1)
  change D (.reg .part L _ ((liftA T .emp).star F) _) at o
  rw [liftA_emp, emp_star] at o
  exact .subEffectReg .part o (Fx.le_none _)

private theorem in_type {A : sig.Ty} (h : D (.reg .part L s F ε)) :
    D (.reg .part L (.inhale A .emp s.wk) F Fx.none) := by
  have o : D (.reg .part L.wk s.wk ((liftA T .emp).star (F.wk (A := A))) ε) := by
    rw [liftA_emp, emp_star]
    exact h.wk_reg closed A
  exact .subEffectReg .part (CDer.inhale (𝓔 := eff 𝔸) (ε := ε) o) (Fx.le_none _)

private theorem ex_wk {A : sig.Ty} (s : CTm T Γ k .reg) :
    (CTm.exhale .unit .emp s.wk).wk (A := A) = .exhale .unit .emp s.wk.wk := by
  change CTm.exhale .unit .emp (s.wk.ren Ren.wk.lift) = _
  rw [← CTm.subst_ofRen, ← Subst.lift_ofRen, CTm.subst_wk, ← CTm.wk_eq_subst]

private theorem pair_eq {A : sig.Ty} (v : (model 𝔸).ty A) (h : D (.reg .part L s F ε)) :
    D (.eqReg b L (.inhale A .emp (CTm.exhale .unit .emp s.wk).wk) s F) := by
  have t := in_type (A := A) (ex_type h)
  rw [ex_wk] at t ⊢
  exact .law' (.inhaleExhale s (fun _ w => ⟨v, SepAlg.emp, rfl, w, SepAlg.join_emp w⟩) emp_precise) t h

-- Generalize the fresh-name argument of DeterministicRule.exhale_choice
-- from a unit exit to an arbitrary stoup and typed region.
theorem erase_ex (h : D (.reg .part L s F ε)) :
    D (.eqReg b L (.exhale .unit .emp s.wk) s F) := by
  let x := CTm.exhale .unit .emp s.wk
  have ht := ex_type h
  have hn := CDer.new (𝓔 := eff 𝔸) (L := L) (P := F) (ε := Fx.none) .part
    (.conseq .part (ht.wk_reg closed (.base .loc)) fun _ _ hx => hx.1)
  have e := CDer.law' (b := b) (.newDiscard x) hn ht
  have i := CDer.law' (b := b) (.newInhale x.wk (fun a => ⟨a, rfl⟩)) hn (in_type ht)
  obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
  exact e.symmReg.transReg (i.transReg (pair_eq (A := .base .loc) a h))

private theorem emp_havoc (h : D (.reg .part L s F ε)) :
    D (.eqReg b L (CTm.havoc .emp s) s F) := by
  have i := erase_ex (b := b) (in_type (A := .unit) h)
  have swap : (CTm.inhale .unit .emp s.wk).wk (A := .unit) = .inhale .unit .emp s.wk.wk := by
    change CTm.inhale .unit .emp (s.wk.ren Ren.wk.lift) = _
    rw [← CTm.subst_ofRen, ← Subst.lift_ofRen, CTm.subst_wk, ← CTm.wk_eq_subst]
  rw [swap] at i
  have body := (erase_ex (b := b) h).wk_eqReg closed .unit
  have c := CDer.congInhale (L := L) (F := F) (A := .unit) (P := .emp)
    (body.symmReg.eqConseq (by rw [liftA_emp, emp_star]; exact entails_refl _))
  exact i.transReg (c.transReg (pair_eq (A := .unit) () h))

/-- A pure restriction of emp has an inert reset on a typed entry.
The predicate may be false on other environments. -/
theorem erase_empty (empty : Q.Entails .emp) (h : D (.reg .part L s ((liftA T Q).star F) ε)) :
    D (.eqReg b L (CTm.havoc Q s) s ((liftA T Q).star F)) := by
  let P := (liftA T Q).star F
  have hp : D (.reg .part L s ((liftA T .emp).star P) ε) := by
    rw [liftA_emp, emp_star]
    exact h
  have ig := UpTo.ignores_weaken closed emp_precise empty hp (emp_havoc (b := b) hp).symmReg
  apply CDer.eqConseq ig.symmReg
  intro γ w hw
  obtain ⟨a, _, ⟨ha, _, _⟩, _, _⟩ := show w ∈ P.sat γ from hw
  have eq : a.1.1 = SepAlg.emp := empty γ ha
  rw [eq] at ha
  exact ⟨SepAlg.emp, w, ⟨ha, rfl, rfl⟩, hw, SepAlg.join_comm (SepAlg.join_emp w)⟩

/-- Availability of the unit refill of a precise standard-heap predicate
is equivalent to being emp at every environment. -/
theorem available_iff_emp (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    (Q.wk (A := .unit)).Avail ↔ Q = .emp := by
  constructor
  · intro h
    have empty : Q.Entails .emp := by
      intro γ u hu
      obtain ⟨x, v, hv, w, j⟩ := h γ u
      have eq : u = v := (hd γ j (SepAlg.join_comm j) (a₁ := x) (a₂ := ()) hv hu).2
      rw [← eq] at j
      change u = Heap.empty
      apply Heap.ext_val
      funext a
      change u.val a = none
      by_contra hn
      have mem := (u.hdom a).mpr hn
      exact Finset.disjoint_left.mp j.1 mem mem
    apply Assn.ext
    intro γ
    apply Set.Subset.antisymm (empty γ)
    rintro _ rfl
    obtain ⟨x, u, hu, _⟩ := h γ SepAlg.emp
    exact (show u = SepAlg.emp from empty γ hu) ▸ hu
  · rintro rfl γ w
    exact ⟨(), SepAlg.emp, rfl, w, SepAlg.join_emp w⟩

/-- Any two placements agree for a predicate owning no cells,
including when the primitive frees or allocates. -/
theorem empty_placement {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ (spec f).G}
    {r : CTm T (sig.etrg f :: Γ) k .reg} (p t : Placement) (empty : Q.Entails .emp)
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.eqReg b L (p.region Q f v r) (t.region Q f v r) (input Q ((spec f).preAt v e) F)) := by
  have hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate :=
    fun γ _ _ _ _ _ _ _ j j' hq hq' => emp_precise γ j j' (empty γ hq) (empty γ hq')
  have post := erase_empty (b := b) (Q := Q.wk (A := sig.etrg f)) (fun γ => empty γ.1) h
  rw [star_left_comm] at post
  have eq := CDer.congOp (Sg := specs 𝔸) (L := L) (F := (liftA T Q).star F) v e post
  rw [star_left_comm] at eq
  have ty := typed .after hd h
  have both := (erase_empty (b := b) empty ty).transReg eq
  have reduce (i : Placement) :
      D (.eqReg b L (i.region Q f v r) (.op f v r) (input Q ((spec f).preAt v e) F)) := by
    cases i
    · exact (UpTo.congruence closed hd eq.symmReg).transReg both
    · exact eq
    · exact both
  exact (reduce p).transReg (reduce t).symmReg

end SSA.HavocDerivations.Proofs
