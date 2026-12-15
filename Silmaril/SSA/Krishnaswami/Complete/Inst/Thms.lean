module

public import Silmaril.SSA.Krishnaswami.Complete.Inst.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Complete.Inst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Inst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

/-- A substitution out of a one-variable context is determined by its value at the variable. -/
theorem Subst.eq_one {Γ : Ctx S} {A : S.Ty} (σ : Subst [A] Γ) : σ = Subst.one (σ .z) :=
  Subst.proof_eq_one σ

namespace Tm

/-- Every substitution into a term in one variable is an instantiation. -/
@[tmnorm]
theorem subst_eq_inst {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (σ : Subst [A] Γ) :
    a.subst σ = a.inst (σ .z) :=
  proof_subst_eq_inst a σ

/-- Every renaming of a term in one variable is an instantiation. -/
@[tmnorm]
theorem ren_eq_inst {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (ρ : Ren [A] Γ) :
    a.ren ρ = a.inst (.var (ρ .z)) :=
  proof_ren_eq_inst a ρ

@[tmnorm]
theorem inst_subst {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (v : Tm S .pure Γ A)
    (σ : Subst Γ Δ) : (a.inst v).subst σ = a.inst (v.subst σ) :=
  proof_inst_subst a v σ

@[tmnorm]
theorem inst_ren {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (v : Tm S .pure Γ A)
    (ρ : Ren Γ Δ) : (a.inst v).ren ρ = a.inst (v.ren ρ) :=
  proof_inst_ren a v ρ

@[tmnorm]
theorem inst_inst {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (a : Tm S ε [B] C) (v : Tm S .pure [A] B)
    (w : Tm S .pure Γ A) : (a.inst v).inst w = a.inst (v.inst w) :=
  proof_inst_inst a v w

/-- Instantiating the variable at itself does nothing. -/
@[tmnorm]
theorem inst_var {ε : Eff} {A B : S.Ty} (a : Tm S ε [A] B) : a.inst (.var .z) = a :=
  proof_inst_var a

/-- Subsumption commutes with instantiation. -/
theorem up_inst {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure [A] B) (w : Tm S .pure Γ A) :
    (v.inst w).up (ε := ε) = v.up.inst w :=
  proof_up_inst v w

/-! `tmnorm` keeps a subsumption outside of a substitution. -/

@[tmnorm]
theorem inst_up {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure [A] B) (w : Tm S .pure Γ A) :
    (v.up : Tm S ε [A] B).inst w = (v.inst w).up :=
  proof_inst_up v w

@[tmnorm]
theorem subst_up {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (v.up : Tm S ε Γ A).subst σ = (v.subst σ).up :=
  proof_subst_up v σ

@[tmnorm]
theorem ren_up {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (v.up : Tm S ε Γ A).ren ρ = (v.ren ρ).up :=
  proof_ren_up v ρ

/-! ### Instantiation and the term formers -/

section Formers

variable {ε : Eff} {Γ : Ctx S} {X : S.Ty} (v : Tm S .pure Γ X)

@[tmnorm] theorem var_inst : (Tm.var .z : Tm S ε [X] X).inst v = v.up :=
  proof_var_inst v

@[tmnorm] theorem pop_inst (p : S.POp) (a : Tm S ε [X] (S.psrc p)) :
    (Tm.pop p a).inst v = .pop p (a.inst v) :=
  proof_pop_inst v p a

@[tmnorm] theorem eop_inst (f : S.EOp) (a : Tm S .imp [X] (S.esrc f)) :
    (Tm.eop f a).inst v = .eop f (a.inst v) :=
  proof_eop_inst v f a

@[tmnorm] theorem let_inst {A B : S.Ty} (a : Tm S ε [X] A) (b : Tm S ε [A, X] B) :
    (Tm.let_ a b).inst v = .let_ (a.inst v) (b.subst (Subst.one v).lift) :=
  proof_let_inst v a b

@[tmnorm] theorem unit_inst : (Tm.unit : Tm S ε [X] .unit).inst v = .unit :=
  proof_unit_inst v

@[tmnorm] theorem pair_inst {A B : S.Ty} (a : Tm S ε [X] A) (b : Tm S ε [X] B) :
    (Tm.pair a b).inst v = .pair (a.inst v) (b.inst v) :=
  proof_pair_inst v a b

@[tmnorm] theorem letpair_inst {A B C : S.Ty} (a : Tm S ε [X] (.prod A B))
    (c : Tm S ε [B, A, X] C) :
    (Tm.letpair a c).inst v = .letpair (a.inst v) (c.subst (Subst.one v).lift.lift) :=
  proof_letpair_inst v a c

@[tmnorm] theorem inl_inst {A B : S.Ty} (a : Tm S ε [X] A) :
    (Tm.inl (B := B) a).inst v = .inl (a.inst v) :=
  proof_inl_inst v a

@[tmnorm] theorem inr_inst {A B : S.Ty} (a : Tm S ε [X] B) :
    (Tm.inr (A := A) a).inst v = .inr (a.inst v) :=
  proof_inr_inst v a

@[tmnorm] theorem case_inst {A B C : S.Ty} (a : Tm S ε [X] (.sum A B)) (b : Tm S ε [A, X] C)
    (c : Tm S ε [B, X] C) :
    (Tm.case a b c).inst v
      = .case (a.inst v) (b.subst (Subst.one v).lift) (c.subst (Subst.one v).lift) :=
  proof_case_inst v a b c

@[tmnorm] theorem abort_inst {A : S.Ty} (a : Tm S ε [X] .zero) :
    (Tm.abort (A := A) a).inst v = .abort (a.inst v) :=
  proof_abort_inst v a

@[tmnorm] theorem iter_inst {A B : S.Ty} (a : Tm S .imp [X] A) (b : Tm S .imp [A, X] (.sum B A)) :
    (Tm.iter a b).inst v = .iter (a.inst v) (b.subst (Subst.one v).lift) :=
  proof_iter_inst v a b

end Formers

section Proj

variable {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty}

@[tmnorm] theorem pr₁_subst (a : Tm S ε Γ (.prod A B)) (σ : Subst Γ Δ) :
    (pr₁ a).subst σ = pr₁ (a.subst σ) :=
  proof_pr₁_subst a σ

@[tmnorm] theorem pr₂_subst (a : Tm S ε Γ (.prod A B)) (σ : Subst Γ Δ) :
    (pr₂ a).subst σ = pr₂ (a.subst σ) :=
  proof_pr₂_subst a σ

@[tmnorm] theorem pr₁_ren (a : Tm S ε Γ (.prod A B)) (ρ : Ren Γ Δ) :
    (pr₁ a).ren ρ = pr₁ (a.ren ρ) :=
  proof_pr₁_ren a ρ

@[tmnorm] theorem pr₂_ren (a : Tm S ε Γ (.prod A B)) (ρ : Ren Γ Δ) :
    (pr₂ a).ren ρ = pr₂ (a.ren ρ) :=
  proof_pr₂_ren a ρ

@[tmnorm] theorem pr₁_inst {X : S.Ty} (a : Tm S ε [X] (.prod A B)) (v : Tm S .pure Γ X) :
    (pr₁ a).inst v = pr₁ (a.inst v) :=
  proof_pr₁_inst a v

@[tmnorm] theorem pr₂_inst {X : S.Ty} (a : Tm S ε [X] (.prod A B)) (v : Tm S .pure Γ X) :
    (pr₂ a).inst v = pr₂ (a.inst v) :=
  proof_pr₂_inst a v

@[tmnorm] theorem pr₁_up (v : Tm S .pure Γ (.prod A B)) : (pr₁ v).up (ε := ε) = pr₁ v.up :=
  proof_pr₁_up v

@[tmnorm] theorem pr₂_up (v : Tm S .pure Γ (.prod A B)) : (pr₂ v).up (ε := ε) = pr₂ v.up :=
  proof_pr₂_up v

end Proj

end Tm

namespace PEqv

variable {Γ : Ctx S}

theorem refl {A : S.Ty} (v : Tm S .pure Γ A) : PEqv v v := Eqv.refl _

theorem rfl {A : S.Ty} {v : Tm S .pure Γ A} : PEqv v v := Eqv.refl _

theorem of_eq {A : S.Ty} {v w : Tm S .pure Γ A} (h : v = w) : PEqv v w := h ▸ Eqv.refl _

theorem symm {A : S.Ty} {v w : Tm S .pure Γ A} (h : PEqv v w) : PEqv w v := Eqv.symm h

theorem trans {A : S.Ty} {v w x : Tm S .pure Γ A} (h : PEqv v w) (h' : PEqv w x) : PEqv v x :=
  Eqv.trans h h'

/-! ### Congruence -/

theorem pop_congr (p : S.POp) {v v' : Tm S .pure Γ (S.psrc p)} (h : PEqv v v') :
    PEqv (pop p v) (pop p v') := by
  simpa only [PEqv, Tm.up] using Eqv.pop_congr p h

theorem let_congr {A B : S.Ty} {v v' : Tm S .pure Γ A} {w w' : Tm S .pure (A :: Γ) B}
    (h : PEqv v v') (h' : PEqv w w') : PEqv (let_ v w) (let_ v' w') := by
  simpa only [PEqv, Tm.up] using Eqv.let_congr h h'

theorem pair_congr {A B : S.Ty} {v v' : Tm S .pure Γ A} {w w' : Tm S .pure Γ B}
    (h : PEqv v v') (h' : PEqv w w') : PEqv (pair v w) (pair v' w') := by
  simpa only [PEqv, Tm.up] using Eqv.pair_congr h h'

theorem letpair_congr {A B C : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
    {w w' : Tm S .pure (B :: A :: Γ) C} (h : PEqv v v') (h' : PEqv w w') :
    PEqv (letpair v w) (letpair v' w') := by
  simpa only [PEqv, Tm.up] using Eqv.letpair_congr h h'

theorem inl_congr {A B : S.Ty} {v v' : Tm S .pure Γ A} (h : PEqv v v') :
    PEqv (inl (B := B) v) (inl v') := by
  simpa only [PEqv, Tm.up] using Eqv.inl_congr h

theorem inr_congr {A B : S.Ty} {v v' : Tm S .pure Γ B} (h : PEqv v v') :
    PEqv (inr (A := A) v) (inr v') := by
  simpa only [PEqv, Tm.up] using Eqv.inr_congr h

theorem case_congr {A B C : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    {w₁ w₁' : Tm S .pure (A :: Γ) C} {w₂ w₂' : Tm S .pure (B :: Γ) C} (h : PEqv v v')
    (h₁ : PEqv w₁ w₁') (h₂ : PEqv w₂ w₂') : PEqv (case v w₁ w₂) (case v' w₁' w₂') := by
  simpa only [PEqv, Tm.up] using Eqv.case_congr h h₁ h₂

theorem abort_congr {A : S.Ty} {v v' : Tm S .pure Γ .zero} (h : PEqv v v') :
    PEqv (abort (A := A) v) (abort v') := by
  simpa only [PEqv, Tm.up] using Eqv.abort_congr h

theorem pr₁_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)} (h : PEqv v v') :
    PEqv (pr₁ v) (pr₁ v') := by
  simp only [PEqv, pr₁_up]
  exact Eqv.letpair_congr h (.refl (var (.s .z)))

theorem pr₂_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)} (h : PEqv v v') :
    PEqv (pr₂ v) (pr₂ v') := by
  simp only [PEqv, pr₂_up]
  exact Eqv.letpair_congr h (.refl (var .z))

/-- Provably equal pure terms give pointwise provably equal substitutions. -/
theorem one {A : S.Ty} {v v' : Tm S .pure Γ A} (h : PEqv v v') :
    SubstEqv (Subst.one v) (Subst.one v')
  | _, .z => h

/-- Instantiation of a pure term preserves provable equality, in both arguments. -/
theorem inst_congr {A B : S.Ty} {u u' : Tm S .pure [A] B} {v v' : Tm S .pure Γ A}
    (hu : PEqv u u') (hv : PEqv v v') : PEqv (u.inst v) (u'.inst v') := by
  simp only [PEqv, up_inst]
  exact Eqv.subst_congr hu hv.one

theorem inst_congr_right {A B : S.Ty} (u : Tm S .pure [A] B) {v v' : Tm S .pure Γ A}
    (hv : PEqv v v') : PEqv (u.inst v) (u.inst v') :=
  inst_congr (.refl u) hv

/-- Substitution in a pure term preserves provable equality. -/
theorem subst {Δ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (h : PEqv v v') (σ : Subst Γ Δ) :
    PEqv (v.subst σ) (v'.subst σ) := by
  simp only [PEqv, up_subst]
  exact Eqv.subst h σ

/-- Renaming a pure term preserves provable equality. -/
theorem ren {Δ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (h : PEqv v v') (ρ : Ren Γ Δ) :
    PEqv (v.ren ρ) (v'.ren ρ) := by
  simp only [PEqv, up_ren]
  exact Eqv.ren h ρ

/-! ### The rules for pure pairs and the unit -/

/-- β for the first projection of a pure pair. -/
theorem pr₁_pair {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    PEqv (pr₁ (pair v w)) v :=
  proof_pr₁_pair v w

/-- β for the second projection of a pure pair. -/
theorem pr₂_pair {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    PEqv (pr₂ (pair v w)) w :=
  proof_pr₂_pair v w

/-- β for the first projection, after a provable equality. -/
theorem pr₁_beta {A B : S.Ty} {t : Tm S .pure Γ (.prod A B)} {v : Tm S .pure Γ A}
    {w : Tm S .pure Γ B} (h : PEqv t (pair v w)) : PEqv (pr₁ t) v :=
  (pr₁_congr h).trans (pr₁_pair v w)

/-- β for the second projection, after a provable equality. -/
theorem pr₂_beta {A B : S.Ty} {t : Tm S .pure Γ (.prod A B)} {v : Tm S .pure Γ A}
    {w : Tm S .pure Γ B} (h : PEqv t (pair v w)) : PEqv (pr₂ t) w :=
  (pr₂_congr h).trans (pr₂_pair v w)

/-- η for pure pairs: `(π₁ v, π₂ v) ≈ v`. -/
theorem pair_eta {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) : PEqv (pair (pr₁ v) (pr₂ v)) v :=
  proof_pair_eta v

/-- η for the unit type. -/
theorem unit_eta (v : Tm S .pure Γ .unit) : PEqv v unit := by
  simpa only [PEqv, Tm.up] using Eqv.unit_eta v

end PEqv

namespace Tm.IsPure

variable {Γ : Ctx S}

theorem up {A : S.Ty} (v : Tm S .pure Γ A) : (v.up : Tm S .imp Γ A).IsPure := ⟨v, rfl⟩

theorem var {A : S.Ty} (x : Var Γ A) : (Tm.var x : Tm S .imp Γ A).IsPure :=
  ⟨.var x, by simp only [Tm.up]⟩

theorem unit : (Tm.unit : Tm S .imp Γ .unit).IsPure := ⟨.unit, by simp only [Tm.up]⟩

theorem pair {A B : S.Ty} {a : Tm S .imp Γ A} {b : Tm S .imp Γ B} (ha : a.IsPure)
    (hb : b.IsPure) : (Tm.pair a b).IsPure := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb
  exact ⟨.pair v w, by simp only [Tm.up]⟩

theorem inl {A B : S.Ty} {a : Tm S .imp Γ A} (ha : a.IsPure) : (Tm.inl (B := B) a).IsPure := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨.inl v, by simp only [Tm.up]⟩

theorem inr {A B : S.Ty} {a : Tm S .imp Γ B} (ha : a.IsPure) : (Tm.inr (A := A) a).IsPure := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨.inr v, by simp only [Tm.up]⟩

theorem pr₁ {A B : S.Ty} {a : Tm S .imp Γ (.prod A B)} (ha : a.IsPure) : (Tm.pr₁ a).IsPure := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨.pr₁ v, pr₁_up v⟩

theorem pr₂ {A B : S.Ty} {a : Tm S .imp Γ (.prod A B)} (ha : a.IsPure) : (Tm.pr₂ a).IsPure := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨.pr₂ v, pr₂_up v⟩

end Tm.IsPure

namespace Eqv

variable {Γ : Ctx S}

/-- Instantiation preserves provable equality, in both arguments. -/
theorem inst_congr {A B : S.Ty} {a a' : Tm S .imp [A] B} {v v' : Tm S .pure Γ A}
    (ha : Eqv a a') (hv : PEqv v v') : Eqv (a.inst v) (a'.inst v') :=
  Eqv.subst_congr ha hv.one

theorem inst_congr_right {A B : S.Ty} (a : Tm S .imp [A] B) {v v' : Tm S .pure Γ A}
    (hv : PEqv v v') : Eqv (a.inst v) (a.inst v') :=
  inst_congr (.refl a) hv

theorem inst {A B : S.Ty} {a a' : Tm S .imp [A] B} (ha : Eqv a a') (v : Tm S .pure Γ A) :
    Eqv (a.inst v) (a'.inst v) :=
  Eqv.subst ha _

theorem pr₁_congr {A B : S.Ty} {a a' : Tm S .imp Γ (.prod A B)} (h : Eqv a a') :
    Eqv (pr₁ a) (pr₁ a') :=
  Eqv.letpair_congr h (.refl _)

theorem pr₂_congr {A B : S.Ty} {a a' : Tm S .imp Γ (.prod A B)} (h : Eqv a a') :
    Eqv (pr₂ a) (pr₂ a') :=
  Eqv.letpair_congr h (.refl _)

/-- β for the first projection of a pair of subsumed pure terms. -/
theorem pr₁_pair {A B : S.Ty} {a : Tm S .imp Γ A} {b : Tm S .imp Γ B} (ha : a.IsPure)
    (hb : b.IsPure) : Eqv (pr₁ (pair a b)) a := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb
  simpa only [PEqv, tmnorm] using PEqv.pr₁_pair v w

/-- β for the second projection of a pair of subsumed pure terms. -/
theorem pr₂_pair {A B : S.Ty} {a : Tm S .imp Γ A} {b : Tm S .imp Γ B} (ha : a.IsPure)
    (hb : b.IsPure) : Eqv (pr₂ (pair a b)) b := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb
  simpa only [PEqv, tmnorm] using PEqv.pr₂_pair v w

/-- β for the first projection, after a provable equality. -/
theorem pr₁_beta {A B : S.Ty} {t : Tm S .imp Γ (.prod A B)} {a : Tm S .imp Γ A}
    {b : Tm S .imp Γ B} (h : Eqv t (pair a b)) (ha : a.IsPure) (hb : b.IsPure) :
    Eqv (pr₁ t) a :=
  (pr₁_congr h).trans (pr₁_pair ha hb)

/-- β for the second projection, after a provable equality. -/
theorem pr₂_beta {A B : S.Ty} {t : Tm S .imp Γ (.prod A B)} {a : Tm S .imp Γ A}
    {b : Tm S .imp Γ B} (h : Eqv t (pair a b)) (ha : a.IsPure) (hb : b.IsPure) :
    Eqv (pr₂ t) b :=
  (pr₂_congr h).trans (pr₂_pair ha hb)

end Eqv

/-- Prove that a term is the subsumption of a pure term. -/
syntax "tm_pure" : tactic

macro_rules
  | `(tactic| tm_pure) => `(tactic| first
      | exact Tm.IsPure.var _
      | exact Tm.IsPure.up _
      | exact Tm.IsPure.unit
      | (refine Tm.IsPure.pr₁ ?_; tm_pure)
      | (refine Tm.IsPure.pr₂ ?_; tm_pure)
      | (refine Tm.IsPure.pair ?_ ?_ <;> tm_pure)
      | (refine Tm.IsPure.inl ?_; tm_pure)
      | (refine Tm.IsPure.inr ?_; tm_pure))

/-! ## Contracting the projections of pairs

`tm_norm` proves a goal `a ≈ ?a'`, choosing `?a'`: it descends through the term formers and
contracts `π₁ (v, w)` and `π₂ (v, w)` wherever a pure pair meets a projection, in the term and
in the pure terms at which its subterms are instantiated.  `tm_beta` applies it to both sides of
a goal `a ≈ a'` and leaves the goal between the two results. -/

/-- Prove `a ≈ ?a'`, contracting the projections of pure pairs in `a`. -/
syntax "tm_norm" : tactic

macro_rules
  | `(tactic| tm_norm) => `(tactic| first
      | (apply PEqv.pr₁_beta; tm_norm)
      | (apply PEqv.pr₂_beta; tm_norm)
      | (apply PEqv.pr₁_congr; tm_norm)
      | (apply PEqv.pr₂_congr; tm_norm)
      | (apply PEqv.pair_congr <;> tm_norm)
      | (apply PEqv.inl_congr; tm_norm)
      | (apply PEqv.inr_congr; tm_norm)
      | (apply PEqv.inst_congr_right; tm_norm)
      | (apply PEqv.pop_congr; tm_norm)
      | (apply PEqv.abort_congr; tm_norm)
      | (apply PEqv.case_congr <;> tm_norm)
      | (apply PEqv.let_congr <;> tm_norm)
      | (apply PEqv.letpair_congr <;> tm_norm)
      | (apply Eqv.pr₁_beta <;> first | tm_norm | tm_pure)
      | (apply Eqv.pr₂_beta <;> first | tm_norm | tm_pure)
      | (apply Eqv.pr₁_congr; tm_norm)
      | (apply Eqv.pr₂_congr; tm_norm)
      | (apply Eqv.inst_congr_right; tm_norm)
      | (apply Eqv.pair_congr <;> tm_norm)
      | (apply Eqv.inl_congr; tm_norm)
      | (apply Eqv.inr_congr; tm_norm)
      | (apply Eqv.pop_congr; tm_norm)
      | (apply Eqv.eop_congr; tm_norm)
      | (apply Eqv.abort_congr; tm_norm)
      | (apply Eqv.case_congr <;> tm_norm)
      | (apply Eqv.let_congr <;> tm_norm)
      | (apply Eqv.letpair_congr <;> tm_norm)
      | (apply Eqv.iter_congr <;> tm_norm)
      | exact Eqv.refl _)

/-- Contract the projections of pure pairs in both sides of a goal `a ≈ a'`. -/
macro "tm_beta" : tactic =>
  `(tactic| refine Eqv.trans (by tm_norm) (Eqv.trans ?_ (Eqv.symm (by tm_norm))))

end SSA
