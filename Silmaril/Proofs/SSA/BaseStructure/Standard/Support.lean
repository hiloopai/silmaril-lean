module

public import Silmaril.SSA.BaseStructure.Standard.Defs

/-!
# Protecting names in refinements

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx Std.sig} {A : Std.sig.Ty}

structure Mask (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Γ Δ : Ctx Std.sig) where
  σ : Subst Γ Δ
  names : (Std.model 𝔸).env Δ → Finset 𝔸
  sub : ∀ δ, names δ ⊆ supp δ
  smul : ∀ (π : FinPerm 𝔸) δ x, x ∈ names (π • δ) ↔ π⁻¹ x ∈ names δ

namespace Mask

variable (g : Mask 𝔸 Γ Δ)

/-- Protect the names made visible by moving into the target context. -/
noncomputable def extra (σ : Subst Γ Δ) : Mask 𝔸 Γ Δ where
  σ := σ
  names δ := supp δ \ supp ((Std.model 𝔸).substEnv σ δ)
  sub _ := Finset.sdiff_subset
  smul _ _ _ := by simp only [Model.substEnv_smul, Finset.mem_sdiff, mem_supp_smul]

/-- Bound variables do not change the protected set. -/
def lift : Mask 𝔸 (A :: Γ) (A :: Δ) where
  σ := g.σ.lift
  names δ := g.names δ.1
  sub δ := (g.sub _).trans (by rw [show supp (𝔸 := 𝔸) δ = _ from supp_cons δ.1 δ.2]; exact Finset.subset_union_left)
  smul π δ x := g.smul π δ.1 x

noncomputable def old (δ : (Std.model 𝔸).env Δ) : (Std.model 𝔸).env Γ :=
  (Std.model 𝔸).substEnv g.σ δ

theorem old_pair (δ : (Std.model 𝔸).env Δ) (a : (Std.model 𝔸).ty A) :
    g.lift.old (δ, a) = (g.old δ, a) := Model.substEnv_lift _ _ _ _

def Safe (D : Finset 𝔸) {X : Type} [Nominal 𝔸 X] (x : X) : Prop := Disjoint (supp x) D

theorem safe_cons (D : Finset 𝔸) (γ : (Std.model 𝔸).env Γ) (a : (Std.model 𝔸).ty A) :
    Safe D ((γ, a) : (Std.model 𝔸).env (A :: Γ)) ↔ Safe D γ ∧ Safe D a := by
  unfold Safe
  rw [supp_cons γ a, Finset.disjoint_union_left]

theorem safe_join (D : Finset 𝔸) {p q w : Heap 𝔸} (hj : Join p q w) :
    Safe D w ↔ Safe D p ∧ Safe D q := by
  simp only [Safe, Heap.w1 _ _ _ hj, Finset.disjoint_union_left]

theorem safe_val (D : Finset 𝔸) (γ : (Std.model 𝔸).env Γ) (v : Tm Std.sig .pure Γ A)
    (h : Safe D γ) : Safe D ((Std.model 𝔸).val v γ) := h.mono_left (supp_val v γ)

theorem safe_smul {X : Type} [Nominal 𝔸 X] {x : X} {δ : (Std.model 𝔸).env Δ}
    (h : Safe (g.names δ) x) (π : FinPerm 𝔸) : Safe (g.names (π • δ)) (π • x) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp h (mem_supp_smul.mp hx) ((g.smul _ _ _).mp hy)

noncomputable def pre (P : Assn (Std.model 𝔸) Γ) : Assn (Std.model 𝔸) Δ where
  sat δ := {w | w ∈ P.sat (g.old δ) ∧ Safe (g.names δ) (g.old δ) ∧ Safe (g.names δ) w}
  smul_mem π δ w h := by
    simp only [old, Model.substEnv_smul, Set.mem_ofPred_eq]
    exact ⟨P.smul_mem π _ _ h.1, g.safe_smul h.2.1 π, g.safe_smul h.2.2 π⟩

theorem pre_pair (P : Assn (Std.model 𝔸) (A :: Γ)) (δ : (Std.model 𝔸).env Δ)
    (a : (Std.model 𝔸).ty A) (w : Heap 𝔸) :
    w ∈ (g.lift.pre P).sat (δ, a) ↔
    w ∈ P.sat (g.old δ, a) ∧ Safe (g.names δ) (g.old δ) ∧ Safe (g.names δ) a ∧ Safe (g.names δ) w := by
  simp only [pre, Set.mem_ofPred_eq]
  rw [old_pair, safe_cons, and_assoc]
  rfl

noncomputable def lab : {l : Std.sig.LTy} → LTyR (Std.model 𝔸) Γ l → LTyR (Std.model 𝔸) Δ l
  | _, .arr A P ε => .arr A (g.lift.pre P) ε
  | _, .prod L M => .prod (lab L) (lab M)
  | _, .top => .top

variable {l : Std.sig.LTy}

theorem mono {L M : LTyR (Std.model 𝔸) Γ l} (h : SubD L M) : SubD (g.lab L) (g.lab M) := by
  induction h with
  | arr h he => exact .arr (fun _ _ hw => ⟨h _ hw.1, hw.2⟩) he
  | prod _ _ ih ih' => exact .prod ih ih'
  | top => exact .top

theorem under (L : LTyR (Std.model 𝔸) Γ l) : SubD ((g.lab L).wk (A := A)) (g.lift.lab L.wk) := by
  induction L with
  | arr B P ε =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨⟨δ, a⟩, b⟩ w hw
    obtain ⟨hu, he, hb, hs⟩ := (g.lift.pre_pair _ (δ, a) b w).mp hw
    rw [old_pair] at hu he
    exact (g.pre_pair P δ b w).mpr ⟨hu, ((safe_cons _ _ _).mp he).1, hb, hs⟩
  | prod _ _ ih ih' => exact .prod ih ih'
  | top => exact .top

theorem seq (L : LTyR (Std.model 𝔸) Γ l) (φ : Fx) : g.lab (L.seq φ) = (g.lab L).seq φ := by
  induction L <;> simp_all [lab, LTyR.seq]

theorem pre_or (P Q : Assn (Std.model 𝔸) Γ) : g.pre (P.or Q) = (g.pre P).or (g.pre Q) :=
  Assn.ext fun _ => Set.ext fun _ => or_and_right

theorem meet (L M : LTyR (Std.model 𝔸) Γ l) : g.lab (L.meet M) = (g.lab L).meet (g.lab M) := by
  induction L <;> cases M <;> simp_all [lab, LTyR.meet, pre_or]

theorem pre_star (P F : Assn (Std.model 𝔸) Γ) : g.pre (P.star F) = (g.pre P).star (g.pre F) := by
  apply Assn.ext
  intro δ
  apply Set.ext
  intro w
  constructor
  · rintro ⟨⟨p, q, hp, hq, hj⟩, he, hw⟩
    obtain ⟨hs, ht⟩ := (safe_join _ hj).mp hw
    exact ⟨p, q, ⟨hp, he, hs⟩, ⟨hq, he, ht⟩, hj⟩
  · rintro ⟨p, q, ⟨hp, he, hs⟩, ⟨hq, _, ht⟩, hj⟩
    exact ⟨⟨p, q, hp, hq, hj⟩, he, (safe_join _ hj).mpr ⟨hs, ht⟩⟩

theorem pre_and (P F : Assn (Std.model 𝔸) Γ) : g.pre (P.and F) = (g.pre P).and (g.pre F) :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩

theorem star (L : LTyR (Std.model 𝔸) Γ l) (F : Assn (Std.model 𝔸) Γ) :
    g.lab (L.star F) = (g.lab L).star (g.pre F) := by
  induction L with
  | top => rfl
  | prod _ _ ih ih' => exact congrArg₂ LTyR.prod ih ih'
  | arr A P ε =>
    refine congrArg (fun H => LTyR.arr A H ε) (Assn.ext fun ⟨δ, a⟩ => Set.ext fun w => ?_)
    rw [g.pre_pair]
    constructor
    · rintro ⟨⟨p, q, hp, hq, hj⟩, he, ha, hw⟩
      obtain ⟨hs, ht⟩ := (safe_join _ hj).mp hw
      exact ⟨p, q, (g.pre_pair _ _ _ _).mpr ⟨hp, he, ha, hs⟩, ⟨hq, he, ht⟩, hj⟩
    · rintro ⟨p, q, hp, ⟨hq, _, ht⟩, hj⟩
      obtain ⟨hu, he, ha, hs⟩ := (g.pre_pair _ _ _ _).mp hp
      exact ⟨⟨p, q, hu, hq, hj⟩, he, ha, (safe_join _ hj).mpr ⟨hs, ht⟩⟩

theorem conj (L : LTyR (Std.model 𝔸) Γ l) (F : Assn (Std.model 𝔸) Γ) :
    g.lab (L.and F) = (g.lab L).and (g.pre F) := by
  induction L with
  | top => rfl
  | prod _ _ ih ih' => exact congrArg₂ LTyR.prod ih ih'
  | arr A P ε =>
    refine congrArg (fun H => LTyR.arr A H ε) (Assn.ext fun ⟨δ, a⟩ => Set.ext fun w => ?_)
    rw [g.pre_pair]
    constructor
    · rintro ⟨⟨hp, hq⟩, he, ha, hw⟩
      exact ⟨(g.pre_pair _ _ _ _).mpr ⟨hp, he, ha, hw⟩, ⟨hq, he, hw⟩⟩
    · rintro ⟨hp, ⟨hq, _⟩⟩
      obtain ⟨hu, he, ha, hw⟩ := (g.pre_pair _ _ _ _).mp hp
      exact ⟨⟨hu, hq⟩, he, ha, hw⟩

/-- Move a ghost witness while fixing all the data in its proposition. -/
theorem freshen {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {D : Finset 𝔸} (a : X) (b : Y) (h : Safe D b) :
    ∃ π : FinPerm 𝔸, π • b = b ∧ Safe D (π • a) := by
  obtain ⟨π, hf, hd⟩ := exists_fresh_perm D (supp b) (supp a) h.symm
  have hb : π • b = b := smul_eq_of_fixes_supp hf
  refine ⟨π⁻¹, by rw [inv_smul_eq_iff, hb], Finset.disjoint_left.mpr fun x hx hy => ?_⟩
  rw [mem_supp_smul, inv_inv] at hx
  exact Finset.disjoint_left.mp hd (Finset.mem_map.mpr ⟨x, hy, rfl⟩) hx

theorem safe_pair {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {x : X} {y : Y} (h : Safe D x) (h' : Safe D y) : Safe D (x, y) := by
  rw [Safe, supp_prod, Finset.disjoint_union_left]
  exact ⟨h, h'⟩

theorem pre_ex (P : Assn (Std.model 𝔸) (A :: Γ)) : (g.pre P.ex).Entails (g.lift.pre P).ex := by
  rintro δ w ⟨⟨a, ha⟩, he, hw⟩
  obtain ⟨π, h, hs⟩ := freshen a (g.old δ, w) (safe_pair he hw)
  have he' : π • g.old δ = g.old δ := congrArg Prod.fst h
  have hw' : π • w = w := congrArg Prod.snd h
  have hp := P.smul_mem π _ _ ha
  change π • w ∈ P.sat (π • g.old δ, π • a) at hp
  rw [he', hw'] at hp
  exact ⟨π • a, (g.pre_pair P _ _ _).mpr ⟨hp, he, hs, hw⟩⟩

theorem ex (M : LTyR (Std.model 𝔸) (A :: Γ) l) : SubD (g.lift.lab M).ex (g.lab M.ex) := by
  induction M with
  | top => exact .top
  | prod _ _ ih ih' => exact .prod ih ih'
  | arr B P ε =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨δ, b⟩ w hw
    obtain ⟨⟨a, hp⟩, he, hb, hw⟩ := (g.pre_pair _ _ _ _).mp hw
    obtain ⟨π, h, hs⟩ := freshen a (g.old δ, b, w) (safe_pair he (safe_pair hb hw))
    have he' : π • g.old δ = g.old δ := congrArg Prod.fst h
    have hb' : π • b = b := congrArg (fun x => x.2.1) h
    have hw' : π • w = w := congrArg (fun x => x.2.2) h
    have hh := P.smul_mem π ((g.old δ, a), b) w hp
    change π • w ∈ P.sat ((π • g.old δ, π • a), π • b) at hh
    rw [he', hb', hw'] at hh
    refine ⟨π • a, (g.lift.pre_pair P (δ, π • a) b w).mpr ?_⟩
    rw [old_pair, safe_cons]
    exact ⟨hh, ⟨he, hs⟩, hb, hw⟩

theorem lower (M : LTyR (Std.model 𝔸) (A :: Γ) l)
    (ρ : (Std.model 𝔸).ty A → (Std.model 𝔸).ty A → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    SubD ((g.lift.lab M).lower ρ hρ) (g.lift.lab (M.lower ρ hρ)) := by
  induction M with
  | top => exact .top
  | prod _ _ ih ih' => exact .prod ih ih'
  | arr B P ε =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨⟨δ, n⟩, b⟩ w hw
    have hh := (g.lift.pre_pair _ (δ, n) b w).mp hw
    rw [old_pair, safe_cons] at hh
    obtain ⟨⟨a, ha, hp⟩, ⟨he, hn⟩, hb, hw⟩ := hh
    obtain ⟨π, h, hs⟩ := freshen a (g.old δ, n, b, w)
      (safe_pair he (safe_pair hn (safe_pair hb hw)))
    have he' : π • g.old δ = g.old δ := congrArg Prod.fst h
    have hn' : π • n = n := congrArg (fun x => x.2.1) h
    have hb' : π • b = b := congrArg (fun x => x.2.2.1) h
    have hw' : π • w = w := congrArg (fun x => x.2.2.2) h
    have hh := P.smul_mem π ((g.old δ, a), b) w hp
    change π • w ∈ P.sat ((π • g.old δ, π • a), π • b) at hh
    rw [he', hb', hw'] at hh
    have hr := hρ π a n ha
    rw [hn'] at hr
    refine ⟨π • a, hr, (g.lift.pre_pair P (δ, π • a) b w).mpr ?_⟩
    rw [old_pair, safe_cons]
    exact ⟨hh, ⟨he, hs⟩, hb, hw⟩

end Mask
end SSA.BaseStructure.Standard.Proofs
