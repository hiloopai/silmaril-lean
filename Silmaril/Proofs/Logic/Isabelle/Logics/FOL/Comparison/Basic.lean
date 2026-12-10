module

public import Silmaril.Logic.Isabelle.Logics.FOL.Comparison.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Comparison

open Silmaril.Consequence Silmaril.Consequence.FirstOrder
open Silmaril.Logic.Isabelle.Logics.FOL Silmaril.Logic.Institution.Examples

variable {k m : ℕ}

private theorem lift_var (ρ : Fin k → Fin m) :
    UFOL.liftSubst (fun i => .var (ρ i) : Fin k → Term m) =
      (fun i => .var (UFOL.liftRename ρ i)) :=
  funext (Fin.cases rfl fun _ => rfl)

private theorem term_rename (ρ : Fin k → Fin m) (t : Term k) :
    t.rename ρ = t.subst (fun i => .var (ρ i)) := by
  induction t <;> simp [UFOL.Term.rename, UFOL.Term.subst, *]

private theorem rename (ρ : Fin k → Fin m) (P : UFOL.Formula signature k) :
    P.rename ρ = P.subst (fun i => .var (ρ i)) := by
  induction P generalizing m <;>
    simp [UFOL.Formula.rename, UFOL.Formula.subst, term_rename, lift_var, *]

theorem ofUFOL_subst (σ : Fin k → Term m) (P : UFOL.Formula signature k) :
    Formula.ofUFOL (P.subst σ) = (Formula.ofUFOL P).subst σ := by
  induction P generalizing m <;>
    simp [UFOL.Formula.subst, Formula.subst, Formula.ofUFOL, Formula.neg, *]

private theorem ofUFOL_shift (P : UFOL.Formula signature k) :
    Formula.ofUFOL P.shift = (Formula.ofUFOL P).shift := by
  rw [UFOL.Formula.shift, rename, ofUFOL_subst]

private theorem isBot_subst (σ : Fin k → Term m) (P : Formula k) :
    (P.subst σ).isBot = P.isBot := by
  cases P <;> rfl

theorem toUFOL_subst (σ : Fin k → Term m) (P : Formula k) :
    (P.subst σ).toUFOL = P.toUFOL.subst σ := by
  induction P generalizing m <;>
    simp only [Formula.subst, Formula.toUFOL, UFOL.Formula.subst, isBot_subst, *]
  case imp P Q hi hj =>
    cases Q.isBot <;> cases P.isBot <;> rfl

private theorem toUFOL_shift (P : Formula k) : P.shift.toUFOL = P.toUFOL.shift := by
  rw [UFOL.Formula.shift, rename, Formula.shift, toUFOL_subst]

private theorem ofUFOL_notBot (P : UFOL.Formula signature k) :
    (Formula.ofUFOL P).isBot = false := by
  cases P <;> rfl

theorem to_ofUFOL (P : UFOL.Formula signature k) : (Formula.ofUFOL P).toUFOL = P := by
  induction P <;> simp [Formula.ofUFOL, Formula.neg, Formula.toUFOL, ofUFOL_notBot, Formula.isBot.eq_1, *]

theorem seq_to_ofUFOL (j : ND.Seq signature) : (Seq.ofUFOL j).toUFOL = j := by
  obtain ⟨k, Γ, P⟩ := j
  simp [Seq.ofUFOL, Seq.toUFOL, List.map_map, Function.comp_def, to_ofUFOL]

private theorem inferStep {J : Type} {D : DerivationSystem.{0, 0} J} {Γ r ps j}
    (h : D.Instance r ps j) (hp : ∀ p ∈ ps, D.derives Γ p) : D.derives Γ j := by
  obtain ⟨ts, ht, rfl⟩ := DerivationSystem.exists_trees hp
  exact ⟨.infer r j ts, .infer h ht, rfl⟩

private theorem simulate {J K : Type} {D : DerivationSystem.{0, 0} J}
    {E : DerivationSystem.{0, 0} K} (f : J → K)
    (h : D.LocallySound (fun Γ p => E.derives Γ (f p))) {Γ j} (d : D.derives Γ j) :
    E.derives (Γ.map f) (f j) :=
  DerivationSystem.derives_soundFor h _ _ d _ fun _ hp =>
    ⟨.assume _, .assume (List.mem_map_of_mem hp), rfl⟩

private theorem map_subset {X Y : Type} (f : X → Y) {A B : List X} (h : A ⊆ B) :
    A.map f ⊆ B.map f := by
  intro _ hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact List.mem_map_of_mem (h hx)

section IntoIsabelle

variable {H : List Seq} {r : Rule} {a b j : Seq}

private theorem zero (h : Step r [] j) : system.derives H j :=
  inferStep (D := system) h (by simp)

private theorem one (h : Step r [a] j) (p : system.derives H a) : system.derives H j :=
  inferStep (D := system) h (List.forall_mem_singleton.mpr p)

private theorem two (h : Step r [a, b] j) (p : system.derives H a) (q : system.derives H b) :
    system.derives H j :=
  inferStep (D := system) h (List.forall_mem_cons.mpr ⟨p, List.forall_mem_singleton.mpr q⟩)

private theorem ofUFOL_step : nd.LocallySound (fun H j => system.derives H (Seq.ofUFOL j)) := by
  rintro H ⟨k, r⟩ _ _ ⟨hs, rfl, rfl⟩ hp
  cases r <;> simp only [ND.Rule.prems, ND.Rule.concl, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, Seq.ofUFOL, List.map_cons, Formula.ofUFOL] at hp ⊢
  case hyp => exact zero (.hyp (List.mem_map_of_mem (of_decide_eq_true hs)))
  case weaken =>
    apply one (.weaken ?_) hp
    exact map_subset _ (of_decide_eq_true hs)
  case ttIntro => exact one .impI (zero (.hyp (.head _)))
  case notIntro => exact one .impI (two .mp hp.2 hp.1)
  case notElim => exact one .falseE (two .mp hp.2 hp.1)
  case dne =>
    apply one .classical
    exact one .falseE (two .mp (one (.weaken (List.subset_cons_self ..)) hp)
      (zero (.hyp (.head _))))
  case andIntro => exact two .conjI hp.1 hp.2
  case andLeft => exact one .conjunct1 hp
  case andRight => exact one .conjunct2 hp
  case allIntro =>
    apply one .allI
    simpa only [List.map_map, Function.comp_def, ofUFOL_shift] using hp
  case allElim Γ P t =>
    rw [UFOL.Formula.inst, ofUFOL_subst]
    exact one (.spec t) hp
  case eqRefl => exact zero .refl
  case eqElim Γ P s t =>
    simp only [UFOL.Formula.inst, ofUFOL_subst] at hp ⊢
    exact two (.subst (Formula.ofUFOL P)) hp.1 hp.2

theorem ofUFOL_derives {Γ j} (d : nd.derives Γ j) :
    system.derives (Γ.map Seq.ofUFOL) (Seq.ofUFOL j) := by
  exact simulate Seq.ofUFOL ofUFOL_step d

end IntoIsabelle

section IntoUFOL

local notation "U" => UFOL.Formula signature
private abbrev Prf (H : List (ND.Seq signature)) (Γ : List (U k)) (P : U k) :=
  nd.derives H ⟨k, Γ, P⟩

variable {H : List (ND.Seq signature)} {Γ Δ : List (U k)} {P Q R : U k}

private theorem run (r : ND.Rule signature k) (hs : r.side = true)
    (hp : ∀ j ∈ r.prems, nd.derives H j) : nd.derives H r.concl :=
  inferStep (D := nd) (r := ⟨_, r⟩) ⟨hs, rfl, rfl⟩ hp

private theorem hyp (h : P ∈ Γ) : Prf H Γ P :=
  run (.hyp Γ P) (decide_eq_true h) (by simp [ND.Rule.prems])

private theorem head : Prf H (P :: Γ) P := hyp (.head _)

private theorem weaken (h : Γ ⊆ Δ) (p : Prf H Γ P) : Prf H Δ P :=
  run (.weaken Γ Δ P) (decide_eq_true h) (List.forall_mem_singleton.mpr p)

private theorem add (p : Prf H Γ P) : Prf H (Q :: Γ) P :=
  weaken (List.subset_cons_self ..) p

private theorem addSecond (p : Prf H (Q :: Γ) P) : Prf H (Q :: R :: Γ) P :=
  weaken (by simp [List.subset_def]; tauto) p

private theorem tt : Prf H Γ .tt :=
  run (.ttIntro Γ) rfl (by simp [ND.Rule.prems])

private theorem notI (p : Prf H (P :: Γ) Q) (q : Prf H (P :: Γ) (.not Q)) :
    Prf H Γ (.not P) :=
  run (.notIntro Γ P Q) rfl (List.forall_mem_cons.mpr ⟨p, List.forall_mem_singleton.mpr q⟩)

private theorem notE (p : Prf H Γ P) (q : Prf H Γ (.not P)) : Prf H Γ Q :=
  run (.notElim Γ P Q) rfl (List.forall_mem_cons.mpr ⟨p, List.forall_mem_singleton.mpr q⟩)

private theorem dne (p : Prf H Γ (.not (.not P))) : Prf H Γ P :=
  run (.dne Γ P) rfl (List.forall_mem_singleton.mpr p)

private theorem conj (p : Prf H Γ P) (q : Prf H Γ Q) : Prf H Γ (.and P Q) :=
  run (.andIntro Γ P Q) rfl (List.forall_mem_cons.mpr ⟨p, List.forall_mem_singleton.mpr q⟩)

private theorem left (p : Prf H Γ (.and P Q)) : Prf H Γ P :=
  run (.andLeft Γ P Q) rfl (List.forall_mem_singleton.mpr p)

private theorem right (p : Prf H Γ (.and P Q)) : Prf H Γ Q :=
  run (.andRight Γ P Q) rfl (List.forall_mem_singleton.mpr p)

private theorem allI {B : U (k + 1)} (p : Prf H (Γ.map UFOL.Formula.shift) B) :
    Prf H Γ (.all B) :=
  run (.allIntro Γ B) rfl (List.forall_mem_singleton.mpr p)

private theorem spec {B : U (k + 1)} (t : Term k) (p : Prf H Γ (.all B)) :
    Prf H Γ (B.inst t) :=
  run (.allElim Γ B t) rfl (List.forall_mem_singleton.mpr p)

private theorem contra (p : Prf H (P :: Γ) Q) : Prf H (.not Q :: Γ) (.not P) :=
  notI (addSecond p) (add head)

private theorem cut (p : Prf H Γ P) (q : Prf H (P :: Γ) Q) : Prf H Γ Q :=
  dne (notI (add p) (contra q))

private theorem impI (q : Prf H (P :: Γ) Q) : Prf H Γ (.not (.and P (.not Q))) :=
  notI (cut (left head) (addSecond q)) (right head)

private theorem mp (h : Prf H Γ (.not (.and P (.not Q)))) (p : Prf H Γ P) : Prf H Γ Q :=
  dne (notI (conj (add p) head) (add h))

private theorem disjE (h : Prf H Γ (.not (.and (.not P) (.not Q))))
    (p : Prf H (P :: Γ) R) (q : Prf H (Q :: Γ) R) : Prf H Γ R :=
  dne (notI (conj (contra p) (contra q)) (add h))

private theorem exE {B : U (k + 1)} (h : Prf H Γ (.not (.all (.not B))))
    (r : Prf H (B :: Γ.map UFOL.Formula.shift) R.shift) : Prf H Γ R := by
  have hc : Prf H ((.not R :: Γ).map UFOL.Formula.shift) (.not B) := contra r
  exact dne (notI (allI hc) (add h))

private theorem objectImpI {A B : Formula k} (q : Prf H (A.toUFOL :: Γ) B.toUFOL) :
    Prf H Γ (A.imp B).toUFOL := by
  simp only [Formula.toUFOL]
  split
  · rename_i hb
    have := B.isBot_iff.mp hb
    subst B
    split
    · exact tt
    · exact notI tt q
  · exact impI q

private theorem objectMP {A B : Formula k} (h : Prf H Γ (A.imp B).toUFOL)
    (p : Prf H Γ A.toUFOL) : Prf H Γ B.toUFOL := by
  simp only [Formula.toUFOL] at h
  split at h
  · rename_i hb
    have := B.isBot_iff.mp hb
    subst B
    split at h
    · rename_i ha
      have := A.isBot_iff.mp ha
      subst A
      exact p
    · exact notE p h
  · exact mp h p

private theorem objectClassical {A : Formula k}
    (q : Prf H (A.neg.toUFOL :: Γ) A.toUFOL) : Prf H Γ A.toUFOL := by
  have hn : Prf H (.not A.toUFOL :: Γ) A.neg.toUFOL := objectImpI (notE head (add head))
  exact dne (notI (cut hn (addSecond q)) head)

private theorem toUFOL_step : system.LocallySound (fun H j => nd.derives H j.toUFOL) := by
  intro H r ps j hr hp
  cases hr <;> simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, Seq.toUFOL, List.map_cons] at hp ⊢
  case hyp h => exact hyp (List.mem_map_of_mem h)
  case weaken h => exact weaken (map_subset _ h) hp
  case refl k Γ a => exact run (.eqRefl (Γ.map Formula.toUFOL) a) rfl (by simp [ND.Rule.prems])
  case subst k Γ a b P =>
    simp only [Formula.inst, toUFOL_subst] at hp ⊢
    exact run (.eqElim (Γ.map Formula.toUFOL) P.toUFOL a b) rfl
      (List.forall_mem_cons.mpr ⟨hp.1, List.forall_mem_singleton.mpr hp.2⟩)
  case conjI => exact conj hp.1 hp.2
  case conjunct1 => exact left hp
  case conjunct2 => exact right hp
  case disjI1 => exact notI (add hp) (left head)
  case disjI2 => exact notI (add hp) (right head)
  case disjE => exact disjE hp.1 hp.2.1 hp.2.2
  case impI => exact objectImpI hp
  case mp => exact objectMP hp.1 hp.2
  case falseE => exact notE tt hp
  case allI =>
    apply allI
    simpa only [List.map_map, Function.comp_def, toUFOL_shift] using hp
  case spec t =>
    rw [Formula.inst, toUFOL_subst]
    exact spec t hp
  case exI P t =>
    simp only [Formula.inst, toUFOL_subst] at hp
    exact notI (add hp) (spec (B := .not P.toUFOL) t head)
  case exE =>
    apply exE hp.1
    simpa only [List.map_map, Function.comp_def, toUFOL_shift] using hp.2
  case classical => exact objectClassical hp

theorem toUFOL_derives {Γ j} (d : system.derives Γ j) :
    nd.derives (Γ.map Seq.toUFOL) j.toUFOL := by
  exact simulate Seq.toUFOL toUFOL_step d

theorem derives_ofUFOL_iff (Γ : List (ND.Seq signature)) (j : ND.Seq signature) :
    system.derives (Γ.map Seq.ofUFOL) (Seq.ofUFOL j) ↔ nd.derives Γ j := by
  refine ⟨fun d => ?_, ofUFOL_derives⟩
  simpa [List.map_map, Function.comp_def, seq_to_ofUFOL] using toUFOL_derives d

end IntoUFOL

end Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Comparison
