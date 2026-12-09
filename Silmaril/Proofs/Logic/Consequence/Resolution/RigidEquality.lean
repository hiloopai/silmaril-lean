module

public import Silmaril.Logic.Consequence.Resolution.RigidEquality.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs
import Silmaril.Logic.Consequence.Resolution.Thms
import Silmaril.Logic.Smt.Euf.Thms

public section

namespace Silmaril.Proofs.Logic.Consequence.Resolution.RigidEquality

open Silmaril.Consequence
open Silmaril.Consequence.Resolution hiding Holds Rule
open Silmaril.Consequence.Resolution.RigidEquality
open Silmaril.Logic.Smt

theorem holds_eval {decls : Declarations} (model : Model decls) (t : SE) :
    Resolution.Holds (eval model) t ↔ eval model t := by
  induction t using eval.induct (decls := decls)
    (motive_2 := fun as => Resolution.HoldsAll (eval model) as ↔ evalAll model as)
    (motive_3 := fun as => Resolution.HoldsAny (eval model) as ↔ evalAny model as) with
  | case1 | case2 => simp [Resolution.Holds, eval]
  | case3 a ih => simp only [Resolution.Holds, eval]; exact not_congr ih
  | case4 as ih => simp only [Resolution.Holds, eval]; exact ih
  | case5 as ih => simp only [Resolution.Holds, eval]; exact ih
  | case6 | case7 => exact Iff.rfl
  | case8 t h1 h2 h3 h4 h5 h6 =>
    rw [Resolution.Holds.eq_def]
    split <;> first | rfl | (exfalso; simp_all)
  | case9 => simp [Resolution.HoldsAll, evalAll]
  | case10 a as iha ihas => simp only [Resolution.HoldsAll, evalAll]; exact and_congr iha ihas
  | case11 => simp [Resolution.HoldsAny, evalAny]
  | case12 a as iha ihas => simp only [Resolution.HoldsAny, evalAny]; exact or_congr iha ihas

theorem unit_iff {v : SE → Prop} {t : SE} : ClauseHolds v [t] ↔ Resolution.Holds v t := by
  simp [ClauseHolds]

/-- The value of a declared constant in the typed model. -/
noncomputable def value {decls : Declarations} (model : Model decls) {x sort : String}
    (hx : decls.lookup x = some sort) :=
  model.eval (Euf.Term.toSmt (A := signature decls)
    (.app (Symbol.rigid x hx) (fun i => i.elim0) : Euf.Term (signature decls) (.user sort)))

theorem termEq_iff {decls : Declarations} (model : Model decls) {x y sort : String}
    (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort) :
    termEq model (.atom x) (.atom y) ↔ value model hx = value model hy := by
  change (∃ (s : String) (hx' : decls.lookup x = some s) (hy' : decls.lookup y = some s),
    model.Holds (atom hx' hy').toSmt) ↔ _
  constructor
  · rintro ⟨s, hx', hy', h⟩
    cases Option.some.inj (hx.symm.trans hx')
    exact (Euf.Atom.holds_iff model _).1 h
  · exact fun h => ⟨sort, hx, hy, (Euf.Atom.holds_iff model _).2 h⟩

theorem eval_equal_boolean {decls : Declarations} (model : Model decls) {a b : SE}
    (ha : boolean decls a = true) (hb : boolean decls b = true) :
    eval model (equal a b) ↔ (eval model a ↔ eval model b) := by
  simp only [boolean, Bool.not_eq_true'] at ha hb
  simp [equal, eval, ha, hb]

theorem eval_equal_constant {decls : Declarations} (model : Model decls) {x y sort : String}
    (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort) :
    eval model (equal (.atom x) (.atom y)) ↔ value model hx = value model hy := by
  have : isConstant decls (.atom x) = true := by simp [isConstant, hx]
  simp only [equal, eval, this, Bool.true_or, ite_true]
  exact termEq_iff model hx hy

theorem eval_refl {decls : Declarations} (model : Model decls) (t : SE) :
    eval model (equal t t) := by
  cases hc : isConstant decls t with
  | false => exact (eval_equal_boolean model (by simp [boolean, hc]) (by simp [boolean, hc])).2 Iff.rfl
  | true =>
    cases t with
    | list => simp [isConstant] at hc
    | atom x =>
      simp only [isConstant] at hc
      obtain ⟨sort, hx⟩ := Option.isSome_iff_exists.1 hc
      exact (eval_equal_constant model hx hx).2 rfl

theorem eval_boolLiteral {decls : Declarations} (model : Model decls) (b : Bool) :
    eval model (boolLiteral b) ↔ b = true := by
  cases b <;> simp [boolLiteral, eval]

theorem ground_sound {decls : Declarations} (model : Model decls) (t : SE) :
    ∀ b, ground t = some b → (eval model t ↔ b = true) := by
  induction t using ground.induct
    (motive_2 := fun as => ∀ b, groundAny as = some b → (evalAny model as ↔ b = true))
    (motive_3 := fun as => ∀ b, groundAll as = some b → (evalAll model as ↔ b = true)) with
  | case1 => intro b h; simp [ground] at h; subst h; simp [eval]
  | case2 => intro b h; simp [ground] at h; subst h; simp [eval]
  | case3 a ih =>
    intro b h
    simp only [ground, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    simp only [eval, ih c hc]; cases c <;> simp
  | case4 as ih => intro b h; simp only [ground] at h; simp only [eval]; exact ih b h
  | case5 as ih => intro b h; simp only [ground] at h; simp only [eval]; exact ih b h
  | case6 t _ _ _ _ _ => intro b h; rw [ground.eq_def] at h; split at h <;> simp_all
  | case7 b h => simp [groundAny] at h; subst h; simp [evalAny]
  | case8 a as iha ihas b h =>
    simp only [groundAny, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, d, hd, rfl⟩ := h
    simp [evalAny, iha c hc, ihas d hd]
  | case9 b h => simp [groundAll] at h; subst h; simp [evalAll]
  | case10 a as iha ihas b h =>
    simp only [groundAll, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, d, hd, rfl⟩ := h
    simp [evalAll, iha c hc, ihas d hd]


theorem holds_unit {decls : Declarations} (model : Model decls) {t : SE} :
    ClauseHolds (valuation model) [t] ↔ eval model t :=
  unit_iff.trans (holds_eval model t)

theorem refl_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkRefl ps c = true) :
    ClauseHolds (valuation model) c := by
  unfold checkRefl at checked
  split at checked
  · rename_i a b
    obtain rfl := of_decide_eq_true checked
    exact (holds_unit model).2 (eval_refl model a)
  · contradiction

theorem equivPos1_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkEquivPos1 decls ps c = true) :
    ClauseHolds (valuation model) c := by
  unfold checkEquivPos1 at checked
  split at checked
  · rename_i a₀ b₀ a b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨ha, hb⟩, rfl, rfl⟩ := checked
    have iff := eval_equal_boolean model ha hb
    by_cases e : eval model (equal a b)
    · by_cases ea : eval model a
      · exact ⟨a, by simp, (holds_eval model a).2 ea⟩
      · refine ⟨neg b, by simp [neg], ?_⟩
        change ¬ Resolution.Holds (eval model) b
        rw [holds_eval]; exact fun eb => ea ((iff.1 e).2 eb)
    · exact ⟨_, List.mem_cons_self .., (holds_eval model _).2 e⟩
  · contradiction

theorem equivPos2_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkEquivPos2 decls ps c = true) :
    ClauseHolds (valuation model) c := by
  unfold checkEquivPos2 at checked
  split at checked
  · rename_i a₀ b₀ a b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨ha, hb⟩, rfl, rfl⟩ := checked
    have iff := eval_equal_boolean model ha hb
    by_cases e : eval model (equal a b)
    · by_cases ea : eval model a
      · exact ⟨b, by simp, (holds_eval model b).2 ((iff.1 e).1 ea)⟩
      · refine ⟨neg a, by simp [neg], ?_⟩
        change ¬ Resolution.Holds (eval model) a
        rw [holds_eval]; exact ea
    · exact ⟨_, List.mem_cons_self .., (holds_eval model _).2 e⟩
  · contradiction

theorem rewrite_sound {decls : Declarations} (model : Model decls) {name : String} {args : List SE}
    {ps : List Clause} {c : Clause} (checked : checkRewrite decls name args ps c = true) :
    ClauseHolds (valuation model) c := by
  unfold checkRewrite at checked
  split at checked
  · rename_i t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨htrue, rfl⟩ := checked
    refine (holds_unit model).2 ((eval_equal_boolean model (by simp [boolean, isConstant, equal])
      htrue).2 ?_)
    simp only [eval, iff_true]
    exact eval_refl model t
  · contradiction

theorem evaluate_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkEvaluate decls ps c = true) :
    ClauseHolds (valuation model) c := by
  unfold checkEvaluate at checked
  split at checked
  · rename_i t v
    split at checked
    · rename_i b hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨ht, hv⟩, rfl⟩ := checked
      refine (holds_unit model).2 ((eval_equal_boolean model ht hv).2 ?_)
      rw [ground_sound model t b hb, eval_boolLiteral]
    · contradiction
  · contradiction

theorem trans_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkTrans decls ps c = true)
    (premises : ∀ p ∈ ps, ClauseHolds (valuation model) p) :
    ClauseHolds (valuation model) c := by
  unfold checkTrans at checked
  split at checked
  · rename_i x y middle z
    have xy := (holds_unit model).1 (premises [equal (.atom x) (.atom y)] (by simp [equal]))
    have yz := (holds_unit model).1 (premises [equal (.atom middle) (.atom z)] (by simp [equal]))
    split at checked
    · rename_i sort hy
      obtain ⟨rfl, hx, hz, rfl⟩ := of_decide_eq_true checked
      rw [eval_equal_constant model hx hy] at xy
      rw [eval_equal_constant model hy hz] at yz
      exact (holds_unit model).2 ((eval_equal_constant model hx hz).2 (xy.trans yz))
    · rename_i hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨hx, hz⟩, rfl, rfl⟩ := checked
      have hy' : boolean decls (.atom middle) = true := by simp [boolean, isConstant, hy]
      rw [eval_equal_boolean model hx hy'] at xy
      rw [eval_equal_boolean model hy' hz] at yz
      exact (holds_unit model).2 ((eval_equal_boolean model hx hz).2 (xy.trans yz))
  · rename_i x y₀ y z _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨hx, hy⟩, hz⟩, rfl, rfl⟩ := checked
    have xy := (holds_unit model).1 (premises [equal x y] (by simp [equal]))
    have yz := (holds_unit model).1 (premises [equal y z] (by simp [equal]))
    rw [eval_equal_boolean model hx hy] at xy
    rw [eval_equal_boolean model hy hz] at yz
    exact (holds_unit model).2 ((eval_equal_boolean model hx hz).2 (xy.trans yz))
  · contradiction


theorem congPremises_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {as bs : List SE} (checked : congPremises ps as bs = true)
    (premises : ∀ p ∈ ps, ClauseHolds (valuation model) p) :
    List.Forall₂ (fun a b => eval model (equal a b)) as bs := by
  induction ps, as, bs using congPremises.induct with
  | case1 => exact .nil
  | case2 a' b' ps a as b bs ih =>
    simp only [congPremises, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨rfl, rfl⟩, rest⟩ := checked
    exact .cons ((holds_unit model).1 (premises _ (List.mem_cons_self ..)))
      (ih rest fun p hp => premises p (List.mem_cons_of_mem _ hp))
  | case3 t x y h1 h2 =>
    rw [congPremises.eq_def] at checked
    split at checked
    · exact (h1 rfl rfl rfl).elim
    · exact (h2 _ _ _ _ _ _ _ rfl rfl rfl).elim
    · contradiction


theorem evalAll_congr {decls : Declarations} (model : Model decls) {as bs : List SE}
    (h : List.Forall₂ (fun a b => eval model a ↔ eval model b) as bs) :
    evalAll model as ↔ evalAll model bs := by
  induction h with
  | nil => exact Iff.rfl
  | cons hab _ ih => simp only [evalAll]; exact and_congr hab ih

theorem evalAny_congr {decls : Declarations} (model : Model decls) {as bs : List SE}
    (h : List.Forall₂ (fun a b => eval model a ↔ eval model b) as bs) :
    evalAny model as ↔ evalAny model bs := by
  induction h with
  | nil => exact Iff.rfl
  | cons hab _ ih => simp only [evalAny]; exact or_congr hab ih

theorem boolean_iffs {decls : Declarations} (model : Model decls) {as bs : List SE}
    (h : List.Forall₂ (fun a b => eval model (equal a b)) as bs)
    (has : as.all (boolean decls) = true) (hbs : bs.all (boolean decls) = true) :
    List.Forall₂ (fun a b => eval model a ↔ eval model b) as bs := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at has hbs
    exact .cons ((eval_equal_boolean model has.1 hbs.1).1 hab) (ih has.2 hbs.2)

theorem boolean_list {decls : Declarations} (xs : List SE) : boolean decls (.list xs) = true := by
  simp [boolean, isConstant]

theorem constant_of_all {decls : Declarations} {sort : String} {xs : List SE}
    (h : (xs.all fun | .atom y => decls.lookup y == some sort | _ => false) = true) :
    ∀ t ∈ xs, ∃ y, t = .atom y ∧ decls.lookup y = some sort := by
  intro t ht
  have := List.all_eq_true.1 h t ht
  split at this
  · exact ⟨_, rfl, by simpa using this⟩
  · contradiction

theorem cong_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkCong decls ps c = true)
    (premises : ∀ p ∈ ps, ClauseHolds (valuation model) p) :
    ClauseHolds (valuation model) c := by
  unfold checkCong at checked
  split at checked
  · rename_i f g as bs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨rfl, symbol⟩, args⟩ := checked
    have pairs := congPremises_sound model args premises
    refine (holds_unit model).2 ((eval_equal_boolean model (boolean_list _) (boolean_list _)).2 ?_)
    unfold congSymbol at symbol
    split at symbol
    · rename_i a b
      simp only [Bool.and_eq_true] at symbol
      cases pairs with
      | cons hab _ =>
        simp only [eval]
        exact not_congr ((eval_equal_boolean model symbol.1 symbol.2).1 hab)
    · simp only [Bool.and_eq_true] at symbol
      simp only [eval]
      exact evalAll_congr model (boolean_iffs model pairs symbol.1 symbol.2)
    · simp only [Bool.and_eq_true] at symbol
      simp only [eval]
      exact evalAny_congr model (boolean_iffs model pairs symbol.1 symbol.2)
    · rename_i a₁ a₂ b₁ b₂
      obtain _ | ⟨h₁, _ | ⟨h₂, _⟩⟩ := pairs
      change eval model (equal a₁ a₂) ↔ eval model (equal b₁ b₂)
      simp only [Bool.or_eq_true] at symbol
      rcases symbol with booleans | constants
      · have all := List.all_eq_true.1 booleans
        have ba₁ := all a₁ (by simp)
        have ba₂ := all a₂ (by simp)
        have bb₁ := all b₁ (by simp)
        have bb₂ := all b₂ (by simp)
        rw [eval_equal_boolean model ba₁ ba₂, eval_equal_boolean model bb₁ bb₂,
          (eval_equal_boolean model ba₁ bb₁).1 h₁, (eval_equal_boolean model ba₂ bb₂).1 h₂]
      · unfold sameSortConstants at constants
        split at constants
        · rename_i x₁ rest
          split at constants
          · rename_i sort hx₁
            obtain ⟨hx, rfl⟩ := List.cons.inj rest
            obtain ⟨y₂, rfl, hy₂⟩ := constant_of_all constants a₂ (by simp)
            obtain ⟨z₁, rfl, hz₁⟩ := constant_of_all constants b₁ (by simp)
            obtain ⟨z₂, rfl, hz₂⟩ := constant_of_all constants b₂ (by simp)
            subst hx
            rw [eval_equal_constant model hx₁ hz₁] at h₁
            rw [eval_equal_constant model hy₂ hz₂] at h₂
            rw [eval_equal_constant model hx₁ hy₂, eval_equal_constant model hz₁ hz₂, h₁, h₂]
          · contradiction
        · contradiction
    · contradiction
  · contradiction


theorem holds_eq {decls : Declarations} (model : Model decls) {x y sort : String}
    (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort) :
    Holds model (eq x y) ↔ model.Holds (atom hx hy).toSmt :=
  ((holds_eval model _).trans (eval_equal_constant model hx hy)).trans
    (Euf.Atom.holds_iff model (atom hx hy)).symm

private theorem notSymm_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkNotSymm decls ps c = true)
    (premises : ∀ p ∈ ps, ClauseHolds (valuation model) p) :
    ClauseHolds (valuation model) c := by
  unfold checkNotSymm at checked
  split at checked
  · rename_i x y
    obtain ⟨sorted, reversed⟩ := Bool.and_eq_true_iff.mp checked
    have conclusion := of_decide_eq_true reversed
    subst c
    cases hx : decls.lookup x with
    | none => simp [compatible, hx] at sorted
    | some sort =>
      have hy : decls.lookup y = some sort := by simpa [compatible, hx] using sorted
      obtain ⟨literal, mem, diseq⟩ := premises _ (List.mem_singleton_self _)
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      change ¬ Holds model (eq x y) at diseq
      change ¬ Holds model (eq y x)
      rw [holds_eq model hx hy, Euf.Atom.holds_iff] at diseq
      rw [holds_eq model hy hx, Euf.Atom.holds_iff]
      exact fun h => diseq h.symm
  · contradiction

theorem checkTrans_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkTrans decls ps c = true)
    (premises : ∀ p ∈ ps, ClauseHolds (valuation model) p) :
    ClauseHolds (valuation model) c :=
  trans_sound model checked premises

theorem locallySound (decls : Declarations) :
    (system decls).LocallySound (fun model : Model decls => ClauseHolds (valuation model)) := by
  intro model rule ps c checked premises
  cases rule with
  | propositional r => exact Resolution.locallySound (valuation model) r ps c checked premises
  | notSymm => exact notSymm_sound model checked premises
  | trans => exact trans_sound model checked premises
  | refl => exact refl_sound model checked
  | cong => exact cong_sound model checked premises
  | equivPos1 => exact equivPos1_sound model checked
  | equivPos2 => exact equivPos2_sound model checked
  | rewrite => exact rewrite_sound model checked
  | evaluate => exact evaluate_sound model checked

theorem finish_unsat {decls : Declarations} {assertions : List SE}
    {lines : List (Line Rule Clause)} (checked : finish decls assertions lines = true) :
    Refutation.Unsat (Holds (decls := decls)) assertions := by
  obtain ⟨h, last⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_, valid⟩ := Bool.and_eq_true_iff.mp h
  have derived : (system decls).linearDerives (assertions.map ([·])) [] :=
    ⟨lines, DerivationSystem.checkLines_iff.1 valid, of_decide_eq_true last⟩
  rw [DerivationSystem.linearDerives_eq] at derived
  intro model satisfies
  have premises : ∀ c ∈ assertions.map ([·]), ClauseHolds (valuation model) c := by
    intro c hc
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hc
    exact ⟨φ, List.mem_singleton_self _, satisfies φ hφ⟩
  obtain ⟨_, impossible, _⟩ :=
    DerivationSystem.derives_soundFor (locallySound decls) _ [] derived model premises
  exact List.not_mem_nil impossible

end Silmaril.Proofs.Logic.Consequence.Resolution.RigidEquality
