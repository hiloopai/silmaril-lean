module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs

namespace Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd

open Silmaril.Logic.Temporal.TLA.ProofFrontEnd
open Silmaril.Logic.Temporal.TLA.DataElab
open Silmaril.Logic.Temporal.TLA Resolution

universe u

private theorem holds_of_termEq {V : Type u} {premise goal : Proposition}
    {model : Interpretation V} {valuation : Valuation V}
    (termEq : premise.term = goal.term) (holds : premise.holds model valuation) :
    goal.holds model valuation := by
  unfold Proposition.holds CheckedExpr.eval at holds ⊢
  rw [← termEq]
  exact holds

section Instantiation

variable {V : Type u} {signature : ExternalSignature} (ops : Operations V .core) (B : Booleans V)
  (external : ExternalInterpretation V signature) (valuation : Valuation V) (target : BindingId → V)

private theorem sameJunction_eq {left right : Surface.Junction}
    (same : sameJunction left right = true) : left = right := by
  cases left <;> cases right <;> simp_all [sameJunction]

private theorem sameQuantifier_eq {left right : Surface.Quantifier}
    (same : sameQuantifier left right = true) : left = right := by
  cases left <;> cases right <;> simp_all [sameQuantifier]

mutual
/-- Matching witness-free terms evaluate equally in any witness environments. -/
private theorem closedMatch_eval : (left right : Term signature) →
    closedMatch left right = true → ∀ w w' : Nat → V,
      left.eval ops B external valuation w target = right.eval ops B external valuation w' target
  | .rigid x, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    subst same; simp [Term.eval]
  | .numeral x, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    subst same; simp [Term.eval]
  | .boolean x, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    subst same; simp [Term.eval]
  | .booleanSet, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    simp [Term.eval]
  | .eq n l r, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    obtain ⟨⟨rfl, hl⟩, hr⟩ := same
    simp only [Term.eval]
    rw [closedMatch_eval l _ hl w w', closedMatch_eval r _ hr w w']
  | .mem n l r, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    obtain ⟨⟨rfl, hl⟩, hr⟩ := same
    simp only [Term.eval]
    rw [closedMatch_eval l _ hl w w', closedMatch_eval r _ hr w w']
  | .not x, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    simp only [Term.eval]
    rw [closedMatch_eval x _ same w w']
  | .logic op l r, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    obtain ⟨⟨rfl, hl⟩, hr⟩ := same
    simp only [Term.eval]
    rw [closedMatch_eval l _ hl w w', closedMatch_eval r _ hr w w']
  | .junction kind xs, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    obtain ⟨hk, hs⟩ := same
    cases sameJunction_eq hk
    simp only [Term.eval]
    rw [closedMatchList_eval xs _ hs w w']
  | .enum xs, right, same, w, w' => by
    cases right <;> simp [closedMatch] at same
    simp only [Term.eval]
    rw [closedMatchList_eval xs _ same w w']
  | .flexible _, right, same, _, _ | .witness _, right, same, _, _
  | .prime .., right, same, _, _ | .ite .., right, same, _, _ | .cases .., right, same, _, _
  | .setUnion .., right, same, _, _ | .setInter .., right, same, _, _
  | .setDiff .., right, same, _, _ | .subsetEq .., right, same, _, _
  | .powerset .., right, same, _, _ | .sUnion .., right, same, _, _
  | .cartesian .., right, same, _, _ | .filter .., right, same, _, _
  | .image .., right, same, _, _ | .quant .., right, same, _, _ | .choose .., right, same, _, _
  | .chooseTuple .., right, same, _, _ | .bounded .., right, same, _, _
  | .function .., right, same, _, _ | .functionSet .., right, same, _, _
  | .record .., right, same, _, _ | .recordSet .., right, same, _, _
  | .graphDomain .., right, same, _, _ | .index .., right, same, _, _
  | .tuple .., right, same, _, _ | .string .., right, same, _, _ | .except .., right, same, _, _
  | .oldValue .., right, same, _, _ | .external .., right, same, _, _ => by
    cases right <;> simp [closedMatch] at same

private theorem closedMatchList_eval : (left right : List (Term signature)) →
    closedMatchList left right = true → ∀ w w' : Nat → V,
      Term.evalList ops B external valuation left w target =
        Term.evalList ops B external valuation right w' target
  | [], right, same, w, w' => by
    cases right <;> simp [closedMatchList] at same
    simp [Term.evalList]
  | x :: xs, right, same, w, w' => by
    cases right <;> simp [closedMatchList] at same
    obtain ⟨hx, hs⟩ := same
    simp only [Term.evalList]
    rw [closedMatch_eval x _ hx w w', closedMatchList_eval xs _ hs w w']
end

private theorem withWitness_self (w : Nat → V) (slot : Nat) (x : V) :
    withWitness w slot x slot = x := by
  simp [withWitness]

private theorem withWitness_other (w : Nat → V) {slot other : Nat} (x : V) (ne : other ≠ slot) :
    withWitness w slot x other = w other := by
  simp [withWitness, ne]

mutual
/-- An instance evaluates like the body with the witness slot set to the
element, for environments that agree on related binder slots. -/
private theorem instantiates_eval (slot : Nat) (element : Term signature) :
    (pairs : List (Nat × Nat)) → (inst body : Term signature) →
    instantiates slot element pairs inst body = true → ∀ wi wb : Nat → V,
    (∀ w, element.eval ops B external valuation w target = wb slot) →
    (∀ pair ∈ pairs, wi pair.1 = wb pair.2) →
      inst.eval ops B external valuation wi target = body.eval ops B external valuation wb target
  | pairs, inst, .witness b, same, wi, wb, hslot, hpairs => by
    by_cases hb : b = slot
    · subst hb
      replace same : closedMatch inst element = true := by
        cases inst <;> simpa [instantiates] using same
      rw [closedMatch_eval ops B external valuation target inst element same wi wi, hslot wi]
      simp [Term.eval]
    · cases inst <;> simp [instantiates, hb] at same
      rename_i a
      cases hfind : pairs.find? (·.2 == b) with
      | none => simp [hfind] at same
      | some pair =>
        simp [hfind] at same
        have member := List.mem_of_find?_eq_some hfind
        have key := List.find?_some hfind
        simp at key
        simp only [Term.eval]
        rw [← same, hpairs pair member, key]
  | pairs, inst, .rigid y, same, wi, wb, _, _ => by
    cases inst <;> simp [instantiates] at same
    subst same; simp [Term.eval]
  | pairs, inst, .numeral y, same, wi, wb, _, _ => by
    cases inst <;> simp [instantiates] at same
    subst same; simp [Term.eval]
  | pairs, inst, .boolean y, same, wi, wb, _, _ => by
    cases inst <;> simp [instantiates] at same
    subst same; simp [Term.eval]
  | pairs, inst, .booleanSet, same, wi, wb, _, _ => by
    cases inst <;> simp [instantiates] at same
    simp [Term.eval]
  | pairs, inst, .eq m l' r', same, wi, wb, hslot, hpairs => by
    cases inst <;> simp [instantiates] at same
    rename_i n l r
    obtain ⟨⟨rfl, hl⟩, hr⟩ := same
    simp only [Term.eval]
    rw [instantiates_eval slot element pairs l l' hl wi wb hslot hpairs,
      instantiates_eval slot element pairs r r' hr wi wb hslot hpairs]
  | pairs, inst, .mem m l' r', same, wi, wb, hslot, hpairs => by
    cases inst <;> simp [instantiates] at same
    rename_i n l r
    obtain ⟨⟨rfl, hl⟩, hr⟩ := same
    simp only [Term.eval]
    rw [instantiates_eval slot element pairs l l' hl wi wb hslot hpairs,
      instantiates_eval slot element pairs r r' hr wi wb hslot hpairs]
  | pairs, inst, .not y, same, wi, wb, hslot, hpairs => by
    cases inst <;> simp [instantiates] at same
    rename_i x
    simp only [Term.eval]
    rw [instantiates_eval slot element pairs x y same wi wb hslot hpairs]
  | pairs, inst, .logic op' l' r', same, wi, wb, hslot, hpairs => by
    cases inst <;> simp [instantiates] at same
    rename_i op l r
    obtain ⟨⟨rfl, hl⟩, hr⟩ := same
    simp only [Term.eval]
    rw [instantiates_eval slot element pairs l l' hl wi wb hslot hpairs,
      instantiates_eval slot element pairs r r' hr wi wb hslot hpairs]
  | pairs, inst, .junction kind' ys, same, wi, wb, hslot, hpairs => by
    cases inst <;> simp [instantiates] at same
    rename_i kind xs
    obtain ⟨hk, hs⟩ := same
    cases sameJunction_eq hk
    simp only [Term.eval]
    rw [instantiatesList_eval slot element pairs xs ys hs wi wb hslot hpairs]
  | pairs, inst, .enum ys, same, wi, wb, hslot, hpairs => by
    cases inst <;> simp [instantiates] at same
    rename_i xs
    simp only [Term.eval]
    rw [instantiatesList_eval slot element pairs xs ys same wi wb hslot hpairs]
  | pairs, inst, .quant kind' b bound' body', same, wi, wb, hslot, hpairs => by
    cases inst <;> simp [instantiates] at same
    rename_i kind a bound body
    obtain ⟨⟨⟨hk, hb⟩, hbound⟩, hbody⟩ := same
    cases sameQuantifier_eq hk
    have step : ∀ x, body.eval ops B external valuation (withWitness wi a x) target =
        body'.eval ops B external valuation (withWitness wb b x) target := fun x =>
      instantiates_eval slot element _ body body' hbody _ _
        (fun w => by rw [hslot w, withWitness_other wb x (Ne.symm hb)])
        (fun pair member => by
          rcases List.mem_cons.mp member with rfl | member
          · simp [withWitness]
          · obtain ⟨inPairs, keep⟩ := List.mem_filter.mp member
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at keep
            rw [withWitness_other wi x keep.1, withWitness_other wb x keep.2]
            exact hpairs pair inPairs)
    have domains := instantiatesBound_eval slot element pairs bound bound' hbound wi wb hslot hpairs
    cases bound <;> cases bound' <;> simp [instantiatesBound] at hbound
    · cases kind' <;> simp only [Term.eval, step]
    · rename_i domain domain'
      simp only [Option.map] at domains
      have domains : domain.eval ops B external valuation wi target =
          domain'.eval ops B external valuation wb target := Option.some.inj domains
      cases kind' <;> simp only [Term.eval, step, domains]
  | _, inst, .flexible _, same, _, _, _, _ | _, inst, .prime .., same, _, _, _, _
  | _, inst, .ite .., same, _, _, _, _ | _, inst, .cases .., same, _, _, _, _
  | _, inst, .setUnion .., same, _, _, _, _ | _, inst, .setInter .., same, _, _, _, _
  | _, inst, .setDiff .., same, _, _, _, _ | _, inst, .subsetEq .., same, _, _, _, _
  | _, inst, .powerset .., same, _, _, _, _ | _, inst, .sUnion .., same, _, _, _, _
  | _, inst, .cartesian .., same, _, _, _, _ | _, inst, .filter .., same, _, _, _, _
  | _, inst, .image .., same, _, _, _, _ | _, inst, .choose .., same, _, _, _, _
  | _, inst, .chooseTuple .., same, _, _, _, _ | _, inst, .bounded .., same, _, _, _, _
  | _, inst, .function .., same, _, _, _, _ | _, inst, .functionSet .., same, _, _, _, _
  | _, inst, .record .., same, _, _, _, _ | _, inst, .recordSet .., same, _, _, _, _
  | _, inst, .graphDomain .., same, _, _, _, _ | _, inst, .index .., same, _, _, _, _
  | _, inst, .tuple .., same, _, _, _, _ | _, inst, .string .., same, _, _, _, _
  | _, inst, .except .., same, _, _, _, _ | _, inst, .oldValue .., same, _, _, _, _
  | _, inst, .external .., same, _, _, _, _ => by
    cases inst <;> simp [instantiates] at same

private theorem instantiatesList_eval (slot : Nat) (element : Term signature) :
    (pairs : List (Nat × Nat)) → (insts bodies : List (Term signature)) →
    instantiatesList slot element pairs insts bodies = true → ∀ wi wb : Nat → V,
    (∀ w, element.eval ops B external valuation w target = wb slot) →
    (∀ pair ∈ pairs, wi pair.1 = wb pair.2) →
      Term.evalList ops B external valuation insts wi target =
        Term.evalList ops B external valuation bodies wb target
  | _, insts, [], same, _, _, _, _ => by
    cases insts <;> simp [instantiatesList] at same
    simp [Term.evalList]
  | pairs, insts, y :: ys, same, wi, wb, hslot, hpairs => by
    cases insts <;> simp [instantiatesList] at same
    rename_i x xs
    obtain ⟨hx, hs⟩ := same
    simp only [Term.evalList]
    rw [instantiates_eval slot element pairs x y hx wi wb hslot hpairs,
      instantiatesList_eval slot element pairs xs ys hs wi wb hslot hpairs]

private theorem instantiatesBound_eval (slot : Nat) (element : Term signature) :
    (pairs : List (Nat × Nat)) → (inst body : Option (Term signature)) →
    instantiatesBound slot element pairs inst body = true → ∀ wi wb : Nat → V,
    (∀ w, element.eval ops B external valuation w target = wb slot) →
    (∀ pair ∈ pairs, wi pair.1 = wb pair.2) →
      inst.map (·.eval ops B external valuation wi target) =
        body.map (·.eval ops B external valuation wb target)
  | _, inst, none, same, _, _, _, _ => by
    cases inst <;> simp [instantiatesBound] at same
    rfl
  | pairs, inst, some y, same, wi, wb, hslot, hpairs => by
    cases inst <;> simp [instantiatesBound] at same
    rename_i x
    simp only [Option.map]
    rw [instantiates_eval slot element pairs x y same wi wb hslot hpairs]
end

/-- The instance at a witness-free element evaluates like the body with the
goal's slot set to the element's value. -/
private theorem instantiatesAt_eval {slot : Nat} {element inst body : Term signature}
    (checked : instantiatesAt slot element inst body = true) (w : Nat → V) :
    inst.eval ops B external valuation w target =
      body.eval ops B external valuation
        (withWitness w slot (element.eval ops B external valuation w target)) target := by
  simp only [instantiatesAt, Bool.and_eq_true] at checked
  exact instantiates_eval ops B external valuation target slot element [] inst body checked.2 _ _
    (fun w' => by
      rw [withWitness_self]
      exact closedMatch_eval ops B external valuation target element element checked.1 w' w)
    (fun _ member => nomatch member)

/-- A copy compared at the empty set evaluates like the original in an
environment of empty sets, because the empty set is then the slot's value. -/
private theorem renamed_eval {slot : Nat} {copy part : Term signature}
    (checked : instantiatesAt slot (.enum []) copy part = true) :
    copy.eval ops B external valuation (fun _ => (Operations.base ops).enum []) target =
      part.eval ops B external valuation (fun _ => (Operations.base ops).enum []) target := by
  rw [instantiatesAt_eval ops B external valuation target checked]
  refine congrArg (fun w => part.eval ops B external valuation w target) ?_
  funext i
  by_cases h : i = slot <;> simp [withWitness, h, Term.eval, Term.evalList]

end Instantiation

section Freshness

variable {V : Type u} {signature : ExternalSignature} (ops : Operations V .core) (B : Booleans V)
  (external : ExternalInterpretation V signature) (id : BindingId)

mutual
/-- A term that does not mention `id` evaluates equally in valuations that
agree except on `id`. -/
private theorem freshIn_eval : (term : Term signature) → freshIn id term = true →
    ∀ (left right : Valuation V), left.flexible = right.flexible →
    (∀ other, other ≠ id → left.rigid other = right.rigid other) → ∀ (w : Nat → V) target,
      term.eval ops B external left w target = term.eval ops B external right w target
  | .rigid x, fresh, left, right, _, rigid, w, target => by
    simp only [freshIn, decide_eq_true_eq] at fresh
    simp only [Term.eval]
    exact rigid x fresh
  | .flexible x, _, left, right, flexible, _, w, target => by
    simp only [Term.eval, flexible]
  | .witness _, _, _, _, _, _, _, _ | .numeral _, _, _, _, _, _, _, _
  | .boolean _, _, _, _, _, _, _, _ | .booleanSet, _, _, _, _, _, _, _ => by
    simp only [Term.eval]
  | .prime _ x, fresh, left, right, _, rigid, w, target => by
    simp only [freshIn] at fresh
    simp only [Term.eval]
    exact freshIn_eval x fresh { left with flexible := target } { right with flexible := target }
      rfl rigid w target
  | .not x, fresh, left, right, flexible, rigid, w, target => by
    simp only [freshIn] at fresh
    simp only [Term.eval]
    rw [freshIn_eval x fresh left right flexible rigid w target]
  | .eq _ l r, fresh, left, right, flexible, rigid, w, target
  | .mem _ l r, fresh, left, right, flexible, rigid, w, target
  | .logic _ l r, fresh, left, right, flexible, rigid, w, target => by
    simp only [freshIn, Bool.and_eq_true] at fresh
    simp only [Term.eval]
    rw [freshIn_eval l fresh.1 left right flexible rigid w target,
      freshIn_eval r fresh.2 left right flexible rigid w target]
  | .ite c y n, fresh, left, right, flexible, rigid, w, target => by
    simp only [freshIn, Bool.and_eq_true] at fresh
    simp only [Term.eval]
    rw [freshIn_eval c fresh.1.1 left right flexible rigid w target,
      freshIn_eval y fresh.1.2 left right flexible rigid w target,
      freshIn_eval n fresh.2 left right flexible rigid w target]
  | .junction _ xs, fresh, left, right, flexible, rigid, w, target
  | .enum xs, fresh, left, right, flexible, rigid, w, target => by
    simp only [freshIn] at fresh
    simp only [Term.eval]
    rw [freshInList_eval xs fresh left right flexible rigid w target]
  | .filter _ bound body, fresh, left, right, flexible, rigid, w, target
  | .image _ bound body, fresh, left, right, flexible, rigid, w, target => by
    simp only [freshIn, Bool.and_eq_true] at fresh
    have inner := freshIn_eval body fresh.2 left right flexible rigid
    simp only [Term.eval, inner]
    rw [freshIn_eval bound fresh.1 left right flexible rigid w target]
  | .quant kind _ bound body, fresh, left, right, flexible, rigid, w, target => by
    simp only [freshIn, Bool.and_eq_true] at fresh
    have inner := freshIn_eval body fresh.2 left right flexible rigid
    cases bound with
    | none => cases kind <;> simp only [Term.eval, inner]
    | some domain =>
      simp only [freshInBound] at fresh
      have domainEq := freshIn_eval domain fresh.1 left right flexible rigid w target
      cases kind <;> simp only [Term.eval, inner] <;> rw [domainEq]
  | .choose _ bound body, fresh, left, right, flexible, rigid, w, target => by
    simp only [freshIn, Bool.and_eq_true] at fresh
    have inner := freshIn_eval body fresh.2 left right flexible rigid
    cases bound with
    | none => simp only [Term.eval, inner]
    | some domain =>
      simp only [freshInBound] at fresh
      simp only [Term.eval, inner]
      rw [freshIn_eval domain fresh.1 left right flexible rigid w target]
  | .cases .., fresh, _, _, _, _, _, _ | .setUnion .., fresh, _, _, _, _, _, _
  | .setInter .., fresh, _, _, _, _, _, _ | .setDiff .., fresh, _, _, _, _, _, _
  | .subsetEq .., fresh, _, _, _, _, _, _ | .powerset .., fresh, _, _, _, _, _, _
  | .sUnion .., fresh, _, _, _, _, _, _ | .cartesian .., fresh, _, _, _, _, _, _
  | .chooseTuple .., fresh, _, _, _, _, _, _ | .bounded .., fresh, _, _, _, _, _, _
  | .function .., fresh, _, _, _, _, _, _ | .functionSet .., fresh, _, _, _, _, _, _
  | .record .., fresh, _, _, _, _, _, _ | .recordSet .., fresh, _, _, _, _, _, _
  | .graphDomain .., fresh, _, _, _, _, _, _ | .index .., fresh, _, _, _, _, _, _
  | .tuple .., fresh, _, _, _, _, _, _ | .string .., fresh, _, _, _, _, _, _
  | .except .., fresh, _, _, _, _, _, _ | .oldValue .., fresh, _, _, _, _, _, _
  | .external .., fresh, _, _, _, _, _, _ => by
    simp [freshIn] at fresh

private theorem freshInList_eval : (terms : List (Term signature)) → freshInList id terms = true →
    ∀ (left right : Valuation V), left.flexible = right.flexible →
    (∀ other, other ≠ id → left.rigid other = right.rigid other) → ∀ (w : Nat → V) target,
      Term.evalList ops B external left terms w target =
        Term.evalList ops B external right terms w target
  | [], _, _, _, _, _, _, _ => by simp [Term.evalList]
  | x :: xs, fresh, left, right, flexible, rigid, w, target => by
    simp only [freshInList, Bool.and_eq_true] at fresh
    simp only [Term.evalList]
    rw [freshIn_eval x fresh.1 left right flexible rigid w target,
      freshInList_eval xs fresh.2 left right flexible rigid w target]
end

end Freshness

section BooleanValued

variable {V : Type u} {signature : ExternalSignature} (ops : Operations V .core) (B : Booleans V)
  (external : ExternalInterpretation V signature)

private theorem logic_isBoolean (op : Logic) {left right : V} (hl : B.IsBoolean left)
    (hr : B.IsBoolean right) : B.IsBoolean (op.eval B left right) := by
  have both : (B.IsBoolean left ∧ B.IsBoolean right) = True := eq_true ⟨hl, hr⟩
  cases op <;> simp only [Logic.eval, both, ite_true] <;> (try split) <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact B.isBoolean_ofProp _

mutual
/-- A Boolean-valued term evaluates to the true or the false value. -/
private theorem booleanValued_eval : (term : Term signature) → booleanValued term = true →
    ∀ (valuation : Valuation V) (w : Nat → V) target,
      B.IsBoolean (term.eval ops B external valuation w target)
  | .boolean b, _, _, _, _ => by
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  | .eq .., _, _, _, _ | .mem .., _, _, _, _ => by
    simp only [Term.eval]
    exact B.isBoolean_ofProp _
  | .quant kind _ bound _, _, _, _, _ => by
    cases kind <;> cases bound <;> simp only [Term.eval] <;> exact B.isBoolean_ofProp _
  | .not x, valued, valuation, w, target => by
    simp only [booleanValued] at valued
    simp only [Term.eval, booleanValued_eval x valued valuation w target, ite_true]
    exact B.isBoolean_ofProp _
  | .logic op l r, valued, valuation, w, target => by
    simp only [booleanValued, Bool.and_eq_true] at valued
    simp only [Term.eval]
    exact logic_isBoolean B op (booleanValued_eval l valued.1 valuation w target)
      (booleanValued_eval r valued.2 valuation w target)
  | .junction kind xs, valued, valuation, w, target => by
    simp only [booleanValued] at valued
    have all := booleanValuedList_eval xs valued valuation w target
    cases kind <;> simp only [Term.eval] <;> split <;> (try split) <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd all ‹_›
  | .rigid .., valued, _, _, _ | .flexible .., valued, _, _, _ | .witness .., valued, _, _, _
  | .prime .., valued, _, _, _ | .numeral .., valued, _, _, _ | .booleanSet, valued, _, _, _
  | .ite .., valued, _, _, _ | .cases .., valued, _, _, _ | .enum .., valued, _, _, _
  | .setUnion .., valued, _, _, _ | .setInter .., valued, _, _, _
  | .setDiff .., valued, _, _, _ | .subsetEq .., valued, _, _, _
  | .powerset .., valued, _, _, _ | .sUnion .., valued, _, _, _
  | .cartesian .., valued, _, _, _ | .filter .., valued, _, _, _
  | .image .., valued, _, _, _ | .choose .., valued, _, _, _
  | .chooseTuple .., valued, _, _, _ | .bounded .., valued, _, _, _
  | .function .., valued, _, _, _ | .functionSet .., valued, _, _, _
  | .record .., valued, _, _, _ | .recordSet .., valued, _, _, _
  | .graphDomain .., valued, _, _, _ | .index .., valued, _, _, _
  | .tuple .., valued, _, _, _ | .string .., valued, _, _, _ | .except .., valued, _, _, _
  | .oldValue .., valued, _, _, _ | .external .., valued, _, _, _ => by
    simp [booleanValued] at valued

private theorem booleanValuedList_eval : (terms : List (Term signature)) →
    booleanValuedList terms = true → ∀ (valuation : Valuation V) (w : Nat → V) target,
      ∀ value ∈ Term.evalList ops B external valuation terms w target, B.IsBoolean value
  | [], _, _, _, _ => by simp [Term.evalList]
  | x :: xs, valued, valuation, w, target => by
    simp only [booleanValuedList, Bool.and_eq_true] at valued
    simp only [Term.evalList, List.mem_cons, forall_eq_or_imp]
    exact ⟨booleanValued_eval x valued.1 valuation w target,
      booleanValuedList_eval xs valued.2 valuation w target⟩
end

/-- One of two complementary conditions is true in every valuation. -/
private theorem complementary_eval {first second : Term signature}
    (covered : Complementary first second) (valuation : Valuation V) (w : Nat → V) target :
    first.eval ops B external valuation w target = B.trueValue ∨
      second.eval ops B external valuation w target = B.trueValue := by
  induction covered with
  | equality negated left right =>
    simp only [Term.eval]
    by_cases same : left.eval ops B external valuation w target =
        right.eval ops B external valuation w target <;>
      cases negated <;> simp [same]
  | membership negated element set =>
    simp only [Term.eval]
    by_cases member : (Operations.base ops).mem (element.eval ops B external valuation w target)
        (set.eval ops B external valuation w target) <;>
      cases negated <;> simp [member]
  | negation condition boolean =>
    rcases booleanValued_eval ops B external condition boolean valuation w target with
      isTrue | isFalse
    · exact Or.inl isTrue
    · refine Or.inr ?_
      have isBoolean := booleanValued_eval ops B external condition boolean valuation w target
      simp only [Term.eval]
      rw [ite_eq_left isBoolean, isFalse]
      simp [B.not_holds_false]
  | symm _ covered => exact covered.symm

end BooleanValued

/-- A fresh proposition holds at a valuation iff it holds after changing the
value of the fresh declaration. -/
private theorem holds_update {V : Type u} {model : Interpretation V} {id : BindingId}
    {proposition : Proposition} (fresh : freshIn id proposition.term = true)
    (valuation : Valuation V) (value : V) :
    proposition.holds model
      { valuation with rigid := fun other => if other = id then value else valuation.rigid other } ↔
      proposition.holds model valuation := by
  unfold Proposition.holds CheckedExpr.eval
  exact Iff.of_eq (congrArg (· = model.booleans.trueValue)
    (freshIn_eval (signature := noPrimitives) model.operations model.booleans _ id proposition.term
      fresh { valuation with rigid := fun other => if other = id then value else valuation.rigid other }
      valuation rfl (fun _ ne => by simp only [ne, ↓reduceIte]) _ valuation.flexible))

public theorem exact_sound {V : Type u} {obligation : Obligation}
    (certificate : ExactCertificate obligation) (model : Interpretation V) :
    obligation.Valid model := by
  induction certificate with
  | assumption premise inScope termEq =>
    intro valuation assumptions _
    exact holds_of_termEq termEq (assumptions premise inScope)
  | hypothesis premise inScope termEq =>
    intro valuation _ hypotheses
    exact holds_of_termEq termEq (hypotheses premise inScope)
  | theoremDecl earlier _ _ inScope closed termEq proved =>
    intro valuation assumptions _
    have holds := proved valuation (fun fact member => assumptions fact (inScope member))
      (fun hypothesis member => by simp [closed] at member)
    exact holds_of_termEq termEq holds
  | applyRule earlier _ _ inScope _ termEq proved premisesProved =>
    intro valuation assumptions hypotheses
    have holds := proved valuation (fun fact member => assumptions fact (inScope member))
      (fun premise member =>
        Obligation.holds_of_valid_withGoal (premisesProved premise member) assumptions hypotheses)
    exact holds_of_termEq termEq holds
  | step _ _ termEq proved =>
    intro valuation assumptions hypotheses
    exact holds_of_termEq termEq
      (Obligation.holds_of_valid_withGoal proved assumptions hypotheses)
  | weaken _ _ sameAssumptions fewer termEq proved =>
    intro valuation assumptions hypotheses
    exact holds_of_termEq termEq (proved valuation (sameAssumptions ▸ assumptions)
      (fun hypothesis member => hypotheses hypothesis (fewer member)))
  | «suffices» sufficient membership reduced _ _ _ _ eigen slot domain body sufficientEq
      membershipEq instantiates freshSufficient freshAssumptions freshHypotheses
      provedJustification provedReduced =>
    intro valuation assumptions hypotheses
    -- `ofProp p` is true only when `p` holds.
    have truth : ∀ p : Prop, model.booleans.ofProp p = model.booleans.trueValue → p := by
      intro p equal
      exact (model.booleans.holds_ofProp p).mp (equal ▸ model.booleans.holds_true)
    unfold Obligation.Valid at provedJustification provedReduced
    simp only [Obligation.withContext_assumptions, Obligation.withContext_hypotheses,
      Obligation.withContext_goal] at provedJustification provedReduced
    have freshParts : freshIn eigen domain = true ∧ freshIn eigen body = true := by
      rw [sufficientEq] at freshSufficient
      simpa [freshIn, freshInBound] using freshSufficient
    apply provedJustification valuation assumptions
    intro hypothesis member
    rcases List.mem_append.mp member with member | member
    · exact hypotheses hypothesis member
    rw [List.mem_singleton] at member
    subst member
    -- The assertion `\A x \in S : P` holds: for each `v \in S`, the reduced goal
    -- holds with `v` for the fresh declaration.
    show sufficient.holds model valuation
    unfold Proposition.holds CheckedExpr.eval
    rw [sufficientEq]
    simp only [Term.eval]
    refine (congrArg model.booleans.ofProp (eq_true ?_)).trans model.booleans.ofProp_true
    intro value inDomain
    let updated : Valuation V :=
      { valuation with rigid := fun other => if other = eigen then value else valuation.rigid other }
    have agree : ∀ other, other ≠ eigen → valuation.rigid other = updated.rigid other :=
      fun _ ne => by simp only [updated, ne, ↓reduceIte]
    have reducedHolds := provedReduced updated
      (fun fact member => (holds_update (freshAssumptions fact member) valuation value).mpr
        (assumptions fact member))
      (fun hypothesis member => by
        rcases List.mem_append.mp member with member | member
        · exact (holds_update (freshHypotheses hypothesis member) valuation value).mpr
            (hypotheses hypothesis member)
        rw [List.mem_singleton] at member
        subst member
        show membership.holds model updated
        unfold Proposition.holds CheckedExpr.eval
        rw [membershipEq]
        simp only [Term.eval]
        rw [← freshIn_eval _ _ _ eigen domain freshParts.1 valuation updated rfl agree]
        simp only [updated, Bool.false_eq_true, ite_false]
        exact (congrArg model.booleans.ofProp (eq_true inDomain)).trans
          model.booleans.ofProp_true)
    unfold Proposition.holds CheckedExpr.eval at reducedHolds
    rw [instantiatesAt_eval model.operations model.booleans _ updated _ instantiates] at reducedHolds
    simp only [Term.eval, updated] at reducedHolds
    rw [← freshIn_eval _ _ _ eigen body freshParts.2 valuation updated rfl agree] at reducedHolds
    exact reducedHolds ▸ model.booleans.holds_true
  | pick existential membership instantiated _ _ _ _ eigen slot domain body existentialEq
      membershipEq instantiates booleanBody freshExistential freshGoal freshAssumptions freshHypotheses
      provedExistential provedRest =>
    intro valuation assumptions hypotheses
    -- `ofProp p` is true only when `p` holds.
    have truth : ∀ p : Prop, model.booleans.ofProp p = model.booleans.trueValue → p := by
      intro p equal
      exact (model.booleans.holds_ofProp p).mp (equal ▸ model.booleans.holds_true)
    unfold Obligation.Valid at provedRest
    simp only [Obligation.withContext_assumptions, Obligation.withContext_hypotheses,
      Obligation.withContext_goal] at provedRest
    have freshParts : freshIn eigen domain = true ∧ freshIn eigen body = true := by
      rw [existentialEq] at freshExistential
      simpa [freshIn, freshInBound] using freshExistential
    -- The justification gives a value `v \in S` with `P` at `v`.
    have existsHolds := Obligation.holds_of_valid_withGoal provedExistential assumptions hypotheses
    unfold Proposition.holds CheckedExpr.eval at existsHolds
    rw [existentialEq] at existsHolds
    simp only [Term.eval] at existsHolds
    obtain ⟨value, inDomain, bodyHolds⟩ := truth _ existsHolds
    -- Give the fresh declaration the value `v`. The context and the goal do not
    -- change, and the domain formula and the instance hold.
    let updated : Valuation V :=
      { valuation with rigid := fun other => if other = eigen then value else valuation.rigid other }
    have agree : ∀ other, other ≠ eigen → valuation.rigid other = updated.rigid other :=
      fun _ ne => by simp only [updated, ne, ↓reduceIte]
    have goalHolds := provedRest updated
      (fun fact member => (holds_update (freshAssumptions fact member) valuation value).mpr
        (assumptions fact member))
      (fun hypothesis member => by
        rcases List.mem_append.mp member with member | member
        · exact (holds_update (freshHypotheses hypothesis member) valuation value).mpr
            (hypotheses hypothesis member)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · show membership.holds model updated
          unfold Proposition.holds CheckedExpr.eval
          rw [membershipEq]
          simp only [Term.eval]
          rw [← freshIn_eval _ _ _ eigen domain freshParts.1 valuation updated rfl agree]
          simp only [updated, ↓reduceIte]
          exact (congrArg model.booleans.ofProp (eq_true inDomain)).trans
            model.booleans.ofProp_true
        · show instantiated.holds model updated
          unfold Proposition.holds CheckedExpr.eval
          rw [instantiatesAt_eval model.operations model.booleans _ updated _ instantiates]
          simp only [Term.eval, updated, ↓reduceIte]
          rw [← freshIn_eval _ _ _ eigen body freshParts.2 valuation updated rfl agree]
          -- A Boolean value that holds is the true value.
          rcases booleanValued_eval _ model.booleans _ body booleanBody _ _ _ with isTrue | isFalse
          · exact isTrue
          · exact absurd (isFalse ▸ bodyHolds) model.booleans.not_holds_false)
    exact (holds_update freshGoal valuation value).mp goalHolds
  | «have» antecedent fact reduced _ _ _ _ slot left right goalEq antecedentEq reducedEq
      booleanAntecedent provedFact provedReduced =>
    intro valuation assumptions hypotheses
    unfold Obligation.Valid at provedFact provedReduced
    simp only [Obligation.withContext_assumptions, Obligation.withContext_hypotheses,
      Obligation.withContext_goal] at provedFact provedReduced
    let empty : Nat → V := fun _ => (Operations.base (fragment := .core) model.operations).enum []
    unfold Proposition.holds CheckedExpr.eval
    rw [goalEq]
    simp only [Term.eval]
    rcases booleanValued_eval model.operations model.booleans _ left booleanAntecedent valuation
      empty valuation.flexible with isTrue | isFalse
    · -- The antecedent holds, so the fact does, and then the reduced goal.
      have factHolds := provedFact valuation assumptions (fun hypothesis member => by
        rcases List.mem_append.mp member with member | member
        · exact hypotheses hypothesis member
        rw [List.mem_singleton] at member
        subst member
        show antecedent.holds model valuation
        unfold Proposition.holds CheckedExpr.eval
        rw [renamed_eval model.operations model.booleans _ valuation _ antecedentEq]
        exact isTrue)
      have reducedHolds := provedReduced valuation assumptions (fun hypothesis member => by
        rcases List.mem_append.mp member with member | member
        · exact hypotheses hypothesis member
        rw [List.mem_singleton] at member
        subst member
        exact factHolds)
      unfold Proposition.holds CheckedExpr.eval at reducedHolds
      rw [renamed_eval model.operations model.booleans _ valuation _ reducedEq] at reducedHolds
      rw [reducedHolds]
      simp [Logic.eval]
    · -- A false antecedent makes the implication true.
      rw [isFalse]
      simp [Logic.eval]
  | caseSplit first second _ _ _ _ covered provedFirst provedSecond =>
    intro valuation assumptions hypotheses
    unfold Obligation.Valid at provedFirst provedSecond
    simp only [Obligation.withContext_assumptions, Obligation.withContext_hypotheses,
      Obligation.withContext_goal] at provedFirst provedSecond
    rcases complementary_eval model.operations model.booleans _ covered valuation
      (fun _ => (Operations.base (fragment := .core) model.operations).enum [])
      valuation.flexible with isFirst | isSecond
    -- The step's condition is a further hypothesis only of its own certificate.
    · exact provedFirst valuation assumptions fun hypothesis member => by
        rcases List.mem_append.mp member with member | member
        · exact hypotheses hypothesis member
        rw [List.mem_singleton] at member
        subst member
        exact isFirst
    · exact provedSecond valuation assumptions fun hypothesis member => by
        rcases List.mem_append.mp member with member | member
        · exact hypotheses hypothesis member
        rw [List.mem_singleton] at member
        subst member
        exact isSecond
  | cut formula _ _ _ provedJustification provedFormula =>
    intro valuation assumptions hypotheses
    unfold Obligation.Valid at provedJustification
    simp only [Obligation.withContext_assumptions, Obligation.withContext_hypotheses,
      Obligation.withContext_goal] at provedJustification
    -- The rest of the block proves `F` in the unchanged context, so `F` holds
    -- and completes the context of the step's proof.
    have formulaHolds := Obligation.holds_of_valid_withGoal provedFormula assumptions hypotheses
    exact provedJustification valuation assumptions fun hypothesis member => by
      rcases List.mem_append.mp member with member | member
      · exact hypotheses hypothesis member
      rw [List.mem_singleton] at member
      subst member
      exact formulaHolds
  | witness membership instantiated _ _ slot element domain body goalEq membershipEq instantiates
      provedDomain provedInstance =>
    intro valuation assumptions hypotheses
    have member := Obligation.holds_of_valid_withGoal provedDomain assumptions hypotheses
    have instanceHolds := Obligation.holds_of_valid_withGoal provedInstance assumptions hypotheses
    unfold Proposition.holds CheckedExpr.eval at member instanceHolds ⊢
    rw [instantiatesAt_eval model.operations model.booleans _ valuation _ instantiates] at instanceHolds
    rw [membershipEq] at member
    rw [goalEq]
    simp only [Term.eval] at member ⊢
    -- `ofProp p` is true only when `p` holds.
    have truth : ∀ p : Prop, model.booleans.ofProp p = model.booleans.trueValue → p := by
      intro p equal
      exact (model.booleans.holds_ofProp p).mp (equal ▸ model.booleans.holds_true)
    have inDomain := truth _ member
    simp only [Bool.false_eq_true, ite_false] at inDomain
    refine (congrArg model.booleans.ofProp (eq_true ?_)).trans model.booleans.ofProp_true
    exact ⟨_, inDomain, instanceHolds ▸ model.booleans.holds_true⟩

end Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd
