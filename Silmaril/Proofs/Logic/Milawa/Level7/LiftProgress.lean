module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Lift.Defs

public section

namespace Silmaril.Milawa.ClauseRules.Level7.Proofs

open Builders

private theorem partsIf (a b c : Term) : ifParts (ifTerm a b c) = some (a,b,c) := rfl

private theorem ifPartsEq {term a b c : Term} (h : ifParts term = some (a,b,c)) :
    term = ifTerm a b c := by
  unfold ifParts at h
  split at h
  · cases h
    rfl
  · contradiction

private theorem partsOther {name : String} {args : Arguments} :
    ifParts (.call name args) = none ↔ ¬ (name = "IF" ∧ args.length = 3) := by
  by_cases hn : name = "IF"
  · subst name
    cases args with
    | nil => simp [ifParts, Arguments.length]
    | cons a args =>
      cases args with
      | nil => simp [ifParts, Arguments.length]
      | cons b args =>
        cases args with
        | nil => simp [ifParts, Arguments.length]
        | cons c rest =>
          cases rest <;> simp [ifParts, Arguments.length]
  · unfold ifParts
    split <;> simp_all

private theorem notConditional {t : Term} (h : ifParts t = none) (a b c : Term)
    (eq : t = ifTerm a b c) : False := by rw [eq, partsIf] at h; contradiction

private theorem excludeCall {name : String} {args : Arguments}
    (h : ifParts (.call name args) = none) (a b c : Term)
    (hn : name = "IF") (ha : args = .cons a (.cons b (.cons c .nil))) : False := by
  subst name
  subst args
  exact notConditional h a b c rfl

private theorem simpleOther {name : String} {args : Arguments}
    (h : ifParts (.call name args) = none) :
    simple (.call name args) = simpleArgs args :=
  simple.eq_2 name args (excludeCall h)

private theorem testsOther {name : String} {args : Arguments}
    (h : ifParts (.call name args) = none) :
    simpleTests (.call name args) = simpleTestsArgs args :=
  simpleTests.eq_2 name args (excludeCall h)

private theorem factorOther {name : String} {args : Arguments} (assignment : Assignment)
    (h : ifParts (.call name args) = none) :
    factorCall assignment name args = .call name args :=
  factorCall.eq_2 assignment name args (excludeCall h)

private theorem testsIf (a b c : Term) :
    simpleTests (ifTerm a b c) =
      ((if simple a then [a] else simpleTests a) ++ (simpleTests b ++ simpleTests c)) := by
  change (if simple a then a :: (simpleTests b ++ simpleTests c)
    else simpleTests a ++ simpleTests b ++ simpleTests c) = _
  split <;> simp [List.append_assoc]

private theorem depthIf (a b c : Term) :
    ifDepth (ifTerm a b c) = max (ifDepth a) (max (ifDepth b) (ifDepth c)) + 1 := by
  simp [ifTerm, ifDepth, argsDepth, Arguments.length]

private theorem depthOther {name : String} {args : Arguments} (h : ifParts (.call name args) = none) :
    ifDepth (.call name args) = argsDepth args := by
  simp [ifDepth, partsOther.1 h]

private theorem argsLength (assignment : Assignment) (args : Arguments) :
    (factorArgs assignment args).length = args.length := by
  induction args using Arguments.rec (motive_1 := fun _ => True) with
  | var | quote | call | lambda => trivial
  | nil => rfl
  | cons a rest _ ih => simp only [factorArgs, Arguments.length, ih]

mutual
  private theorem simpleZero (t : Term) : simple t = true ↔ ifDepth t = 0 := by
    cases t with
    | var | quote => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | lambda formals body actuals =>
      exact simpleArgsZero actuals
    | call name args =>
      cases h : ifParts (.call name args) with
      | none => rw [simpleOther h, depthOther h]; exact simpleArgsZero args
      | some triple =>
        obtain ⟨a,b,c⟩ := triple
        rw [ifPartsEq h, depthIf]
        change false = true ↔ _ + 1 = 0
        simp

  private theorem simpleArgsZero (args : Arguments) : simpleArgs args = true ↔ argsDepth args = 0 := by
    cases args with
    | nil => decide
    | cons a rest =>
      simp [simpleArgs, argsDepth, Bool.and_eq_true, simpleZero a, simpleArgsZero rest,
        Nat.max_eq_zero_iff]
end

mutual
  private theorem testsAllSimple (t : Term) : ∀ x ∈ simpleTests t, simple x = true := by
    cases t with
    | var | quote => simp [simpleTests]
    | lambda _ _ actuals => exact testsArgsAllSimple actuals
    | call name args =>
      have recurse := testsArgsAllSimple args
      cases h : ifParts (.call name args) with
      | none => rw [testsOther h]; exact recurse
      | some triple =>
        obtain ⟨a,b,c⟩ := triple
        have eq := ifPartsEq h
        have shape := Term.call.inj eq
        obtain ⟨rfl, rfl⟩ := shape
        change ∀ x ∈ simpleTests (ifTerm a b c), simple x = true
        rw [testsIf]
        intro x mx
        simp only [simpleTestsArgs, List.mem_append] at recurse
        rw [List.mem_append] at mx
        rcases mx with m | m
        · split at m
          · exact (List.mem_singleton.1 m).symm ▸ ‹simple a = true›
          · exact recurse x (.inl m)
        · exact recurse x (.inr (by simpa [simpleTestsArgs] using m))

  private theorem testsArgsAllSimple (args : Arguments) :
      ∀ x ∈ simpleTestsArgs args, simple x = true := by
    cases args with
    | nil => simp [simpleTestsArgs]
    | cons a rest =>
      intro x hx
      exact (List.mem_append.1 hx).elim (testsAllSimple a x) (testsArgsAllSimple rest x)
end

mutual
  private theorem testsNonempty (t : Term) (h : simple t = false) : simpleTests t ≠ [] := by
    cases t with
    | var | quote => contradiction
    | lambda _ _ actuals => exact testsArgsNonempty actuals h
    | call name args =>
      have recurse := testsArgsNonempty args
      cases hIf : ifParts (.call name args) with
      | none =>
        rw [testsOther hIf]
        exact recurse ((simpleOther hIf).symm ▸ h)
      | some triple =>
        obtain ⟨a,b,c⟩ := triple
        obtain ⟨rfl,rfl⟩ := Term.call.inj (ifPartsEq hIf)
        change simpleTests (ifTerm a b c) ≠ []
        rw [testsIf]
        split
        · simp
        · exact fun empty => recurse (by
            change (simple a && (simple b && (simple c && true))) = false
            simp [Bool.eq_false_iff.2 ‹¬ simple a = true›])
            (by simpa [simpleTestsArgs, List.append_assoc] using empty)

  private theorem testsArgsNonempty (args : Arguments) (h : simpleArgs args = false) :
      simpleTestsArgs args ≠ [] := by
    cases args with
    | nil => contradiction
    | cons a rest =>
      intro empty
      obtain ⟨ha, hr⟩ := List.append_eq_nil_iff.1 empty
      have hfalse : simple a = false ∨ simpleArgs rest = false := by
        simpa only [simpleArgs, Bool.and_eq_false_iff] using h
      exact hfalse.elim (fun h => testsNonempty a h ha) (fun h => testsArgsNonempty rest h hr)
end

mutual
  private theorem simpleFixed (assignment : Assignment) (t : Term) (h : simple t = true) :
      factor assignment t = t ∧ simpleTests t = [] := by
    cases t with
    | var | quote => exact ⟨rfl, rfl⟩
    | lambda formals body actuals =>
      obtain ⟨eq, empty⟩ := simpleArgsFixed assignment actuals h
      exact ⟨congrArg (Term.lambda formals body) eq, empty⟩
    | call name args =>
      cases hp : ifParts (.call name args) with
      | none =>
        obtain ⟨eq, emp⟩ := simpleArgsFixed assignment args ((simpleOther hp).symm ▸ h)
        exact ⟨by rw [factor, eq, factorOther assignment hp], (testsOther hp).trans emp⟩
      | some triple =>
        obtain ⟨a,b,c⟩ := triple
        have impossible := ifPartsEq hp ▸ h
        contradiction

  private theorem simpleArgsFixed (assignment : Assignment) (args : Arguments)
      (h : simpleArgs args = true) :
      factorArgs assignment args = args ∧ simpleTestsArgs args = [] := by
    cases args with
    | nil => exact ⟨rfl,rfl⟩
    | cons a rest =>
      have checked := Bool.and_eq_true_iff.mp h
      obtain ⟨ea,ta⟩ := simpleFixed assignment a checked.1
      obtain ⟨er,tr⟩ := simpleArgsFixed assignment rest checked.2
      simp only [factorArgs, ea, er, simpleTestsArgs, ta, tr, List.nil_append, true_and]
end

private def Covers (assignment : Assignment) (tests : List Term) : Prop :=
  ∀ test ∈ tests, (assignment.lookup test).isSome = true

private theorem factorConditional (assignment : Assignment) (a b c : Term) :
    factor assignment (ifTerm a b c) =
      match assignment.lookup (factor assignment a) with
      | some true => factor assignment b
      | some false => factor assignment c
      | none => ifTerm (factor assignment a) (factor assignment b) (factor assignment c) := rfl

mutual
  private theorem factorDepthDrop (assignment : Assignment) (t : Term)
      (covered : Covers assignment (simpleTests t)) :
      ifDepth (factor assignment t) ≤ ifDepth t - 1 := by
    cases t with
    | var | quote => exact Nat.le_refl 0
    | lambda _ _ actuals => exact factorArgsDepthDrop assignment actuals covered
    | call name args =>
      cases hp : ifParts (.call name args) with
      | none =>
        have target : ifParts (.call name (factorArgs assignment args)) = none :=
          partsOther.2 (by simpa only [argsLength assignment args] using partsOther.1 hp)
        have bound := factorArgsDepthDrop assignment args (testsOther hp ▸ covered)
        rw [factor, factorOther assignment target, depthOther target, depthOther hp]
        exact bound
      | some triple =>
        obtain ⟨a,b,c⟩ := triple
        obtain ⟨rfl,rfl⟩ := Term.call.inj (ifPartsEq hp)
        change ifDepth (factor assignment (ifTerm a b c)) ≤ ifDepth (ifTerm a b c) - 1
        have ac : Covers assignment (simpleTestsArgs (.cons a (.cons b (.cons c .nil)))) := by
          change Covers assignment (simpleTests (ifTerm a b c)) at covered
          rw [testsIf] at covered
          by_cases simpleA : simple a = true
          · obtain ⟨_, empty⟩ := simpleFixed assignment a simpleA
            intro test m
            simp only [simpleTestsArgs, empty, List.nil_append, List.append_nil] at m
            exact covered test (by simp [simpleA, m])
          · intro test m
            exact covered test (by simpa [simpleA, simpleTestsArgs, List.append_assoc] using m)
        have bound := factorArgsDepthDrop assignment (.cons a (.cons b (.cons c .nil))) ac
        simp only [factorArgs, argsDepth, Nat.max_zero] at bound
        rw [factorConditional, depthIf]
        cases lookup : assignment.lookup (factor assignment a) with
        | some flag =>
          cases flag
          · exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
              (Nat.le_trans bound (by omega))
          · exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
              (Nat.le_trans bound (by omega))
        | none =>
          rw [depthIf]
          have positive : 0 < ifDepth a := by
            by_cases zero : ifDepth a = 0
            · have sa := (simpleZero a).2 zero
              have mem : a ∈ simpleTests (ifTerm a b c) := by
                rw [testsIf]
                simp [sa]
              have someValue := covered a mem
              rw [(simpleFixed assignment a sa).1] at lookup
              simp [lookup] at someValue
            · omega
          omega

  private theorem factorArgsDepthDrop (assignment : Assignment) (args : Arguments)
      (covered : Covers assignment (simpleTestsArgs args)) :
      argsDepth (factorArgs assignment args) ≤ argsDepth args - 1 := by
    cases args with
    | nil => exact Nat.le_refl 0
    | cons a rest =>
      simp only [factorArgs, argsDepth]
      have ha := factorDepthDrop assignment a
        (fun t m => covered t (List.mem_append_left _ m))
      have hr := factorArgsDepthDrop assignment rest
        (fun t m => covered t (List.mem_append_right _ m))
      omega
end

private theorem rankIf (a b c : Term) :
    unliftedRank (ifTerm a b c) =
      max (unliftedRank a) (max (unliftedRank b) (unliftedRank c)) := rfl

private theorem rankLeDepth (t : Term) : unliftedRank t ≤ ifDepth t := by
  fun_induction unliftedRank t
  case case1 a b c ha hb hc =>
    change max (unliftedRank a) (max (unliftedRank b) (unliftedRank c)) ≤ ifDepth (ifTerm a b c)
    rw [depthIf]
    omega
  case case2 => exact Nat.le_refl _

private theorem caseSplitBound (term : Term) (tests : List Term) (assignment : Assignment)
    (simpleKeys : ∀ test ∈ tests, simple test = true)
    (covered : ∀ test ∈ simpleTests term, test ∈ tests ∨ (assignment.lookup test).isSome = true) :
    unliftedRank (caseSplit term tests assignment) ≤ ifDepth term - 1 := by
  induction tests generalizing assignment with
  | nil =>
    exact Nat.le_trans (rankLeDepth _) (factorDepthDrop assignment term
      (fun test member => (covered test member).resolve_left List.not_mem_nil))
  | cons test rest ih =>
    have recurse : ∀ flag : Bool,
        unliftedRank (caseSplit term rest ((test, flag) :: assignment)) ≤ ifDepth term - 1 := by
      intro flag
      apply ih _ (fun key m => simpleKeys key (List.mem_cons_of_mem _ m))
      intro key m
      have direct : key = test ∨ key ∈ rest ∨ (assignment.lookup key).isSome = true := by
        rcases covered key m with old | old
        · exact (List.mem_cons.1 old).elim Or.inl (fun h => .inr (.inl h))
        · exact .inr (.inr old)
      rcases direct with rfl | tail | older
      · exact .inr (by simp)
      · exact .inl tail
      · exact .inr (by simp only [List.lookup_cons]; split <;> simp_all)
    change unliftedRank
      (if caseSplit term rest ((test, true) :: assignment) =
          caseSplit term rest ((test, false) :: assignment) then
        caseSplit term rest ((test, true) :: assignment)
      else ifTerm test (caseSplit term rest ((test, true) :: assignment))
        (caseSplit term rest ((test, false) :: assignment))) ≤ ifDepth term - 1
    split
    · exact recurse true
    · rw [rankIf]
      have testZero := (simpleZero test).1 (simpleKeys test List.mem_cons_self)
      have testBound := rankLeDepth test
      have left := recurse true
      have right := recurse false
      omega

private theorem rankZero (t : Term) : lifted t = true ↔ unliftedRank t = 0 := by
  fun_induction unliftedRank t
  case case1 a b c ha hb hc =>
    change (lifted a && lifted b && lifted c) = true ↔
      max (unliftedRank a) (max (unliftedRank b) (unliftedRank c)) = 0
    simp only [Bool.and_eq_true, Nat.max_eq_zero_iff, ha, hb, hc, and_assoc]
  case case2 term noIf =>
    have eq : lifted term = simple term := by
      unfold lifted
      split
      · rename_i a b c
        exact (noIf a b c rfl).elim
      · rfl
    rw [eq]
    exact simpleZero term

theorem liftPassUnlimited (budget : Option Nat) (term : Term) (h : budget = none) :
    (liftStep budget term).2 = none ∧
      unliftedRank (liftStep budget term).1 ≤ unliftedRank term - 1 := by
  fun_induction liftStep budget term with
  | case1 budget a b c nextA remA eqA nextB remB eqB nextC remC eqC ihA ihB ihC =>
    obtain ⟨hA, boundA⟩ := ihA h
    rw [eqA] at hA boundA
    obtain ⟨hB, boundB⟩ := ihB hA
    rw [eqB] at hB boundB
    obtain ⟨hC, boundC⟩ := ihC hB
    rw [eqC] at hC boundC
    change unliftedRank nextA ≤ unliftedRank a - 1 at boundA
    change unliftedRank nextB ≤ unliftedRank b - 1 at boundB
    change unliftedRank nextC ≤ unliftedRank c - 1 at boundC
    refine ⟨hC, ?_⟩
    change unliftedRank (ifTerm nextA nextB nextC) ≤
      max (unliftedRank a) (max (unliftedRank b) (unliftedRank c)) - 1
    rw [rankIf]
    omega
  | case2 budget term noIf isSimple =>
    have hz := (rankZero term).1 ((lifted.eq_2 term noIf).trans isSimple)
    exact ⟨h, by change unliftedRank term ≤ unliftedRank term - 1; omega⟩
  | case3 budget term noIf _ =>
    subst budget
    refine ⟨rfl, ?_⟩
    change unliftedRank (caseSplit term (simpleTests term) []) ≤ unliftedRank term - 1
    rw [unliftedRank.eq_2 term noIf]
    exact caseSplitBound term _ [] (testsAllSimple term) (fun _ m => .inl m)

theorem liftPassLimited (budget : Option Nat) (term : Term) (k : Nat) (h : budget = some k) :
    ∃ rem, (liftStep budget term).2 = some rem ∧ rem ≤ k ∧
      (lifted term = false → 0 < k → rem < k) := by
  fun_induction liftStep budget term generalizing k with
  | case1 budget a b c nextA remA eqA nextB remB eqB nextC remC eqC ihA ihB ihC =>
    obtain ⟨ka, hA, leA, decrA⟩ := ihA k h
    rw [eqA] at hA
    obtain ⟨kb, hB, leB, decrB⟩ := ihB ka hA
    rw [eqB] at hB
    obtain ⟨kc, hC, leC, decrC⟩ := ihC kb hB
    rw [eqC] at hC
    refine ⟨kc, hC, by omega, ?_⟩
    intro notLifted nonzero
    change (lifted a && lifted b && lifted c) = false at notLifted
    simp only [Bool.and_eq_false_iff] at notLifted
    rcases notLifted with (ha | hb) | hc
    · have := decrA ha nonzero
      omega
    · by_cases pos : 0 < ka
      · have := decrB hb pos
        omega
      · omega
    · by_cases pos : 0 < kb
      · have := decrC hc pos
        omega
      · omega
  | case2 budget term noIf isSimple =>
    refine ⟨k, h, Nat.le_refl _, ?_⟩
    rw [lifted.eq_2 term noIf, isSimple]
    simp
  | case3 budget term noIf notSimple =>
    subst budget
    refine ⟨k - (simpleTests term).length, rfl, Nat.sub_le _ _, ?_⟩
    intro _ positive
    have nonempty := testsNonempty term (Bool.eq_false_iff.2 notSimple)
    have tests := List.length_pos_iff.2 nonempty
    omega

theorem unlimitedDecrease (t : Term) (h : lifted t = false) :
    unliftedRank (liftStep none t).1 < unliftedRank t := by
  have hpos : 0 < unliftedRank t := by
    by_cases eq : unliftedRank t = 0
    · have eq' := (rankZero t).2 eq
      simp [h] at eq'
    · omega
  have hbound := (liftPassUnlimited none t rfl).2
  omega

theorem limitedDecrease (t : Term) (k : Nat) (h : lifted t = false) (positive : 0 < k) :
    (liftStep (some k) t).2.getD 0 < k := by
  obtain ⟨rem, hr, _, hdrop⟩ := liftPassLimited (some k) t k rfl
  rw [hr]
  exact hdrop h positive

end Silmaril.Milawa.ClauseRules.Level7.Proofs
