module

public import Silmaril.Computability.UniformHaltingClock.Initialization.Defs

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.Initialization

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.UniformHaltingClock.Initialization
open Turing.TM2 (stepAux)

variable (source : Program)

private abbrev Symbol := source.tm.Γ source.tm.k₀
private abbrev Key := Option (Option source.tm.K)
private abbrev Contents := ∀ k : Key source, List (Alphabet (FuelSimulation.program source) (Symbol source) k)
private abbrev Input := (some (some source.tm.k₀) : Key source)
private abbrev Fuel := (some none : Key source)
private abbrev State := (source.tm.σ × Bool) × Option (Symbol source)

private def update (contents : Contents source) (key : Key source)
    (value : List (Alphabet (FuelSimulation.program source) (Symbol source) key)) : Contents source :=
  @Function.update _ _ (linearSetup source).program.tm.kDecidableEq contents key value

private theorem updateAt (contents : Contents source) (k : Key source)
    (value : List (Alphabet (FuelSimulation.program source) (Symbol source) k)) :
    update source contents k value k = value := Function.update_self ..

private theorem updateAway (contents : Contents source) (k next : Key source) (distinct : next ≠ k)
    (value : List (Alphabet (FuelSimulation.program source) (Symbol source) k)) :
    update source contents k value next = contents next := Function.update_of_ne distinct ..

private def cfg (label : Bool ⊕ source.tm.Λ) (state : State source) (contents : Contents source) :
    (linearSetup source).program.tm.Cfg := ⟨some label, state, contents⟩

private theorem countStep (contents : Contents source) (state : State source) (head : Symbol source)
    (rest : List (Symbol source)) (input : contents (Input source) = head :: rest) :
    (linearSetup source).program.tm.step (cfg source (.inl false) state contents) =
      some (cfg source (.inl false) (state.1, some head)
        (update source (update source (update source contents (Input source) rest) (Fuel source)
          (() :: contents (Fuel source))) none (head :: contents none))) := by
  have fuel : update source contents (Input source) rest (Fuel source) = contents (Fuel source) :=
    updateAway source _ _ _ (by simp [Fuel, Input]) _
  change some (@stepAux _ _ _ _ (linearSetup source).program.tm.kDecidableEq
    ((linearSetup source).statement false) state contents) = _
  apply congrArg some
  simp only [linearSetup, stepAux, List.head?, List.tail]
  -- Keep the dependent updates folded so their indices are explicit.
  change (bif (contents (Input source)).head?.isSome then
      cfg source (.inl false) (state.1, (contents (Input source)).head?)
        (update source (update source (update source contents (Input source) (contents (Input source)).tail)
          (Fuel source) (() :: update source contents (Input source) (contents (Input source)).tail (Fuel source)))
          none (((contents (Input source)).head?).getD (source.inputSymbol false) ::
            update source (update source contents (Input source) (contents (Input source)).tail)
              (Fuel source) (() :: update source contents (Input source) (contents (Input source)).tail (Fuel source)) none))
    else _) = _
  rw [input]
  let popped := update source contents (Input source) rest
  let counted := update source popped (Fuel source) (() :: popped (Fuel source))
  change cfg source (.inl false) (state.1, some head)
    (update source counted none (head :: counted none)) = _
  have fuelEq : counted = update source popped (Fuel source) (() :: contents (Fuel source)) :=
    congrArg (fun stack => update source popped (Fuel source) (() :: stack)) fuel
  have scratch : counted none = contents none :=
    (updateAway source _ _ _ (by simp [Fuel]) _).trans
      (updateAway source _ _ _ (by simp [Input]) _)
  exact congrArg (cfg source (.inl false) (state.1, some head))
    (congrArg₂ (fun stack value => update source stack none (head :: value)) fuelEq scratch)

private theorem countEnd (contents : Contents source) (state : State source)
    (input : contents (Input source) = []) :
    (linearSetup source).program.tm.step (cfg source (.inl false) state contents) =
      some (cfg source (.inl true) (state.1, none)
        (update source contents (Fuel source) (() :: contents (Fuel source)))) := by
  have noPop : update source contents (Input source) [] = contents :=
    input ▸ Function.update_eq_self _ _
  change some (@stepAux _ _ _ _ (linearSetup source).program.tm.kDecidableEq
    ((linearSetup source).statement false) state contents) = _
  apply congrArg some
  simp only [linearSetup, stepAux]
  change (bif (contents (Input source)).head?.isSome then _ else
    cfg source (.inl true) (state.1, (contents (Input source)).head?)
      (update source (update source contents (Input source) (contents (Input source)).tail) (Fuel source)
        (() :: update source contents (Input source) (contents (Input source)).tail (Fuel source)))) = _
  rw [input]
  exact congrArg (fun stack => cfg source (.inl true) (state.1, none)
    (update source stack (Fuel source) (() :: stack (Fuel source)))) noPop

private theorem restoreStep (contents : Contents source) (state : State source) (head : Symbol source)
    (rest : List (Symbol source)) (scratch : contents none = head :: rest) :
    (linearSetup source).program.tm.step (cfg source (.inl true) state contents) =
      some (cfg source (.inl true) (state.1, some head)
        (update source (update source contents none rest) (Input source) (head :: contents (Input source)))) := by
  have input : update source contents none rest (Input source) = contents (Input source) :=
    updateAway source _ _ _ (Option.some_ne_none _) _
  change some (@stepAux _ _ _ _ (linearSetup source).program.tm.kDecidableEq
    ((linearSetup source).statement true) state contents) = _
  apply congrArg some
  simp only [linearSetup, stepAux]
  change (bif (contents none).head?.isSome then
    cfg source (.inl true) (state.1, (contents none).head?)
      (update source (update source contents none (contents none).tail) (Input source)
        ((contents none).head?.getD (source.inputSymbol false) ::
          update source contents none (contents none).tail (Input source))) else _) = _
  rw [scratch]
  exact congrArg (fun word => cfg source (.inl true) (state.1, some head)
    (update source (update source contents none rest) (Input source) (head :: word))) input

private theorem restoreEnd (contents : Contents source) (state : State source) (scratch : contents none = []) :
    (linearSetup source).program.tm.step (cfg source (.inl true) state contents) =
      some (cfg source (.inr source.tm.main) (state.1, none) contents) := by
  have noPop : update source contents none [] = contents :=
    scratch ▸ Function.update_eq_self _ _
  change some (@stepAux _ _ _ _ (linearSetup source).program.tm.kDecidableEq
    ((linearSetup source).statement true) state contents) = _
  apply congrArg some
  simp only [linearSetup, stepAux]
  change (bif (contents none).head?.isSome then _ else
    cfg source (.inr source.tm.main) (state.1, (contents none).head?)
      (update source contents none (contents none).tail)) = _
  rw [scratch]
  exact congrArg (cfg source (.inr source.tm.main) (state.1, none)) noPop

private def layout (original : ∀ k, List (source.tm.Γ k)) (remaining reversed : List (Symbol source))
    (ticks : List Unit) : Contents source :=
  (linearSetup source).withScratch
    (FuelSimulation.withFuel source
      (@Function.update _ _ source.tm.kDecidableEq original source.tm.k₀ remaining) ticks) reversed

private theorem layoutInput (original : ∀ k, List (source.tm.Γ k)) (remaining reversed : List (Symbol source))
    (ticks : List Unit) : layout source original remaining reversed ticks (Input source) = remaining :=
  @Function.update_self _ (fun k => List (source.tm.Γ k)) source.tm.kDecidableEq source.tm.k₀ remaining original

private theorem layoutUpdateInput (original : ∀ k, List (source.tm.Γ k))
    (word reversed : List (Symbol source)) (ticks : List Unit) (next : List (Symbol source)) :
    update source (layout source original word reversed ticks) (Input source) next =
      layout source original next reversed ticks := by
  funext key
  rcases key with _ | (_ | k)
  · exact updateAway source _ _ _ (by simp [Input]) _
  · exact updateAway source _ _ _ (by simp [Input]) _
  · let _ := source.tm.kDecidableEq
    by_cases h : k = source.tm.k₀
    · subst k
      exact (updateAt source ..).trans (layoutInput source ..).symm
    · have different : (some (some k) : Key source) ≠ Input source := by simpa [Input] using h
      refine (updateAway source _ _ _ different _).trans ?_
      exact (Function.update_of_ne h word original).trans (Function.update_of_ne h next original).symm

private theorem layoutUpdateFuel (original : ∀ k, List (source.tm.Γ k))
    (word reversed : List (Symbol source)) (ticks next : List Unit) :
    update source (layout source original word reversed ticks) (Fuel source) next =
      layout source original word reversed next := by
  funext key
  rcases key with _ | (_ | k)
  · exact updateAway source _ _ _ (by simp [Fuel]) _
  · exact updateAt source ..
  · exact updateAway source _ _ _ (by simp [Fuel]) _

private theorem layoutUpdateScratch (original : ∀ k, List (source.tm.Γ k))
    (word reversed : List (Symbol source)) (ticks : List Unit) (next : List (Symbol source)) :
    update source (layout source original word reversed ticks) none next =
      layout source original word next ticks := by
  funext key
  cases key with
  | none => exact updateAt source ..
  | some k => exact updateAway source _ _ _ (Option.some_ne_none _) _

private theorem count (original : ∀ k, List (source.tm.Γ k)) (state : State source)
    (word reversed : List (Symbol source)) (ticks : List Unit) :
    ∃ tally, tally.length = ticks.length + (word.length + 1) ∧
      (linearSetup source).program.Path (word.length + 1)
        (cfg source (.inl false) state (layout source original word reversed ticks))
        (cfg source (.inl true) (state.1, none)
          (layout source original [] (word.reverse ++ reversed) tally)) := by
  induction word generalizing state reversed ticks with
  | nil =>
    refine ⟨() :: ticks, by simp, .cons ?_ (.nil _)⟩
    have edge := countEnd source (layout source original [] reversed ticks) state (layoutInput source ..)
    exact edge.trans (congrArg (fun contents => some (cfg source (.inl true) (state.1, none) contents))
      (layoutUpdateFuel source original [] reversed ticks (() :: ticks)))
  | cons head tail ih =>
    obtain ⟨tally, len, path⟩ := ih (state.1, some head) (head :: reversed) (() :: ticks)
    have len' : tally.length = ticks.length + ((head :: tail).length + 1) := by
      simp only [List.length_cons] at len ⊢
      omega
    have edge := countStep source (layout source original (head :: tail) reversed ticks) state head tail
      (layoutInput source ..)
    have changeInput := layoutUpdateInput source original (head :: tail) reversed ticks tail
    have changeFuel := layoutUpdateFuel source original tail reversed ticks (() :: ticks)
    have changeScratch := layoutUpdateScratch source original tail reversed (() :: ticks) (head :: reversed)
    have changed := congrArg (fun contents => update source
      (update source contents (Fuel source) (() :: ticks)) none (head :: reversed)) changeInput
    have changed' := changed.trans
      ((congrArg (fun contents => update source contents none (head :: reversed)) changeFuel).trans changeScratch)
    have move := edge.trans (congrArg (fun contents => some (cfg source (.inl false) (state.1, some head) contents)) changed')
    have reverseEq : (head :: tail).reverse ++ reversed = tail.reverse ++ (head :: reversed) := by simp
    exact ⟨tally, len', .cons move (reverseEq.symm ▸ path)⟩

private theorem restore (original : ∀ k, List (source.tm.Γ k)) (state : State source)
    (word reversed : List (Symbol source)) (ticks : List Unit) :
    (linearSetup source).program.Path (reversed.length + 1)
      (cfg source (.inl true) state (layout source original word reversed ticks))
      (cfg source (.inr source.tm.main) (state.1, none)
        (layout source original (reversed.reverse ++ word) [] ticks)) := by
  induction reversed generalizing state word with
  | nil =>
    exact .cons (restoreEnd source (layout source original word [] ticks) state rfl) (.nil _)
  | cons head rest ih =>
    have edge := restoreStep source (layout source original word (head :: rest) ticks) state head rest rfl
    have changeScratch := layoutUpdateScratch source original word (head :: rest) ticks rest
    have changeInput := layoutUpdateInput source original word rest ticks (head :: word)
    have changed := (congrArg (fun value => update source
      (update source (layout source original word (head :: rest) ticks) none rest) (Input source) (head :: value))
      (layoutInput source original word (head :: rest) ticks)).trans
      ((congrArg (fun contents => update source contents (Input source) (head :: word))
        changeScratch).trans changeInput)
    have move := edge.trans (congrArg (fun contents => some (cfg source (.inl true) (state.1, some head) contents)) changed)
    have reverseEq : (head :: rest).reverse ++ word = rest.reverse ++ (head :: word) := by simp
    exact .cons move (reverseEq.symm ▸ ih (state.1, some head) (head :: word))

private theorem appendPath {body : Program} {start middle final : body.tm.Cfg} {m n : Nat}
    (first : body.Path m start middle) (second : body.Path n middle final) :
    body.Path (m + n) start final := by
  induction first with
  | nil => simpa using second
  | cons edge _ ih =>
    rw [Nat.succ_add]
    exact .cons edge (ih second)

private theorem setupInitial (encoding : InputEncoding) (n : Nat) :
    ((linearSetup source).program.machine encoding).initial n =
      cfg source (.inl false) ((source.tm.initialState, true), none)
        (layout source ((source.machine encoding).initial n).stk
          (((source.machine encoding).initial n).stk source.tm.k₀) [] []) := by
  let start := (source.machine encoding).initial n
  let targetWord := ((encoding.word n).map source.inputSymbol)
  have updateEq : @Function.update _ _ source.tm.kDecidableEq start.stk source.tm.k₀
      (start.stk source.tm.k₀) = start.stk := @Function.update_eq_self _ _ source.tm.kDecidableEq _ _
  have sameContents : layout source start.stk (start.stk source.tm.k₀) [] [] =
      (linearSetup source).withScratch (FuelSimulation.withFuel source start.stk []) [] :=
    congrArg (fun contents => (linearSetup source).withScratch (FuelSimulation.withFuel source contents []) []) updateEq
  refine (congrArg (cfg source (.inl false) ((source.tm.initialState, true), none)) ?_).trans
    (congrArg (cfg source (.inl false) ((source.tm.initialState, true), none)) sameContents.symm)
  change (Turing.initList (linearSetup source).program.tm targetWord).stk = _
  funext key
  rcases key with _ | (_ | key)
  · rfl
  · rfl
  · let _ := source.tm.kDecidableEq
    by_cases h : key = source.tm.k₀
    · subst key
      have onTarget : (Turing.initList (linearSetup source).program.tm targetWord).stk (Input source) =
          targetWord := by
        change (if same : Input source = Input source then _ else []) = _
        exact dite_eq_left rfl
      have onSource : start.stk source.tm.k₀ = targetWord := by
        change (if same : source.tm.k₀ = source.tm.k₀ then _ else []) = _
        exact dite_eq_left rfl
      exact onTarget.trans onSource.symm
    · have outerNe : (some (some key) : Key source) ≠ Input source := by simpa [Input] using h
      have noSourceInput : start.stk key = [] := by
        change (if same : key = source.tm.k₀ then _ else []) = []
        exact dite_eq_right h
      have noTargetInput : (Turing.initList (linearSetup source).program.tm targetWord).stk (some (some key)) = [] := by
        change (if same : (some (some key) : Key source) = Input source then _ else []) = []
        exact dite_eq_right outerNe
      exact noTargetInput.trans noSourceInput.symm

/-- The handoff restores the original source configuration, including the entire input,
clears the scratch stack, and uses exactly two passes plus two boundary transitions. -/
theorem linearPrepares (encoding : InputEncoding) (n : Nat) :
    let start := (source.machine encoding).initial n
    ∃ ticks : List Unit,
      ticks.length = encoding.size n + 1 ∧
      (linearSetup source).program.Path (2 * (encoding.size n + 1))
        (((linearSetup source).program.machine encoding).initial n)
        ((linearSetup source).embed (FuelSimulation.embed source start ticks) none []) ∧
      FuelSimulation.Initialized source start (encoding.size n + 1) (FuelSimulation.embed source start ticks) := by
  let start := (source.machine encoding).initial n
  let word := start.stk source.tm.k₀
  have wordEq : word = (encoding.word n).map source.inputSymbol := by
    change (if same : source.tm.k₀ = source.tm.k₀ then _ else []) = _
    exact dite_eq_left rfl
  have size : word.length = encoding.size n := wordEq ▸ (List.length_map _)
  obtain ⟨ticks, length, countPath⟩ := count source start.stk ((source.tm.initialState, true), none) word [] []
  have restorePath := restore source start.stk ((source.tm.initialState, true), none) [] (word.reverse ++ []) ticks
  have both := appendPath countPath restorePath
  have tally : ticks.length = encoding.size n + 1 := by simpa [size] using length
  have restored : (word.reverse ++ []).reverse ++ [] = word := by simp
  have time : (word.length + 1) + ((word.reverse ++ []).length + 1) = 2 * (encoding.size n + 1) := by
    simp only [List.append_nil, List.length_reverse, size]
    omega
  have original : layout source start.stk word [] ticks =
      (linearSetup source).withScratch (FuelSimulation.withFuel source start.stk ticks) [] :=
    congrArg (fun contents => (linearSetup source).withScratch (FuelSimulation.withFuel source contents ticks) [])
      (@Function.update_eq_self _ _ source.tm.kDecidableEq _ _)
  have final : cfg source (.inr source.tm.main) ((source.tm.initialState, true), none)
      (layout source start.stk ((word.reverse ++ []).reverse ++ []) [] ticks) =
      (linearSetup source).embed (FuelSimulation.embed source start ticks) none [] :=
    congrArg (cfg source (.inr source.tm.main) ((source.tm.initialState, true), none))
      ((congrArg (fun word => layout source start.stk word [] ticks) restored).trans original)
  exact ⟨ticks, tally, time ▸ (setupInitial source encoding n).symm ▸ final ▸ both,
    ⟨rfl, rfl, fun _ => rfl, tally⟩⟩

end Silmaril.Proofs.Computability.UniformHaltingClock.Initialization
