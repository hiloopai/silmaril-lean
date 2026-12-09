module

public import Silmaril.Computability.Pds.Represent.Defs
public import Silmaril.Computability.UniformHaltingClock.Initialization.Thms
public import Silmaril.Computability.UniformHaltingClock.Thms

public section

namespace Silmaril.Proofs.Computability.Pds.Represent

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.UniformHaltingClock.Initialization
open Silmaril.Computability.Pds.Represent
open Silmaril.Semantics.Operational (StepsN)
open Turing.TM2 (stepAux)

/-! ## The representation -/

theorem encodeBits_ne_zero : ∀ bs : List Bool, encodeBits bs ≠ 0
  | [] => by decide
  | b :: bs => Nat.bit_ne_zero b (encodeBits_ne_zero bs)

theorem bits_encodeBits : ∀ bs : List Bool, (encodeBits bs).bits = bs ++ [true]
  | [] => Nat.one_bits
  | b :: bs => by
    rw [encodeBits, Nat.bits_append_bit _ _ (fun h => absurd h (encodeBits_ne_zero bs)),
      bits_encodeBits bs]
    rfl

theorem decodeBits_encodeBits (bs : List Bool) : decodeBits (encodeBits bs) = some bs := by
  simp [decodeBits, encodeBits_ne_zero, bits_encodeBits]

theorem encodeBits_injective : Function.Injective encodeBits := fun a b h =>
  Option.some.inj ((decodeBits_encodeBits a).symm.trans (h ▸ decodeBits_encodeBits b))

theorem encodeBits_dropLast_bits (n : Nat) (h : n ≠ 0) : encodeBits n.bits.dropLast = n := by
  induction n using Nat.binaryRec with
  | zero => exact absurd rfl h
  | bit b m ih =>
    by_cases hm : m = 0
    · subst hm
      cases b
      · exact absurd rfl h
      · rw [Nat.bits_append_bit _ _ (fun _ => rfl)]
        rfl
    · rw [Nat.bits_append_bit _ _ (fun h' => absurd h' hm)]
      have hne : m.bits ≠ [] := fun hb => hm (Nat.size_eq_zero.mp
        ((Nat.size_eq_bits_len m).symm.trans (congrArg List.length hb)))
      rw [List.dropLast_cons_of_ne_nil hne, encodeBits, ih hm]

theorem decodeBits_eq_some_iff (n : Nat) (bs : List Bool) :
    decodeBits n = some bs ↔ encodeBits bs = n := by
  constructor
  · intro h
    unfold decodeBits at h
    split at h
    · cases h
    · cases h
      exact encodeBits_dropLast_bits n ‹_›
  · rintro rfl
    exact decodeBits_encodeBits bs

theorem decodeBits_eq_none_iff (n : Nat) : decodeBits n = none ↔ n = 0 := by
  unfold decodeBits
  split <;> simp_all

theorem binary_size_encodeBits (bs : List Bool) :
    InputEncoding.binary.size (encodeBits bs) = bs.length + 1 := by
  simp [InputEncoding.size, InputEncoding.word, bits_encodeBits]

theorem natLanguage_encodeBits (L : List Bool → Prop) (bs : List Bool) :
    natLanguage L (encodeBits bs) ↔ L bs :=
  ⟨fun ⟨_, h, hL⟩ => encodeBits_injective h ▸ hL, fun h => ⟨bs, rfl, h⟩⟩

theorem not_natLanguage_zero (L : List Bool → Prop) : ¬ natLanguage L 0 :=
  fun ⟨bs, h, _⟩ => encodeBits_ne_zero bs h

theorem natLanguage_iff (L : List Bool → Prop) (n : Nat) :
    natLanguage L n ↔ ∃ bs, decodeBits n = some bs ∧ L bs := by
  simp only [natLanguage, decodeBits_eq_some_iff]

/-! ## The wrapper's configurations -/

section Machine

variable (p : Program)

private abbrev Sym := p.tm.Γ p.tm.k₀
private abbrev Mem := Option (Sym p) × Bool

/-- The body's stacks when only the input stack holds anything. -/
private abbrev bodyStk (w : List (Sym p)) : ∀ k, List (p.tm.Γ k) := (Turing.initList p.tm w).stk

/-- A wrapper configuration in phase `ph`, input `w`, scratch `r`. -/
private def cfgAt (ph : Phase) (mem : Mem p) (w r : List (Sym p)) : (wrap p).tm.Cfg :=
  ⟨some (.inl ph), (p.tm.initialState, mem), (stripSetup p).withScratch (bodyStk p w) r⟩

private theorem bodyStk_input (w : List (Sym p)) : bodyStk p w p.tm.k₀ = w := by
  let _ := p.tm.kDecidableEq
  simp [bodyStk, Turing.initList]

private theorem stmt_down : (stripSetup p).statement .down =
    .pop (some p.tm.k₀) (fun v x => (v.1, (x, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push none (fun v => v.2.1.getD (p.inputSymbol false)) (.goto fun _ => .inl .down))
        (.goto fun _ => .inl .drop)) := rfl

private theorem stmt_drop : (stripSetup p).statement .drop =
    .pop none (fun v x => (v.1, (x, v.2.2)))
      (.branch (fun v => v.2.1.isSome) (.goto fun _ => .inl .up) .halt) := rfl

private theorem stmt_up : (stripSetup p).statement .up =
    .pop none (fun v x => (v.1, (x, v.2.2)))
      (.branch (fun v => v.2.1.isSome)
        (.push (some p.tm.k₀) (fun v => v.2.1.getD (p.inputSymbol false)) (.goto fun _ => .inl .up))
        (.load (fun v => (v.1, (none, true))) (.goto fun _ => .inr p.tm.main))) := rfl

private theorem down_cons (mem : Mem p) (a : Sym p) (w r : List (Sym p)) :
    (wrap p).tm.step (cfgAt p .down mem (a :: w) r) = some (cfgAt p .down (some a, mem.2) w (a :: r)) := by
  change some (@stepAux _ _ _ _ (wrap p).tm.kDecidableEq ((stripSetup p).statement .down)
    (p.tm.initialState, mem) ((stripSetup p).withScratch (bodyStk p (a :: w)) r)) = _
  rw [stmt_down]
  simp only [stepAux, cfgAt, bodyStk_input, Setup.withScratch, List.head?, List.tail, Option.isSome, Bool.cond_true, Option.getD]
  congr 2
  funext k
  cases k with
  | none => dsimp only [wrap, Setup.program]; simp [Function.update]; rfl
  | some k =>
    let _ := p.tm.kDecidableEq
    dsimp only [wrap, Setup.program]
    by_cases hk : k = p.tm.k₀
    · subst hk; simp [Function.update, bodyStk, Turing.initList]; rfl
    · simp [Function.update, bodyStk, Turing.initList, hk]; rfl

private theorem down_nil (mem : Mem p) (r : List (Sym p)) :
    (wrap p).tm.step (cfgAt p .down mem [] r) = some (cfgAt p .drop (none, mem.2) [] r) := by
  change some (@stepAux _ _ _ _ (wrap p).tm.kDecidableEq ((stripSetup p).statement .down)
    (p.tm.initialState, mem) ((stripSetup p).withScratch (bodyStk p []) r)) = _
  rw [stmt_down]
  simp only [stepAux, cfgAt, bodyStk_input, Setup.withScratch, List.head?, List.tail, Option.isSome, Bool.cond_false, Option.getD]
  congr 2
  funext k
  cases k with
  | none => dsimp only [wrap, Setup.program]; simp [Function.update]; rfl
  | some k =>
    let _ := p.tm.kDecidableEq
    dsimp only [wrap, Setup.program]
    by_cases hk : k = p.tm.k₀
    · subst hk; simp [Function.update, bodyStk, Turing.initList]; rfl
    · simp [Function.update, bodyStk, Turing.initList, hk]; rfl

private theorem drop_cons (mem : Mem p) (a : Sym p) (r : List (Sym p)) :
    (wrap p).tm.step (cfgAt p .drop mem [] (a :: r)) = some (cfgAt p .up (some a, mem.2) [] r) := by
  change some (@stepAux _ _ _ _ (wrap p).tm.kDecidableEq ((stripSetup p).statement .drop)
    (p.tm.initialState, mem) ((stripSetup p).withScratch (bodyStk p []) (a :: r))) = _
  rw [stmt_drop]
  simp only [stepAux, cfgAt, Setup.withScratch, List.head?, List.tail, Option.isSome, Bool.cond_true]
  congr 2
  funext k
  cases k with
  | none => dsimp only [wrap, Setup.program]; simp [Function.update]; rfl
  | some k => rfl

/-- The halt on the empty input: the configuration `drop` stops in. -/
private def zeroHalt (mem : Mem p) : (wrap p).tm.Cfg :=
  ⟨none, (p.tm.initialState, (none, mem.2)), (stripSetup p).withScratch (bodyStk p []) []⟩

private theorem drop_nil (mem : Mem p) :
    (wrap p).tm.step (cfgAt p .drop mem [] []) = some (zeroHalt p mem) := by
  change some (@stepAux _ _ _ _ (wrap p).tm.kDecidableEq ((stripSetup p).statement .drop)
    (p.tm.initialState, mem) ((stripSetup p).withScratch (bodyStk p []) [])) = _
  rw [stmt_drop]
  simp only [stepAux, zeroHalt, Setup.withScratch, List.head?, List.tail, Option.isSome, Bool.cond_false]
  congr 2
  funext k
  cases k with
  | none => dsimp only [wrap, Setup.program]; simp [Function.update]; rfl
  | some k => rfl

private theorem up_cons (mem : Mem p) (a : Sym p) (w r : List (Sym p)) :
    (wrap p).tm.step (cfgAt p .up mem w (a :: r)) = some (cfgAt p .up (some a, mem.2) (a :: w) r) := by
  change some (@stepAux _ _ _ _ (wrap p).tm.kDecidableEq ((stripSetup p).statement .up)
    (p.tm.initialState, mem) ((stripSetup p).withScratch (bodyStk p w) (a :: r))) = _
  rw [stmt_up]
  simp only [stepAux, cfgAt, Setup.withScratch, List.head?, List.tail, Option.isSome, Bool.cond_true, Option.getD]
  congr 2
  funext k
  cases k with
  | none => dsimp only [wrap, Setup.program]; simp [Function.update]; rfl
  | some k =>
    let _ := p.tm.kDecidableEq
    dsimp only [wrap, Setup.program]
    by_cases hk : k = p.tm.k₀
    · subst hk; simp [Function.update, bodyStk, Turing.initList]; rfl
    · simp [Function.update, bodyStk, Turing.initList, hk]; rfl

/-- The handover: the body's own initial configuration on `w`, embedded with the answer armed
and the scratch stack empty. -/
private def handover (w : List (Sym p)) : (wrap p).tm.Cfg :=
  (stripSetup p).embed (Turing.initList p.tm w) (none, true) []

private theorem up_nil (mem : Mem p) (w : List (Sym p)) :
    (wrap p).tm.step (cfgAt p .up mem w []) = some (handover p w) := by
  change some (@stepAux _ _ _ _ (wrap p).tm.kDecidableEq ((stripSetup p).statement .up)
    (p.tm.initialState, mem) ((stripSetup p).withScratch (bodyStk p w) [])) = _
  rw [stmt_up]
  simp only [stepAux, handover, Setup.embed, Setup.withScratch, List.head?, List.tail, Option.isSome, Bool.cond_false, Option.getD]
  congr 2
  funext k
  cases k with
  | none => dsimp only [wrap, Setup.program]; simp [Function.update]; rfl
  | some k => rfl

private theorem initial_eq (n : Nat) :
    ((wrap p).machine .binary).initial n =
      cfgAt p .down (none, false) ((InputEncoding.binary.word n).map p.inputSymbol) [] := by
  change Turing.initList (wrap p).tm _ = _
  simp only [Turing.initList, cfgAt]
  congr 1
  funext k
  dsimp only [wrap, Setup.program]
  cases k with
  | none => simp; rfl
  | some k =>
    let _ := p.tm.kDecidableEq
    by_cases hk : k = p.tm.k₀
    · subst hk; simp [bodyStk, Turing.initList, Setup.withScratch]; rfl
    · simp [bodyStk, Turing.initList, Setup.withScratch, hk]; rfl

/-! ## Runs of the stripping phases -/

private theorem path_trans {q : Program} {k m : Nat} {a b c : q.tm.Cfg}
    (first : q.Path k a b) (second : q.Path m b c) : q.Path (k + m) a c := by
  induction first with
  | nil => simpa using second
  | cons edge _ ih => rw [Nat.add_right_comm]; exact .cons edge (ih second)

/-- `down` moves the whole input onto the scratch stack, reversed, one symbol per transition,
then spends one transition on the empty input. -/
private theorem down_run (w r : List (Sym p)) (mem : Mem p) :
    ∃ mem' : Mem p, mem'.2 = mem.2 ∧
      (wrap p).Path (w.length + 1) (cfgAt p .down mem w r)
        (cfgAt p .drop mem' [] (w.reverse ++ r)) := by
  induction w generalizing r mem with
  | nil => exact ⟨(none, mem.2), rfl, .cons (down_nil p mem r) (.nil _)⟩
  | cons a w ih =>
    obtain ⟨mem', h2, path⟩ := ih (a :: r) (some a, mem.2)
    refine ⟨mem', h2, .cons (down_cons p mem a w r) ?_⟩
    rw [List.reverse_cons, List.append_assoc]
    exact path

/-- `up` moves the scratch stack back, one symbol per transition, then arms the answer and
hands over in one more. -/
private theorem up_run (r w : List (Sym p)) (mem : Mem p) :
    (wrap p).Path (r.length + 1) (cfgAt p .up mem w r) (handover p (r.reverse ++ w)) := by
  induction r generalizing w mem with
  | nil => exact .cons (up_nil p mem w) (.nil _)
  | cons a r ih =>
    refine .cons (up_cons p mem a w r) ?_
    rw [List.reverse_cons, List.append_assoc]
    exact ih (a :: w) (some a, mem.2)

private theorem lift_path {steps : Nat} {start final : p.tm.Cfg} (path : p.Path steps start final) :
    (wrap p).Path steps ((stripSetup p).embed start (none, true) [])
      ((stripSetup p).embed final (none, true) []) := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih =>
    exact .cons ((Setup.step_embed (stripSetup p) _ _ _).trans (congrArg (Option.map _) edge)) ih

end Machine

/-! ## The wrapper's runs -/

/-- On the representation of a raw list, the wrapper strips the sentinel in `stripCost` steps
and then runs the body exactly, with the body's answer. -/
theorem wrap_returns {p : Program} {bs : List Bool} {result : Bool} {steps : Nat}
    (h : RawReturns p bs result steps) :
    (wrap p).Returns .binary (encodeBits bs) result (stripCost bs.length + steps) := by
  obtain ⟨final, path, halt, answer⟩ := h
  have hw : (InputEncoding.binary.word (encodeBits bs)).map p.inputSymbol =
      bs.map p.inputSymbol ++ [p.inputSymbol true] := by
    simp [InputEncoding.word, bits_encodeBits]
  obtain ⟨mem, -, down⟩ := down_run p ((InputEncoding.binary.word (encodeBits bs)).map p.inputSymbol)
    [] (none, false)
  rw [hw] at down
  have drop := drop_cons p mem (p.inputSymbol true) (bs.map p.inputSymbol).reverse
  have up := up_run p (bs.map p.inputSymbol).reverse [] (some (p.inputSymbol true), mem.2)
  have body := lift_path p path
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.append_nil, List.reverse_reverse] at down up
  refine ⟨(stripSetup p).embed final (none, true) [], ?_, ?_, ?_⟩
  · have whole := path_trans (path_trans (path_trans down (.cons drop (.nil _))) up) body
    have e : (bs.map p.inputSymbol ++ [p.inputSymbol true]).length + 1 + (0 + 1) +
        ((bs.map p.inputSymbol).reverse.length + 1) + steps = stripCost bs.length + steps := by
      simp [stripCost]
      omega
    rw [initial_eq, hw]
    exact e ▸ whole
  · exact (Setup.step_embed (stripSetup p) _ _ _).trans (by rw [halt]; rfl)
  · change (true && p.answer final.var) = result
    simpa using answer

/-- On `0`, which represents no raw list, the wrapper halts in `drop` after two transitions and
answers `false`, whatever the body is. -/
theorem wrap_returns_zero (p : Program) : (wrap p).Returns .binary 0 false 2 := by
  refine ⟨zeroHalt p (none, false), ?_, rfl, rfl⟩
  rw [initial_eq]
  exact .cons (down_nil p _ _) (.cons (drop_nil p _) (.nil _))

/-! ## Clocks -/

theorem budget_mono (kind : ClockKind) (clock : PolynomialClock) {m n : Nat} (h : m ≤ n) :
    kind.budget clock m ≤ kind.budget clock n := by
  have poly : clock.budget m ≤ clock.budget n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  cases kind with
  | polynomial => exact poly
  | exponential => exact Nat.pow_le_pow_right (by decide) poly

theorem hasTimeDecider_natLanguage {kind : ClockKind} {L : List Bool → Prop}
    (h : HasRawTimeDecider kind L) : HasTimeDecider kind .binary (natLanguage L) := by
  obtain ⟨p, clock, decides⟩ := h
  obtain ⟨runtime, bound⟩ := ClockKind.overhead_bound kind clock ⟨2, by decide, 1⟩
  refine ⟨wrap p, runtime, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨false, 2, wrap_returns_zero p, ?_, ?_⟩
    · refine le_trans ?_ (bound _)
      simp [PolynomialClock.budget]
    · simpa using not_natLanguage_zero L
  · obtain ⟨bs, rfl⟩ : ∃ bs, encodeBits bs = n :=
      ⟨n.bits.dropLast, encodeBits_dropLast_bits n hn⟩
    obtain ⟨result, steps, returns, within, correct⟩ := decides bs
    refine ⟨result, stripCost bs.length + steps, wrap_returns returns, ?_,
      correct.trans (natLanguage_encodeBits L bs).symm⟩
    rw [binary_size_encodeBits]
    refine le_trans ?_ (bound _)
    have mono := budget_mono kind clock (Nat.le_add_right bs.length 1)
    simp only [PolynomialClock.budget, stripCost, Nat.pow_one]
    omega
