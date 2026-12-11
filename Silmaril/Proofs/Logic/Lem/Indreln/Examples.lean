module

public import Silmaril.Logic.Lem.Indreln.Examples.Defs

public section

namespace Silmaril.Logic.Lem.Indreln.Proofs

open Core Indreln.Examples

section Parity

variable {T : TypeModel}

private def residue (m : Nat) : Relations T (unary m) Fin.elim0 :=
  fun i => {xs | (show Nat from xs 0) % 2 = i.val}

theorem even_iff (x : Nat) :
    (fun _ => x) ∈ even.denotes Data.model Fin.elim0 0 ↔ x % 2 = 0 := by
  have inv : even.Closed Data.model Fin.elim0 (residue 1) := by
    intro r hr ρ hp
    simp only [even, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rfl
    · let n : Nat := ρ (0 : Fin 1)
      change n % 2 = 0 at hp
      change (n + 2) % 2 = 0
      omega
  refine ⟨fun hx => even.induction Data.model Fin.elim0 inv 0 hx, ?_⟩
  have closed := even.closed_denotes Data.model Fin.elim0
  induction x using Nat.twoStepInduction with
  | zero => exact fun _ => closed (zeroRule 0) (by simp [even]) (fun i => i.elim0) rfl
  | one => omega
  | more x ih _ =>
      intro h
      exact closed (stepRule "even_plus" 0 0 (.app Data.succ plusOne)) (by simp [even])
        (fun _ => x) (ih (by omega))

theorem parity_iff (i : Fin 2) (x : Nat) :
    (fun _ => x) ∈ parity.denotes Data.model Fin.elim0 i ↔ x % 2 = i.val := by
  have inv : parity.Closed Data.model Fin.elim0 (residue 2) := by
    intro r hr ρ hp
    simp only [parity, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rfl
    · let n : Nat := ρ (0 : Fin 1)
      change n % 2 = 0 at hp
      change (n + 1) % 2 = 1
      omega
    · let n : Nat := ρ (0 : Fin 1)
      change n % 2 = 1 at hp
      change (n + 1) % 2 = 0
      omega
  refine ⟨fun hx => parity.induction Data.model Fin.elim0 inv i hx, ?_⟩
  have closed := parity.closed_denotes Data.model Fin.elim0
  induction x generalizing i with
  | zero =>
      intro h
      have : i = 0 := Fin.ext h.symm
      subst i
      exact closed (zeroRule 0) (by simp [parity]) (fun j => j.elim0) rfl
  | succ x ih =>
      intro h
      by_cases hi : i = 0
      · subst i
        exact closed (stepRule "to_even" 1 0 plusOne) (by simp [parity])
          (fun _ => x) (ih 1 (by omega))
      · have : i = 1 := by omega
        subst i
        exact closed (stepRule "to_odd" 0 1 plusOne) (by simp [parity])
          (fun _ => x) (ih 0 (by omega))

end Parity

section Numerals

variable {T : TypeModel}
open Peano (numeral Carrier)

private theorem natTriple_holds {d : Nat} {F : Fragment} (M : @Model T F)
    (a b c : Term F (peanos d).types Peano.ty) (ρ : Fin d → Carrier T)
    (X : Relations T ternary Fin.elim0) :
    ((natTriple a b c).fact M Fin.elim0 ρ).holds X ↔
      triple (a.eval M Fin.elim0 ρ) (b.eval M Fin.elim0 ρ)
        (c.eval M Fin.elim0 ρ) ∈ X 0 := by
  have h : (fun j => (triple a b c j).eval M Fin.elim0 ρ) =
      triple (a.eval M Fin.elim0 ρ) (b.eval M Fin.elim0 ρ)
        (c.eval M Fin.elim0 ρ) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ k => cases k using Fin.cases <;> rfl
  exact iff_of_eq (congrArg (fun xs => xs ∈ X 0) h)

variable (M : @Model T Peano.fragment)

-- An arbitrary orbit may repeat. Its equality relation on indices
-- respects both addition and multiplication.
private theorem shift {b k : Nat} (e : numeral M b = numeral M k) (a : Nat) :
    numeral M (b+a) = numeral M (k+a) := by
  induction a with
  | zero => exact e
  | succ a ih => exact congrArg (Peano.s.value M Fin.elim0) ih

private theorem add_congr {b k : Nat} (e : numeral M b = numeral M k) (a : Nat) :
    numeral M (a+b) = numeral M (a+k) := by
  rw [Nat.add_comm a b, Nat.add_comm a k]
  exact shift M e a

private theorem mul_congr {b k : Nat} (e : numeral M b = numeral M k) (a : Nat) :
    numeral M (a*b) = numeral M (a*k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (shift M ih b).trans (add_congr M e (a*k))

private def orbit (op : Nat → Nat → Nat) : Relations T ternary Fin.elim0 :=
  fun _ => {xs | ∀ a, xs 0 = numeral M a → ∃ b, xs 1 = numeral M b ∧ xs 2 = numeral M (op a b)}

theorem add_numerals (a b : Nat) (z : Carrier T) :
    triple (numeral M a) (numeral M b) z ∈ add.denotes M Fin.elim0 0 ↔ numeral M (a+b) = z := by
  have h : add.Closed M Fin.elim0 (orbit M Nat.add) := by
    intro r hr ρ hp
    simp only [add, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fun x hx => ⟨0, rfl, hx⟩
    · intro x hx
      obtain ⟨y, hy, hz⟩ := hp x hx
      exact ⟨y+1, congrArg (Peano.s.value M Fin.elim0) hy, congrArg (Peano.s.value M Fin.elim0) hz⟩
  constructor
  · intro hx
    obtain ⟨k, hk, hz⟩ := add.induction M Fin.elim0 h 0 hx a rfl
    exact (add_congr M hk a).trans hz.symm
  rintro rfl
  have closed := add.closed_denotes M Fin.elim0
  simp only [Block.Closed, add, List.forall_mem_cons] at closed
  induction b with
  | zero =>
      exact (natTriple_holds M _ _ _ _ _).mp (closed.1 (fun _ => numeral M a) rfl)
  | succ b ih =>
      let ρ := triple (numeral M a) (numeral M b) (numeral M (a+b))
      have hp := (natTriple_holds M (.var 0) (.var 1) (.var 2) ρ _).mpr ih
      exact (natTriple_holds M _ _ _ _ _).mp (closed.2.1 ρ hp)

private theorem addPremise_iff (ρ : Fin 4 → Carrier T) :
    (Compile.invoke addPremise).eval (Compile.extend add M) Fin.elim0 ρ = true ↔
      triple (ρ 2) (ρ 0) (ρ 3) ∈ add.denotes M Fin.elim0 0 :=
  (Compile.eval_invoke M Fin.elim0 add addPremise ρ).trans (natTriple_holds M _ _ _ ρ _)

theorem mul_numerals (a b : Nat) (z : Carrier T) :
    triple (numeral M a) (numeral M b) z ∈ mul.denotes (Compile.extend add M) Fin.elim0 0 ↔
      numeral M (a*b) = z := by
  let N := Compile.extend add M
  have h : mul.Closed N Fin.elim0 (orbit M Nat.mul) := by
    intro r hr ρ hp
    simp only [mul, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fun _ _ => ⟨0, rfl, rfl⟩
    · intro x hx
      obtain ⟨y, hy, hz⟩ := hp.1 x hx
      change Fin 4 → Carrier T at ρ
      change ρ 0 = numeral M x at hx
      change ρ 2 = numeral M (x*y) at hz
      have had := (addPremise_iff M ρ).mp hp.2
      rw [hz, hx] at had
      refine ⟨y+1, congrArg (Peano.s.value M Fin.elim0) hy, ?_⟩
      change ρ 3 = numeral M (x * (y+1))
      rw [Nat.mul_succ]
      exact ((add_numerals M _ _ _).mp had).symm
  constructor
  · intro hx
    obtain ⟨k, hk, hz⟩ := mul.induction N Fin.elim0 h 0 hx a rfl
    exact (mul_congr M hk a).trans hz.symm
  rintro rfl
  have closed := mul.closed_denotes N Fin.elim0
  simp only [Block.Closed, mul, List.forall_mem_cons] at closed
  induction b with
  | zero =>
      exact (natTriple_holds N _ _ _ _ _).mp (closed.1 (fun _ => numeral M a) rfl)
  | succ b ih =>
      let ρ : Fin 4 → Carrier T :=
        Fin.cases (numeral M a) (triple (numeral M b) (numeral M (a*b)) (numeral M (a*(b+1))))
      have hp := (natTriple_holds N (.var 0) (.var 1) (.var 2) ρ _).mpr ih
      have hq := (addPremise_iff M ρ).mpr ((add_numerals M (a*b) a _).mpr
        (congrArg (numeral M) (Nat.mul_succ a b).symm))
      exact (natTriple_holds N _ _ _ _ _).mp (closed.2.1 ρ ⟨hp, hq⟩)

end Numerals

section Arithmetic

attribute [local instance] Peano.types

theorem numeral_model (a : Nat) : Peano.numeral Peano.model a = a := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih

theorem add_iff (a b c : Nat) :
    triple a b c ∈ add.denotes Peano.model Fin.elim0 0 ↔ a + b = c := by
  have h := add_numerals Peano.model a b c
  simp only [numeral_model] at h
  exact h

theorem mul_iff (a b c : Nat) :
    triple a b c ∈ mul.denotes (Compile.extend add Peano.model) Fin.elim0 0 ↔ a * b = c := by
  have h := mul_numerals Peano.model a b c
  simp only [numeral_model] at h
  exact h

theorem mulCall_iff (a b c : Nat) :
    (mulCall.fact (Compile.extend add Peano.model) Fin.elim0 (triple a b c)).holds
      (mul.denotes (Compile.extend add Peano.model) Fin.elim0) ↔ a * b = c :=
  (natTriple_holds (Compile.extend add Peano.model) _ _ _ (triple a b c) _).trans (mul_iff a b c)

end Arithmetic

variable {T : TypeModel}

theorem tc_iff (δ : TyEnv 1) (r : (δ 0).carrier → (δ 0).carrier → Bool) (x y : (δ 0).carrier) :
    tcArgs r x y ∈ tc.denotes Data.model δ 0 ↔ x = y ∧ r x x = true := by
  let inv : Relations T tcSig δ :=
    fun _ => {xs | xs 1 = xs 2 ∧ xs 0 (xs 1) (xs 1) = true}
  have h : tc.Closed Data.model δ inv := by
    intro u hu ρ hp
    simp only [tc, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨rfl, hp⟩
    · exact ⟨hp.1.1.trans hp.2.1, hp.1.2⟩
  refine ⟨fun hx => tc.induction Data.model δ h 0 hx, ?_⟩
  rintro ⟨rfl, hr⟩
  have closed := tc.closed_denotes Data.model δ
  simp only [Block.Closed, tc, List.forall_mem_cons] at closed
  let ρ : Env δ (tcVars 1).types := Fin.cases r (fun _ => x)
  have he : ((tcAtom 0 0).fact Data.model δ ρ).2 = tcArgs r x x := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ k => cases k using Fin.cases <;> rfl
  rw [← he]
  exact closed.1 ρ hr

end Silmaril.Logic.Lem.Indreln.Proofs
