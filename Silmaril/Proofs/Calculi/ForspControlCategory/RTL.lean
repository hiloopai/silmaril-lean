module

public import Silmaril.Calculi.ForspControlCategory.Thms
public import Silmaril.Calculi.ForspControl.RTL.Thms
import Silmaril.SSA.LambdaRTL.CFG.Thms

/-! # Recovering mutable executions from the register-effect SSA image -/

public section
namespace Silmaril.Calculi.ForspControlCategory.RTL.Proofs

open Silmaril.SSA.LambdaRTL StatefulSSA
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval Follow)
open CFG.Cyclic (Transfer runFuel runFromFuel)

variable {V K F α : Type} [DecidableEq V] {m : Model F Option α}
  {env : Env α} {σ τ : V → α} {k : Nat} {v : Value α}

private theorem value_back {a : Val V}
    (h : Isotope.LambdaSSA.Semantics.Tm.Eval (step m) env (value a) σ v τ) :
    v = .atom (a.eval m σ) ∧ τ = σ := by
  induction a generalizing v σ τ with
  | var | unit =>
      cases h with | op arg act =>
        cases arg
        cases act
        exact ⟨rfl, rfl⟩
  | pair _ _ ih ik =>
      cases h with | op arg act =>
        cases arg with | pair l r =>
          obtain ⟨rfl, rfl⟩ := ih l
          obtain ⟨rfl, rfl⟩ := ik r
          cases act
          exact ⟨rfl, rfl⟩

private theorem operand_back {o : Op V F}
    (h : Isotope.LambdaSSA.Semantics.Tm.Eval (step m) env (operand o) σ v τ) :
    ∃ y, o.eval m σ = some y ∧ v = .atom y ∧ τ = σ := by
  cases o with
  | val a => exact ⟨_, rfl, value_back h⟩
  | inl | inr =>
      cases h with | op arg act =>
        obtain ⟨rfl, rfl⟩ := value_back arg
        cases act
        exact ⟨_, rfl, rfl, rfl⟩
  | app | abort =>
      cases h with | op arg act =>
        obtain ⟨rfl, rfl⟩ := value_back arg
        simp only [step, runInstr, Option.map_eq_some_iff, Prod.mk.injEq] at act
        obtain ⟨y, hy, rfl, rfl⟩ := act
        exact ⟨y, hy, rfl, rfl⟩

private theorem write_back {r : Code V F} {x : V} {a : α} {i : Nat} (hi : env i = .atom a)
    (h : Eval (step m) env (.let₁ (.op (.write x) (.var i)) r) σ k v τ) :
    Eval (step m) (extend env .unit) r (upd σ x a) k v τ := by
  cases h with | let₁ arg hr =>
    cases arg with | op hv act =>
      cases hv
      rw [hi] at act
      cases act
      exact hr

variable [DecidableEq K] {exit : K → Nat}

theorem region_back {r : Region V K F} (h : Eval (step m) env (region exit r) σ k v τ) :
    ∃ j y, r.evalRTL m σ = some (j, y, τ) ∧ k = exit j ∧ v = .atom y := by
  induction r generalizing env exit σ k v τ with
  | br j a =>
      cases h with | br hv =>
        obtain ⟨rfl, rfl⟩ := value_back hv
        exact ⟨j, _, rfl, rfl, rfl⟩
  | let1 x o r ih =>
      cases h with | let₁ arg hr =>
        cases arg with | op hv act =>
          obtain ⟨a, ha, rfl, rfl⟩ := operand_back hv
          cases act
          simpa [Region.evalRTL, ha] using ih hr
  | let2 x y o r ih =>
      cases h with | let₂ arg hr =>
        cases arg with | op hv act =>
          obtain ⟨a, ha, rfl, rfl⟩ := operand_back hv
          simp only [step, runInstr, Option.map_eq_some_iff, Prod.mk.injEq, Value.pair.injEq] at act
          obtain ⟨⟨l, u⟩, pair, ⟨rfl, rfl⟩, rfl⟩ := act
          simpa [Region.evalRTL, ha, pair] using ih (write_back rfl (write_back rfl hr))
  | case o x r y s il ir =>
      cases h with
      | case_inl arg hr | case_inr arg hr =>
          cases arg with | op hv act =>
            obtain ⟨a, ha, rfl, rfl⟩ := operand_back hv
            simp only [step, runInstr, Option.map_eq_some_iff, Prod.mk.injEq] at act
            obtain ⟨(_ | _), tag, eq, rfl⟩ := act <;> cases eq
            first
            | simpa [Region.evalRTL, ha, tag] using il (write_back rfl hr)
            | simpa [Region.evalRTL, ha, tag] using ir (write_back rfl hr)
  | join r j x t ir it =>
      cases h with | cfg start tail =>
        obtain ⟨l, a, hr, rfl, rfl⟩ := ir start
        by_cases hit : l = j
        · simp only [hit, ↓reduceIte] at tail
          cases tail with
          | exit outside => omega
          | step _ block done =>
              obtain ⟨j', y, ht, rfl, rfl⟩ := it (write_back rfl block)
              cases done with
              | step inside => omega
              | exit => exact ⟨j', y, by simp [Region.evalRTL, hr, hit, ht], rfl, rfl⟩
        · simp only [hit, ↓reduceIte] at tail
          cases tail with
          | step inside => omega
          | exit => exact ⟨l, a, by simp [Region.evalRTL, hr, hit], rfl, rfl⟩

omit [DecidableEq V] in
private theorem positions (bs : List (K × CFG.Block V K F)) (j : K) :
    (bs.lookup j = none ∧ resolve exit j bs = exit j + bs.length) ∨
    ∃ i : Fin bs.length, resolve exit j bs = i.val ∧ bs.lookup j = some bs[i].2 := by
  induction bs with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons hd tl ih =>
      obtain ⟨l, b⟩ := hd
      by_cases h : j = l
      · exact .inr ⟨0, by simp [resolve, h], by simp [List.lookup, h]⟩
      · have ne : (j == l) = false := by simp [h]
        rcases ih with ⟨miss, eq⟩ | ⟨i, eq, found⟩
        · exact .inl ⟨by simp [List.lookup, ne, miss], by simp [resolve, h, eq, Nat.add_assoc]⟩
        · exact .inr ⟨i.succ, by simp [resolve, h, eq], by simpa [List.lookup, ne] using found⟩

/-- Abstract the block table so the induction hypothesis applies to every
subsequent jump, including repeated jumps to the very same label. -/
private theorem follow_back {n first : Nat} {b : Fin n → Code V F} {x : Value α}
    (h : Follow (step m) env b first x σ k v τ) (bs : List (K × CFG.Block V K F))
    (table : ∀ j, (bs.lookup j = none ∧ resolve exit j bs = exit j + n) ∨
      ∃ (i : Fin n) (block : CFG.Block V K F), resolve exit j bs = i.val ∧
        bs.lookup j = some block ∧ b i = assign block.param (region (fun j => resolve exit j bs) block.body.toRegion))
    {l : K} {a : α} (hk : first = resolve exit l bs) (hx : x = .atom a) :
    ∃ fuel j y, runFromFuel m bs fuel (l, a, σ) = some (j, y, τ) ∧ k = exit j ∧ v = .atom y := by
  induction h using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) generalizing l a with
  | br | let₁ | let₂ | case_inl | case_inr | cfg => trivial
  | exit outside =>
      rcases table l with ⟨miss, eq⟩ | ⟨i, _, eq, _⟩
      · exact ⟨1, l, a, by simp [runFromFuel, CFG.Cyclic.step, miss], by omega, hx⟩
      · omega
  | step inside block _ _ ih =>
      rcases table l with ⟨_, eq⟩ | ⟨i, body, eq, found, code⟩
      · omega
      · have pos : (⟨_, inside⟩ : Fin _) = i := Fin.ext (hk.trans eq)
        rw [pos, code, hx] at block
        obtain ⟨j, y, hr, next, val⟩ := region_back (write_back (env := extend _ (.atom a)) (i := 0) rfl block)
        obtain ⟨fuel, o, z, done, label, value⟩ := ih table next val
        refine ⟨fuel + 1, o, z, ?_, label, value⟩
        simpa [runFromFuel, CFG.Cyclic.step, found, CFG.Body.exec_eq_evalRTL, hr] using done

theorem graph_back {g : CFG V K F} (h : Eval (step m) env (graph exit g) σ k v τ) :
    ∃ fuel j y, runFuel m g fuel σ = some (j, y, τ) ∧ k = exit j ∧ v = .atom y := by
  cases h with | cfg start tail =>
    obtain ⟨l, a, ha, first, arg⟩ := region_back start
    have follow := follow_back tail g.blocks (exit := exit) (fun j => by
      rcases positions (exit := exit) g.blocks j with miss | ⟨i, eq, found⟩
      · exact .inl miss
      · exact .inr ⟨i, _, eq, found, rfl⟩) first arg
    obtain ⟨fuel, j, y, done, label, value⟩ := follow
    exact ⟨fuel, j, y, by simpa [runFuel, CFG.Body.exec_eq_evalRTL, ha] using done, label, value⟩

end Silmaril.Calculi.ForspControlCategory.RTL.Proofs
