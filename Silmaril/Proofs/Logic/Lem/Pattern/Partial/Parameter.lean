module

public import Silmaril.Logic.Lem.Pattern.Partial.Parameter.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Parameter.Proofs
open Core Elaboration Linker Indreln.Binders
open Expression (packed pack)

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n k : Nat} {l : Locals n} {r : Ty n}

theorem returns (R : Resolver M n) (L : Includes M Lists.model) (ts : Ctx n (k+1))
    (cs : List (Clause M l (packed ts) r)) (δ : TyEnv n) (ρ : Env δ l.ctx) (xs : Env δ ts) :
    Returns δ ρ (pack δ ts xs) cs (r.denote δ).point
      (Curried.uncurry δ ts r ((curried R L ts cs).eval M δ ρ) xs) := by
  let x := pack δ ts xs
  let shift := Directives.Inline.shift l.ctx (packed ts)
  let u : Term F (l.ctx.push (packed ts)) (packed ts) := .var 0
  let d : Term F (l.ctx.push (packed ts)) r := Optional.defaultTerm R.data L R.primitives r
  let t := (compileWith R.data (rename shift) u d cs).value
  change Returns δ ρ x cs _ (Curried.uncurry δ ts r
    ((Expression.currier R.data r ts).eval M δ ρ (fun z => t.eval M δ (ρ.push z))) xs)
  erw [Expression.eval_currier]
  change Returns δ ρ x cs _ (t.eval M δ (ρ.push x))
  by_cases h : ∃ i y, First δ ρ x cs i y
  · obtain ⟨i, y, hi⟩ := h
    have ok {b} (v : Term F l.ctx b) : (rename shift v).eval M δ (ρ.push x) = v.eval M δ ρ :=
      eval_rename M δ v shift (ρ.push x)
    have e : t.eval M δ (ρ.push x) = y :=
      (compileWith_hit R.data δ ρ (ρ.push x) (rename shift) ok u d hi).2
    exact .inl ⟨i, e.symm ▸ hi⟩
  · refine .inr ⟨mt (first_exists_iff δ ρ x cs).mpr h, ?_⟩
    have e : t.eval M δ (ρ.push x) = d.eval M δ (ρ.push x) :=
      (compileWith_miss R.data δ ρ (ρ.push x) (rename shift) u d h).2
    rw [e]
    simp only [d, Optional.defaultTerm, Term.eval, Includes.eval, Data.eval_fst, Lists.eval_nil]
    rfl

end Silmaril.Logic.Lem.Pattern.Partial.Parameter.Proofs
