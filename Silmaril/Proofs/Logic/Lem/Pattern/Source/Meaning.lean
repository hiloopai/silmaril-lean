module

public import Silmaril.Logic.Lem.Pattern.Source.Rows
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows
import Silmaril.Logic.Lem.Datatype.Operators.Transport

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Proofs
open Core Linker Reconstruction.Expression
open Pattern.Expression (packed pack)
open Indreln.Binders (rename eval_rename)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} (L : Includes M Lists.model) {k : Nat}

theorem function_returns (ts : Ctx ps.length (k+1)) (cs : List (Clause M l (packed ts) r))
    (δ : TyEnv ps.length) (ρ : Env δ l.ctx) (xs : Env δ ts) :
    Partial.Returns δ ρ (pack δ ts xs) cs (r.denote δ).point
      (Curried.uncurry δ ts r ((functionCode R L ts cs).eval M δ ρ) xs) := by
  unfold functionCode
  split
  · rename_i full
    let x := pack δ ts xs
    let c := cs.head (covered_sound full).ne_nil
    let shift := Directives.Inline.shift l.ctx (packed ts)
    let u : Term F (l.ctx.push (packed ts)) (packed ts) := .var 0
    let d := c.pat.feed u (rename shift (c.pat.close l c.body))
    let b := (compileWith R.data (rename shift) u d cs).value
    change Partial.Returns δ ρ x cs _ (Curried.uncurry δ ts r
      ((Pattern.Expression.currier R.data r ts).eval M δ ρ (fun z => b.eval M δ (ρ.push z))) xs)
    erw [Pattern.Expression.eval_currier]
    obtain ⟨i,y,hit⟩ := covered_sound full δ ρ x
    have ok {t} (v : Term F l.ctx t) : (rename shift v).eval M δ (ρ.push x) = v.eval M δ ρ :=
      eval_rename M δ v shift (ρ.push x)
    have eq : b.eval M δ (ρ.push x) = y := (compileWith_hit R.data δ ρ (ρ.push x) (rename shift) ok u d hit).2
    exact .inl ⟨i,eq.symm ▸ hit⟩
  · exact (Partial.Parameter.curried_iff R L ts cs δ ρ xs _).mp rfl

theorem evaluation (δ : TyEnv ps.length) {q : Site ps} {n} {qs : Fin n → Site ps}
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code F) :
    (code L tag bs).eval M δ = meaning δ tag (fun i => (bs i).eval M δ) := by
  funext ρ
  cases tag with
  | @input ls Γ e src rows l a r s h A =>
    let u := (scope l).property.inward (bs 0)
    let cs := A.clauses (fun i => bs i.succ)
    let t := Partial.atInput R L u cs
    change (s.outward t).eval M δ ρ = _
    rw [← s.eval_inward, s.in_out]
    have ok := (Partial.atInput_iff R L u cs δ (s.env δ ρ) _).mp rfl
    have eq := returns A (fun i => bs i.succ) ok
    erw [child_eval src (bs 0)] at eq
    exact eq
  | @function ls Γ e k rows l r s ts h A =>
    let t := functionCode R L ts (A.clauses bs)
    change (s.outward t).eval M δ ρ = _
    rw [← s.eval_inward, s.in_out, ← Datatype.curry_uncurry δ ts r (t.eval M δ (s.env δ ρ))]
    unfold meaning
    apply congrArg (Curried.curry δ ts r)
    funext xs
    exact returns A bs (function_returns L ts (A.clauses bs) δ (s.env δ ρ) xs)

end Silmaril.Logic.Lem.Pattern.Source.Proofs
