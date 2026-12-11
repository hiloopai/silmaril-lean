module

public import Silmaril.Logic.Lem.Pattern.Source.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Meaning
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows

/-! # Ordered parameter rows for declaration rules -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core
open Pattern.Expression (packed pack)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps : List String} {R : Resolver M ps.length} {l : Locals ps.length}
  {rows : Pattern.Expression.Rows} {r : Ty ps.length} {δ : TyEnv ps.length}

/-- A declaration can supply several parameter rows without a source
lambda. The ordered compiler has the same saturated meaning. -/
theorem functionCode_select {k} (L : Includes M Lists.model) (ts : Ctx ps.length (k+1))
    (A : Arms R l (packed ts) rows) (bs : ∀ i, (A.sites r i).Code F)
    (ρ : Env δ l.ctx) (xs : Env δ ts) :
    Curried.uncurry δ ts r ((functionCode R L ts (A.clauses bs)).eval M δ ρ) xs =
      A.select δ (fun i => (bs i).eval M δ) ρ (pack δ ts xs) (r.denote δ).point :=
  Proofs.returns A bs (Proofs.function_returns L ts (A.clauses bs) δ ρ xs)

end Silmaril.Logic.Lem.Pattern.Source
