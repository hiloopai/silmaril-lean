module

public import Silmaril.Logic.Lem.Recursion.Iteration.Terms
import Silmaril.Proofs.Logic.Lem.Recursion.Iteration.Steps

/-! # Recover the test and update without trusting names or size annotations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core Indreln.Binders Directives.Linker
variable {F : Fragment} {n l : Nat} {d a : Ty n} {k : Kind}

theorem Kernel.valid {I : TypeModel} (p : Kernel F d a) (M : Model F) (e : Arms F d a k)
    (s : k.Supply) (ok : e.Validates M p) : e.Valid (M.sum (p.table M s)) :=
  Proofs.valid p M e s ok

def part {Γ : Ctx n l} (r : Ren (inputs d a) Γ) (t : Ty n) (x : Linked F n l) :
    Option {u : Term F (inputs d a) t // (rename r u).erase = x} := do
  let ⟨v, hv⟩ ← Ranked.recover (Γ := Γ) x t
  let ⟨u, hu⟩ ← Ranked.narrow r v
  return ⟨u, hu ▸ hv⟩

variable (w : Elaboration.World)

def succ? (u : More w.frag d a) : Option {p : Kernel w.frag d a // u = p.succ w.data} :=
  match eq : u.erase with
  | .lam b (.lam f (.lam x (.app (.app (.app c test) yes) (.app call arg)))) => do
    if ty : b = .nat ∧ f = endo a ∧ x = a then
      let ⟨h⟩ ← sameSyntaxWith w.symbolEq c ((Data.cond (Γ := outer d a) a).map w.data).erase
      let ⟨hy⟩ ← sameSyntax yes (.var 0)
      let ⟨hc⟩ ← sameSyntax call (.app (.app (.var 4) (.var 5)) (.var 1))
      let ⟨p, hp⟩ ← part (keepB (d := d) (a := a)) .bool test
      let ⟨v, hv⟩ ← part (keepB (d := d) (a := a)) a arg
      return ⟨⟨p, v⟩, Term.erase_injective (by
        simp only [eq, ty.1, ty.2.1, ty.2.2, h, hy, hc, Kernel.succ, Term.erase, hp, hv])⟩
    else none
  | _ => none

def body? (u : Base w.frag d (iter a)) : Option {p : Kernel w.frag d a // u = p.body w.data} :=
  match eq : u.erase with
  | .lam f (.lam x (.app (.app (.app c test) yes) (.app call arg))) => do
    if ty : f = endo a ∧ x = a then
      let ⟨h⟩ ← sameSyntaxWith w.symbolEq c ((Data.cond (Γ := inner d a) a).map w.data).erase
      let ⟨hy⟩ ← sameSyntax yes (.var 0)
      let ⟨hc⟩ ← sameSyntax call (.app (.var 3) (.var 1))
      let ⟨p, hp⟩ ← part (keepU (d := d) (a := a)) .bool test
      let ⟨v, hv⟩ ← part (keepU (d := d) (a := a)) a arg
      return ⟨⟨p, v⟩, Term.erase_injective (by
        simp only [eq, ty.1, ty.2, h, hy, hc, Kernel.body, Term.erase, hp, hv])⟩
    else none
  | _ => none

/-- Retain the exact normalized calls. Equivalence just at the
installed function would give no information about recursive demand. -/
def Certified (data : Hom Data.fragment F) : {k : Kind} → Arms F d a k → Kernel F d a → Prop
  | _, .bounded z c, p => beta z = zero ∧ beta c = p.succ data
  | _, .unbounded t, p => beta t = p.body data

/-- At every oracle and in every interpretation with standard data.
No laws on the recovered operators are needed. -/
theorem Certified.validates {I : TypeModel} {p : Kernel F d a} {g : Hom Data.fragment F} {e : Arms F d a k}
    (ok : Certified g e p) (M : Model F) (std : M.reduct g = Data.model) : e.Validates M p := by
  cases e with
  | bounded z c => exact Proofs.validateB p M g std z c ok.1 ok.2
  | unbounded t => exact Proofs.validateU p M g std t ok

def compile : {k : Kind} → (e : Arms w.frag d a k) → Option {p : Kernel w.frag d a // Certified w.data e p}
  | _, .bounded z c => do
    let ⟨h⟩ ← NatMatch.sameTerm w (beta z) zero
    let ⟨p, e⟩ ← succ? w (beta c)
    return ⟨p, h, e⟩
  | _, .unbounded t => do
    let ⟨p, e⟩ ← body? w (beta t)
    return ⟨p, e⟩

end Silmaril.Logic.Lem.Recursion.Iteration
