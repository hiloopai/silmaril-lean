module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Unfolding
public import Silmaril.Logic.Lem.Recursion.Ranked.Decimal

public section
namespace Silmaril.Logic.Lem.Recursion.Native.Proofs
open Core Library.Strings
variable {F : Fragment} {D : TypeModel} {M : Model F}

theorem signed {a i : Ty 0} {h : @Signed.V D i = Int}
    {p : Signed.Program F a} {u : Signed.Body F a i} (ok : p.Validates M h u)
    {α : Type} (view : @Signed.V D a ≃ α) (z : α) (mul div : α → α → α)
    (initial : view (p.initial.value M Fin.elim0) = z)
    (pos : ∀ x y, view (p.mul.value M Fin.elim0 x y) = mul (view x) (view y))
    (neg : ∀ x y, view (p.div.value M Fin.elim0 x y) = div (view x) (view y)) :
    Determines (.lam u) M Fin.elim0 (fun b e => view.symm (Signed.run z mul div (view b) (cast h e))) := by
  have eq := (p.solves_iff ok _).mpr rfl
  have law := p.map_solution ok _ eq view z mul div initial pos neg
  have hv : p.value M h = fun b e => view.symm (Signed.run z mul div (view b) (cast h e)) := by
    funext b e
    apply view.injective
    simpa [Signed.atInt] using law b (cast h e)
  rw [← hv]
  exact p.determines ok _

theorem decimal {n : Nat} {a c b : Ty n} (e : Ranked.Arms F a c b)
    {data : Hom Data.fragment F} (std : M.reduct data = Data.model) (δ : TyEnv n)
    (size : Val δ a → Nat) (acc : Val δ c → List UInt8) (out : Val δ b ≃ List UInt8)
    (stop : ∀ x, e.stops M δ x = true ↔ size x = 0)
    (base : ∀ x y, size x = 0 → out (e.answer M δ x y) = acc y)
    (div : ∀ x, size x ≠ 0 → size (e.key M δ x) = size x / 10)
    (push : ∀ x y, size x ≠ 0 → acc (e.accum M δ x y) = digit (size x) :: acc y) :
    Determines (e.operator data) M δ (fun x y => out.symm (digits (size x) (acc y))) := by
  let r := e.quotientRank M δ size (fun _ => 10) (fun x => (stop x).mpr)
    (fun _ _ => by decide) (fun x call => div x (mt (stop x).mpr (Bool.eq_false_iff.mp call)))
  have hs : r.AtZero := stop
  have hv : r.loop hs = fun x y => out.symm (digits (size x) (acc y)) :=
    funext fun x => funext fun y => out.eq_symm_apply.mpr (e.decimal M δ size acc out stop base div push
      (r.loop_eq hs) x y)
  rw [← hv]
  exact e.determines_loop std δ r hs

end Silmaril.Logic.Lem.Recursion.Native.Proofs
