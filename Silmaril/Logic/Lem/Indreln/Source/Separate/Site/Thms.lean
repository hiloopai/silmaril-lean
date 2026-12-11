module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Site.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Separate.Site.Range

/-! # Range of the checker relative to the preceding declarations -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Site

open Core Generation
variable {m : Nat} {T : TypeModel} {σ : Signature 0 m} {S : Shape 0 m}
  (b : Site T σ S)

theorem least : IsLeast {X | b.Closed X} b.denotes := Proofs.least b

theorem fixed {i a} (h : b.input i = some a) (xs : Args T σ Fin.elim0 i) :
    xs ∈ b.denotes i ↔ a.pred xs = true := Proofs.fixed b h xs

theorem accepts_iff (Q : Adapter.Full T) (f : Fact T σ Fin.elim0) :
    b.accepts Q f = true ↔ f.holds b.denotes := Proofs.accepts b Q f

variable (eqs : EqualArgs T σ Fin.elim0) (test : Fact T σ Fin.elim0 → Bool)

theorem read_input {i a} (h : b.input i = some a) (v : S.value T Fin.elim0 i) :
    b.read eqs test v = a.read v := Proofs.input b eqs test h v

theorem read_node {k r} (hr : b.row k = some r) (hi : b.input (S.ctor k).head = none)
    (ρ : @Env 0 _ T Fin.elim0 (S.ctor k).locals.types)
    (sub : ∀ j, S.value T Fin.elim0 ((S.ctor k).child j)) (xs : Args T σ Fin.elim0 (S.ctor k).head) :
    b.read eqs test (.node k ρ sub) = some xs ↔
      (r ρ).guards = true ∧ (∀ j, b.read eqs test (sub j) = some ((r ρ).direct j)) ∧
      (∀ f ∈ (r ρ).mapped, test f = true) ∧ (r ρ).head = xs :=
  Proofs.node b eqs test hr hi ρ sub xs

theorem range_iff (ha : b.ExactInputs) (ht : ∀ f, test f = true ↔ f.holds b.denotes)
    {i} (xs : Args T σ Fin.elim0 i) :
    (∃ v, b.read eqs test v = some xs) ↔ xs ∈ b.denotes i :=
  Proofs.exactRange b eqs test ha ht xs

end Silmaril.Logic.Lem.Indreln.Source.Separate.Site
