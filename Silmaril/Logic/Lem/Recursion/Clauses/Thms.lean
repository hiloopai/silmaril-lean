module

public import Silmaril.Logic.Lem.Recursion.Clauses.Source
public import Silmaril.Logic.Lem.Recursion.Clauses.Equations
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
import Silmaril.Proofs.Logic.Lem.Recursion.Clauses.Group
import Silmaril.Proofs.Logic.Lem.Recursion.Clauses.Targets

/-! # Unique simultaneous solution and target equations -/

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses
open Core
variable {F : Fragment} {n : Nat} {a b g : Ty n} {I : TypeModel} (e : Group F a b g)

theorem Group.valid_iff (N : Model (F.sum (Spine.decl (fn a b)))) :
    e.arms.Valid N ↔ ∀ δ, e.Equations (N.reduct Hom.left) δ (N _ (.inr .fresh) δ)
      (e.peer.value (N.reduct Hom.left) δ) :=
  Proofs.valid_iff e N

theorem Group.implements (q : Spine.Compiled e.arms) (D : Hom Data.fragment F) (L : Hom Lists.fragment F) :
    e.Implements D L (q.body D L) :=
  Proofs.implements e q D L

/-- Use both installed global symbols in all three target equations.
Only the list constructors need their standard interpretation here. -/
theorem Group.targets_iff {H : Fragment} (ι : Hom F H) (L : Hom Lists.fragment H)
    (f : H.Const ⟨n, fn a b⟩) (h : H.Const ⟨n, g⟩) (N : Model H) (hl : N.reduct L = Lists.model) :
    ClosedTargets (e.sides ι L f h) N ↔ ∀ δ, e.Equations (N.reduct ι) δ (N _ f δ) (N _ h δ) :=
  Proofs.joint_iff e ι L f h N hl

/-- In every standard interpretation of the predecessor, both
installed symbols satisfy the literal open equations. -/
theorem Group.realizes (D : Hom Data.fragment F) (L : Hom Lists.fragment F)
    (u : Term F Fin.elim0 (fn a b)) (ok : e.Implements D L u)
    (M : Model F) (hd : M.reduct D = Data.model) (hl : M.reduct L = Lists.model) :
    let N := e.model M u
    (∀ δ, e.Equations M δ (N _ (.inl (.inr .fresh)) δ) (N _ (.inr .fresh) δ)) ∧
    ClosedTargets (e.sides (H := (F.sum (Spine.decl (fn a b))).sum (Spine.decl g))
      (Hom.left.comp Hom.left) ((L.comp Hom.left).comp Hom.left)
      (.inl (.inr .fresh)) (.inr .fresh)) N :=
  Proofs.realizes e D L u ok M hd hl

variable {w v : Elaboration.World} {x y : Elaboration.Key}

/-- Read both original names and all three equations in the final
contract, through any number of definitions and primitive imports. -/
theorem Group.portable (e : Group w.frag a b g) (u : Elaboration.Body w.frag ⟨n, fn a b⟩)
    (ok : e.Implements w.data w.lists u) (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (hy : (w.extend x ⟨n, fn a b⟩ u).lookup y = none)
    (tail : Elaboration.Extension ((w.extend x ⟨n, fn a b⟩ u).extend y ⟨n, g⟩ (e.peer.map Hom.left)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      ((C.define (Elaboration.define u)).define (Elaboration.define (s := ⟨n, g⟩) (e.peer.map Hom.left))))).Model)
    (hd : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types)
    (hl : @Model.reduct A.val.types _ _ v.lists A.val.terms = @Lists.model A.val.types) :
    letI := A.val.types
    let ι := Hom.left.comp (Hom.left.comp tail.hom)
    let f := tail.hom _ (.inl (.inr .fresh))
    let h := tail.hom _ (.inr .fresh)
    let N := A.val.terms
    v.lookup x = some ⟨⟨n, fn a b⟩, f⟩ ∧ v.lookup y = some ⟨⟨n, g⟩, h⟩ ∧
    (∀ δ, e.Equations (N.reduct ι) δ (N _ f δ) (N _ h δ)) ∧
    ClosedTargets (e.sides ι v.lists f h) N :=
  Proofs.portable e u ok P C hy tail A hd hl

theorem Position.every {α} (p : Position) (flip : Bool) {P : α → Prop} {z h c : α}
    (hz : P z) (hh : P h) (hc : P c) : ∀ x ∈ p.arrange flip z h c, P x := by
  cases p <;> cases flip <;> simp [Position.arrange, hz, hh, hc]

/-- Every list input selects its constructor clause in the actual
source ordering, including when the other member is interleaved. -/
theorem Rows.first_eq {s : Elaboration.Scope} {α} (m : Rows s) (xs : List α) :
    m.first xs = some (if xs.isEmpty then m.zero else m.more) :=
  Proofs.first_eq m xs

end Silmaril.Logic.Lem.Recursion.Clauses
