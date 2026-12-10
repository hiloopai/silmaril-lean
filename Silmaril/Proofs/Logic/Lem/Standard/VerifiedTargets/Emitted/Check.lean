module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Defs

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs

theorem agrees_sound {w : Elaboration.World} (ids : w.Identities) {d : Nat}
    (x y : Core.Linked w.frag 0 d) (ok : agrees ids x y) : x = y := by
  induction x <;> cases y <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at ok
  case var.var | bool.bool => rw [ok]
  case global.global r s =>
    split at ok
    · cases ok
    · rename_i k _
      exact instance_sound ids _ s k.property (of_decide_eq_true ok)
  case lam.lam ih _ _ => rw [ok.1, ih _ ok.2]
  case app.app f x ihf ihx g y => rw [ihf _ ok.1, ihx _ ok.2]

open Core
open HOL4.FromLem

theorem local_iff {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
    {plan : Mapping.Plan} {reg w fs k} {b : Elaboration.Build .hol reg w fs} {a : Ty 0}
    {T : Core.TypeModel} (M : Model b.world.frag) (N : HOL4.Model S)
    (v : Shallow.Value b k ⟨0, a⟩) (u : Mapping.Visible plan b.world B S ⟨0, a⟩)
    (key : u.route.source = v.key) :
    let L := Mapping.link plan b.world B S
    let r : Ref (Mapping.fragment plan b.world B S) 0 := ⟨_, u, Fin.elim0⟩
    HEq (N.value _ _ u.declared Fin.elim0) (M _ v.symbol Fin.elim0) ↔
      AgreesAt L (M.reduct (Mapping.forget plan b.world B S)) N Fin.elim0 r := by
  intro L r
  have sym := eq_of_heq (Sigma.mk.inj (Option.some.inj (u.resolved.symm.trans (key ▸ v.found)))).2
  let τ := fun i : Fin 0 => (HOL4.FromLem.ty B (r.args i)).subst (Fin.elim0 : Fin 0 → HOL4.Ty O 0)
  change _ ↔ HEq (N.value _ _ u.declared τ) (M _ u.sym (params N.families τ))
  rw [sym, show params N.families τ = Fin.elim0 from funext fun i => i.elim0,
    show τ = Fin.elim0 from funext fun i => i.elim0]

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs
