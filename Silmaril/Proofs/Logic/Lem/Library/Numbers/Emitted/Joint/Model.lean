module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.HOL4

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs
open Core
private local instance : TypeModel := Native.D
private abbrev Input := Σ r : Ref F 0, Shape r.type

private def Matches (c : HOL4.Instance O 0) (p : Input) :=
  name p.1 = [c.key.thy,c.key.name] ∧ p.2.ty = c.type

private theorem unique {c p q} (h : Matches c p) (g : Matches c q) : p = q := by
  obtain ⟨r,s⟩ := p
  obtain ⟨t,u⟩ := q
  have ty := (Sigma.mk.inj (s.injective u (h.2.trans g.2.symm))).1
  have same : r = t := symbol_unique (h.1.trans g.1.symm) ty
  subst t
  rw [Subsingleton.elim s u]

private noncomputable def supply (c : HOL4.Instance O 0) : HOL4.Value H c.type := by
  classical
  exact if h : ∃ p, Matches c p then
    cast (congrArg (HOL4.Value H) h.choose_spec.2) (h.choose.2.encode (h.choose.1.eval (model false) Fin.elim0))
  else @HOL.defaultValue _ H.toHOL c.type.lower

@[instance_reducible] private noncomputable def interpretation : Meaning :=
  letI := H.toHOL
  { denote := fun | .const c, _, h => h.symm ▸ supply c }

private theorem supplied {c p} (hit : Matches c p) :
    HEq (supply c) (p.2.encode (p.1.eval (model false) Fin.elim0)) := by
  have ok : ∃ t, Matches c t := ⟨p,hit⟩
  have eq : ok.choose = p := unique ok.choose_spec hit
  unfold supply; rw [dite_eq_left ok]
  subst p; exact cast_heq _ _

private theorem declared {r s} (x : Declaration r s) : x.Law interpretation := by
  have value := supplied (c := x.const) (p := ⟨r,s⟩) ⟨x.name,x.type.symm⟩
  have casted {a b : HOL4.Ty O 0} (u : HOL4.Term signature [] a) (e : a = b) :
      HEq ((e ▸ u : HOL4.Term signature [] b).closed ((kernel interpretation).restrict signature))
        (u.closed ((kernel interpretation).restrict signature)) := by cases e; rfl
  exact eq_of_heq ((casted (.const x.const x.visible) x.type).trans value)

public theorem models : ∃ m, ∀ rs, Aligned m rs :=
  ⟨interpretation,fun _ _ _ _ x => declared x⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol.Proofs
