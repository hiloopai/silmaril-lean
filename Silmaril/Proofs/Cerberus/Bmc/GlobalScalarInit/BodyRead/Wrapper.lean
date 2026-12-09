module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Proofs
open Core Core.Dynamics

theorem splitBody_iff (body : Body) (c : Control) (inner : Body) :
    splitBody body = some (c, inner) ↔ body = c.typedBody inner := by
  constructor
  · intro h
    unfold splitBody at h
    split at h
    next => cases h; rfl
    next => contradiction
  · rcases c with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩
    rintro rfl
    rfl

theorem select_iff (file : TypedFile) (converter fn : Sym) (s : Shape) :
    select file converter fn = some s ↔ Matches file converter fn s := by
  constructor
  · intro h
    unfold select at h
    split at h
    · contradiction
    next hsig =>
      have ok : (file.callingConvention == .normal && signature file fn && (file.stdlib.lookup fn).isNone) = true := by
        simpa using hsig
      obtain ⟨header, unshadowed⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨cc, sig⟩ := Bool.and_eq_true_iff.mp header
      split at h
      next loc marker body decl =>
        cases hsplit : splitBody body with
        | none => simp [hsplit] at h
        | some x =>
          obtain ⟨control, inner⟩ := x
          cases hload : loadBody loc marker inner with
          | none => simp [hsplit, hload] at h
          | some l =>
            simp only [hsplit, Bind.bind, Option.bind, hload] at h
            split at h
            next links =>
              cases h
              obtain ⟨hloc, hm, hb⟩ := (loadBody_iff _ _ _ _).mp hload
              refine ⟨beq_iff_eq.mp cc, sig, unshadowed, ?_, links⟩
              rw [decl, Shape.declaration, Shape.body, hloc, hm, ← hb,
                ← (splitBody_iff _ _ _).mp hsplit]
            next => contradiction
      next => contradiction
  · rintro ⟨cc, sig, unshadowed, decl, links⟩
    have hs := (splitBody_iff s.body s.control s.load.body).mpr rfl
    have hl := (loadBody_iff s.load.procedureLoc s.load.marker s.load.body s.load).mpr ⟨rfl, rfl, rfl⟩
    rcases s with ⟨control, load⟩
    simp only [select, cc, sig, unshadowed, decl, Shape.declaration, beq_self_eq_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ite_false, hs, Bind.bind, Option.bind, hl, links, ite_true]

theorem occurrences (s : Shape) :
    Bmc.CoreVariadic.occurrences [] s.body = [([0, 0, 0, 0, 1], s.load.action)] := by
  simp [Shape.body, Control.typedBody, Control.body, Control.transfer, Control.epilogue, Control.save,
    Load.body, Bmc.CoreVariadic.occurrences, Bmc.CoreAdapter.child]

theorem inner_selected {file : TypedFile} {converter fn : Sym} {s : Shape}
    (checked : select file converter fn = some s) : BodyRead.select (s.innerFile file fn) fn = some s.load := by
  obtain ⟨cc, sig, _, _, _⟩ := (select_iff _ _ _ _).mp checked
  apply (BodyRead.select_iff _ _ _).mpr
  exact ⟨cc, sig, Map.lookup_insert _ _ _⟩

theorem inner_load {file : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Prepared file converter fn o env) : p.inner.load = p.shape.load :=
  Option.some.inj (p.inner.selected.symm.trans (inner_selected p.selected))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Proofs
