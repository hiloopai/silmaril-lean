module

public import Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Whole.Families.Heads

/-! # Meaning of installed patterns at the declaration and at uses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Families
open Core Elaboration Library Reconstruction.Whole

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules}
  (inc : Component p.rules r p.types) {w v : World} (hr : w.rules = some r) (hd : w.types = p.types)
  {s : Scope} {f : Extension w v} {d : Surface.Decl} {pub : Publication}
  {k : Kind} {e m : Surface.Path} {ns : Namespace}

/-- Applies in any later world satisfying the same component and model
equations, once the two names resolve to the registered family there. -/
theorem Registered.meaning (reg : Registered ns e m k) (on : k = .sets → p.collections?.isSome) :
    Meaning p inc hr hd ns e m k :=
  Proofs.meaning inc hr hd reg on

theorem Header.supports {node} (h : Header p s f node k e m) : k = .sets → p.collections?.isSome := by
  cases h <;> simp_all

theorem Header.unchanged {node} (h : Header p s f node k e m) : v = w := by cases h <;> rfl

theorem Header.empty {node} (h : Header p s f node k e m) : operands node = [] := by cases h <;> rfl

theorem Issued.empty (h : Issued p f s d pub) : operands d.val = [] := by
  obtain ⟨_, _, _, _, decl, _⟩ := h
  exact decl.empty

def certificate (h : Issued p f s d pub) : Reconstruction.Whole.Installation (contract p) f s d pub where
  plan i := Fin.elim0 (Fin.cast (congrArg List.length h.empty) i)
  authorized := h
  trees i := Fin.elim0 (Fin.cast (congrArg List.length h.empty) i)

include hr hd in
theorem certified (x : Reconstruction.Whole.Installation (contract p) f s d pub) : law p inc x := by
  obtain ⟨_, k, e, m, decl, reg⟩ := x.authorized
  exact ⟨decl.unchanged, hr, hd, k, e, m, decl, reg, reg.meaning inc hr hd decl.supports⟩

end Silmaril.Logic.Lem.Pattern.Source.Whole.Families
