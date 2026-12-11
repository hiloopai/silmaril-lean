module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Installed

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
open Core Elaboration Recursion

variable {u w : World} {T : TypeModel} {a : Ty 0}

private theorem mapped (f : Extension u w) (v : Closed u.frag a) :
    letI := u.types
    (v.map f.hom).value (w.runtimeAt f.types_eq) Fin.elim0 = v.value u.runtime Fin.elim0 := by
  let _ := u.types
  unfold Term.value
  rw [Term.eval_map, f.runtime_reduct]

private theorem lifted (s : Site w a) (q : s.Checked) (ht : s.before.types = T)
    (hi : @Signed.V T Z = Int) :
    letI := T
    let M := w.runtimeAt (s.extension.types_eq.trans ht)
    s.term.value M Fin.elim0 = (s.program q).value M hi := by
  cases ht
  let _ := s.before.types
  let M := w.runtimeAt s.extension.types_eq
  have h := s.batch.fixedLaw ⟨_,s.fixed⟩ s.seen
  have solved := (Signed.Program.solves_iff q.validates _).mp h
  have sym : M _ s.symbol Fin.elim0 = s.batch.reference _ s.fixed.sym Fin.elim0 :=
    congrFun (congrFun (congrFun (s.batch.agreement s.after) _) s.fixed.sym) Fin.elim0
  have read := (Ref.mk ⟨0,powAt a⟩ s.symbol Ty.param).eval_term (powAt a).subst_id M Fin.elim0
    (Γ := Fin.elim0) (fun i => i.elim0)
  have val : s.term.value M Fin.elim0 = M _ s.symbol Fin.elim0 := by
    exact eq_of_heq (read.trans (by congr 2))
  change s.term.value M Fin.elim0 = _
  rw [val, sym, solved]
  unfold Site.program Signed.Program.value
  simp only [mapped]; rfl

public theorem solution {t ss} (d : Standard.Linked t ss) (s : Site d.development.world a) (q : s.Checked) :
    source d s.term = Signed.run (source d (s.program q).initial)
      (source d (s.program q).mul) (source d (s.program q).div) :=
  lifted s q (s.extension.types_eq.symm.trans (types d)) rfl

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
