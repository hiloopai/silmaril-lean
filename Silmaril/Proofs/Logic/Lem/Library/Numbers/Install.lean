module

public import Silmaril.Logic.Lem.Library.Numbers.Defs

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Proofs
open Core Elaboration
variable {D : TypeModel} {C : Catalogue D} {e : Op D}

theorem realized {w v : World} (f : Extension w v) (h : e.Realized w.frame) :
    e.Realized v.frame := by
  obtain ⟨hd, c, found, val⟩ := h
  refine ⟨f.types_eq.trans hd, f.hom _ c, f.lookup found, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (f.runtimeAt_reduct hd) e.scheme) c) δ).trans (val δ)

theorem named {w s node pub v} (dec : Declaration C w s node pub v) (named : pub.values ≠ []) :
    ∃ a, C.lookup (s.key a.name) = some a ∧ Specifies C s a node ∧ pub = a.publication ∧ a.Realized v := by
  cases dec with
  | symbol spec _ value =>
    refine ⟨_, ?_, spec, rfl, value⟩
    cases spec with
    | intro found owner _ _ _ =>
      have name := congrArg (fun k : Key => k.getLastD "") owner
      simp [Scope.key, Op.key] at name
      rw [← name]; exact found
  | opaqueType | imports => exact (named rfl).elim

theorem installed {r T inputs s d} (b : DevelopmentWith r T inputs)
    (only : ∀ w v, (r.declaration w s d e.publication v ∨
      ∃ cs, r.declarationStep w s d e.publication v cs) → Declaration C w s d.val e.publication v)
    (job : Job.install s d e.publication ∈ b.files.jobs) (found : C.lookup (s.key e.name) = some e) :
    Specifies C s e d.val ∧ e.Realized b.world.frame := by
  obtain ⟨w, i, tail, _⟩ := b.installed job
  have hr : w.rules = some r := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨_, reg, h⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  have dec := only _ _ (h.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩)
  obtain ⟨a, lookup, spec, pub, value⟩ := named dec (List.cons_ne_nil _ _)
  have same : e.name = a.name := (List.cons.inj (congrArg Publication.values pub)).1
  rw [← same, found] at lookup
  cases Option.some.inj lookup
  exact ⟨spec, realized tail value⟩

theorem scalar_excluded {base t w v s span x ty pub}
    (other : s.key x.val ∉ Adapter.externals.map Adapter.Symbol.key)
    (h : (Adapter.rules t base).declaration w s ⟨span, .spec x none ty⟩ pub v) : False := by
  obtain ⟨_, dec⟩ := h
  cases dec with
  | symbol origin _ _ =>
    cases origin with
    | external spec _ =>
      cases spec with
      | intro mem key _ _ => exact other (by rw [Scope.key, key]; exact List.mem_map_of_mem mem)
    | boolean h _ _ _ _ => cases h

open Op
variable {v : Frame} (hd : v.types = D) (c : v.frag.Const e.scheme)
  (test : Term v.frag Fin.elim0 (.arr e.ty .bool))

theorem observe_iff (h : e.Realized v) (lookup : v.lookup e.key = some ⟨e.scheme, c⟩) :
    letI := D
    (observe c test).close.holds ⟨D, v.runtimeAt hd⟩ ↔
      test.value (v.runtimeAt hd) Fin.elim0 e.value = true := by
  let _ := D
  obtain ⟨_, c', found, law⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans lookup))).2
  have ev := eq_of_heq ((Ref.mk e.scheme c Ty.param).eval_term e.ty.subst_id
    (v.runtimeAt hd) Fin.elim0 (fun i : Fin 0 => i.elim0) (Γ := Fin.elim0))
  have eq : (observe c test).value (v.runtimeAt hd) Fin.elim0 =
      test.value (v.runtimeAt hd) Fin.elim0 e.value := congrArg _ (ev.trans (law _))
  refine ⟨fun h => eq.symm.trans (h _ _), fun h δ ρ => ?_⟩
  cases (show δ = Fin.elim0 from funext fun i => i.elim0)
  cases (show ρ = (fun i => i.elim0) from funext fun i => i.elim0); exact eq.trans h

end Silmaril.Logic.Lem.Library.Numbers.Proofs
