module

public import Silmaril.SSA.BaseStructure.Standard.Thms

/-! Keep the scheduler's nonblocking effect when allocation forgets the stored pointer.
Adapts the existential read ghost used by Silmaril's BaseStructure.Weakening. -/

public section

namespace SSA.BasePreservation.Grades.Proofs

open Nom Ref SepAlg BaseStructure BaseStructure.Weakening

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx Std.sig}

private abbrev V : Std.sig.Ty := .base .val
private abbrev A : Std.sig.Ty := .base .loc
private abbrev withoutReplace := On (Weakening.specs N) (HeapTypicality.effects N) NoReplace

local macro "ok" : term => `(by unfold NoReplace; decide)

private theorem move {j : Judg (Std.model N) (HeapTypicality.effects N)}
    (d : withoutReplace j) (B : Std.sig.Ty) : withoutReplace (wk B j) :=
  weaken (heapSubst N) ok (fun _ => ok) (fun h => h rfl) d B

private abbrev loadGrade := Fx.one.both (Fx.detNb.both Fx.one)
private abbrev codeGrade := Fx.detNb.both (Fx.detNb.both loadGrade)
private abbrev directGrade := Fx.detNb.both Fx.one

private theorem load_top (x : Var Γ A) :
    withoutReplace (N := N) (.reg .tot (.arr V .top Fx.one) (load x) (Std.ptAny (.var x)) loadGrade) := by
  refine .conseq ok (.exReg (rules := NoReplace) (P := Std.pt (.var (.s x)) (.var .z)) ok ?_) ?_
  rotate_left
  · rintro γ w ⟨b, hb⟩
    refine ⟨b, ?_⟩
    simpa only [Std.pt, Set.mem_ofPred_eq, Model.val, Model.var] using hb
  refine .conseq ok (.op (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N)
    (f := .read) (ε := Fx.detNb.both Fx.one) (F := .emp) ok (.var (.s x)) (.var .z) ?_) ?_
  · refine .conseq ok (.op (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N)
      (f := .free) (ε := Fx.one) (F := .emp) ok (.var (.s (.s x))) .unit ?_) ?_
    · exact .conseq ok (.app ok (.stoup ok) (.var (.s .z)) (Fx.one_le _)) (fun _ _ _ => trivial)
    · rintro γ w ⟨p, q, ⟨_, hp⟩, hq, hj⟩
      refine ⟨p, q, ⟨γ.1.2, ?_⟩, hq, hj⟩
      change p = Heap.single ((Std.model N).val (.var (.s x)) γ.1)
        ((Std.model N).val (.var .z) γ.1) at hp
      simpa only [Model.val, Model.var] using hp
  · exact fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩

private theorem code_top :
    withoutReplace (.reg .tot (.arr V .top Fx.one) (code N) .emp codeGrade) := by
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both loadGrade) ok ?_
  refine .conseq ok (.op (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N)
    (f := .alloc) (ε := loadGrade) (F := .emp) ok (ptr .z) .unit ?_) ?_
  · refine .conseq ok (load_top .z) ?_
    rintro γ w ⟨p, q, hp, rfl, hj⟩
    obtain rfl := join_func hj (join_emp p)
    change ∃ b, w = Heap.single ((Std.model N).val (.var .z) γ) b
    simp only [Model.val, Model.var]
    rcases hp with he | ⟨a, he⟩
    · exact ⟨_, he⟩
    · exact ⟨_, he⟩
  · exact fun _ w h => ⟨w, emp, h.1, rfl, join_emp w⟩

private theorem direct_top :
    withoutReplace (.reg .tot (.arr V .top Fx.one) (direct N) .emp directGrade) := by
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok ?_
  exact .conseq ok (.app ok (.stoup ok) (ptr .z) (Fx.one_le _)) (fun _ _ _ => trivial)

theorem scheduler_total (N : Type) [DecidableEq N] [Infinite N] :
    On (Weakening.specs N) (HeapTypicality.effects N) NoReplace (regionTyping N .tot Fx.nbOnly) := by
  let d := move (move (code_top (N := N)) (.sum .unit .unit)) .unit
  let e := move (move (direct_top (N := N)) (.sum .unit .unit)) .unit
  refine .sletReg (M := .arr V .top Fx.one) ok
    (.lam (𝓔 := HeapTypicality.effects N) (rules := NoReplace) (ε := Fx.one) ok ?_) ?_
  · exact .app ok (.stoup ok) _ (Fx.one_le _)
  refine .subEffectReg (ε := (Std.actFx .ch).both (codeGrade.both directGrade)) ok ?_ ?_
  · refine .conseq ok (.op (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N)
      (f := .ch) (F := .emp) (ε := codeGrade.both directGrade) ok .unit .unit ?_) ?_
    · refine .conseq ok (.case (𝓔 := HeapTypicality.effects N) (ε := codeGrade)
        (ε' := directGrade) (P := .emp) ok ?_ ?_) ?_
      · exact .conseq ok d (fun _ _ h => h.1)
      · exact .conseq ok e (fun _ _ h => h.1)
      · rintro γ w ⟨p, q, rfl, rfl, j⟩
        exact join_func j (join_emp _)
    · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩
  · exact ⟨False.elim, False.elim, fun _ => ⟨trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩,
      trivial, trivial⟩⟩

theorem scheduler_wk (N : Type) [DecidableEq N] [Infinite N] (B : Std.sig.Ty) :
    Der (Weakening.specs N) (HeapTypicality.effects N) (wk B (regionTyping N .tot Fx.nbOnly)) ∧
    Der (Weakening.specs N) (HeapTypicality.effects N) (wk B (labelTyping N .tot Fx.nbOnly)) := by
  have d := scheduler_total N
  have t : withoutReplace (labelTyping N .tot Fx.nbOnly) := .lam ok (move d .unit)
  exact ⟨toDer (move d B), toDer (move t B)⟩

end SSA.BasePreservation.Grades.Proofs
