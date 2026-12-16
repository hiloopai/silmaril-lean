module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Defs
public import Silmaril.SSA.MLIR.SQLite.Nominal.Locals.Thms

public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions.Proofs

open Silmaril.SSA.SimpleProfiles.Nominal (Schema Kind)
open Silmaril.SSA.SQLite.CallsABI.Nominal (View LocalTy void_local)
open Arith (Width)

variable {s : Schema} {k : Kind} {L : List Width → Type} {Γ Δ : List Width}
variable {ts out : Scope} {predicates : Bool}

theorem allows {s predicates d v} (ok : SourceFits s predicates d v)
    (t : LocalTy) (ht : { s.locals with allowI1 := predicates }.allows v t) : d.allows v t := by
  cases t with
  | i1 => exact ok.2.2.1 ht
  | atom u => exact decide_eq_true (ok.2.2.2.1 u (of_decide_eq_true ht))
  | record tag =>
    obtain ⟨r, member, name⟩ := List.any_eq_true.mp ht
    exact List.any_eq_true.mpr ⟨r, ok.2.2.2.2 r member, name⟩

theorem atoms_project (ts : Sorts) : atoms .voidPtr ts = projectScope (atoms .typed ts) := by
  simp only [atoms, projectScope, List.map_map, Function.comp_def, LocalTy.voidPtr, View.ty]

private theorem scope_project (ok : ScopeOK s predicates .typed Γ ts) :
    ScopeOK s predicates .voidPtr Γ (projectScope ts) := by
  constructor
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact void_local (ok.1 t ht)
  · simpa only [projectScope, List.map_map, Function.comp_def, Locals.storage_void] using ok.2

private theorem selects_project {xs : MLIR.Pure.Operands Γ Δ} (ok : Selects ts xs out) :
    Selects (projectScope ts) xs (projectScope out) := by
  unfold Selects at ok ⊢
  have cast := congrArg (List.map (Option.map LocalTy.voidPtr)) ok
  simpa only [projectScope, List.map_map, List.getElem?_map, Function.comp_def, Option.map_some]
    using cast

private theorem integer_eq (n : Nat) : (integer n).voidPtr = integer n := by
  unfold integer
  split <;> rfl

theorem bindings_project (b : Body (s.opaque k) Γ Δ) :
    bindings .voidPtr b = projectScope (bindings .typed b) := by
  induction b <;> simp only [bindings, atoms_project, projectScope, List.map_cons, List.map_nil,
    List.map_append, integer_eq, show LocalTy.i1.voidPtr = .i1 from rfl, *]

theorem bindings_allowed {v : View} (b : Body (s.opaque k) Γ Δ)
    (ok : bodyOK predicates v ts out b) :
    ∀ t ∈ bindings v b, { s.locals with allowI1 := predicates }.allows v t := by
  induction b generalizing ts with
  | yield _ => simp [bindings]
  | arith rhs next ih | mask _ _ next ih =>
    simp only [bodyOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [bindings, List.forall_mem_cons]
    exact ⟨ok.1.1.1 _ (by simp), ih ok.2⟩
  | isNull p next ih =>
    simp only [bodyOK, Bool.and_eq_true] at ok
    simp only [bindings, List.forall_mem_cons]
    exact ⟨ok.1.1, ih ok.2⟩
  | effect op xs next ih =>
    simp only [bodyOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [bindings, List.forall_mem_append]
    exact ⟨ok.1.2.1, ih ok.2⟩

private theorem data_eq (t : Option LocalTy) : isData (t.map LocalTy.voidPtr) = isData t := by
  cases t with
  | none => rfl
  | some a =>
    cases a with
    | atom u => cases u <;> rfl
    | i1 | record _ => rfl

theorem body_project (b : Body (s.opaque k) Γ Δ) (ok : bodyOK predicates .typed ts out b) :
    bodyOK predicates .voidPtr (projectScope ts) (projectScope out) b := by
  induction b generalizing ts with
  | yield xs =>
    simp only [bodyOK, decide_eq_true_eq] at ok ⊢
    exact selects_project ok
  | arith rhs next ih =>
    simp only [bodyOK, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [projectScope, List.map_cons, List.map_nil, integer_eq] using scope_project ok.1.1
    · intro i hi
      simp only [projectScope, List.getElem?_map, ok.1.2 i hi, Option.map_some, integer_eq]
    · simpa only [projectScope, List.map_cons, integer_eq] using ih ok.2
  | mask x bits next ih =>
    simp only [bodyOK, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [projectScope, List.map_cons, List.map_nil, integer_eq] using scope_project ok.1.1
    · simp only [projectScope, List.getElem?_map, ok.1.2, Option.map_some, integer_eq]
    · simpa only [projectScope, List.map_cons, integer_eq] using ih ok.2
  | isNull p next ih =>
    simp only [bodyOK, Bool.and_eq_true] at ok ⊢
    refine ⟨⟨ok.1.1, ?_⟩, ih ok.2⟩
    simpa only [projectScope, List.getElem?_map, data_eq] using ok.1.2
  | effect op xs next ih =>
    simp only [bodyOK, Bool.and_eq_true, decide_eq_true_eq, atoms_project] at ok ⊢
    refine ⟨⟨selects_project ok.1.1, scope_project ok.1.2⟩, ?_⟩
    simpa only [projectScope, List.map_append] using ih ok.2

private theorem term_project {params : Tags L} (t : CF.Terminator L Δ Γ)
    (ok : termOK params ts out t) :
    termOK (projectTags params) (projectScope ts) (projectScope out) t := by
  cases t <;> simp only [termOK, decide_eq_true_eq] at ok ⊢
  case br | ret => exact selects_project ok
  case condBr =>
    refine ⟨?_, selects_project ok.2.1, selects_project ok.2.2⟩
    simp only [projectScope, List.getElem?_map, ok.1, Option.map_some, LocalTy.voidPtr]

theorem block_project {params : Tags L} {b : CF.Ordered.Block (Body (s.opaque k)) L Γ (outputs s)}
    (ok : BlockOK predicates .typed params ts out b) :
    BlockOK predicates .voidPtr (projectTags params) (projectScope ts) (projectScope out) b := by
  refine ⟨scope_project ok.1, scope_project ok.2.1, body_project _ ok.2.2.1, ?_⟩
  rw [atoms_project]
  exact term_project _ ok.2.2.2

end Silmaril.MLIR.SQLite.Nominal.Functions.Proofs
