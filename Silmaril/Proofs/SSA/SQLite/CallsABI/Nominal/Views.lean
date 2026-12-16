module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Pointers

public section
namespace Silmaril.Proofs.SSA.SQLite.CallsABI.Nominal

open Silmaril.SSA.SQLite.CallsABI.Nominal
variable {Id : Type}

theorem void_types (ts : TypeEnv) :
    (TypeEnv.voidPtr ts).Nodup ∧
      ∀ t, t ∈ TypeEnv.voidPtr ts ↔ t ∈ ts.map Ty.voidPtr := by
  induction ts with
  | nil => simp [TypeEnv.voidPtr]
  | cons t ts ih =>
    by_cases seen : t.voidPtr ∈ TypeEnv.voidPtr ts
    · refine ⟨by simpa [TypeEnv.voidPtr, seen] using ih.1, ?_⟩
      intro u
      simp only [TypeEnv.voidPtr, seen, ↓reduceIte, List.map_cons, List.mem_cons, ← ih.2]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ seen) id⟩
    · simp only [TypeEnv.voidPtr, seen, ↓reduceIte, List.nodup_cons, List.map_cons, List.mem_cons]
      exact ⟨⟨id, ih.1⟩, fun u => or_congr_right (ih.2 u)⟩

theorem void_erase (t : Ty) : t.voidPtr.erase = t.erase ∧ t.voidPtr.toABI? = t.toABI? := by
  cases t <;> exact ⟨rfl, rfl⟩

theorem void_decl (d : Decl) : d.voidPtr.erase = d.erase := by
  simp [Decl.voidPtr, Sig.voidPtr, Decl.erase, Sig.erase, List.map_map,
    Function.comp_def, void_erase]

theorem void_env (b : Body) : b.voidPtr.eraseEnv = b.eraseEnv := by
  simp [Body.voidPtr, Body.eraseEnv, List.map_map, Function.comp_def, void_decl]

private theorem void_sig {types : TypeEnv} {s : Sig} (wf : s.WF types) :
    s.voidPtr.WF (TypeEnv.voidPtr types) := by
  intro t ht
  have mapped : t ∈ (s.params ++ s.result.toList).map Ty.voidPtr := by
    cases s with | mk ps r => cases r <;> simpa [Sig.voidPtr] using ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mapped
  obtain ⟨used, abi⟩ := wf u hu
  exact ⟨((void_types types).2 _).2 (List.mem_map.mpr ⟨u, used, rfl⟩),
    by simpa only [(void_erase u).1, (void_erase u).2] using abi⟩

theorem void_wf {b : Body} (wf : b.WF) : b.voidPtr.WF := by
  obtain ⟨_, valid, self, sorts, calls⟩ := wf
  refine ⟨(void_types b.types).1, ?_, ?_, void_sig sorts, ?_⟩
  · apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (((void_types b.types).2 _).1 ht)
    have v := List.all_eq_true.mp valid u hu
    cases u <;> first | exact v | rfl
  · simpa only [Body.voidPtr, void_decl] using self
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    obtain ⟨sorts, recCall, ok⟩ := calls d hd
    exact ⟨void_sig sorts, fun eq => congrArg Decl.voidPtr (recCall eq),
      by rw [void_decl, void_env]; exact ok⟩

theorem void_local {d : Dialect} {t : LocalTy} (ok : d.allows .typed t) :
    d.allows .voidPtr t.voidPtr := by
  cases t with
  | i1 | record _ => exact ok
  | atom u =>
    apply decide_eq_true
    exact ((void_types d.body.types).2 _).2 (List.mem_map.mpr ⟨u, of_decide_eq_true ok, rfl⟩)

theorem pointer_spec (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id spec.tag) :
    p.valid d ctx spec ↔ spec.WF d ∧ p.metadata = spec ∧
      ((p.origin = none ∧ p.bits = 0#64 ∧ spec.nullable = true) ∨
        ∃ x block, p.origin = some x ∧ ctx.fits spec p.bits x block) := by
  cases h : p.origin with
  | none => simp [DataPtr.valid, PtrContext.check, h, and_assoc]
  | some x =>
    cases hl : ctx.live spec.space x.allocation <;>
      simp [DataPtr.valid, PtrContext.check, h, hl, and_assoc, PtrContext.fits, Location.within]
    cases spec.read <;> cases spec.write <;> simp

theorem reconstruct_spec (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id "void") (q : { r : DataPtr Id spec.tag // r.valid d ctx spec }) :
    reconstruct? d ctx spec p = some q ↔ q.val.voidPtr = p := by
  rcases q with ⟨⟨v, x, md⟩, valid⟩
  cases p with | mk bits origin metadata =>
    simp [reconstruct?, DataPtr.voidPtr]
    grind [DataPtr.valid]

end Silmaril.Proofs.SSA.SQLite.CallsABI.Nominal
