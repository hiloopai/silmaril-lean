module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.DriverGlobals.Defs

@[expose] public section

/-! # Proofs: the globals pass on inert fields, and the driver's elaboration globals

`lowerField_inert` unfolds production `lowerField`. A type field changes only `out` and `prov`,
and `globalsOnly` skips a function body. `lowerFieldsRec_inert` is induction on the list.
The globals equality then reduces to
`E.globals ++ E.globals.filter (· ∉ E.globals) = E.globals`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.DriverGlobals

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.DriverGlobals

theorem lowerField_inert (f : Located (ModuleField Loc)) (l : Loc) (d : ModuleField Loc)
    (hd : Inert d) (st st' : FieldState) (C : FieldCtx) (hg : C.globalsOnly = true)
    (h : lowerField f l d st C = .ok st') : st'.env = st.env ∧ st'.defined = st.defined := by
  cases d <;> simp only [Inert] at hd
  · simp only [lowerField] at h
    simp at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp only [lowerField] at h
    simp [hg] at h
    cases h
    exact ⟨rfl, rfl⟩

theorem lowerFieldsRec_inert (fs : List (Located (ModuleField Loc)))
    (hfs : ∀ f ∈ fs, Inert f.desc)
    (st st' : FieldState) (C : FieldCtx) (hg : C.globalsOnly = true)
    (h : lowerFieldsRec fs st C = .ok st') : st'.env = st.env ∧ st'.defined = st.defined := by
  induction fs generalizing st with
  | nil => simp [lowerFieldsRec, pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    rw [lowerFieldsRec] at h
    cases hf : lowerLocatedRec f st C with
    | error _ => simp [hf, bind, Except.bind] at h
    | ok s =>
      simp only [hf, bind, Except.bind] at h
      obtain ⟨he, hd⟩ := ih (fun g hg' => hfs g (List.mem_cons_of_mem _ hg')) s h
      rcases f with ⟨d, l⟩
      rw [lowerLocatedRec] at hf
      obtain ⟨he', hd'⟩ := lowerField_inert _ l d (hfs _ (List.mem_cons_self ..)) st s C hg hf
      exact ⟨he.trans he', hd.trans hd'⟩

theorem rollingGlobals_driver_of_inert (m : List (Located (ModuleField Loc)))
    (hm : ∀ f ∈ m, Inert f.desc) (C : FieldCtx) (E : Elab.ModuleEnv) (pre : FieldState)
    (hpre : lowerFields { C with globalsOnly := true } m { env := E } = .ok pre)
    (hscope : C.scopeImports = E.globals) :
    rollingGlobals C.scopeImports C.selection pre.defined =
      E.globals ++ pre.env.globals.filter fun (g, _, _) => !(E.globals.any (·.1 == g)) := by
  obtain ⟨he, hd⟩ := lowerFieldsRec_inert m hm _ pre _ rfl hpre
  rw [hd, he, hscope, rollingGlobals]
  simp only [List.filter_nil, List.map_nil, List.append_nil]
  have hnil : E.globals.filter (fun x => !E.globals.any fun y => y.1 == x.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq]
    exact ⟨x, hx, rfl⟩
  rw [hnil, List.append_nil]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.DriverGlobals
