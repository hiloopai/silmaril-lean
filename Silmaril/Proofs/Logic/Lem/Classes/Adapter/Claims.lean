module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Code.Check

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Core
open Elaboration (inputCtx inputNames validInputs)

variable {F : Fragment} {n : Nat}

theorem slot {ls : List String} (Γ : Ctx n ls.length) (extra : List (String × Ty n))
    (x : String) (a : Ty n) (distinct : (inputNames extra ls).Nodup) (member : (x, a) ∈ extra) :
    ∃ i, (inputNames extra ls).finIdxOf? x = some i ∧ inputCtx Γ extra i = a := by
  induction extra with
  | nil => simp at member
  | cons b rest ih =>
    obtain ⟨y, t⟩ := b
    change (y :: inputNames rest ls).Nodup at distinct
    rcases List.mem_cons.mp member with same | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      refine ⟨⟨0, by simp [inputNames]⟩, ?_, rfl⟩
      simp [inputNames]
    · obtain ⟨i, hi, ht⟩ := ih (List.nodup_cons.mp distinct).2 later
      have ne : y ≠ x := by
        rintro rfl
        exact (List.nodup_cons.mp distinct).1
          (List.mem_append_left ls (List.mem_map.mpr ⟨_, later, rfl⟩))
      refine ⟨i.succ, ?_, ht⟩
      change (y :: inputNames rest ls).finIdxOf? x = some i.succ
      simp [List.finIdxOf?_cons, ne, hi]

theorem realized {rs : List (Entry F)} {q : Qualified} {σ : Fin q.plain.arity → Ty n}
    {xs extra : List (String × Ty n)} (h : ClaimLeaves rs q σ xs)
    {ls : List String} (Γ : Ctx n ls.length) (valid : validInputs extra ls) (covers : xs ⊆ extra)
    (i : Fin q.needs.length) :
    ∃ e : Evidence F (q.goals σ i), ∃ t, Selected rs e ∧
      Builds (dictionaries (inputNames extra ls) (inputCtx Γ extra)).env e t := by
  obtain ⟨es, selected, rfl⟩ := h
  let b := dictionaries (inputNames extra ls) (inputCtx Γ extra)
  have ok : ((es i).build b.env).isSome := (Evidence.build_isSome _ _).mpr (by
    intro p hp
    have mem : p ∈ (List.ofFn (fun j => (es j).requirements)).flatten :=
      List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩
    have dist := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
    obtain ⟨j, hj, he⟩ := slot Γ extra (dictionaryName p) p.goal.dict dist
      (covers (List.mem_map.mpr ⟨p, mem, rfl⟩))
    simp [Bindings.env, b, dictionaries, hj, he])
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨_, t, (selected i).2, Evidence.build_iff.mp ht⟩

theorem checked_inputs (fuel : Nat) (w : Elaboration.World) (hook : Elaboration.GroupExpressionHook w)
    (ns : Elaboration.Namespace) (k : Surface.ClaimKind) (e : Surface.Expr)
    {t : Elaboration.ClaimBody w ns e.val} (h : Elaboration.checkClaimKeys fuel w hook ns k e = .ok t) :
    t.usesInputs := by
  unfold Elaboration.checkClaimKeys at h
  cases he : Elaboration.closeClaimKeys fuel w hook ns k e with
  | error err => rw [he] at h; cases h
  | ok t' =>
    rw [he] at h
    change (if t'.usesInputs then Except.ok t' else Elaboration.reject _ _) = .ok t at h
    by_cases valid : t'.usesInputs
    · simp [valid] at h
      subst t
      exact valid
    · simp [valid, Elaboration.reject] at h

open Elaboration (claimSymbols Comparison)
theorem operands {w ns ls e} (c : Comparison w ns ls e) :
    ∃ r x y, c.matrix = .app (.app (.global r) x) y ∧ r.sym.2.isSome ∧
      r.type = c.carrier.arr (c.carrier.arr .bool) ∧
      HasType claimSymbols c.domains.ctx x c.carrier ∧ HasType claimSymbols c.domains.ctx y c.carrier := by
  obtain ⟨r, x, y, eq, op, ty⟩ := c.operator
  refine ⟨r, x, y, eq, op, ty, ?_⟩
  have ht := c.typed
  rw [eq] at ht
  cases ht with
  | app hf hy =>
    cases hf with
    | app hr hx =>
      have same := (hr.unique (.global r)).trans ty
      obtain ⟨ex, ey, _⟩ := (by simpa only [Ty.arr.injEq] using same)
      exact ⟨ex ▸ hx, ey ▸ hy⟩

theorem offered {f info k s} {p : Σ a, Elaboration.ClaimInputs a} (h : claimOffer f info k s = some p)
    {σ : Fin p.1.arity → Ty n} {xs} (ok : p.2 σ = some xs) :
    AdmissibleInputs f info k s p.1 σ xs := by
  unfold claimOffer at h
  split at h
  · rename_i u hu
    cases Option.some.inj h
    exact ⟨u.present, u.sig.needs, u.table, u.frozen, u.installed, u.admissible ok⟩
  · split at h
    · cases Option.some.inj h
      cases ok
    · cases h

theorem uniqueLeaves {rs : List (Entry F)} {q : Qualified} {σ : Fin q.plain.arity → Ty n}
    {xs ys} (hx : ClaimLeaves rs q σ xs) (hy : ClaimLeaves rs q σ ys) : xs = ys := by
  obtain ⟨es, he, rfl⟩ := hx
  obtain ⟨fs, hf, rfl⟩ := hy
  rw [show es = fs from funext fun i => (he i).2.unique (hf i).2]

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
