module

public import Silmaril.Logic.Lem.Classes.Resolution.Defs
public import Silmaril.Logic.Lem.Inference.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Proofs
open Core Inference

variable {F : Fragment} {k n : Nat} {s : Core.Scheme} {a : Ty n}

private def extend (σ : Fin k → Ty n) (x : Nat) : Ty n :=
  if h : x < k then σ ⟨x, h⟩ else .bool

@[simp] private theorem extend_fin (σ : Fin k → Ty n) (i : Fin k) :
    extend σ i.val = σ i := by simp [extend]

theorem parameters_perm {r : Profile} (h : r.Valid) :
    (parameters r.spec.plain).Perm (List.range r.spec.plain.arity) := by
  apply (List.perm_ext_iff_of_nodup h.2.2.1 List.nodup_range).mpr
  intro x
  rw [List.mem_range]
  constructor
  · intro hx
    simpa using (Inference.instantiate_fresh (n := 0) r.spec.plain 0 hx).2
  · intro hx
    exact h.2.2.2 ⟨x, hx⟩

theorem unique_args (hc : ∀ i : Fin s.arity, i.val ∈ parameters s)
    {σ τ : Fin s.arity → Ty n} (h : s.body.subst σ = s.body.subst τ) : σ = τ := by
  have eq : Pattern.decode Fin.elim0 (extend σ) (instantiate s 0) =
      Pattern.decode Fin.elim0 (extend τ) (instantiate s 0) := by
    simpa only [decode_instantiate, Nat.zero_add, extend_fin] using h
  funext i
  simpa using (Pattern.decode_eq_iff _ _ _ _).mp eq i.val (hc i)

private theorem match_sound {σ : Fin s.arity → Ty n} (h : matchArgs s a = some σ) :
    s.body.subst σ = a := by
  simp only [matchArgs, Option.map_eq_some_iff] at h
  obtain ⟨μ, hs, rfl⟩ := h
  have he := solve_sound hs _ (List.mem_singleton_self _)
  have ht := congrArg (Pattern.decode Ty.param (fun _ => .bool)) he
  simpa only [Pattern.decode_subst, decode_instantiate, Nat.zero_add, Pattern.decode_rigid,
    Ty.subst_id] using ht

theorem match_iff (hc : ∀ i : Fin s.arity, i.val ∈ parameters s) (σ : Fin s.arity → Ty n) :
    matchArgs s a = some σ ↔ s.body.subst σ = a := by
  refine ⟨match_sound, fun he => ?_⟩
  let μ := fun x => Pattern.encode Pattern.rigid (extend σ x)
  have hs : Solves μ [(instantiate s 0, Pattern.encode Pattern.rigid a)] := by
    simp only [Solves, List.forall_mem_singleton, Pattern.subst_rigid]
    rw [subst_instantiate s 0 σ μ (by simp [μ]), he]
  obtain ⟨τ, ht⟩ := solve_complete hs
  have hm : (matchArgs s a).isSome := by simp [matchArgs, ht]
  obtain ⟨args, ha⟩ := Option.isSome_iff_exists.mp hm
  rw [ha, unique_args hc ((match_sound ha).trans he.symm)]

theorem match_complete (r : Entry F) {g : Goal n} {σ : r.Args n} (h : r.result σ = g) :
    r.match? g = some ⟨σ, h⟩ := by
  subst g
  have hm := (match_iff r.valid.2.2.2 σ).mpr rfl
  simp [Entry.match?, Entry.result, hm]

end Silmaril.Logic.Lem.Classes.Proofs
