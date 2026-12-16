module

public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Thms

/-! One growth choice suffices, because each command makes at most one reservation. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single.Proofs

open Core Numerics

variable {e : Engine} {P : Profile} {mi out : MemInst} {im im' : Image} {i : Cell}
  {choice : Option MemInst} {W : Type} {x : State W} {op : Step.Basic} {p : Step.Plan} {st : Status}

private theorem permit_eq (cap : mi.type.limits.max.map Fin.val = e.maxPages) (refuse : Bool) :
    e.permit P mi.pages refuse = Step.oraclePermit (oracle P refuse) e.ma mi := by
  funext delta
  unfold Engine.permit Step.oraclePermit
  rw [← cap]
  cases mi.type.limits.max <;> rfl

private theorem may_lift {refuse : Bool}
    (g : Room.Grant (.deterministic (oracle P refuse)) e.ma mi i choice) :
    Room.Grant P e.ma mi i choice := by
  cases g with
  | enough h => exact .enough h
  | grow h hg ok =>
    apply Room.Grant.grow h hg
    cases hp : P.grow <;> simp [Profile.growMaySucceed, hp, Profile.deterministic, oracle] at ok ⊢
    exact ok
  | fail h why =>
    apply Room.Grant.fail h
    cases hp : P.grow <;> simp [Profile.growMayFail, hp, Profile.deterministic, oracle] at why ⊢
    exact why

private theorem grant_oracle (g : Room.Grant P e.ma mi i choice) :
    Room.Grant (.deterministic (oracle P choice.isNone)) e.ma mi i choice := by
  cases g with
  | enough h => exact .enough h
  | grow h hg ok =>
    apply Room.Grant.grow h hg
    cases hp : P.grow <;> simp [Profile.growMaySucceed, hp, Profile.deterministic, oracle] at ok ⊢
    exact ok
  | fail h why =>
    apply Room.Grant.fail h
    cases hp : P.grow <;> simp [Profile.growMayFail, hp, Profile.deterministic, oracle] at why ⊢
    exact why

theorem allocator (h : Memory.Rep mi im) (cap : mi.type.limits.max.map Fin.val = e.maxPages)
    (P : Profile) (refuse : Bool) : Step.Allocator P e.ma mi (e.permit P mi.pages refuse) := by
  rw [permit_eq cap]
  intro i hi
  obtain ⟨m, grant, eq⟩ := Step.allocator_oracle (oracle P refuse) e.ma h.mem32 i hi
  exact ⟨m, may_lift grant, eq⟩

theorem reserve_selected {need : Option Cell} (h : Memory.Rep mi im)
    (cap : mi.type.limits.max.map Fin.val = e.maxPages) (hi : ∀ i, need = some i → i < maxSlots)
    (res : Step.Reserve P e.ma mi need choice) :
    choice.isSome = Step.accepted mi.pages (e.permit P mi.pages choice.isNone) need := by
  cases need with
  | none => cases res; rfl
  | some i =>
    have g := grant_oracle res
    obtain ⟨m, grant, eq⟩ := Step.allocator_oracle (oracle P choice.isNone) e.ma h.mem32 i (hi i rfl)
    rw [← g.unique grant, ← permit_eq cap] at eq
    exact eq

theorem effect_selected (h : Step.Resident e.bounds mi im x.vm) (hb : e.bounds.valid)
    (cap : mi.type.limits.max.map Fin.val = e.maxPages)
    (pick : op.action e.bounds im = .inl p) (eff : Step.Effect P e.ma mi im p out im' st) :
    ∃ refuse, Step.Matches mi.pages (e.permit P mi.pages refuse) p st := by
  obtain ⟨c, plan, safe⟩ := Step.basic_safe h.live hb pick
  cases eff with
  | done _ => exact ⟨false, True.intro⟩
  | fail res =>
    have eq := reserve_selected h.memory cap (Step.safe_commit h.memory.positive safe plan).1 res
    exact ⟨true, by simp only [Option.isNone_none, Option.isSome_none] at eq; simp [Step.Matches, ← eq]⟩
  | commit res _ =>
    have eq := reserve_selected h.memory cap (Step.safe_commit h.memory.positive safe plan).1 res
    exact ⟨false, by simp only [Option.isNone_some, Option.isSome_some] at eq; simp [Step.Matches, ← eq]⟩

end Silmaril.Wasm.Execution.ForthEngine.Single.Proofs
