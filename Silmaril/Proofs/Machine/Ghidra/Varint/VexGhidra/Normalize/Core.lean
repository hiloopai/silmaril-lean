module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Defs

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Proofs
open Vex
open Codec (Layout State)
open Raw (Block)

theorem addresses (n : Nat) (bs : List Block) :
    (rounds n bs).map Block.address = bs.map Block.address := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [rounds, ih, round, List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply]
    split <;> rfl

theorem shape {bs out : List Block} (h : normalize bs = some out) :
    admissible bs ∧ admissible out ∧ separated out ∧
    out.map Block.address = bs.map Block.address := by
  simp [normalize] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,rfl⟩ := h
  exact ⟨a,b,c.1,addresses _ _⟩

private theorem unfoldStep (m : Mode) (l : Layout) (bs : List Block) (f pc : Nat)
    (g : Guest) (s : State) :
    execute m bs l (f+1) pc g s =
      match step m l bs pc g s with
      | .error e => .error e
      | .ok (.done h t) => .ok (h,t)
      | .ok (.next a h t) => execute m bs l f a h t := by
  rw [execute]
  unfold step
  cases bs.find? (·.address == pc) with
  | none => rfl
  | some b =>
    dsimp
    cases execBlock m l b g s with
    | error => rfl
    | ok v => cases v <;> rfl

theorem simulate {m : Mode} {l : Layout} {src dst : List Block}
    (h : Compatible m l src dst) (f pc : Nat) (g : Guest) (s : State) :
    ∃ k, f ≤ k ∧ k ≤ 2*f ∧ execute m dst l k pc g s = execute m src l f pc g s := by
  induction f generalizing pc g s with
  | zero => exact ⟨0, by omega, by omega, rfl⟩
  | succ f ih =>
    have finish (a : Nat) (u : Guest) (t : State)
        (eq : step m l dst a u t = step m l src pc g s) :
        ∃ k, f ≤ k ∧ k ≤ 2*f ∧
          execute m dst l (k+1) a u t = execute m src l (f+1) pc g s := by
      simp only [unfoldStep, eq]
      cases step m l src pc g s with
      | error => exact ⟨f, by omega, by omega, rfl⟩
      | ok v =>
        cases v with
        | done => exact ⟨f, by omega, by omega, rfl⟩
        | next x y z => exact ih x y z
    rcases h pc g s with eq | ⟨a,u,t,e,eq⟩
    · obtain ⟨k,p,q,r⟩ := finish _ _ _ eq
      exact ⟨k+1, by omega, by omega, r⟩
    · obtain ⟨k,p,q,r⟩ := finish _ _ _ eq
      exact ⟨k+1+1, by omega, by omega, by rw [unfoldStep,e]; exact r⟩

private theorem iterate {m : Mode} {l : Layout} (n : Nat) (bs : List Block)
    (h : Certified m l n bs) (f pc : Nat) (g : Guest) (s : State) :
    ∃ k, f ≤ k ∧ k ≤ 2^n*f ∧
      execute m (rounds n bs) l k pc g s = execute m bs l f pc g s := by
  induction n generalizing bs f with
  | zero => exact ⟨f, by omega, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨j,p,q,r⟩ := simulate h.1 f pc g s
    obtain ⟨k,u,v,w⟩ := ih _ h.2 j
    refine ⟨k, by omega, ?_, w.trans r⟩
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans v (Nat.mul_le_mul_left _ q)

theorem preservation {m : Mode} {l : Layout} {bs out : List Block}
    (ok : normalize bs = some out) (h : Certified m l bs.length bs)
    (f pc : Nat) (g : Guest) (s : State) :
    ∃ k, f ≤ k ∧ k ≤ 2^bs.length*f ∧ execute m out l k pc g s = execute m bs l f pc g s := by
  simp [normalize] at ok
  rw [← ok.2]
  exact iterate _ _ h f pc g s

theorem idempotent {bs out : List Block} (h : normalize bs = some out) :
    normalize out = some out := by
  simp [normalize] at h
  rw [h.2] at h
  obtain ⟨⟨⟨_, a⟩, b, c⟩, _⟩ := h
  have fixed : round out = out := by
    unfold round
    refine Eq.trans ?_ (List.map_id out)
    apply List.map_congr_left
    intro x hx
    have e : (pivot out x == x.address) = true := List.all_eq_true.mp c x hx
    simp [eq_of_beq e]
  have allFixed (n : Nat) : rounds n out = out := by
    induction n with
    | zero => rfl
    | succ n ih => rw [rounds, fixed, ih]
  simp [normalize, allFixed, a, b, c]

theorem disjoint {bs out : List Block} (ok : normalize bs = some out)
    {b c : Block} (hb : b ∈ out) (hc : c ∈ out) (lt : b.address < c.address) :
    ∃ e, stop b = some e ∧ e ≤ c.address := by
  obtain ⟨_, valid, sep, _⟩ := shape ok
  unfold admissible at valid
  simp only [Bool.and_eq_true] at valid
  have v := List.all_eq_true.mp valid.2 b hb
  have p := List.all_eq_true.mp (List.all_eq_true.mp sep b hb) c hc
  cases h : stop b with
  | none => simp [h] at v
  | some e =>
    refine ⟨e, rfl, ?_⟩
    simp [h] at p
    omega

private theorem persists {m : Mode} {l : Layout} {bs : List Block}
    (f k pc : Nat) (g : Guest) (s : State) (le : f ≤ k)
    (h : execute m bs l f pc g s ≠ .error .exhausted) :
    execute m bs l k pc g s = execute m bs l f pc g s := by
  induction f generalizing k pc g s with
  | zero => exact (h rfl).elim
  | succ f ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [unfoldStep] at h ⊢
      cases eq : step m l bs pc g s with
      | error => rfl
      | ok v =>
        cases v with
        | done => rfl
        | next a u t =>
          rw [eq] at h
          exact ih k a u t (by omega) h

theorem result_iff {m : Mode} {l : Layout} {bs out : List Block}
    (ok : normalize bs = some out) (h : Certified m l bs.length bs)
    (pc : Nat) (g : Guest) (s : State) (r : Except Fault (Guest × State))
    (hr : r ≠ .error .exhausted) :
    (∃ f, execute m bs l f pc g s = r) ↔ (∃ k, execute m out l k pc g s = r) := by
  constructor
  · rintro ⟨f,eq⟩
    obtain ⟨k,_,_,same⟩ := preservation ok h f pc g s
    exact ⟨k,same.trans eq⟩
  · rintro ⟨k,eq⟩
    obtain ⟨j,le,_,same⟩ := preservation ok h k pc g s
    exact ⟨k,same.symm.trans ((persists k j pc g s le (eq ▸ hr)).trans eq)⟩
