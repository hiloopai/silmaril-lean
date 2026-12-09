module

public import Silmaril.Machine.BNIL.Ninja.Phi

public section

namespace Silmaril.Machine.BNIL.Ninja

variable {scratch : Nat → Bool} {locals : Nat} {v w v' : Vars}

theorem Agree.set (a : Agree scratch v w) (size : v.size = w.size) (i : Nat) (x : Option UInt64) :
    Agree scratch (v.set! i x) (w.set! i x) := by
  intro j hj
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, size, a j hj]

private def copy (prev : Option Nat) (w : Vars) (phi : Phi) (acc : Vars) :
    Except String (ForInStep Vars) := do
  let some pred := prev | throw "entry phi"
  let some (_, src) := phi.incoming.find? (·.1 == pred) | throw "missing phi edge"
  return .yield (acc.set! phi.dst w[src]!)

private theorem copies_sound {prev : Option Nat} {phis : List Phi} {a b : Vars}
    {xs : List (Nat × Option UInt64)} (safe : phisSafe scratch locals phis = true)
    (agree : Agree scratch v w) (selected : phis.mapM (selectPhi prev v) = .ok xs)
    (sa : a.size = locals) (sb : b.size = locals) (acc : Agree scratch a b) :
    let out := xs.foldl (fun dst (i, x) => dst.set! i x) a
    out.size = locals ∧ ∃ w', forIn phis b (copy prev w) = .ok w' ∧ w'.size = locals ∧
      Agree scratch out w' := by
  induction phis generalizing xs a b with
  | nil =>
    cases selected
    exact ⟨sa, b, rfl, sb, acc⟩
  | cons phi phis ih =>
    simp only [phisSafe, List.all_cons, Bool.and_eq_true] at safe
    rw [List.mapM_cons] at selected
    cases hp : prev with
    | none => rw [hp] at selected; contradiction
    | some pred =>
      rw [hp] at selected
      cases he : phi.incoming.find? (·.1 == pred) with
      | none => simp only [selectPhi, he] at selected; contradiction
      | some edge =>
        obtain ⟨key, src⟩ := edge
        have hs : scratch src = false := by
          have h := List.all_eq_true.mp safe.1.2 (key, src) (List.mem_of_find?_eq_some he)
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact h.2
        cases hv : v[src]? with
        | none => simp only [selectPhi, he, hv] at selected; contradiction
        | some value =>
          have read : w[src]! = value := by rw [getElem!_def, ← agree src hs, hv]
          have sel : selectPhi (some pred) v phi = .ok (phi.dst, value) := by
            simp only [selectPhi, he, hv]
            rfl
          rw [sel] at selected
          cases rest : phis.mapM (selectPhi (some pred) v) with
          | error => simp only [rest] at selected; contradiction
          | ok ys =>
            rw [rest] at selected
            cases selected
            rw [List.forIn_cons]
            have hcopy : copy (some pred) w phi b = .ok (.yield (b.set! phi.dst value)) := by
              simp only [copy, he, read]
              rfl
            rw [hcopy]
            rw [hp] at ih
            exact ih (xs := ys) (a := a.set! phi.dst value) (b := b.set! phi.dst value)
              safe.2 rest ((Array.size_set! ..).trans sa) ((Array.size_set! ..).trans sb)
              (acc.set (sa.trans sb.symm) phi.dst value)

theorem merge_sound {f : Frame} {b : Block}
    (safe : phisSafe scratch locals b.phis = true) (sz : f.vars.size = locals)
    (vs : v.size = locals) (agree : Agree scratch v f.vars)
    (ok : merge f.prev v b.phis = .ok v') :
    v'.size = locals ∧ ∃ w', phiValues f b = .ok w' ∧ w'.size = locals ∧ Agree scratch v' w' := by
  unfold merge at ok
  cases selected : b.phis.mapM (selectPhi f.prev v) with
  | error => rw [selected] at ok; contradiction
  | ok xs =>
    rw [selected] at ok
    cases ok
    simp only [phiValues, bind_pure]
    exact copies_sound safe agree selected vs sz agree

end Silmaril.Machine.BNIL.Ninja
