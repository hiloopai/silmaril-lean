module

public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Binaryen.Exe

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

private theorem encU_length_le_five_local {n : Nat} (h : n < 2 ^ 32) :
    (encU n).length ≤ 5 := by
  rw [encU]
  split
  · simp
  · rw [encU]
    split
    · simp
    · rw [encU]
      split
      · simp
      · rw [encU]
        split
        · simp
        · rw [encU]
          split
          · simp
          · omega

private theorem encU32_ok_local {n : Nat} (h : n < 2 ^ 32) :
    encU32 n = .ok (encU n) := by
  simp only [encU32, h, ↓reduceIte]
  rfl

private theorem encValType_num_local (v : NumType) :
    encValType (.num v) = .ok [match v with
      | .int t => Binaryen.Exe.encIntType t
      | .float t => Binaryen.Exe.encFloatType t] := by
  cases v <;> rfl

private theorem groupLocals_length_le : ∀ ls : List ValType,
    (groupLocals ls).length ≤ ls.length
  | [] => by simp [groupLocals]
  | t :: ts => by
      have ih := groupLocals_length_le ts
      rw [groupLocals]
      split
      · next n t' rest hrest =>
          split
          · simp only [List.length_cons] at ih ⊢
            rw [hrest] at ih
            have ih' : rest.length + 1 ≤ ts.length := by simpa using ih
            exact Nat.le_trans ih' (Nat.le_succ _)
          · simp_all [List.length_cons]
      · simp_all

private theorem groupLocals_type_mem : ∀ (ls : List ValType) (p : Nat × ValType),
    p ∈ groupLocals ls → p.2 ∈ ls
  | [], p, h => by simp [groupLocals] at h
  | t :: ts, p, h => by
      rw [groupLocals] at h
      split at h
      · next n t' rest hrest =>
          split at h
          · simp only [List.mem_cons] at h
            rcases h with rfl | hp
            · simp
            · exact List.mem_cons_of_mem t (groupLocals_type_mem ts p (by
                rw [hrest]
                exact List.mem_cons_of_mem _ hp))
          · simp only [List.mem_cons] at h
            rcases h with rfl | hp
            · simp
            · exact List.mem_cons_of_mem t (groupLocals_type_mem ts p (by
                rw [hrest]
                rcases hp with rfl | hp
                · simp
                · exact List.mem_cons_of_mem _ hp))
      · next hrest =>
          simp only [List.mem_singleton] at h
          subst p
          simp

private theorem groupLocals_count_le : ∀ (ls : List ValType) (p : Nat × ValType),
    p ∈ groupLocals ls → p.1 ≤ ls.length
  | [], p, h => by simp [groupLocals] at h
  | t :: ts, p, h => by
      rw [groupLocals] at h
      split at h
      · next n t' rest hrest =>
          split at h
          · simp only [List.mem_cons] at h
            rcases h with rfl | hp
            · have hn : n ≤ ts.length := groupLocals_count_le ts (n, t') (by simp [hrest])
              simp_all
            · exact Nat.le_trans (groupLocals_count_le ts p (by
                rw [hrest]
                exact List.mem_cons_of_mem _ hp)) (Nat.le_succ _)
          · simp only [List.mem_cons] at h
            rcases h with rfl | hp
            · simp
            · exact Nat.le_trans (groupLocals_count_le ts p (by
                rw [hrest]
                rcases hp with rfl | hp
                · simp
                · exact List.mem_cons_of_mem _ hp)) (Nat.le_succ _)
      · next hrest =>
          simp only [List.mem_singleton] at h
          subst p
          simp

private theorem encGroup_num_ok {p : Nat × ValType}
    (hp : ∃ v : NumType, p.2 = .num v) (hn : p.1 < 2 ^ 32) :
    ∃ b, (do
      let n ← encU32 p.1
      let v ← encValType p.2
      pure (n ++ v)) = .ok b ∧ b.length ≤ 6 := by
  obtain ⟨v, hv⟩ := hp
  cases v with
  | int t =>
      refine ⟨encU p.1 ++ [Binaryen.Exe.encIntType t], ?_, ?_⟩
      · rw [hv]
        rw [encU32_ok_local hn, encValType_num_local]
        rfl
      · have hu := encU_length_le_five_local hn
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
  | float t =>
      refine ⟨encU p.1 ++ [Binaryen.Exe.encFloatType t], ?_, ?_⟩
      · rw [hv]
        rw [encU32_ok_local hn, encValType_num_local]
        rfl
      · have hu := encU_length_le_five_local hn
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega

private theorem encList_num_ok : ∀ (gs : List (Nat × ValType)),
    (∀ p ∈ gs, ∃ v : NumType, p.2 = .num v) →
    (∀ p ∈ gs, p.1 < 2 ^ 32) →
    ∃ b, (encList (fun (p : Nat × ValType) => do
      let n ← encU32 p.1
      let v ← encValType p.2
      pure (n ++ v)) gs) = .ok b ∧ b.length ≤ 6 * gs.length
  | [], hnum, hcount => by
      refine ⟨[], rfl, by simp⟩
  | p :: ps, hnum, hcount => by
      obtain ⟨bp, hbp, lbp⟩ := encGroup_num_ok (hnum p (by simp)) (hcount p (by simp))
      obtain ⟨bs, hbs, lbs⟩ := encList_num_ok ps
        (fun q hq => hnum q (by simp [hq]))
        (fun q hq => hcount q (by simp [hq]))
      refine ⟨bp ++ bs, ?_, ?_⟩
      · rw [encList, hbp, hbs]
        rfl
      · simp only [List.length_append, List.length_cons]
        omega

theorem encLocals_nums_ok_length (ts : List NumType) (hlen : ts.length < 2 ^ 32) :
    ∃ bs, encLocals (ts.map ValType.num) = .ok bs ∧ bs.length ≤ 5 + 6 * ts.length := by
  let gs := groupLocals (ts.map ValType.num)
  have hgs : gs.length ≤ ts.length := by
    unfold gs
    simpa using groupLocals_length_le (ts.map ValType.num)
  have hgs32 : gs.length < 2 ^ 32 := lt_of_le_of_lt hgs hlen
  have hnum : ∀ p ∈ gs, ∃ v : NumType, p.2 = .num v := by
    intro p hp
    have hm : p.2 ∈ ts.map ValType.num := groupLocals_type_mem _ p hp
    rcases List.mem_map.mp hm with ⟨v, hv, hvm⟩
    exact ⟨v, hvm.symm⟩
  have hcount : ∀ p ∈ gs, p.1 < 2 ^ 32 := by
    intro p hp
    have hc := groupLocals_count_le _ p hp
    have hlen' : (ts.map ValType.num).length < 2 ^ 32 := by simpa using hlen
    omega
  obtain ⟨body, hbody, lbody⟩ := encList_num_ok gs hnum hcount
  refine ⟨encU gs.length ++ body, ?_, ?_⟩
  · unfold encLocals
    change (do
      let n ← encU32 gs.length
      let v ← encList (fun (p : Nat × ValType) => do
        let n ← encU32 p.1
        let v ← encValType p.2
        pure (n ++ v)) gs
      pure (n ++ v)) = .ok (encU gs.length ++ body)
    rw [encU32_ok_local hgs32, hbody]
    rfl
  · have hu := encU_length_le_five_local hgs32
    simp only [List.length_append]
    omega

end Silmaril.Proofs.Wasm.Binaryen.Exe
