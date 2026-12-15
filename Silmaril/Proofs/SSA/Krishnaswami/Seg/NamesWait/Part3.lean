module

public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Part2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesWait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

variable {E : NEnv 𝔸 P L}

variable (E)

variable {E}

variable (E)

theorem proof_segN_ret_run (E : NEnv 𝔸 P L) {X : Type u} [Nominal 𝔸 X] (x : X) (p : P) :
    ((segN.{a, u} 𝔸 E).ret x).1.1 p =
      { ex := {e | ∃ N p', NMoves E e.1 p N p' ∧
          e.2 = kmap (supp x) (fun _ : Pt.{u} => x) (Res.mk N (Pt.pt, p'))}
        dead := {d | ∃ m N p', NMoves E m p N p' ∧ d = Res.mk N (E.cov p')}
        inf := NMInf E p } := by
  have hx : ∀ π : FinPerm 𝔸, (∀ a ∈ supp x, π a = a) → ∀ z : Pt.{u},
      π • (fun _ : Pt.{u} => x) z = (fun _ : Pt.{u} => x) (π • z) :=
    fun π hπ _ => smul_eq_of_fixes_supp hπ
  have e : ((segN.{a, u} 𝔸 E).ret x).1.1 = nbind (waitN E) fun (_ : Pt.{u}) p => nret x p :=
    NSeg.bind_val _ (NSeg.adm_const _)
  rw [e]
  show Obs.bind (waitN E p) (ext fun (_ : Pt.{u}) p => (nret x p : NObs 𝔸 P L X)) = _
  rw [funext (ext_kmap hx)]
  refine Obs.ext' (fun m o => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨m₁, o₁, m₂, ⟨N, p₁, h1, rfl⟩, h2, rfl⟩
      obtain ⟨rfl, rfl⟩ := Obs.mem_ret_ex.1 h2
      refine ⟨N, p₁, ?_, rfl⟩
      show NMoves E (m₁ * 1) p N p₁
      rw [mul_one]
      exact h1
    · rintro ⟨N, p', h, e'⟩
      exact ⟨m, Res.mk N (Pt.pt, p'), 1, ⟨N, p', h, rfl⟩, Obs.mem_ret_ex.2 ⟨rfl, e'⟩,
        (mul_one m).symm⟩
  · constructor
    · rintro (h | ⟨_, _, -, h⟩)
      · exact h
      · exact h.elim
    · exact fun h => Or.inl h
  · constructor
    · rintro (h | ⟨_, _, -, h⟩)
      · exact h
      · exact h.elim
    · exact fun h => Or.inl h

end SSA.Seg
