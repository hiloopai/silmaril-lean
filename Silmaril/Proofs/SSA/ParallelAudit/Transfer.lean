module

public import Silmaril.SSA.Krishnaswami.Par.Known.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms

/-! New proofs of the fresh-name test in **Neel Krishnaswami**'s
*ssa-v2*, `lab-assertions-par.md` §8.8, using his two-step exchange
and machine with known names. -/

public section

universe u

namespace SSA.Machine.ParallelProofs

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

theorem keepSet_newSet (w : W) (k : Kn 𝔸) :
    keepSet (newSet w) k = newSet (𝔸 := 𝔸) (w, k) := by
  ext o
  constructor
  · rintro ⟨B, x, v, h, d, rfl⟩
    obtain ⟨l, hk, hw, he⟩ := newSet_rep h (supp k)
    obtain ⟨π, ep, ek, hfix, hm⟩ :=
      Res.exists_perm_of_mk_eq he (supp k) d (Finset.disjoint_singleton_left.mpr hk)
    refine ⟨l, by simp only [supp_prod, Finset.mem_union, not_or]; exact ⟨hw, hk⟩,
      Res.mk_eq_mk.mpr ⟨π, ?_, ?_⟩⟩
    · have hx : π • x = l := congrArg Prod.fst ep
      have hv : π • v = w := congrArg Prod.snd ep
      exact Prod.ext hx
        (Prod.ext hv (smul_eq_of_fixes_supp ek))
    · intro a ha
      rw [supp_prod, supp_prod, ← Finset.union_assoc, ← supp_prod] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ⟨hfix a ha, hm a ha⟩
      · have hn : a ∉ B := fun h => Finset.disjoint_left.mp d h ha
        have hl : π a ∉ ({l} : Finset 𝔸) := by
          rw [ek a ha, Finset.mem_singleton]
          exact fun h => hk (h ▸ ha)
        exact ⟨fun _ => ek a ha, iff_of_false hn hl⟩
  · rintro ⟨l, hl, rfl⟩
    rw [supp_prod, Finset.mem_union, not_or] at hl
    exact ⟨{l}, l, w, ⟨l, hl.1, rfl⟩, Finset.disjoint_singleton_left.mpr hl.2, rfl⟩

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z]

private theorem safeTwo (hE : M.Equivariant) {w : W} {a b : S.Act} {f : S.R a → S.R b → Z}
    (ha : M.step a w ≠ none)
    (hb : ∀ B x v, M.Exits (Tree.op a) w B x v → M.step b v ≠ none) :
    ¬ M.Faults (two a b f) w := by
  intro h
  rcases Halts.of_bind hE hE.fault (Tree.supports_op (supp_supports a)) h ∅ with
    h | ⟨B, x, v, ex, _, h⟩
  · exact ha (faults_op_iff.mp h)
  rcases Halts.of_bind hE hE.fault (Tree.supports_op (supp_supports b)) h ∅ with
    h | ⟨_, _, _, _, _, h⟩
  · exact hb B x v ex (faults_op_iff.mp h)
  · exact M.not_faults_ret h

variable {Srt : Type u} {El : Srt → Type u} [∀ s, Nominal 𝔸 (El s)]

theorem new_take_known (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Srt} (F : Fam 𝔸 (El s) W) :
    let S' := knownSig 𝔸 S El W
    let a := newA 𝔸 S' El (W × Kn 𝔸)
    let b : (ghostSig 𝔸 S' El (W × Kn 𝔸)).Act := ⟨.inl (.inr (.take s)), F⟩
    ((M.withKnown El).withGhost El).Agree
      (two a b fun x y => (x, y)) (two b a fun y x => (x, y)) (kn Set.univ) := by
  intro S' a b h hh g w hj
  let N := (M.withKnown El).withGhost El
  have hN : N.Equivariant := withGhost_equivariant (withKnown_equivariant hE)
  have hJ : N.NoInvent := withGhost_noInvent (withKnown_noInvent hI hW) (knownAlg_W1 hW)
  have hn (v : W × Kn 𝔸) : N.step a v = some (newSet v) := rfl
  have hb : N.step b w ≠ none := by
    obtain ⟨_, K, he⟩ := hh
    have hw := (known_join_some.mp (show Join (h.1, Kn.some K) g w by rw [← he]; exact hj)).2.2
    change knStep _ w.2 ≠ none
    rw [hw]
    exact Option.some_ne_none _
  refine out_eq_of_exits ?_ ?_ (not_diverges_two hN w) (not_diverges_two hN w)
    (fun o => exitsTo_new_comm hN hJ b (fun _ _ _ => rfl) w o)
  · refine safeTwo hN (by rw [hn]; exact Option.some_ne_none _) ?_
    intro B x v ex
    obtain ⟨O, e, mem, sub, _, d⟩ := exits_op_iff.mp ex
    rw [hn] at e
    obtain rfl := Option.some.inj e
    obtain ⟨rfl, _, _⟩ := newSet_mk mem sub d
    exact hb
  · exact safeTwo hN hb (fun _ _ v _ => by rw [hn]; exact Option.some_ne_none _)

end SSA.Machine.ParallelProofs
