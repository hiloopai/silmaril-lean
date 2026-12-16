module

public import Silmaril.SSA.ParallelAudit.Tests.Defs

/-! New proofs for **Neel Krishnaswami**'s closed test criterion
in `lab-assertions-threads.md` §10.5. -/

public section

universe u v

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 W Fml : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : HoleTy 𝔸 W Fml H} {s : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {ι : Type v}

namespace ParallelProofs

theorem ctxEq_iff_answers :
    Fill.CtxEq M sem ty s r r' ↔ Fill.Has M sem ty s r ∧ Fill.Has M sem ty s r' ∧
      Fill.answers M sem ty s r = Fill.answers M sem ty s r' := by
  constructor
  · rintro ⟨hr, hr', eq⟩
    refine ⟨hr, hr', Set.ext fun U => and_congr_right fun hu => ?_⟩
    obtain ⟨X, _, Φ, Q, D, h, g, w, o, hc, hs, hh, hg, hj, rfl⟩ := hu
    exact Iff.of_eq (congrArg (· = o) (eq X Φ Q D h g w hc hs hh hg hj))
  · rintro ⟨hr, hr', eq⟩
    refine ⟨hr, hr', ?_⟩
    intro X _ Φ Q D h g w hc hs hh hg hj
    let obs := fun a => M.withSched.out (run (St.init (Tree.forget (Φ a)))) w
    have hx : {a | obs a = obs r'} ∈ Fill.answers M sem ty s r' :=
      ⟨⟨X, inferInstance, Φ, Q, D, h, g, w, obs r', hc, hs, hh, hg, hj, rfl⟩, rfl⟩
    rw [← eq] at hx
    exact hx.2

variable (P : ι → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))

theorem has_unionPre [Nonempty ι] :
    Fill.Has M sem (ty.unionPre P) s r ↔ ∀ i, Fill.Has M sem {ty with pre := P i} s r := by
  constructor
  · exact fun h i => ⟨h.1, fun k z D p hs hz hp hi => h.2 k z D p hs hz hp ⟨i, hi⟩⟩
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨(h i).1, ?_⟩
    rintro k z D p hs hz hp ⟨j, hj⟩
    exact (h j).2 k z D p hs hz hp hj

theorem equiv_unionPre :
    Fill.Equiv M sem (ty.unionPre P) s r r' ↔ ∀ i, Fill.Equiv M sem {ty with pre := P i} s r r' := by
  constructor
  · exact fun h i k z D p hs hz hp hi => h k z D p hs hz hp ⟨i, hi⟩
  · rintro h k z D p hs hz hp ⟨j, hj⟩
    exact h j k z D p hs hz hp hj

private theorem holed_union {X : Type u} [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {p : Part 𝔸 W Fml} {i : ι}
    (h : Holed M sem {ty with pre := P i} Φ Q Sp D p) :
    Holed M sem (ty.unionPre P) Φ Q Sp D p := by
  induction h with
  | tree h => exact .tree h
  | hole j hm a b c => exact .hole j ⟨i, hm⟩ a b c
  | bind a b c d _ _ ih ih' => exact .bind a b c d ih ih'
  | fork a b c d e f _ _ ih ih' => exact .fork a b c d e f ih ih'
  | loop a b c _ d e ih => exact .loop a b c ih d e
  | conseq _ a b ih => exact .conseq ih a b

theorem testSets_unionPre (i : ι) :
    Fill.testSets M sem {ty with pre := P i} s ⊆ Fill.testSets M sem (ty.unionPre P) s := by
  rintro _ ⟨X, _, Φ, Q, D, h, g, w, o, hc, other⟩
  exact ⟨X, inferInstance, Φ, Q, D, h, g, w, o, holed_union P hc, other⟩

theorem ctxEq_unionPre_iff [Nonempty ι] :
    (∀ r r', (∀ i, Fill.CtxEq M sem {ty with pre := P i} s r r') →
        Fill.CtxEq M sem (ty.unionPre P) s r r') ↔
    ∃ decode : (ι → Set (Set (Fill 𝔸 S Fml H))) → Set (Set (Fill 𝔸 S Fml H)),
      ∀ r, Fill.Has M sem (ty.unionPre P) s r →
        Fill.answers M sem (ty.unionPre P) s r = decode (fun i => Fill.answers M sem {ty with pre := P i} s r) := by
  let obs := Fill.answers M sem (ty.unionPre P) s
  let f := fun r i => Fill.answers M sem {ty with pre := P i} s r
  constructor
  · intro h
    refine ⟨fun x => {U | ∃ r, Fill.Has M sem (ty.unionPre P) s r ∧ f r = x ∧ U ∈ obs r}, ?_⟩
    intro r hr
    refine Set.ext fun U => ⟨fun hu => ⟨r, hr, rfl, hu⟩, ?_⟩
    rintro ⟨t, ht, e, hu⟩
    have same := h t r fun i => ctxEq_iff_answers.mpr
      ⟨(has_unionPre P).mp ht i, (has_unionPre P).mp hr i, congrFun e i⟩
    exact (ctxEq_iff_answers.mp same).2.2 ▸ hu
  · rintro ⟨decode, hd⟩ r t h
    have hr := (has_unionPre P).mpr fun i => (h i).1
    have ht := (has_unionPre P).mpr fun i => (h i).2.1
    refine ctxEq_iff_answers.mpr ⟨hr, ht, ?_⟩
    rw [hd r hr, hd t ht]
    exact congrArg decode (funext fun i => (ctxEq_iff_answers.mp (h i)).2.2)

end ParallelProofs
end SSA.Pool
