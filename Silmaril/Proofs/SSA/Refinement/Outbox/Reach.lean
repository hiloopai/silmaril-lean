module

public import Silmaril.SSA.Refinement.Outbox.Defs

/-! New Silmaril proof for Neel Krishnaswami's *ssa-v2*, concurrent
refinement §4.11, H3. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Ret k)]

namespace Proofs

variable {E : Pool.Env A W F X} {M : Machine A S W} {sem : F → Set (Part A W F)}

private abbrev U (S : ActSig.{u}) (E : Pool.Env A W F X) := Finset A × Pool.Cfg A S W F X × E.Q

private def embed (w : U S E) : U S (recorder E) := (w.1, w.2.1, .inl w.2.2)

private theorem lift {u v : U S E} (hr : (sys M sem E).Reach u v) :
    (sys M sem (recorder E)).Reach (embed u) (embed v) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    rcases h with hs | ⟨b, hm⟩
    · cases hs with
      | mk hf hs hd => exact ih.tail (.inl (.mk hf hs hd))
    · cases hm with
      | mk hf he hm hf' hd => exact ih.tail (.inr ⟨b, .mk hf (.follow he) hm hf' hd⟩)

theorem collect {u : Finset A × Pool.Cfg A S W F X × E.Q} {D : Finset A} {σ : Pool.Cfg A S W F X} {q : E.Q}
    {t : A} {x : X} {p : Part A W F} (hr : (sys M sem E).Reach u (D, σ, q))
    (hf : Fits sem σ (E.part q)) (ho : σ.out.val t = some (x, p)) :
    ∃ g, Covers M sem (recorder E) u.1 u.2.1 (.inl u.2.2) (.inr (q, .cont t x p (σ.tok.val t), g)) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨r, g, hp, hj⟩ := Cfg.cont_exists hz.prod ho
  have fit : Fits sem ((σ.dropOut t).dropTok t) g := by
    refine ⟨z, Cfg.bigJoin_cont hz.prod ho hp hj, hz.agree, hz.good, ?_⟩
    exact hz.out.mono_right (Finset.erase_subset _ _)
  refine ⟨g, D ∪ ∅ ∪ supp z.1, (σ.dropOut t).dropTok t, (lift hr).tail (.inr ⟨false, ?_⟩)⟩
  exact .mk hz (.collect hp hj) (.cont ho hp hj) fit (Finset.disjoint_empty_left _)

/-- Before collection, project the entire run. Afterwards, keep the
witness from immediately before collection, even across further pool steps. -/
private def Witness (M : Machine A S W) (sem : F → Set (Part A W F)) (u : U S E)
    (v : U S (recorder E)) : Prop :=
  match v.2.2 with
  | .inl q => (sys M sem E).Reach u (v.1, v.2.1, q)
  | .inr (q, l, _) => ∀ t x p o, l = .cont t x p o → Seen M sem E u q t x p o

private theorem witness {u : Finset A × Pool.Cfg A S W F X × E.Q} {v : U S (recorder E)}
    (hr : (sys M sem (recorder E)).Reach (embed u) v) : Witness M sem u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    rcases h with hs | ⟨b, hm⟩
    · cases hs with
      | @mk _ _ _ q _ _ _ _ hf hs hd =>
        cases q with
        | inl q => exact ih.tail (.inl (.mk hf hs hd))
        | inr z => exact ih
    · cases hm with
      | mk hf he hm hf' hd =>
        cases he with
        | follow he => exact ih.tail (.inr ⟨b, .mk hf he hm hf' hd⟩)
        | collect =>
          cases hm with
          | cont ho _ _ =>
            intro t x p o eq
            cases eq
            exact ⟨_, _, ih, ho, rfl⟩

theorem recover {u : Finset A × Pool.Cfg A S W F X × E.Q} {q : E.Q} {t : A} {x : X} {p g : Part A W F} {o : Option F}
    (hc : Covers M sem (recorder E) u.1 u.2.1 (.inl u.2.2) (.inr (q, .cont t x p o, g))) :
    Seen M sem E u q t x p o := by
  obtain ⟨_, _, hr⟩ := hc
  exact witness (u := u) hr t x p o rfl

end Proofs
end SSA.Refinement.Outbox
