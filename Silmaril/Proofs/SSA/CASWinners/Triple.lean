module

public import Silmaril.SSA.CASWinners.Ownership.Defs

public section
namespace SSA.CASWinners.Proofs

open Nom RAV RAV.Atomic SepAlg
open scoped ProdAlg
variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]
    {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
    {Q : Fam} {J : VAssn A Fam Fml} {q : ℚ} {l : A} {s : Finset A}

theorem unlock_triple (L : LockFam sem app Q J) (mono : sem.Mono) (known : l ∈ s) :
    Protocols.ATriple sem app s (vstar (atTok Fml q l Q) J)
      (opA Fml (.inr .cas) (l, .num 1, .num 0))
      fun b => vstar (atTok Fml q l Q) fun V =>
        {p | (b = Sum.inr PUnit.unit ∧ p = emp) ∨ (b = Sum.inl (.num 0) ∧ p ∈ J V)} := by
  have hex : ∀ V, vstar J (sem (app Q (.num 1))) V ⊆
      vstar (sem (app Q (.num 0))) (vpure A Fam Fml True) V := by
    rintro V p ⟨a, b, j, ha, hb⟩
    rw [L.held V] at hb
    exact ⟨a, b, j, (L.free V).symm ▸ ha, trivial, hb⟩
  have bits : ∀ x, Sat sem (app Q x) → x = .num 0 ∨ x = .num 1 := by
    rintro x ⟨V, p, hp⟩
    by_cases h : x = .num 0
    · exact .inl h
    right
    by_contra ne
    rw [L.other x h ne] at hp
    exact hp
  refine (Protocols.ATriple.cas mono (L.mono mono) (vpure_mono True) hex bits known
    (by rw [Val.supp_num]; exact Finset.empty_subset s)
    (by rw [Val.supp_num]; exact Finset.empty_subset s)).conseq subset_rfl (fun _ => subset_rfl) ?_
  rintro b V p ⟨a, r, j, tok, ⟨x, rfl, ne, alt, hr⟩ | ⟨rfl, _, hr⟩⟩
  · exact ⟨a, r, j, tok, .inr ⟨congrArg Sum.inl (alt.resolve_right ne), hr⟩⟩
  · exact ⟨a, r, j, tok, .inl ⟨rfl, hr⟩⟩

theorem triple_admits_miss (L : LockFam sem app Q J)
    {B : Val A ⊕ PUnit.{1} → VAssn A Fam Fml}
    (tr : Protocols.ATriple sem app s (vstar (atTok Fml q l Q) J)
      (opA Fml (.inr .cas) (l, .num 1, .num 0)) B)
    {V : RA.View A} {p : APart A Fam Fml} (pre : p ∈ vstar (atTok Fml q l Q) J V) :
    p ∈ B (.inl (.num 0)) V := by
  let D := s ∪ supp V
  have hs := tr D V p Finset.subset_union_left Finset.subset_union_right pre
  obtain ⟨c, r, j, _, miss, _⟩ := ((Protocols.aSafe_cas_iff).1 hs).2.2
  obtain ⟨_, a, j', ⟨c', _, fam, _, rfl⟩, ha⟩ := pre
  have family (k : ACell Fam) (sub : Sub (acell Fml l k) p) :
      (p.1.2.val l).map ACell.fam = some k.fam := by
    obtain ⟨cz, e, rfl | ⟨u, ju⟩⟩ := acell_sub sub
    · rw [e]; rfl
    · rw [e, Option.map_some, (ACell.cjoin_fam (Cell.cjoin_comm ju)).1]
  have eq : c.fam = Q := (Option.some.inj
    ((family c ⟨r, j⟩).symm.trans (family c' ⟨a, join_comm j'⟩))).trans fam
  have sat : Sat sem (app c.fam (.num 0)) := ⟨V, a, by rw [eq, L.free]; exact ha⟩
  have fail := miss (.num 0) (by simp) sat V
  rw [RA.View.sup_eq_left le_rfl] at fail
  exact ((rSafeX_ret_iff).1 fail).2.2

end SSA.CASWinners.Proofs
