module

public import Silmaril.SSA.RoundNames.Guard.Defs
import Silmaril.SSA.RoundNames.Access.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms

namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] {S : ActSig}
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)}

open Relation

variable {σ : Cfg 𝔸 S (Heap 𝔸) Fml X} {a b : 𝔸} {T U : Tbl 𝔸 (Heap 𝔸) Fml}
  {g r g' : Part 𝔸 (Heap 𝔸) Fml}

private theorem acquired_keys (h : TAct sem T g (.acquire b r) U g') :
    g'.2.2.1.dom = g.2.2.1.dom ∪ r.2.2.1.dom := by
  obtain ⟨_, _, _, _, orig, _, flip, take, _⟩ := h.acquire_inv
  rw [FMap.join_dom take.2.2.1, FMap.join_dom flip.2.2.1, FMap.join_dom orig.2.2.1]
  rfl

/-- Previously opened guards may recur on a graph walk. Their keys
are already available, so they need not be acquired twice. -/
private theorem open_route (walk : ReflTransGen (Guards T) b a)
    (fit : Fits sem σ g) (root : b ∈ g.2.2.1.dom)
    (ready : ∀ i j, Guards T i j → Guards σ.toTbl i j ∨ j ∈ g.2.2.1.dom) :
    LockPath sem a σ.toTbl g := by
  induction walk using ReflTransGen.head_induction_on generalizing σ g with
  | refl => exact .here root
  | @head b c edge rest ih =>
    by_cases eq : b = a
    · exact .here (eq ▸ root)
    rcases ready b c edge with ⟨Q, p, atB, next⟩ | haveKey
    · obtain ⟨g', act⟩ := can_acquire fit atB root
      have keys := acquired_keys act
      have fit' := act.fitsAt_env trivial fit.choose_spec
      apply LockPath.under eq act
      apply ih fit' (keys.symm ▸ Finset.mem_union_right _ next)
      intro i j ij
      rcases ready _ _ ij with ⟨R, q, atI, shared⟩ | old
      · by_cases same : i = b
        · subst i
          have e := Option.some.inj (atI.symm.trans atB)
          have h : q = p := LockE.free.inj (congrArg Prod.snd e)
          subst q
          exact .inr (keys.symm ▸ Finset.mem_union_right _ shared)
        · exact .inl ⟨R, q, (FMap.val_insert_of_ne _ same _).trans atI, shared⟩
      · exact .inr (keys.symm ▸ Finset.mem_union_left _ old)
    · exact ih fit haveKey ready

private theorem extract_route (path : LockPath sem a T g) :
    ∃ b ∈ g.2.2.1.dom, ReflTransGen (Guards T) b a := by
  induction path with
  | here share => exact ⟨a, share, .refl⟩
  | @under T g b r U g' _ act _ ih =>
    obtain ⟨cl, _, _, _, _, free, _, _, eq⟩ := act.acquire_inv
    obtain ⟨c, share, rest⟩ := ih
    have sub : Guards U ≤ Guards T := by
      rintro i j ⟨R, p, place, has⟩
      rw [eq] at place
      by_cases same : i = b
      · simp [Tbl.lkIns, same] at place
      · exact ⟨R, p, (FMap.val_insert_of_ne _ same _).symm.trans place, has⟩
    have walk := ReflTransGen.mono sub _ _ rest
    rw [acquired_keys act, Finset.mem_union] at share
    rcases share with old | received
    · exact ⟨c, old, walk⟩
    · exact ⟨b, acquire_requires act, .head ⟨cl.fml, r, free, received⟩ walk⟩

/-- Exact graph test for reversible access to a share. Cycles need no
special condition. A starting share is essential. -/
public theorem lockPath_iff (fit : Fits sem σ g) :
    LockPath sem a σ.toTbl g ↔
      ∃ b ∈ g.2.2.1.dom, Relation.ReflTransGen (Guards σ.toTbl) b a := by
  refine ⟨extract_route, ?_⟩
  rintro ⟨b, root, walk⟩
  exact open_route walk fit root (fun _ _ h => .inl h)

end SSA.Pool.RoundNames.Proofs
