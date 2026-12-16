module

import Silmaril.SSA.AddressSimulation.Thms

/-! Public client of the derivation of M9 for a loop with a location
parameter and no decreasing variant. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.AddressSimulation.Client

open ResetSimulation Ref SSA.Std RuleCorrespondence Silmaril.SSA.FixIgnores BaseStructure

private abbrev loc : sig.Ty := .base .loc
private noncomputable abbrev cell : Assn (model ℕ) [loc] := ptAny (.var .z)
private noncomputable abbrev M := inv .emp cell
private noncomputable abbrev loop : RTm (model ℕ) [] (.arr loc) (.lab (.arr loc)) :=
  .fix .stoup (.snd .stoup)

-- An actual proof in the base calculus, using the validated heap schemas.
private theorem reset : Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
    (.eqLab M loop (hv cell loop) M) :=
  silent_address (.var .z) .emp (K := M) (.stoup (by decide))

example : EqLab M loop (hv cell loop) M := base_sound reset

-- Use unrestricted derivations of the handler and the reset endpoint.
-- The location argument prevents using the name-free theorem.
example (s : RTm (model ℕ) [] (.arr loc) (.lab (.arr loc)))
    (hs : Der (baseSpecs ℕ) (HeapTypicality.effects ℕ) (.lab .part M s M))
    (hr : Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.lab .part M (hv cell (.fix s (.snd .stoup))) M)) :
    Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab M (.fix s (.snd .stoup)) (hv cell (.fix s (.snd .stoup))) M) := by
  have t : On (baseSpecs ℕ) (HeapTypicality.effects ℕ) WithoutReplaceInv
      (.lab .part (.prod M M) .stoup (.prod M M)) := .stoup (by decide)
  have q : Silmaril.SSA.FixIgnores.Precise cell := Cell.cell_precise (.var .z)
  have u := reset_insert (heapSubst ℕ) q (On.snd (by decide) t)
  have v := On.snd (by decide) (On.pair (by decide) (On.fst (by decide) t) u)
  exact address_endpoints (.var .z) hs Der.stoup.snd (toDer v)
    (toDer (reset_insert (heapSubst ℕ) q v)) hr (silent_square (.var .z) .emp M)

-- Check a live input and the behavior of the original loop.
example : Heap.single 0 (.name 1) ∈ M.at .unit 0 := by
  refine ⟨SepAlg.emp, _, rfl, ⟨.name 1, ?_⟩, SepAlg.join_comm (SepAlg.join_emp _)⟩
  simp only [Model.val]
  rfl

example (w : Heap ℕ) : (model ℕ).M.Diverges (loop.den .unit 0) w := by
  rw [show loop.den .unit 0 = ⊥ from silent_bottom _ _ _]
  exact Machine.diverges_bot _

end SSA.AddressSimulation.Client
