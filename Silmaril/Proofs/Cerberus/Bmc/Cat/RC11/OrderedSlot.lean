module

public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Defs
import Silmaril.Cerberus.Bmc.Cat.RC11.Thms

public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

variable {n : Nat} {η : Env n} {r w : Fin n}

theorem latestProof (h : ReadChecks η) (slot : OrderedSlot η) (read : ReadSources η r)
    (rf : η.rel .rf w r = true) : LatestWrite η r w := by
  obtain ⟨aw, ww⟩ := read.writeSource rf
  have different : w ≠ r := by
    intro eq
    subst w
    rw [slot.disjoint read.active read.read] at ww
    contradiction
  have prior : w < r := by
    rcases (show w < r ∨ w = r ∨ r < w by omega) with before | eq | after
    · exact before
    · exact (different eq).elim
    · exact (h.noFutureRfSb read.active aw (slot.order read.active aw after) rf).elim
  refine ⟨aw,ww,prior,?_⟩
  intro j active write later before
  have co := slot.coTotal aw active ww write (by omega)
  rcases co with forward | backward
  · exact h.noStaleRfSb aw active read.active ww write read.read (slot.order active read.active before)
      rf forward (by omega)
  · exact h.noBackwardCoSb aw active ww write (slot.order aw active later) backward

theorem latestUniqueProof {j : Fin n} (a : LatestWrite η r w) (b : LatestWrite η r j) : w = j := by
  rcases (show w < j ∨ w = j ∨ j < w by omega) with earlier | eq | later
  · exact (a.noIntervening b.active b.write earlier b.prior).elim
  · exact eq
  · exact (b.noIntervening a.active a.write later a.prior).elim

theorem rfIffProof (h : ReadChecks η) (slot : OrderedSlot η) (read : ReadSources η r) :
    η.rel .rf w r = true ↔ LatestWrite η r w := by
  refine ⟨latestProof h slot read,?_⟩
  intro hw
  obtain ⟨j,rf⟩ := read.existsSource
  have eq := latestUniqueProof (latestProof h slot read rf) hw
  exact eq ▸ rf

end Silmaril.Cerberus.Bmc.Cat.RC11
