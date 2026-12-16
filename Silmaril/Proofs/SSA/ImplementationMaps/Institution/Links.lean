module

public import Silmaril.SSA.ImplementationMaps.Institution.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Institution.Refined

/-! Satisfaction for all sentences, including compound separation formulas. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open CategoryTheory Silmaril.SSA.SeparationInstitution

private theorem sat {G W X K M N : Type} [SepAlg W]
    (U : Native.Meaning G W X M) (V : Native.Meaning G W X N) (a : K → M) (b : K → N)
    (h : ∀ g r p q, U g (a r) p q ↔ V g (b r) p q) (g : Discrete G)
    (s : Sentence (Native.signature G W X K)) :
    (Native.room V (Native.native G W X N)).Sat g (s.map (Native.translate b)) ↔
      (Native.room U (Native.codeLink a)).Sat g s := by
  refine (Native.linked_satisfaction V (Native.toNative b) g s).trans ?_
  cases s with
  | entails _ => rfl
  | triple _ _ t _ =>
    cases t with
    | name r => exact (h g.as r _ _).symm
    | const k => exact k.elim
    | app b _ _ => exact b.elim

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hp : Progress F) {m : Mode} (hu : m = .tot → Unblocked F)

include he hi hw hp hu

theorem region_sat (ε : Fx) (φ : I.lab l → Fx) (g : Discrete (I.env Γ))
    (s : Sentence (Native.signature (I.env Γ) W (I.lab l) (SeqTerm I Γ l .reg))) :
    (Native.room (Native.Refined.regions (I := I) m ε φ) (Native.native _ _ _ _)).Sat
      g (s.map (Native.translate (image F))) ↔
      (Native.room (Native.Refined.regions (I := reduct F keep) m ε φ)
        (Native.codeLink (source F keep))).Sat g s := by
  apply sat
  intro γ r P Q
  exact region_point keep he hi hw hp hu r.property γ P (Native.post Q) ε φ

theorem label_sat (ε : I.lab k → Fx) (φ : I.lab l → Fx) (g : Discrete (I.env Γ × I.lab k))
    (s : Sentence (Native.signature (I.env Γ × I.lab k) W (I.lab l) (SeqTerm I Γ l (.lab k)))) :
    (Native.room (Native.Refined.labels (I := I) m ε φ) (Native.native _ _ _ _)).Sat
      g (s.map (Native.translate (image F))) ↔
      (Native.room (Native.Refined.labels (I := reduct F keep) m ε φ)
        (Native.codeLink (source F keep))).Sat g s := by
  apply sat
  intro γ t P Q
  exact label_point keep he hi hw hp hu t.property γ.1 γ.2 P (Native.post Q) (ε γ.2) φ

end SSA.Ref.ImplementationMaps.Proofs
