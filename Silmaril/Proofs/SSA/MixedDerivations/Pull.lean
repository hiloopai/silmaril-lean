module

public import Silmaril.SSA.MixedSafety.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open _root_.SSA SSA.RAV SSA.Nom Silmaril.SSA.MixedSafety

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {M L : Type} [NomSepAlg 𝔸 M] [Nominal 𝔸 L] (f : ActSig.Hom 𝔸 S T) {E : XFam 𝔸 T M L}

/-- Permutations commute with both directions of a signature map. -/
theorem pull_equiv (h : E.Equiv) : (pullFamily f E).Equiv := by
  intro k C he π v D V p K hx
  obtain ⟨C', he', rfl⟩ := Option.map_eq_some_iff.mp he
  have hx' := h (f.kind k) C' he' π hx
  rw [← f.arg_smul] at hx'
  exact C'.mono (fun _ _ b _ hb => by rwa [f.ret_smul] at hb) hx'

theorem pull_names (h : E.Names) : (pullFamily f E).Names := by
  intro k C he v D V p K hv hV hp hx
  obtain ⟨C', he', rfl⟩ := Option.map_eq_some_iff.mp he
  exact h _ _ he' ((supp_map_subset (f.arg k) (fun π => f.arg_smul π k) v).trans hv) hV hp hx

/-- Neither the forward argument map nor the backward reply map
introduces names. No injectivity is needed to forget names. -/
theorem pull_forget (h : E.Forget) : (pullFamily f E).Forget := by
  intro k C he v D s V p K hv hV hp hK hx
  obtain ⟨C', he', rfl⟩ := Option.map_eq_some_iff.mp he
  have hv' := (supp_map_subset (f.arg k) (fun π => f.arg_smul π k) v).trans hv
  have hk' : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) →
      ∀ D₁ V₁ b p₁, K D₁ V₁ (f.ret k b) p₁ →
      K (D₁.map π.toEmbedding) (π • V₁) (f.ret k (π • b)) (π • p₁) := by
    intro π hπ d u b t he
    rw [f.ret_smul]
    exact hK π hπ d u _ t he
  refine C'.mono ?_ (h _ _ he' hv' hV hp hk' hx)
  rintro _ _ b _ ⟨hd, hb, hr⟩
  exact ⟨hd, (supp_map_subset (f.ret k) (fun π => f.ret_smul π k) b).trans hb, hr⟩

theorem restrict_grows {N : Machine 𝔸 (T.withView 𝔸) M} (hb : f.RetBij)
    (hg : ViewGrows N) : ViewGrows (N.restrict f.withView) := by
  intro k v V m B b V' m' hs
  obtain ⟨b', rfl⟩ := (hb k).2 b
  exact hg (f.kind k) (f.arg k v) V m B b' V' m'
    ((Machine.restrict_actStep (f := f.withView) hb.withView (a := ⟨k, (v, V)⟩) (b' := (b', V'))).mp hs)

end Silmaril.Proofs.SSA.MixedDerivations
