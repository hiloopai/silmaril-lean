module

public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Subtyping.Defs
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Spawn.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaTag.Thms

/-!
New Silmaril proofs relating Neel Krishnaswami's two sequential subtyping
judgments. See the public subtyping header for the source revisions.
-/

public section

namespace SSA.Ref.Proofs.Subtyping

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {L M : LTyR I Γ l}

theorem complete (h : L.SubRev M) : SubDRev L M := by
  induction L with
  | arr A P φ =>
    cases M with
    | arr _ Q ψ =>
      by_cases hs : ∃ γ, (Q.sat γ).Nonempty
      · obtain ⟨⟨γ, a⟩, ha⟩ := hs
        exact .arr (fun ⟨δ, b⟩ => h.1 δ b) (h.2 γ a ha)
      · exact .bot (fun γ w hw => (hs ⟨γ, w, hw⟩).elim)
  | prod L R ihL ihR =>
    cases M with
    | prod L' R' =>
      exact .prod
        (ihL ⟨fun γ a => h.1 γ (.inl a), fun γ a => h.2 γ (.inl a)⟩)
        (ihR ⟨fun γ b => h.1 γ (.inr b), fun γ b => h.2 γ (.inr b)⟩)
  | top =>
    cases M
    exact .top

theorem subD_toRevised (h : SubD L M) : SubDRev L M := by
  induction h with
  | arr hP hφ => exact .arr hP hφ
  | prod _ _ ihL ihR => exact .prod ihL ihR
  | top => exact .top

theorem subD_toPinned (h : SubDRev L M) (hs : M.ArrowsSatisfiable) : SubD L M := by
  induction h with
  | arr hP hφ => exact .arr hP hφ
  | bot hQ =>
    obtain ⟨γ, w, hw⟩ := hs
    exact (hQ γ hw).elim
  | prod _ _ ihL ihR => exact .prod (ihL hs.1) (ihR hs.2)
  | top => exact .top

variable {Sg : Specs I} {𝓔 : EffAlg I}

theorem der_toRevised {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : DerRev Sg 𝓔 j := by
  induction h <;> rule_by_tag SSA.Ref.DerRev <;> first | assumption | exact subD_toRevised ‹_›

theorem derS_toRevised {s : STm I Γ l} {P : Assn I Γ} (h : DerS Sg 𝓔 L s P) :
    DerSRev Sg 𝓔 L s P := by
  induction h with
  | lift hd ht => exact .lift (der_toRevised hd) ht
  | narrow _ hL ih => exact .narrow ih (subD_toRevised hL)
  | _ => rule_by_tag SSA.Ref.DerSRev <;> assumption

end SSA.Ref.Proofs.Subtyping
