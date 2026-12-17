module

public import Silmaril.SSA.SignatureRestriction.RA.Overlay.Thms
public import Silmaril.SSA.SignatureRestriction.RA.Consequences.Thms
public import Silmaril.SSA.SignatureRestriction.RA.Safety.Thms

import Silmaril.Proofs.SSA.SignatureRestriction.RA.Composition

/-! The machine, currency and action clauses under two changes of signature. -/

public section

namespace SSA.SignatureRestriction.Viewed

open Nom RAV

variable {𝔸 W Mem F : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 F] {S U T : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {L : Machine 𝔸 S W} {M : Machine 𝔸 U W} {N : Machine 𝔸 T W}
  {f : ActSig.Hom 𝔸 S U} {g : ActSig.Hom 𝔸 U T}

theorem overlay_id (R : Over L Mem) :
    overlay identityReplies R (SignatureRestriction.restrict_id L).symm = R :=
  Proofs.overlay_id R

/-- Literal equality of overlays on the same source machine, even for contractions. -/
theorem overlay_comp (hf : f.RetBij) (hg : g.RetBij) (R : Over N Mem)
    (e : L = M.restrict f) (d : M = N.restrict g) :
    overlay hf (overlay hg R d) e = overlay (composeReplies hf hg) R
      (e.trans ((congrArg (fun m => m.restrict f) d).trans (SignatureRestriction.restrict_comp N).symm)) :=
  Proofs.overlay_comp hf hg R e d

theorem clauses_id (E : XFam 𝔸 S Mem F) : XFam.comap (identity 𝔸 S) E = E :=
  Proofs.clauses_id E

theorem clauses_comp (f : ActSig.Hom 𝔸 S U) (g : ActSig.Hom 𝔸 U T) (E : XFam 𝔸 T Mem F) :
    XFam.comap (compose f g) E = XFam.comap f (XFam.comap g E) :=
  Proofs.clauses_comp f g E

/-- The reply-name hypothesis is inherited down a chain of restrictions. -/
theorem recordsReply_comap (hf : f.RetBij) {k : S.Kind} {C : XCl 𝔸 U Mem F (f.kind k)}
    (h : RecordsReply C) : RecordsReply (XCl.comap f k C) :=
  Proofs.recordsReply_comap hf h

end SSA.SignatureRestriction.Viewed
