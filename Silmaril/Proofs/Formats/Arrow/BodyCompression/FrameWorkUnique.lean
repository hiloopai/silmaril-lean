module

public import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Defs

public section

/-! The framed block-header chain and the plan charge are determined by the
bytes: both are relational, and both have at most one result. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWorkUnique

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame

/-- The bytes determine their framed block-header chain. -/
theorem headerChain_unique {header : Header} :
    ∀ {bytes : List UInt8} {blocks blocks' : List BlockHeader},
      HeaderChain header bytes blocks → HeaderChain header bytes blocks' → blocks = blocks'
  | _, _, _, .last isLast _ _, .last _ _ _ => rfl
  | _, _, _, .last isLast _ _, .next notLast _ _ _ => by rw [isLast] at notLast; cases notLast
  | _, _, _, .next notLast _ _ _, .last isLast _ _ => by rw [isLast] at notLast; cases notLast
  | _, _, _, .next _ _ _ rest, .next _ _ _ rest' => by rw [headerChain_unique rest rest']

/-- The plans and the starting work determine the plan charge. -/
theorem plansCharge_unique {limits : BodyCompression.Limits} {body : KBytes} :
    ∀ {plans : List BufferPlan} {work final final' : Internal.FrameWork},
      PlansCharge limits body plans work final → PlansCharge limits body plans work final' →
      final = final'
  | _, _, _, _, .nil _, .nil _ => rfl
  | _, _, _, _, .other _ rest, .other _ rest' => plansCharge_unique rest rest'
  | _, _, _, _, .other other _, .frame encoding _ _ _ _ => absurd encoding (other _)
  | _, _, _, _, .frame encoding _ _ _ _, .other other _ => absurd encoding (other _)
  | _, _, _, _, .frame encoding payloadEq parsed chain rest,
      .frame encoding' payloadEq' parsed' chain' rest' => by
    rw [encoding] at encoding'
    cases encoding'
    rw [payloadEq] at payloadEq'
    cases List.append_cancel_left payloadEq'
    rw [parsed] at parsed'
    cases parsed'
    cases headerChain_unique chain chain'
    exact plansCharge_unique rest rest'

end Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWorkUnique
