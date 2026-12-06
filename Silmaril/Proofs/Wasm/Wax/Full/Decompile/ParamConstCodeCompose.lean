module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstEncCodesThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeSectionThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstCodeCompose

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constI32_codes_section_eq (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encVec encCode (constI32 b).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) := by
  obtain ⟨body, hbody, hcodes⟩ := constI32_encCodes_eq b
  obtain ⟨body', hbody', hsection⟩ := constI32_codeSection_eq b
  have heq : body' = body := by
    apply Except.ok.inj
    exact hbody'.symm.trans hbody
  subst body'
  exact ⟨body, hbody, hcodes, hsection⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstCodeCompose
