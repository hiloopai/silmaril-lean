module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Groups.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Parse.Infix.Groups.Tests

def tok (t : Token) (i : Nat) : LToken := ⟨t,⟨i,i+1⟩⟩
def num (s : String) (i : Nat) : Instr Loc := .ofDesc (.int s) ⟨i,i+1⟩

def both : Array LToken := #[tok .lparen 0, tok (.int "1") 1, tok .lt 2, tok (.int "2") 3,
  tok .rparen 4, ⟨.equalequal,⟨5,7⟩⟩, tok .lparen 7, tok (.int "3") 8, tok .lt 9,
  tok (.int "4") 10, tok .rparen 11, ⟨.eof,⟨12,12⟩⟩]

/-- `(1<2)==(3<4)` is legal. Inner locations exclude both pairs of parentheses. -/
theorem grouped_comparisons : (expr both (64*(both.size+1)) 0 false).run 0 = .ok
    ((.ofDesc (.binOp ⟨.eq,⟨5,7⟩⟩
      (.ofDesc (.binOp ⟨.lt none,⟨2,3⟩⟩ (num "1" 1) (num "2" 3)) ⟨1,4⟩)
      (.ofDesc (.binOp ⟨.lt none,⟨9,10⟩⟩ (num "3" 8) (num "4" 10)) ⟨8,11⟩)) ⟨0,12⟩,.plain),11) := by
  have a := Grouped.int (ts := both) (i := 1) rfl
  have b := Grouped.int (ts := both) (i := 3) rfl
  have c := Grouped.int (ts := both) (i := 7) rfl
  have d := Grouped.int (ts := both) (i := 9) rfl
  have ab := Grouped.bin a rfl .lt b (by decide) (by decide) (by decide)
  have cd := Grouped.bin c rfl .lt d (by decide) (by decide) (by decide)
  have left := Grouped.par (i := 0) rfl ab rfl
  have right := Grouped.par (i := 6) rfl cd rfl
  exact complete (Grouped.bin left rfl .eq right (by decide) (by decide) (by decide)) rfl .eof

def nested : Array LToken := #[tok .semi 0, tok (.int "1") 1, tok .star 2, tok .lparen 3,
  tok .lparen 4, tok (.int "2") 5, tok .plus 6, tok (.int "3") 7, tok .rparen 8,
  tok .rparen 9, tok .semi 10]

/-- `;1*((2+3));`: change precedence, retain the inner span, stop before `;`. -/
theorem override : (expr nested (64*(nested.size+1)) 0 false).run 1 = .ok
    ((.ofDesc (.binOp ⟨.mul,⟨2,3⟩⟩ (num "1" 1)
      (.ofDesc (.binOp ⟨.add,⟨6,7⟩⟩ (num "2" 5) (num "3" 7)) ⟨5,8⟩)) ⟨1,10⟩,.plain),10) := by
  have a := Grouped.int (ts := nested) (i := 1) rfl
  have b := Grouped.int (ts := nested) (i := 5) rfl
  have c := Grouped.int (ts := nested) (i := 7) rfl
  have bc := Grouped.bin b rfl .add c (by decide) (by decide) (by decide)
  have inner := Grouped.par (i := 4) rfl bc rfl
  have outer := Grouped.par (i := 3) rfl inner rfl
  exact complete (Grouped.bin a rfl .mul outer (by decide) (by decide) (by decide)) rfl .semi

def bad : Array LToken := #[tok (.int "1") 0, tok .plus 1, tok .lparen 2, tok (.int "2") 3,
  tok .lt 4, tok (.int "3") 5, ⟨.equalequal,⟨6,8⟩⟩, tok (.int "4") 8, tok .rparen 9,
  ⟨.eof,⟨10,10⟩⟩]

/-- `1+(2<3==4)`: grouping the entire chain does not legalize it. -/
theorem inner_chain : (expr bad (64*(bad.size+1)) 0 false).run 0 = .error (chainError ⟨6,8⟩) := by
  have a := Grouped.int (ts := bad) (i := 0) rfl
  have b := Grouped.int (ts := bad) (i := 3) rfl
  have c := Grouped.int (ts := bad) (i := 5) rfl
  have err := Fault.chain b (by decide) rfl .lt c (by decide) rfl .eq
  have par := Fault.par (i := 2) rfl err
  exact reject (.bin a rfl .add par (by decide) (by decide) (by decide))

def unclosed (t : Token) (l : Loc) : Array LToken := #[tok .lparen 0, tok (.ident "x") 1, ⟨t,l⟩]

theorem wrong_close : (expr (unclosed .rbracket ⟨2,3⟩) (64*(3+1)) 0 false).run 0 =
    .error ⟨⟨2,3⟩,"Expecting ')', ':' or ','."⟩ := by
  have x := Grouped.name (ts := unclosed .rbracket ⟨2,3⟩) (i := 1) rfl
  exact reject (.mismatch (i := 0) rfl x rfl .rbracket (by decide) (by decide))

theorem missing_close : (expr (unclosed .eof ⟨2,2⟩) (64*(3+1)) 0 false).run 0 =
    .error ⟨⟨2,2⟩,"Expecting ')', ':' or ','."⟩ := by
  have x := Grouped.name (ts := unclosed .eof ⟨2,2⟩) (i := 1) rfl
  exact reject (.mismatch (i := 0) rfl x rfl .eof (by decide) (by decide))

end Silmaril.Wasm.Wax.Full.Parse.Infix.Groups.Tests
