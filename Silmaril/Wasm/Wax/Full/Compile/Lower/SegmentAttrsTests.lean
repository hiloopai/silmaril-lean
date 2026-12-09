module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Attributes on data and element segments: regressions

Issue #8272: `wax` v0.3.0 accepts no annotation on a `data` or `elem` field
(`check_attributes`), and `wax-full-lean` used to accept and ignore them. These tests run
the public pipeline (`Pipeline.compile`, source to binary) on each case. Each expectation
is the reference's own outcome: the release binary `wax-linux-x86_64` (SHA-256
`b30db250…7c9ed`), run as `wax p.wax -f wasm -o out [-D a=…]`, either accepts or prints
the first diagnostic quoted here. The cases cover:
* unannotated segments, active and passive (accepted, unchanged);
* every known attribute, unguarded, with a valid value (`The X annotation is not allowed
  here.`) and with a malformed one (the value error comes first);
* unknown attributes, with and without a value;
* guarded attributes (`if(a)`), known and unknown: the attribute's error is printed, not
  the guard's or the refusal to emit an open conditional;
* two attributes in either order (the first decides);
* a segment inside a `#[if(a)]` field group;
* each case with no `-D`, with `-D a=true` and with `-D a=false`.

`SegmentAttrs.segmentAttrError?` is also checked directly. The messages are the attribute
diagnostics of the segment; their order against other module errors is covered in the last
section, with one known difference.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.SegmentAttrsTests

meta section

open Pipeline

/-- `none` when the pipeline accepts, else the message of its error. -/
def outcome (defines : List (String × CondValue)) (src : String) : Option String :=
  match compile { defines } src.toUTF8 with
  | .ok _ => none
  | .error e => some e.message

/-! ## The rule -/

def l : Loc := ⟨0, 0⟩
def at_ (name : String) (value : Option (Instr Loc) := none) : Attribute :=
  { name, value, guard := none, span := l }
def str (s : String) : Instr Loc := .mk (.string none s.toUTF8.toList) l {}
def num (s : String) : Instr Loc := .mk (.int s) l {}

#guard SegmentAttrs.segmentAttrError? [] == none
#guard SegmentAttrs.segmentAttrError? [at_ "export"] == some "The export annotation is not allowed here."
#guard SegmentAttrs.segmentAttrError? [at_ "export" (some (num "1"))] ==
  some "The export annotation expects a string."
#guard SegmentAttrs.segmentAttrError? [at_ "priority" (some (num "4294967296"))] ==
  some "The priority annotation expects an integer in the u32 range."
#guard SegmentAttrs.segmentAttrError? [at_ "priority" (some (num "4294967295"))] ==
  some "The priority annotation is not allowed here."
#guard SegmentAttrs.segmentAttrError? [at_ "module" (some (str "m"))] ==
  some "The module annotation is not allowed here."
#guard SegmentAttrs.segmentAttrError? [at_ "foo" (some (num "1")), at_ "export"] ==
  some "Unknown annotation 'foo'."
#guard SegmentAttrs.segmentAttrError? [at_ "export", at_ "foo"] ==
  some "The export annotation is not allowed here."

/-! ## The reference's outcomes, through the pipeline -/

def src_cond_group_data_plain : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[if(a)] { data d @ m[0] = \"ab\"; }\n"
def src_cond_group_data_unknown : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[if(a)] { #[foo] data d @ m[0] = \"ab\"; }\n"
def src_data_export : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export] data d @ m[0] = \"ab\";\n"
def src_data_export_if : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export = \"x\", if(a)] data d @ m[0] = \"ab\";\n"
def src_data_export_int : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export = 1] data d @ m[0] = \"ab\";\n"
def src_data_export_str : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export = \"x\"] data d @ m[0] = \"ab\";\n"
def src_data_feature : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[feature = \"x\"] data d @ m[0] = \"ab\";\n"
def src_data_import : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[import = \"x\"] data d @ m[0] = \"ab\";\n"
def src_data_module : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[module = \"x\"] data d @ m[0] = \"ab\";\n"
def src_data_module_int : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[module = 1] data d @ m[0] = \"ab\";\n"
def src_data_optimization : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[optimization = 1] data d @ m[0] = \"ab\";\n"
def src_data_passive_export : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export] data d = \"ab\";\n"
def src_data_passive_plain : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\ndata d = \"ab\";\n"
def src_data_plain : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\ndata d @ m[0] = \"ab\";\n"
def src_data_priority : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[priority = 1] data d @ m[0] = \"ab\";\n"
def src_data_priority_if : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[priority = 1, if(a)] data d @ m[0] = \"ab\";\n"
def src_data_priority_str : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[priority = \"x\"] data d @ m[0] = \"ab\";\n"
def src_data_run_once : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[run_once] data d @ m[0] = \"ab\";\n"
def src_data_run_once_val : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[run_once = 1] data d @ m[0] = \"ab\";\n"
def src_data_start : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[start] data d @ m[0] = \"ab\";\n"
def src_data_start_if : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[start, if(a)] data d @ m[0] = \"ab\";\n"
def src_data_start_val : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[start = 1] data d @ m[0] = \"ab\";\n"
def src_data_two_export_first : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export] #[foo] data d @ m[0] = \"ab\";\n"
def src_data_two_unknown_first : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[foo] #[export] data d @ m[0] = \"ab\";\n"
def src_data_unknown : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[foo] data d @ m[0] = \"ab\";\n"
def src_data_unknown_if : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[foo, if(a)] data d @ m[0] = \"ab\";\n"
def src_data_unknown_val : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[foo = 1] data d @ m[0] = \"ab\";\n"
def src_elem_export : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export] elem e: &?func @ t[0] = [f];\n"
def src_elem_export_if : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export = \"x\", if(a)] elem e: &?func @ t[0] = [f];\n"
def src_elem_export_int : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[export = 1] elem e: &?func @ t[0] = [f];\n"
def src_elem_passive_plain : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\nelem e: &?func = [f];\n"
def src_elem_plain : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\nelem e: &?func @ t[0] = [f];\n"
def src_elem_priority_if : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[priority = 1, if(a)] elem e: &?func @ t[0] = [f];\n"
def src_elem_start : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[start] elem e: &?func = [f];\n"
def src_elem_unknown : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[foo] elem e: &?func @ t[0] = [f];\n"
def src_elem_unknown_if : String := "memory m: i32 [1];\ntable t: &?func [1];\nfn f() {}\n#[foo, if(a)] elem e: &?func @ t[0] = [f];\n"

#guard outcome [] src_cond_group_data_plain == some "Conditional annotations cannot be emitted to the WebAssembly binary format."
#guard outcome [] src_cond_group_data_unknown == some "Unknown annotation 'foo'."
#guard outcome [] src_data_export == some "The export annotation is not allowed here."
#guard outcome [] src_data_export_if == some "The export annotation is not allowed here."
#guard outcome [] src_data_export_int == some "The export annotation expects a string."
#guard outcome [] src_data_export_str == some "The export annotation is not allowed here."
#guard outcome [] src_data_feature == some "The feature annotation is not allowed here."
#guard outcome [] src_data_import == some "The import annotation is not allowed here."
#guard outcome [] src_data_module == some "The module annotation is not allowed here."
#guard outcome [] src_data_module_int == some "The module annotation expects a string."
#guard outcome [] src_data_optimization == some "The optimization annotation is not allowed here."
#guard outcome [] src_data_passive_export == some "The export annotation is not allowed here."
#guard outcome [] src_data_passive_plain == none
#guard outcome [] src_data_plain == none
#guard outcome [] src_data_priority == some "The priority annotation is not allowed here."
#guard outcome [] src_data_priority_if == some "The priority annotation is not allowed here."
#guard outcome [] src_data_priority_str == some "The priority annotation expects an integer in the u32 range."
#guard outcome [] src_data_run_once == some "The run_once annotation is not allowed here."
#guard outcome [] src_data_run_once_val == some "The run_once annotation expects no value."
#guard outcome [] src_data_start == some "The start annotation is not allowed here."
#guard outcome [] src_data_start_if == some "The start annotation is not allowed here."
#guard outcome [] src_data_start_val == some "The start annotation expects no value."
#guard outcome [] src_data_two_export_first == some "The export annotation is not allowed here."
#guard outcome [] src_data_two_unknown_first == some "Unknown annotation 'foo'."
#guard outcome [] src_data_unknown == some "Unknown annotation 'foo'."
#guard outcome [] src_data_unknown_if == some "Unknown annotation 'foo'."
#guard outcome [] src_data_unknown_val == some "Unknown annotation 'foo'."
#guard outcome [] src_elem_export == some "The export annotation is not allowed here."
#guard outcome [] src_elem_export_if == some "The export annotation is not allowed here."
#guard outcome [] src_elem_export_int == some "The export annotation expects a string."
#guard outcome [] src_elem_passive_plain == none
#guard outcome [] src_elem_plain == none
#guard outcome [] src_elem_priority_if == some "The priority annotation is not allowed here."
#guard outcome [] src_elem_start == some "The start annotation is not allowed here."
#guard outcome [] src_elem_unknown == some "Unknown annotation 'foo'."
#guard outcome [] src_elem_unknown_if == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool true)] src_cond_group_data_plain == none
#guard outcome [("a", .bool true)] src_cond_group_data_unknown == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool true)] src_data_export == some "The export annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_export_if == some "The export annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_export_int == some "The export annotation expects a string."
#guard outcome [("a", .bool true)] src_data_export_str == some "The export annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_feature == some "The feature annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_import == some "The import annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_module == some "The module annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_module_int == some "The module annotation expects a string."
#guard outcome [("a", .bool true)] src_data_optimization == some "The optimization annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_passive_export == some "The export annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_passive_plain == none
#guard outcome [("a", .bool true)] src_data_plain == none
#guard outcome [("a", .bool true)] src_data_priority == some "The priority annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_priority_if == some "The priority annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_priority_str == some "The priority annotation expects an integer in the u32 range."
#guard outcome [("a", .bool true)] src_data_run_once == some "The run_once annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_run_once_val == some "The run_once annotation expects no value."
#guard outcome [("a", .bool true)] src_data_start == some "The start annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_start_if == some "The start annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_start_val == some "The start annotation expects no value."
#guard outcome [("a", .bool true)] src_data_two_export_first == some "The export annotation is not allowed here."
#guard outcome [("a", .bool true)] src_data_two_unknown_first == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool true)] src_data_unknown == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool true)] src_data_unknown_if == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool true)] src_data_unknown_val == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool true)] src_elem_export == some "The export annotation is not allowed here."
#guard outcome [("a", .bool true)] src_elem_export_if == some "The export annotation is not allowed here."
#guard outcome [("a", .bool true)] src_elem_export_int == some "The export annotation expects a string."
#guard outcome [("a", .bool true)] src_elem_passive_plain == none
#guard outcome [("a", .bool true)] src_elem_plain == none
#guard outcome [("a", .bool true)] src_elem_priority_if == some "The priority annotation is not allowed here."
#guard outcome [("a", .bool true)] src_elem_start == some "The start annotation is not allowed here."
#guard outcome [("a", .bool true)] src_elem_unknown == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool true)] src_elem_unknown_if == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool false)] src_cond_group_data_plain == none
#guard outcome [("a", .bool false)] src_cond_group_data_unknown == none
#guard outcome [("a", .bool false)] src_data_export == some "The export annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_export_if == some "The export annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_export_int == some "The export annotation expects a string."
#guard outcome [("a", .bool false)] src_data_export_str == some "The export annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_feature == some "The feature annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_import == some "The import annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_module == some "The module annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_module_int == some "The module annotation expects a string."
#guard outcome [("a", .bool false)] src_data_optimization == some "The optimization annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_passive_export == some "The export annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_passive_plain == none
#guard outcome [("a", .bool false)] src_data_plain == none
#guard outcome [("a", .bool false)] src_data_priority == some "The priority annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_priority_if == some "The priority annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_priority_str == some "The priority annotation expects an integer in the u32 range."
#guard outcome [("a", .bool false)] src_data_run_once == some "The run_once annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_run_once_val == some "The run_once annotation expects no value."
#guard outcome [("a", .bool false)] src_data_start == some "The start annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_start_if == some "The start annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_start_val == some "The start annotation expects no value."
#guard outcome [("a", .bool false)] src_data_two_export_first == some "The export annotation is not allowed here."
#guard outcome [("a", .bool false)] src_data_two_unknown_first == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool false)] src_data_unknown == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool false)] src_data_unknown_if == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool false)] src_data_unknown_val == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool false)] src_elem_export == some "The export annotation is not allowed here."
#guard outcome [("a", .bool false)] src_elem_export_if == some "The export annotation is not allowed here."
#guard outcome [("a", .bool false)] src_elem_export_int == some "The export annotation expects a string."
#guard outcome [("a", .bool false)] src_elem_passive_plain == none
#guard outcome [("a", .bool false)] src_elem_plain == none
#guard outcome [("a", .bool false)] src_elem_priority_if == some "The priority annotation is not allowed here."
#guard outcome [("a", .bool false)] src_elem_start == some "The start annotation is not allowed here."
#guard outcome [("a", .bool false)] src_elem_unknown == some "Unknown annotation 'foo'."
#guard outcome [("a", .bool false)] src_elem_unknown_if == some "Unknown annotation 'foo'."

/-! ## Value boundaries and competing errors

Each expectation is again the reference's outcome. Integer values follow upstream's
`int_literal` (`u32`: up to `4294967295`, written in decimal, hex or with `_`); a negated or
float value is not an integer, and a numeric value is not a string. Competing errors: an
earlier field's attribute error, and a type error in a function body before or after the
segment, agree with upstream.

**Known difference, verdict only.** With a duplicate export, or a second start function,
*before* the segment, upstream prints that module-wide error, the earliest by position.
`Check.checkModule` raises those after its field loop, so ours prints the segment's
attribute error. A function's attribute error behaves the same way on `main`. Both
compilers reject, which is all the two guards below assert. -/

def src2_prio_u32max : String := "memory m: i32 [1];\nfn f() {}\n#[priority = 4294967295] data d @ m[0] = \"ab\";\n"
def src2_prio_u32max_hex : String := "memory m: i32 [1];\nfn f() {}\n#[priority = 0xFFFF_FFFF] data d @ m[0] = \"ab\";\n"
def src2_prio_underscore : String := "memory m: i32 [1];\nfn f() {}\n#[priority = 1_0] data d @ m[0] = \"ab\";\n"
def src2_prio_2p32 : String := "memory m: i32 [1];\nfn f() {}\n#[priority = 4294967296] data d @ m[0] = \"ab\";\n"
def src2_prio_2p32_hex : String := "memory m: i32 [1];\nfn f() {}\n#[priority = 0x1_0000_0000] data d @ m[0] = \"ab\";\n"
def src2_prio_u64max : String := "memory m: i32 [1];\nfn f() {}\n#[priority = 18446744073709551615] data d @ m[0] = \"ab\";\n"
def src2_prio_past_u64 : String := "memory m: i32 [1];\nfn f() {}\n#[priority = 18446744073709551616] data d @ m[0] = \"ab\";\n"
def src2_prio_neg : String := "memory m: i32 [1];\nfn f() {}\n#[priority = -1] data d @ m[0] = \"ab\";\n"
def src2_prio_neg0 : String := "memory m: i32 [1];\nfn f() {}\n#[priority = -0] data d @ m[0] = \"ab\";\n"
def src2_prio_float : String := "memory m: i32 [1];\nfn f() {}\n#[priority = 1.5] data d @ m[0] = \"ab\";\n"
def src2_opt_neg : String := "memory m: i32 [1];\nfn f() {}\n#[optimization = -1] data d @ m[0] = \"ab\";\n"
def src2_export_neg : String := "memory m: i32 [1];\nfn f() {}\n#[export = -1] data d @ m[0] = \"ab\";\n"
def src2_start_neg : String := "memory m: i32 [1];\nfn f() {}\n#[start = -1] data d @ m[0] = \"ab\";\n"
def src2_module_neg : String := "memory m: i32 [1];\nfn f() {}\n#[module = -1] data d @ m[0] = \"ab\";\n"
def src2_unknown_neg : String := "memory m: i32 [1];\nfn f() {}\n#[foo = -1] data d @ m[0] = \"ab\";\n"
def src2_compete_earlier_type_error : String := "memory m: i32 [1];\nfn f() {}\nfn g() -> i32 { 1.5; }\n#[foo] data d @ m[0] = \"ab\";\n"
def src2_compete_later_type_error : String := "memory m: i32 [1];\nfn f() {}\n#[foo] data d @ m[0] = \"ab\";\nfn g() -> i32 { 1.5; }\n"
def src2_compete_bad_offset_same_seg : String := "memory m: i32 [1];\nfn f() {}\n#[foo] data d @ m[1.5] = \"ab\";\n"
def src2_compete_unknown_memory_same_seg : String := "memory m: i32 [1];\nfn f() {}\n#[foo] data d @ nomem[0] = \"ab\";\n"
def src2_compete_earlier_func_attr : String := "memory m: i32 [1];\nfn f() {}\n#[bar] fn h() {}\n#[foo] data d @ m[0] = \"ab\";\n"
def src2_compete_earlier_global_attr : String := "memory m: i32 [1];\nfn f() {}\n#[bar] let g: i32 = 0;\n#[foo] data d @ m[0] = \"ab\";\n"
def src2_compete_dup_export_later : String := "memory m: i32 [1];\nfn f() {}\n#[foo] data d @ m[0] = \"ab\";\n#[export = \"x\"] fn a() {}\n#[export = \"x\"] fn b() {}\n"
def src2_compete_dup_export_earlier : String := "memory m: i32 [1];\nfn f() {}\n#[export = \"x\"] fn a() {}\n#[export = \"x\"] fn b() {}\n#[foo] data d @ m[0] = \"ab\";\n"
def src2_compete_two_starts_earlier : String := "memory m: i32 [1];\nfn f() {}\n#[start] fn a() {}\n#[start] fn b() {}\n#[foo] data d @ m[0] = \"ab\";\n"

#guard outcome [] src2_prio_u32max == some "The priority annotation is not allowed here."
#guard outcome [] src2_prio_u32max_hex == some "The priority annotation is not allowed here."
#guard outcome [] src2_prio_underscore == some "The priority annotation is not allowed here."
#guard outcome [] src2_prio_2p32 == some "The priority annotation expects an integer in the u32 range."
#guard outcome [] src2_prio_2p32_hex == some "The priority annotation expects an integer in the u32 range."
#guard outcome [] src2_prio_u64max == some "The priority annotation expects an integer in the u32 range."
#guard outcome [] src2_prio_past_u64 == some "The priority annotation expects an integer in the u32 range."
#guard outcome [] src2_prio_neg == some "The priority annotation expects an integer in the u32 range."
#guard outcome [] src2_prio_neg0 == some "The priority annotation expects an integer in the u32 range."
#guard outcome [] src2_prio_float == some "The priority annotation expects an integer in the u32 range."
#guard outcome [] src2_opt_neg == some "The optimization annotation expects an integer in the u32 range."
#guard outcome [] src2_export_neg == some "The export annotation expects a string."
#guard outcome [] src2_start_neg == some "The start annotation expects no value."
#guard outcome [] src2_module_neg == some "The module annotation expects a string."
#guard outcome [] src2_unknown_neg == some "Unknown annotation 'foo'."
#guard outcome [] src2_compete_earlier_type_error == some "Unknown annotation 'foo'."
#guard outcome [] src2_compete_later_type_error == some "Unknown annotation 'foo'."
#guard outcome [] src2_compete_bad_offset_same_seg == some "Unknown annotation 'foo'."
#guard outcome [] src2_compete_unknown_memory_same_seg == some "Unknown annotation 'foo'."
#guard outcome [] src2_compete_earlier_func_attr == some "Unknown annotation 'bar'."
#guard outcome [] src2_compete_earlier_global_attr == some "Unknown annotation 'bar'."
#guard outcome [] src2_compete_dup_export_later == some "Unknown annotation 'foo'."
#guard (outcome [] src2_compete_dup_export_earlier).isSome
#guard (outcome [] src2_compete_two_starts_earlier).isSome

end

end Silmaril.Wasm.Wax.Full.Lower.SegmentAttrsTests
