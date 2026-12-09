# Public SQLite 3.50.4 instruction inventory

Each link opens an opcode arm in the pinned REMS Sail source. A slash gives
the ModR/M opcode extension. The decimal offsets are relative to each image,
including alignment. **Parentheses mark padding outside the graph** swept
from length 0 and codec 0, 192 and 272. The sweep follows both outcomes of
each conditional branch, the put tail jump and fallthrough, and stops at
each RET. Graph reachability alone does not show path feasibility.

The [checker](check.py) matches GNU objdump spans and direct branch targets
against the pinned Lean markers, then groups the offsets by dispatch.
It normalizes `66 90` to NOP. The table shows source coverage only.
Neither opcode lookup nor disassembly establishes successful Sail decoding
or agreement on the instruction’s effects.

| Dispatch | Operation | Length PCs | Codec PCs |
|---|---|---|---|
| [01](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L163) | add | — | 64 |
| [09](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L229) | or | — | 318, 341, 384, 413, 420, 444, 475, 508, 526, 528, 535, 560, 591, 598, 619, 653, 685, 688, 726, 729, 773, 776 |
| [0f1f/0](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/two_byte_opcodes_dispatch.sail#L677) | nop | 11, (26) | 22, 72, 83, (119), 140, 151, (212), (241), (257), (267), (549), (573), (603), (630), (658), (696), (737) |
| [0f84](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/two_byte_opcodes_dispatch.sail#L1534) | je | — | 328, 359, 394, 430, 454, 485 |
| [0f89](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/two_byte_opcodes_dispatch.sail#L1564) | jns | — | 286, 301 |
| [0fb6](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/two_byte_opcodes_dispatch.sail#L1811) | movzx | — | 96, 296, 307, 315, 334, 367, 403, 436, 460, 516 |
| [0fbe](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/two_byte_opcodes_dispatch.sail#L1882) | movsx | — | 272, 292 |
| [25](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L437) | and | — | 408, 555, 611, 648 |
| [31](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L517) | xor | — | 17 |
| [39](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L569) | cmp | — | 111, 178 |
| [63](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L945) | movsxd | — | 35 |
| [74](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1036) | je | 9 | — |
| [75](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1042) | jne | 23 | 10, 57, 114, 181 |
| [76](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1048) | jbe | — | 196, 205 |
| [80/4](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1108) | and | — | 59 |
| [81/4](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1153) | and | — | 321, 346, 353, 375, 387, 423, 447, 469, 478, 498, 675, 715, 748, 762 |
| [81/7](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1153) | cmp | — | 198 |
| [83/0](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1248) | add | 16 | 38, 42, 99 |
| [83/1](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1248) | or | — | 45, 166, 230 |
| [83/4](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1248) | and | — | 219, 520, 588, 608 |
| [83/5](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1248) | sub | — | 103, 174 |
| [83/7](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1248) | cmp | — | 192 |
| [84](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1293) | test | — | 284, 299 |
| [88](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1317) | mov | — | 49, 107, 128, 169, 226, 233, 248 |
| [89](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1323) | mov | — | 0, 3, 19, 32, 116, 160, 171, 188, 216, 276, 343, 365, 381, 511, 514, 543, 546, 567, 570, 621 |
| [8d](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1347) | lea | — | 12, 67, 132 |
| [90](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1369) | nop | — | 94, (191) |
| [b8](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1622) | mov | 4 | 235, 251 |
| [ba](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1634) | mov | — | 183, 279, 538, 562, 583, 623, 643, 670, 710, 757 |
| [c1/4](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1710) | shl | — | 312, 338, 372, 400, 416, 441, 465, 491, 495, 505, 531, 552, 579, 594, 616, 640, 664, 681, 704, 722, 744, 769 |
| [c1/5](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1710) | shr | 0, 19 | 6, 53, 136, 162, 222, 523, 576, 667, 707, 754 |
| [c3](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1756) | ret | 25, 32 | 118, 190, 240, 256, 548, 572 |
| [e9](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L2161) | jmp | — | 207, 691, 732, 779 |
| [eb](https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L2182) | jmp | — | 601, 628, 656 |
