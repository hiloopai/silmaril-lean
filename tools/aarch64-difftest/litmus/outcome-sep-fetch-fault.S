// Litmus outcome-sep-fetch-fault: an instruction fetch at a PC whose bits [1:0] are not 0b00
// faults. The two words are mapped at 0x1000 and the test starts with PC = 0x1002
// (Silmaril.Machine.AArch64.Litmus.Defs): the bytes at 0x1002..0x1005 are mapped and
// executable, and the fault comes from the alignment alone. Two instructions, NOP; the PC
// alignment check is Arm ARM DDI 0487 M.d, D1.4.10.1.
	nop
	nop
