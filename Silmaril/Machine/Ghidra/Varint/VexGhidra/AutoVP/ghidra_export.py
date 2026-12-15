"""Materialize PCode.wire rows inside PyGhidra using the AutoVP register ABI."""
from ghidra.program.model.pcode import PcodeOp, Varnode
from jpype import JArray


def materialize(factory, pc, rows):
    """pc is a Ghidra Address. Retain the parallel fault table by op index."""
    ram = factory.getDefaultAddressSpace()
    spaces = {"ram": ram, "const": factory.getConstantSpace(),
              "unique": factory.getUniqueSpace(),
              "register": factory.getRegisterSpace()}

    def node(token):
        space, offset, size = token.split(":")
        value = int(offset)
        if not 0 <= value < 2**64:
            raise ValueError("offset exceeds Ghidra address width")
        signed = value if value < 2**63 else value - 2**64
        return Varnode(spaces[space].getAddress(signed), int(size))

    result = []
    for index, row in enumerate(rows.splitlines()):
        opcode, output, *args = row.split()
        if opcode in ("LOAD", "STORE"):
            args[0] = "const:%d:4" % (ram.getSpaceID() & 0xffffffff)
        result.append(PcodeOp(pc, index, getattr(PcodeOp, opcode),
                              JArray(Varnode)([node(a) for a in args]),
                              None if output == "-" else node(output)))
    return result
