import tla2sany.drivers.SANY;
import tla2sany.drivers.SanyExitCode;
import tla2sany.drivers.SanySettings;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.output.LogLevel;
import tla2sany.output.SimpleSanyOutput;
import util.SimpleFilenameToStream;

/** Inspect levels and positional constraints from the pinned semantic frontend. */
public final class SanyLevels {
    public static void main(String[] args) throws Exception {
        var spec = new SpecObj(args[0], new SimpleFilenameToStream());
        var result = SANY.parse(spec, args[0], new SimpleSanyOutput(System.out, LogLevel.ERROR),
            SanySettings.validAstSettings());
        if (result != SanyExitCode.OK || spec.getErrorLevel() != 0
                || !spec.getParseErrors().isSuccess() || !spec.getSemanticErrors().isSuccess()) {
            throw new AssertionError("SANY failed on " + args[0]);
        }
        var module = spec.getRootModule();
        for (int i = 1; i < args.length; i += 2) {
            var op = module.getOpDef(args[i]);
            int expected = Integer.parseInt(args[i + 1]);
            if (op == null || op.getLevel() != expected) {
                throw new AssertionError("Unexpected level for " + args[0] + "!" + args[i]);
            }
        }
        if (args[0].equals("Sequences.tla")) {
            var select = module.getOpDef("SelectSeq");
            if (select.getArity() != 2 || select.getLevel() != 0
                    || select.getMaxLevel(0) != 2 || select.getMaxLevel(1) != 2
                    || select.getWeight(0) != 1 || select.getWeight(1) != 1
                    || select.getMinMaxLevel(1, 0) != 0 || !select.getOpLevelCond(1, 0, 0)) {
                throw new AssertionError("Unexpected level summary for the original SelectSeq");
            }
        }
    }
}
