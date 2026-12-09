import tla2sany.drivers.SANY;
import tla2sany.drivers.SanyExitCode;
import tla2sany.drivers.SanySettings;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.output.LogLevel;
import tla2sany.output.SimpleSanyOutput;
import util.SimpleFilenameToStream;

/**
 * Pinned semantic frontend verdicts for the action composition fixture.
 * {@code accept File.tla Name level ...} checks operator levels;
 * {@code reject File.tla message} requires a semantic error containing the message.
 */
public final class SanyComposition {
    public static void main(String[] args) throws Exception {
        boolean accept = args[0].equals("accept");
        var spec = new SpecObj(args[1], new SimpleFilenameToStream());
        var result = SANY.parse(spec, args[1], new SimpleSanyOutput(System.out, LogLevel.ERROR),
            SanySettings.validAstSettings());
        boolean ok = result == SanyExitCode.OK && spec.getErrorLevel() == 0
            && spec.getParseErrors().isSuccess() && spec.getSemanticErrors().isSuccess();
        if (!accept) {
            String errors = spec.getSemanticErrors().toString();
            if (ok || !spec.getParseErrors().isSuccess() || !errors.contains(args[2])) {
                throw new AssertionError("Expected the SANY error for " + args[1] + ":\n" + errors);
            }
            System.out.println(args[1] + ": SANY rejected: " + args[2]);
            return;
        }
        if (!ok) throw new AssertionError("SANY failed on " + args[1]);
        var module = spec.getRootModule();
        for (int i = 2; i < args.length; i += 2) {
            var op = module.getOpDef(args[i]);
            int expected = Integer.parseInt(args[i + 1]);
            if (op == null || op.getLevel() != expected) {
                throw new AssertionError("Unexpected level for " + args[1] + "!" + args[i]
                    + (op == null ? "" : ": " + op.getLevel()));
            }
        }
        System.out.println(args[1] + ": SANY levels matched");
    }
}
