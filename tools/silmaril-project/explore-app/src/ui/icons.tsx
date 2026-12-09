import {
  Activity, ArrowLeft, ArrowRight, BookOpen, Box, Boxes, Braces, Check, ChevronDown, ChevronRight, CircleDot, CircleHelp, Code,
  Command, Copy, Cpu, Database, Download, ExternalLink, File, FileBox, FileCode, FlaskConical, FolderTree, Gauge,
  History, Info, Languages, ListChecks, LoaderCircle, Menu, Monitor, Moon, Network, Package, Play, RefreshCw, Search, Sigma,
  SquareTerminal, Sun, Table2, TestTube, TrendingUp, AlertTriangle, Variable, Waypoints, Workflow, X, Binary, Hash,
} from "lucide-preact";
import type { ComponentType } from "preact";
import type { Icon as IconName } from "../nav";

type P = { size?: number; strokeWidth?: number; class?: string; "aria-hidden"?: boolean | "true" };

const MAP: Record<IconName, ComponentType<P>> = {
  gauge: Gauge, trend: TrendingUp, graph: Network, folder: FolderTree, list: ListChecks, sigma: Sigma, logic: Waypoints,
  system: Workflow, translate: Languages, language: Braces, corpus: Boxes, compiler: Code, ir: Binary, c: FileCode,
  chip: Cpu, wasm: Package, flask: FlaskConical, box: Box, test: TestTube, machine: Activity, file: FileBox,
  format: File, value: Variable, terminal: SquareTerminal, table: Table2, book: BookOpen, info: Info, dot: CircleDot,
};

export function Icon({ name, size = 16, class: cls }: { name: IconName; size?: number; class?: string }) {
  const C = MAP[name] || CircleDot;
  return <C size={size} strokeWidth={1.75} class={cls} aria-hidden="true" />;
}

export {
  ArrowLeft, ArrowRight, BookOpen, Check, ChevronDown, ChevronRight, CircleHelp, Command, Copy, Database, Download, ExternalLink,
  History, LoaderCircle, Menu, Monitor, Moon, Play, RefreshCw, Search, Sun, Table2, X, AlertTriangle, Hash,
};
