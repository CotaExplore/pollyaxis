import type { StationExample } from "./types.ts";

export type AxesInput = {
  source: string;
  left: string[] | null;
  right: string[] | null;
  correspondence: "identity" | "positional";
};
export type CollectiveInput = {
  established: { x: string; y: string };
  proposal: { x: string; y: string };
  authority: "sum-ten" | "missing" | "stale";
};
export type JointInput = {
  source: string;
  relation: string;
  domain: boolean[];
  coverage: "complete" | "partial";
  components?: {
    left: string;
    right: string;
    boundary: string[];
    leftFields: string[];
    rightFields: string[];
  };
};

export const AXES_SOURCE = `module AxisCase {
  import Core
  import Dimensions
  import Input
  axis east = Dimensions::axisDescription(Input::leftDomain)
  axis west = Dimensions::axisDescription(Input::rightDomain)
  fn left() -> Dimensions::AxisReference = east
  fn right() -> Dimensions::AxisReference = west
  export { left, right }
}`;
export const JOINT_SOURCE = `module JointCase {
  import Core
  import Relations
  relation Joint(x:Core::Boolean, y:Core::Boolean, z:Core::Boolean)
    semantics Relations::Classical {
    condition even: if (x) { if (y) { not z } else { z } }
                    else { if (y) { z } else { not z } };
  }
  relation Left(x:Core::Boolean, y:Core::Boolean)
    semantics Relations::Classical { }
  relation Right(y:Core::Boolean, z:Core::Boolean)
    semantics Relations::Classical { }
}`;
export const DEFAULT_AXES: AxesInput = {
  source: AXES_SOURCE,
  left: ["0", "1", "2", "3", "4"],
  right: ["0", "1", "2", "3", "4"],
  correspondence: "identity",
};
export const DEFAULT_COLLECTIVE: CollectiveInput = {
  established: { x: "4", y: "6" },
  proposal: { x: "7", y: "3" },
  authority: "sum-ten",
};
export const DEFAULT_JOINT: JointInput = {
  source: JOINT_SOURCE,
  relation: "module:JointCase::Joint",
  domain: [false, true],
  coverage: "complete",
  components: {
    left: "module:JointCase::Left",
    right: "module:JointCase::Right",
    boundary: ["y"],
    leftFields: ["x"],
    rightFields: ["z"],
  },
};
export const relationalInput = (
  value: AxesInput | CollectiveInput | JointInput,
) => JSON.stringify(value, null, 2);

const example = (
  id: string,
  station: "axes" | "collective" | "joint",
  title: string,
  value: AxesInput | CollectiveInput | JointInput,
  clauses: string[],
): StationExample => ({
  id,
  station,
  title,
  input: relationalInput(value),
  format: "json",
  clauses,
});
const axesAlias = AXES_SOURCE.replace(
  "axis west = Dimensions::axisDescription(Input::rightDomain)",
  "let west = east",
);
export const RELATIONAL_EXAMPLES: StationExample[] = [
  example(
    "axes-distinct",
    "axes",
    "Equal domains, independent axes",
    DEFAULT_AXES,
    ["§6.1", "§6.7.1"],
  ),
  example(
    "axes-alias",
    "axes",
    "An alias preserves the axis origin",
    { ...DEFAULT_AXES, source: axesAlias },
    ["§6.1"],
  ),
  example(
    "axes-positional",
    "axes",
    "Explicit positional correspondence",
    {
      ...DEFAULT_AXES,
      right: ["a", "b", "c", "d", "e"],
      correspondence: "positional",
    },
    ["§6.7.1"],
  ),
  example(
    "axes-invalid",
    "axes",
    "Duplicate source declaration",
    {
      ...DEFAULT_AXES,
      source: AXES_SOURCE.replace("axis west =", "axis east ="),
    },
    ["§4.2"],
  ),
  example(
    "axes-unresolved",
    "axes",
    "Alias with an unavailable domain",
    { ...DEFAULT_AXES, source: axesAlias, right: null },
    ["§6.7.2"],
  ),
  example(
    "collective-complete",
    "collective",
    "Admit the complete pair",
    DEFAULT_COLLECTIVE,
    ["§15.4", "§15.5", "I.6"],
  ),
  example(
    "collective-single",
    "collective",
    "Reject an isolated coordinate change",
    { ...DEFAULT_COLLECTIVE, proposal: { x: "7", y: "6" } },
    ["§15.4", "I.6"],
  ),
  example(
    "collective-invalid",
    "collective",
    "Reject a malformed integer",
    { ...DEFAULT_COLLECTIVE, proposal: { x: "7.5", y: "3" } },
    ["§15.4"],
  ),
  example(
    "collective-missing",
    "collective",
    "Transition authority is missing",
    { ...DEFAULT_COLLECTIVE, authority: "missing" },
    ["§15.5", "I.6"],
  ),
  example(
    "collective-stale",
    "collective",
    "Reject stale assessment after a commit",
    { ...DEFAULT_COLLECTIVE, authority: "stale" },
    ["§15.5", "I.6"],
  ),
  example(
    "joint-parity",
    "joint",
    "Even parity and its pairwise projections",
    DEFAULT_JOINT,
    ["§2.1", "I.7"],
  ),
  example(
    "joint-product",
    "joint",
    "An exact finite product",
    {
      ...DEFAULT_JOINT,
      source: JOINT_SOURCE.replace(
        "if (x) { if (y) { not z } else { z } }\n                    else { if (y) { z } else { not z } }",
        "true",
      ),
    },
    ["I.7"],
  ),
  example(
    "joint-invalid",
    "joint",
    "A non-Boolean relation condition",
    {
      ...DEFAULT_JOINT,
      source: JOINT_SOURCE.replace(
        "condition even:",
        'condition even: "not a proposition" and',
      ),
    },
    ["§4.3", "I.2"],
  ),
  example(
    "joint-unresolved",
    "joint",
    "Incomplete finite-domain coverage",
    { ...DEFAULT_JOINT, coverage: "partial" },
    ["I.4", "I.7"],
  ),
  example(
    "joint-components-missing",
    "joint",
    "Projections supply no independent components",
    {
      source: JOINT_SOURCE,
      relation: DEFAULT_JOINT.relation,
      domain: [false, true],
      coverage: "complete",
    },
    ["I.7"],
  ),
];
