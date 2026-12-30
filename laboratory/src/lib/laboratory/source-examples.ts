import type { StationExample } from "./types.ts";

/** These are editable inputs. Outcomes are obtained only from the shared engine. */
export const ORDER_SOURCE = [
  "import Core",
  "import Integer",
  "let answer = twice(seed)",
  "fn twice(x: Core::Integer) -> Core::Integer = Integer::add(x, x)",
  "let seed = 21",
  "fn result() -> Core::Integer = answer",
  "entry result",
].join("\n");

const logic = (expression: string) => [
  "let p = false",
  "let q = true",
  "let r = true",
  "check " + expression,
].join("\n");

export function logicBinderSource(inner: string): string {
  return [
    "import Core",
    "import Dimensions",
    'external fn domain() -> Dimensions::Domain::<Core::Boolean> = "logical-domain"',
    "check forall x in domain(): exists " + inner + " in domain(): true",
  ].join("\n");
}

const collection = [
  "import Core",
  "variant Collection[T] { Empty(), One(value: T) }",
  "fn empty[T]() -> Collection::<T> = Collection::Empty::<T>()",
].join("\n");

export const SOURCE_EXAMPLES: StationExample[] = [
  { id: "order-forward", station: "order", title: "Forward declarations and exact result", input: ORDER_SOURCE, format: "source", clauses: ["4.4", "16.2", "J.7"] },
  { id: "order-duplicate", station: "order", title: "Duplicate seed declaration", input: ORDER_SOURCE + "\nlet seed = 0", format: "source", clauses: ["4.4", "16.2"] },
  { id: "order-unresolved", station: "order", title: "An unavailable source dependency", input: ORDER_SOURCE.replace("let seed = 21", "let seed = missing"), format: "source", clauses: ["4.4", "14.2"] },
  { id: "order-text", station: "order", title: "Text result through a forward reference", input: 'import Core\nlet answer = identity(seed)\nfn identity(x: Core::Text) -> Core::Text = x\nlet seed = "preserved"\nfn result() -> Core::Text = answer\nentry result', format: "source", clauses: ["4.4", "J.7", "J.8"] },
  { id: "order-application-error", station: "order", title: "An admitted entry returns an application error", input: 'import Core\nfn result() -> Core::Result::<Core::Integer, Core::Text> = Core::Result::Error::<Core::Integer, Core::Text>("an application error")\nentry result', format: "source", clauses: ["15.9.3", "J.2", "J.8"] },
  { id: "logic-plain", station: "logic", title: "p implies q", input: logic("p implies q"), format: "source", clauses: ["10.4", "16.5"] },
  { id: "logic-parenthesised", station: "logic", title: "(p and q) implies r", input: logic("(p and q) implies r"), format: "source", clauses: ["10.4", "16.5"] },
  { id: "logic-mixed", station: "logic", title: "p and q implies r", input: logic("p and q implies r"), format: "source", clauses: ["10.4", "16.5"] },
  { id: "logic-chain", station: "logic", title: "p implies q implies r", input: logic("p implies q implies r"), format: "source", clauses: ["10.4", "16.5"] },
  { id: "logic-not", station: "logic", title: "not p and q", input: logic("not p and q"), format: "source", clauses: ["10.4", "D.4"] },
  { id: "logic-or", station: "logic", title: "p or q and r", input: logic("p or q and r"), format: "source", clauses: ["10.4", "16.5"] },
  { id: "logic-domain", station: "logic", title: "Quantified source with unavailable domain evidence", input: logicBinderSource("y"), format: "source", clauses: ["10.2", "10.3", "F.4"] },
  { id: "logic-shadow", station: "logic", title: "Escaped binder preserves the same name", input: logicBinderSource("`x`"), format: "source", clauses: ["3.2", "10.3", "16.5"] },
  { id: "logic-false", station: "logic", title: "A formed but refuted proposition", input: "check false", format: "source", clauses: ["9.2", "10.4"] },
  { id: "calls-generic", station: "calls", title: "Generic application followed by a call", input: 'import Core\nfn f[T](x: T) -> T = x\nlet answer = f::<Core::Text>("held")', format: "source", clauses: ["11.2", "13", "16.6"] },
  { id: "calls-index-result", station: "calls", title: "Index the result of a call", input: 'import Core\nimport Dimensions\nfn f(x: Core::Text) -> Dimensions::Values::<Dimensions::ScalarStructure, Core::Text> = Dimensions::generate(Dimensions::scalarSpace(), lambda(c: Dimensions::Coordinate::<Dimensions::ScalarStructure>) -> Core::Text { x })\nlet answer = f("held")[]', format: "source", clauses: ["11.2", "J.5"] },
  { id: "calls-call-index", station: "calls", title: "Call an indexed callable", input: 'import Core\nimport Dimensions\nlet f = Dimensions::generate(Dimensions::scalarSpace(), lambda(c: Dimensions::Coordinate::<Dimensions::ScalarStructure>) -> fn(Core::Text) -> Core::Text { lambda(x: Core::Text) -> Core::Text { x } })\nlet answer = f[]("held")', format: "source", clauses: ["11.2", "D.6", "J.5"] },
  { id: "calls-annotation", station: "calls", title: "Immediate binding annotation", input: collection + "\nlet result: Collection::<Core::Text> = empty()", format: "source", clauses: ["13", "16.7", "G.6"] },
  { id: "calls-argument", station: "calls", title: "Immediate parameter context", input: collection + "\nfn consume(value: Collection::<Core::Text>) -> Core::Boolean = true\nlet result = consume(empty())", format: "source", clauses: ["13", "16.7", "G.6"] },
  { id: "calls-remote", station: "calls", title: "A remote consumer cannot revise inference", input: collection + "\nlet result = empty()\nfn consume(value: Collection::<Core::Text>) -> Core::Boolean = true\nlet later = consume(result)", format: "source", clauses: ["13", "16.7", "G.9"] },
  { id: "calls-ambiguous", station: "calls", title: "Two unchosen generic instantiations", input: "import Core\nimport Kind\nfn choose[T: Kind::Type]() -> Core::Boolean = true\nlet result = choose()", format: "source", clauses: ["13", "16.7", "G.9"] },
  { id: "calls-conflict", station: "calls", title: "Argument and expected type conflict", input: "import Core\nfn identity[T](x: T) -> T = x\nlet result: Core::Text = identity(1)", format: "source", clauses: ["13", "16.7", "G.6"] },
  { id: "calls-unresolved", station: "calls", title: "A required callable condition is unavailable", input: 'import Core\nexternal fn allowed(x: Core::Text) -> Core::Boolean = "unavailable-predicate"\nfn protect(x: Core::Text) -> Core::Text requires { allowed(x); } = x\nlet result = protect("held")', format: "source", clauses: ["D.4", "D.6", "F.7"] },
  { id: "calls-rigid", station: "calls", title: "Rigid caller type remains rigid", input: "import Core\nfn identity[A](x: A) -> A = x\nfn wrapper[X](x: X) -> X = identity(x)", format: "source", clauses: ["G.6", "G.9", "13"] },
  { id: "calls-record", station: "calls", title: "Generic inference with an ordinary record", input: 'import Core\nrecord Box { value: Core::Text }\nfn identity[T](x: T) -> T = x\nlet result = identity(Box { value = "held" })', format: "source", clauses: ["G.2", "G.6", "13"] },
  { id: "calls-structure", station: "calls", title: "Generic inference with dimensional values", input: 'import Core\nimport Kind\nimport Dimensions\nfn keep[S: Kind::Structure, T](x: Dimensions::Values::<S, T>) -> Dimensions::Values::<S, T> = x\nlet values = Dimensions::generate(Dimensions::scalarSpace(), lambda(c: Dimensions::Coordinate::<Dimensions::ScalarStructure>) -> Core::Text { "held" })\nlet result = keep(values)', format: "source", clauses: ["G.1", "G.6", "J.5"] },
  { id: "calls-capture", station: "calls", title: "Returned callable retains its captured requirement", input: 'import Core\nfn maker(ready: Core::Boolean) -> fn(Core::Text) -> Core::Text = lambda(x: Core::Text) -> Core::Text requires { ready; } { x }\nlet held: (fn(x: Core::Text) -> Core::Text requires { }) = maker(true)\nlet result = held("captured")', format: "source", clauses: ["D.6", "D.4.4"] },
  { id: "calls-recursive", station: "calls", title: "Recursive source requires its interpretation", input: "import Core\nfn again(x: Core::Boolean) -> Core::Boolean = again(x)\nlet result = again(true)", format: "source", clauses: ["D.8", "7.3"] },
];
