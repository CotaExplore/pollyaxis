# Pollyaxis Programming Language: Technical Specification

**Specification date:** 5 November 2026  
**Version:** 0.32.4 (5 November 2026)  
**Language:** Pollyaxis  

**Public edition by CotaExplore · 30 December 2026**

[Run the language](../README.md) · [Source grammar](source-profile.ebnf) · [Research by section](README.md) · [Academic references](../research/sources.md)

Compare the [schematic definition](#162-pure-names-and-independence) with its [runnable example](../examples/twice.plyx). The [collective example](#b10-changes-within-and-to-relationships) shows how two changes can preserve a condition together when either change on its own would break it. The [glossary](#appendix-c-glossary-and-language-reference) points to the controlling clauses.

This edition retains the rules of Pollyaxis 0.32.4. The research links lead to public notes and bibliographies. [K.8](#k8-reference-verification-coverage) distinguishes the dated implementation account from the checks available with the source. The [integrated grammar](#k4-integrated-grammar) matches the Build 42 source profile 0.32.1. The document hashes used by the [grammar generator](../tools/generate-grammar.mjs) identify its original inputs. This edition has its own typesetting and references.

**Normative scope:** Appendices D–K contain the adopted rules for functions, recursion, operators, evidence, types, effects, relationships, libraries, grammar and conformance. They apply together with Sections 1–16, including the contract modes in Section 7.2.1. The applicable rules specify the certificates and provider guarantees required for admission.

## Contents

1. [Language scope and specification conventions](#1-language-scope-and-specification-conventions)
2. [Language model and execution](#2-language-model-and-execution)
    - [2.4 Relationships and arising order](#24-relationships-and-arising-order)
3. [Source text, lexical structure and grammar](#3-source-text-lexical-structure-and-grammar)
4. [Declarations, references and scope](#4-declarations-references-and-scope)
5. [Values and dimensional structures](#5-values-and-dimensional-structures)
    - [5.4 Terms and dimensions of relationships](#54-terms-and-dimensions-of-relationships)
    - [5.6 Indexed dimensional descriptions and construction](#56-indexed-dimensional-descriptions-and-construction)
    - [5.7 Coordinate transformations](#57-coordinate-transformations)
    - [5.8 Dimensional descriptions during execution](#58-dimensional-descriptions-during-execution)
6. [Identity, compatibility and correspondence](#6-identity-compatibility-and-correspondence)
    - [6.4 Identity of relationships](#64-identity-of-relationships)
    - [6.5 Existence and participation in a configuration](#65-existence-and-participation-in-a-configuration)
    - [6.7 Dimensional correspondence and domain policies](#67-dimensional-correspondence-and-domain-policies)
7. [Functions and generic mathematical requirements](#7-functions-and-generic-mathematical-requirements)
8. [Operators, contracts and resolution](#8-operators-contracts-and-resolution)
9. [Predicates, constraints and evidence](#9-predicates-constraints-and-evidence)
    - [9.3.2 Finite positive justification reference account](#932-finite-positive-justification-reference-account)
10. [Quantification and logical expressions](#10-quantification-and-logical-expressions)
11. [Expression composition, indexing and generic application](#11-expression-composition-indexing-and-generic-application)
12. [Generic kinds and instantiation](#12-generic-kinds-and-instantiation)
13. [Local inference and boundaries of expected information](#13-local-inference-and-boundaries-of-expected-information)
14. [Static semantics and diagnostics](#14-static-semantics-and-diagnostics)
15. [Evaluation and execution semantics](#15-evaluation-and-execution-semantics)
    - [15.4 Nonlinear semantic configurations and collective composition](#154-nonlinear-semantic-configurations-and-collective-composition)
    - [15.5 Admissibility, independence, conflict and substitution](#155-admissibility-independence-conflict-and-substitution)
    - [15.6 Execution procedures](#156-execution-procedures)
    - [15.7 Recursive outcome families relative to a configuration](#157-recursive-outcome-families-relative-to-a-configuration)
    - [15.8 Preservation of relational meaning](#158-preservation-of-relational-meaning)
    - [15.8.1 Structural interpretation](#1581-structural-interpretation)
    - [15.8.2 Structural reference maps and transition correspondence](#1582-structural-reference-maps-and-transition-correspondence)
16. [Conformance requirements and examples](#16-conformance-requirements-and-examples)
    - [16.11 Illustrative relational cases](#1611-illustrative-relational-cases)

[Appendix A: Source traceability](#appendix-a-source-traceability)

[Appendix B: Relational semantics research](#appendix-b-relational-semantics-research)

[Appendix C: Glossary and language reference](#appendix-c-glossary-and-language-reference)

[Appendix D: Function contracts and recursion](#appendix-d-function-contracts-and-recursion)

[Appendix E: Operator declarations and resolution](#appendix-e-operator-declarations-and-resolution)

[Appendix F: Proofs, evidence and runtime obligations](#appendix-f-proofs-evidence-and-runtime-obligations)

[Appendix G: Types, kinds and local inference](#appendix-g-types-kinds-and-local-inference)

[Appendix H: Effects, concurrency and resources](#appendix-h-effects-concurrency-and-resources)

[Appendix I: Relationships and collective mathematics](#appendix-i-relationships-and-collective-mathematics)

[Appendix J: Standard interfaces and execution protocols](#appendix-j-standard-interfaces-and-execution-protocols)

[Appendix K: Integrated grammar, diagnostics and conformance](#appendix-k-integrated-grammar-diagnostics-and-conformance)

## 1. Language scope and specification conventions

### 1.1 Language scope

Pollyaxis is a standalone, general-purpose, nonlinear programming language. It supports independent pure definitions, mathematical relationships and dimensions introduced or changed during execution. An operation remains applicable through a structural change when its mathematical contract permits it.

This specification defines Pollyaxis source constructs, static semantics, execution semantics and conformance requirements.

### 1.2 Language boundary

Pollyaxis separates pure mathematical dependencies from temporal and effectful operations. The ordering of observable operations follows their applicable dependencies, relationships and operation contracts. Source position does not impose an order on unrelated definitions or operations.


### 1.3 Specification conventions

The body and Appendices D–K state the normative language rules. Examples marked *illustrative* or *schematic* explain those rules. Appendix B contains informative research, derived examples and candidate definitions. Appendix C points to the controlling clauses. Candidates in Appendix B do not define language rules.

In examples, `Number`, `Integer`, `Vector`, `Collection`, `Real`, `Data`, `over` and `coordinates` denote illustrative types or operations unless a separate language definition establishes their meaning.

In this specification, *programme* means Pollyaxis source together with the meaning assigned to it by the language.

## 2. Language model and execution

### 2.1 Standalone language execution

Pollyaxis executes through its own internal engine. The engine parses source, checks its semantics and executes it under Pollyaxis rules. Execution does not depend on translation or transpilation into another programming language. The engine itself can be implemented in any host language.

Pollyaxis uses a normative semantic machine and a private semantic intermediate representation (IR) between source checking and execution. The IR represents language semantics. Its storage format and internal data structures are private implementation choices.

A conforming engine can interpret or lower the IR, or compile it just in time. Its observable behaviour stays within the behaviours permitted by the semantic machine. Ordering and state introduced solely by the implementation have no effect on language semantics.

When several outcomes are admissible, normal execution is permitted to realise any one of them. The observable behaviour of a conforming engine is a subset of the semantic machine's permitted behaviours. Exhaustive enumeration belongs to analysis and conformance work.

Execution advances through collective transitions relative to the current configuration. At each configuration, the semantic machine determines the permitted collective transformations. A realised outcome establishes the next configuration. A collective transition can be indivisible even when its constituent contributions are not independently admissible. Engine scheduling, decomposition and computation introduce no additional semantic transitions or ordering.

The applicable language rule classifies an obligation at the execution boundary as *static-required* or *runtime-checkable*. An obligation in the first category is established before executable semantic IR is admitted. An obligation in the second category can remain unresolved in the IR only when its rule permits discharge at runtime. The IR retains the proposition, scope and provenance.

Solver failure, timeout and incomplete proof search leave the obligation unresolved. The runtime contract must discharge the required obligation before the protected operation takes effect. Established falsehood remains distinct from unresolved evidence. For a collective transition, assessment covers the complete relation between the starting and resulting configurations. Every required condition and item of evidence is established before effect. A proposed result cannot justify its own admissibility circularly.

A proposed collective transformation is assessed as a complete mathematical relation. Mathematical admissibility, evidence judgement and engine failure are separate outcomes. The admissibility judgement is established admissible, established inadmissible or unresolved.

Commitment requires established admissibility and discharge of every obligation required before effect. The complete result commits atomically as one semantic transition. An inadmissible or unresolved proposal leaves the established configuration unchanged. Other permitted collective outcomes can be considered without a prescribed search order. Continuation, termination and reporting follow the applicable language contract. Engine failure is reported separately.

The semantic machine interprets complete symbolic descriptions formed by associative recursive composition of identified contributions. Composition retains the identities, mathematical relationships, constraints and evidence required to assess the complete collective change. Interpretation is relative to the applicable semantic configuration and permits collectively admissible descriptions whose constituents are not independently executable. Admissible complete outcomes establish the recursive permitted behaviour of subsequent configurations. Contextual equivalence governs substitution. Completion is defined by the applicable contract and is distinct from termination of continuing collective behaviour.

### 2.2 General-purpose programming requirements

Pollyaxis supports general-purpose values, including non-numeric values, reusable calculations, names, modules, input and output, errors and independent computations. Operations can declare required ordering. Dimensions can be introduced or changed during execution.

Modules, imports and exported interfaces follow Section 4.4. User-defined data follow Section 5.5. Pure local definitions and callable values follow Section 7.4, and explicit choice follows Section 11.4. Observable and external callables, resource boundaries, entry selection and library dependencies follow Section 15.9.

### 2.3 Nonlinearity and dependence

Dependencies between pure definitions follow their references. Reordering independent pure declarations preserves their meaning. Effectful operations follow their declared ordering and conflict semantics.

Operation declarations and their interface boundary are defined in Section 15.9.

### 2.4 Relationships and arising order

Relationships create the order that arises in a Pollyaxis programme. The language expresses those relationships without imposing an independent order. Both linear and nonlinear working are permitted. Ordering expressed by a programme remains part of its meaning under the applicable rules for dependencies and observable operations.

A relationship can have its own identity and terms, as described in Sections 5.4 and 6.4. Sections 15.4–15.7 define its collective interpretation.

### 2.5 Relational meaning and query execution

A mathematical relationship has a meaning independent of which quantities a particular query supplies or requests. A separate query contract specifies the supplied information, requested information, admissible domains and the claim established by the result. The contract distinguishes one permitted result, several results and a complete set of results. A query does not assign permanent input and output roles to the relationship's quantities.

The query contract must establish termination, completeness and the existence of an inverse computation wherever it claims those properties. Parameters and results of `fn` declarations retain their meaning under Section 7. Invertibility requires its own justification.

### 2.6 Relationship kinds and solution interpretation

Each relationship kind has an established mathematical interpretation. That interpretation and its applicable domain determine the satisfying configurations. Classical satisfaction and stable-model interpretation apply to the relationship kinds whose definitions adopt them. The meaning of a relationship is distinct from the execution procedure used to investigate it.

The number of satisfying configurations and the status of a query or analysis are separate judgements. A relationship can admit no satisfying configuration, one, several or infinitely many, according to its semantics. A result establishes only the claim justified by its query contract and admissible evidence.

Absence of a solution requires proof under the relationship's semantics. Incomplete analysis remains unresolved. Established solutions, proved absence and unresolved analysis retain the evidence and diagnostic distinctions in Sections 9, 14 and 15.

Classical quantifiers follow Section 10. The unique generic instantiation requirement follows Section 13. Permitted collective outcomes follow Sections 2.1 and 15.

## 3. Source text, lexical structure and grammar

### 3.1 Declaration forms

The basic pure value, pure function and nominal axis declarations have these source forms:

```pollyaxis
let name = expression
fn name(parameters) -> type = expression
axis identifier = expression
```

`let` binds a name to a pure value. `fn` declares a pure reusable calculation with a parameter list and result description. `axis` introduces a distinct nominal dimension identity. Sections 4 and 6 define name resolution, dependencies and identity.

Generic declaration binders follow the declaration name, as in `fn f[A](...)`. Brackets in expression position denote indexing. Explicit generic application uses `::<...>` (Sections 11–12). Predicate declarations and `check` follow the productions in Appendix K.4 and the meaning and evidence rules in Sections 4.3 and 9.

The function form above defines a typed signature. Parameters, descriptors and permitted declaration contexts follow Section 3.4 and Appendix K.4.

### 3.2 Source spellings and lexical boundaries

#### 3.2.1 Encoding, line endings and source locations

Pollyaxis source uses UTF-8. Invalid UTF-8 is a lexical error. A single UTF-8 byte order mark is permitted only at the beginning of a source file. LF, CRLF and CR are recognised as logical newlines. The original byte spans remain available for diagnostics. Section 3.2.5 governs line endings within literals.

The lexical Unicode profile is Unicode 18.0.0, including its specified identifier properties and NFC normalisation. Changing that profile requires an explicit specification revision.

#### 3.2.2 Identifiers and keywords

An ordinary identifier begins with `_` or a character in Unicode `XID_Start`. Its remaining characters belong to `XID_Continue`. Unicode default-ignorable code points are excluded from identifiers. Names are case-sensitive and compared after NFC normalisation.

Canonically equivalent spellings resolve to one name. Diagnostics retain the original spelling and location. Unicode compatibility equivalence and visual resemblance do not establish name equality.

The reserved words are `let`, `fn`, `axis`, `predicate`, `check`, `forall`, `exists`, `in`, `not`, `and`, `or`, `implies`, `true`, `false`, `module`, `import`, `from`, `as`, `export`, `record`, `variant`, `alias`, `local`, `lambda`, `if`, `else`, `match`, `case`, `operation`, `effects`, `external`, `type`, `entry`, `requires`, `recursive`, `operator`, `prefix`, `infix`, `postfix`, `group`, `associativity`, `precedence`, `above`, `applies`, `proof`, `assumes`, `proves`, `evidence`, `by`, `conclude`, `relation`, `semantics`, `term`, `condition` and `observation`. Keywords are recognised after the complete identifier token has been scanned.

An otherwise valid identifier can be enclosed in backticks to use a reserved word as a name, for example `` `check` ``. The backticks are not part of its name. An escaped identifier cannot contain spaces, punctuation or forbidden identifier characters. Escaped and unescaped spellings of the same permitted identifier resolve to the same name. A word appearing in an illustrative grammar is not reserved unless it is listed here.

#### 3.2.3 Whitespace, layout and comments

Ordinary space, horizontal tab and logical newline separate tokens outside literals and comments. Indentation and line breaks do not introduce semantic grouping, declaration termination, semicolons or execution order. Source continuation does not use a backslash. Grammar determines where adjacent constructs end.

`//` starts an ordinary comment that ends at the physical line ending. `/*` and `*/` delimit a block comment. Block comments can nest. `///` starts a documentation comment that ends at the line ending. Tools retain documentation comments as text without affecting programme execution.

Comments separate tokens in the surrounding source. Comment markers inside text literals are literal content. An unclosed block comment or stray `*/` is a lexical error. The three comment introducers and the block terminator are reserved and cannot be used as programmer-defined operators.

#### 3.2.4 Numeric and Boolean literals

`true` and `false` are Boolean literal tokens. Numeric literals use ASCII digits. A decimal integer contains one or more digits. Binary, octal and hexadecimal integers use `0b`/`0B`, `0o`/`0O` and `0x`/`0X`, respectively, followed by at least one digit valid for that radix.

A decimal fractional literal has digits on both sides of `.`. An optional decimal exponent consists of `e` or `E`, an optional sign and at least one decimal digit. A leading `+` or `-` is a separate operator. A sign after the exponent marker belongs to the literal. Leading zeroes do not imply octal notation.

Underscores are forbidden in every numeric literal, including integer, radix, fraction and exponent forms. `1000000` is a numeric literal and `1_000_000` is not. A malformed radix, incomplete exponent or immediately attached identifier suffix is a lexical error rather than implicit multiplication.

A numeric token retains its exact source digits and radix. Lexical recognition does not select a numeric type, precision or rounding mode. `1..3` tokenises as integer `1`, punctuation `..`, integer `3`.

#### 3.2.5 Text, scalar and raw literals

Double quotes delimit escaped text. Single quotes delimit a literal that decodes to exactly one Unicode scalar value. Ordinary quoted literals cannot contain physical newlines. Their escapes are `\\`, `\"`, `\'`, `\n`, `\r`, `\t`, `\0` and `\u{HEX}`, where `HEX` contains one to six hexadecimal digits and denotes a Unicode scalar value. Invalid or unknown escapes, surrogate values and code points above U+10FFFF are errors. Text literal contents are not normalised to NFC.

Raw text begins with `r"` or `r#"`, with further opening hashes permitted, and ends with a quotation mark followed by the matching number of hashes. Raw text does not decode escapes and can contain logical newlines. The source line ending conversion also applies inside multiline raw text. Literal prefixes and their delimiters are recognised at token boundaries before identifiers.

#### 3.2.6 Structural punctuation, operators and token boundaries

Structural tokens include `(`, `)`, `[`, `]`, `,`, `:`, `::`, `=`, `->` and the generic introducer `::<`, which consists of `::` followed by `<`. The punctuation tokens `{`, `}`, `;`, `.`, `..` and `...` receive their grammatical and semantic roles from the applicable language productions, not from lexical recognition alone.

Programmer-defined symbolic operators use non-reserved sequences from `! $ % & * + - / < = > ? @ ^ | ~` and assigned Unicode mathematical symbols that do not begin ordinary identifiers. Permitted nonspacing marks can follow those symbols. Operator spellings are compared after NFC normalisation. Default-ignorable characters, structural tokens and comment delimiters cannot form user-defined operator spellings. Section 8 governs fixity, applicability and precedence.

Outside syntactically recognised generic arguments, the lexer takes the longest permitted token independently of visible operator declarations and imports. Thus `a+-b` contains the operator token `+-`, while `a + -b` contains separate `+` and `-` tokens. `x=-1` contains the operator token `=-`, so `x = -1` separates assignment and sign.

Within generic arguments, the parser can consume leading `>` characters as closing delimiters and retain any remaining operator characters for further recognition. This exception depends on the syntactic `::<...>` context, not type inference or imported declarations.

#### 3.2.7 Forbidden controls, confusables and lexical diagnostics

Raw bidirectional formatting controls and non-ASCII hard line separators, including NEL, U+2028 and U+2029, are rejected in source. Literal escapes can express these data values. Default-ignorable characters are forbidden in identifier and operator spellings. When compared names in a relevant scope are established to be visually confusable, a diagnostic reports the resemblance without merging the names.

Lexical errors include malformed encoding, forbidden source characters, invalid identifier or operator characters, malformed numerals and escapes, unterminated quoted or raw literals, unterminated backtick identifiers and unbalanced block comments. Diagnostics retain the original source range. A valid token with no applicable grammatical or semantic interpretation is passed to the corresponding checker rather than silently retokenised.

### 3.3 Integrated grammar for the defined source constructs

Appendix K.4 is the controlling integrated grammar for Pollyaxis source. Its productions include the adopted declarations, contracts, recursive groups, operators, proof and evidence constructs, relationships and expression forms. Section 3.2 defines the lexical categories. Section 3.4 states additional source-boundary conditions. After parsing, each construct must satisfy its applicable static and mathematical rules.

The notation in Appendix K.4 uses `::=` for productions, `|` for alternatives, `[ ... ]` for optional material, `{ ... }` for repetition and a final unquoted `;` to end a production. Quoted strings denote source tokens. `IDENT`, `NUMBER`, `TEXT`, `SCALAR` and `SYMBOL` are lexical categories, and `EOF` marks the end of source.

### 3.4 Source boundaries and static grammar conditions

An item ends before the next unescaped keyword introducing an item at the same delimiter depth, an explicit semicolon or the end of its containing source. Each item permits one optional trailing semicolon. Empty items are invalid.

Line breaks and indentation do not delimit items. An item introducer cannot repair an unmatched nested delimiter. A semicolon separates grammatical items without imposing an execution order. A construct that introduces a containing scope must define its item boundaries.

Function and predicate parameters have explicit type descriptions. A `let` binding can have a type annotation, and a generic binder can have a kind annotation in the same colon position. Written generic binder lists and explicit generic argument lists must be nonempty.

Calls can have no arguments. Index suffixes can have zero indices syntactically, subject to the indexing contract. A nonempty comma list permits one trailing comma. `values[i,j]` is one indexing operation, while `values[i][j]` contains two. Parentheses group an expression without introducing tuples or unit values.

A qualified reference uses `name::name`, with further named segments permitted. A `::` followed by `<` introduces explicit generic application. In descriptor positions, the form is `Constructor::<Argument>`. Brackets in expressions denote indexing, and brackets in declarations denote generic binders. A parsed descriptor must also satisfy the applicable type and kind rules. `check` is an item that requests evidence, not an operation that returns a value within an expression.

A quantified body is a postfix expression optionally preceded by `not`, or a further quantified expression. A compound operator body must be parenthesised. A quantified expression used as an operand in a larger expression must also be grouped. The quantifier binder is scoped to its body, not its own domain. Section 10 defines the required checks on the logical AST and active binders.

An operator chain supplies the structure for fixity and grouping validation. The applicable syntactic information identifies prefix, infix and postfix roles, together with established grouping and associativity relationships. Only a unique justified syntax tree is admitted. Missing or conflicting grouping information, or more than one surviving tree, is an error.

Section 8 separately governs operator meaning. Parentheses are authoritative. Section 10 governs logical grouping, including implication and combinations with custom operators. Neither a universal precedence table nor an arbitrary parser convention resolves missing information.

Generic arguments are postfix expressions or callable descriptors under Appendix K.4. A compound operator expression used as an argument must be parenthesised. Within a generic argument list, a leading `>` closes the current context under Section 3.2.6. An operator containing `>` remains intact inside a parenthesised argument.

Whitespace or comments can separate the `::` and `<` tokens in a generic introducer, but `<` must be a complete token under the longest-token rule. Generic closing delimiters can be adjacent or separated by whitespace or comments. Parsing and source position do not establish an execution sequence.

### 3.5 Containing scopes and additional expression boundaries

Module braces delimit module items. Modules and entry declarations occur at source level. A module body does not contain nested module declarations. An unwrapped source unit has its own scope. Where its declarations require an identity, that identity comes from the resolved compilation context. Hierarchical module names do not grant private access to other modules.

The `item` production in Appendix K.4 contains the five core forms for pure declarations and checks. Item introducers apply only in their defined grammatical contexts. A `fn` required within a descriptor is part of that descriptor rather than a new source item. Every header and body must be complete before a following item boundary is accepted. Declaration separators are optional, and empty items are invalid.

A `local` expression contains only the specified local items. It forms a complete expression and must be grouped when used as an operand in a larger operator expression. Lambda bodies and conditional branches each contain one expression. Match arms require terminating semicolons. Nested delimiters prevent an internal semicolon from ending an outer arm.

Record construction consists of a named or parenthesised descriptor followed by field initialisers enclosed in braces. Conditional tests and match scrutinees are parenthesised to distinguish record construction from the braces enclosing branches. Field selection is a postfix suffix. Recognition of these forms does not establish representation access or type validity.

Callable descriptor arrows associate to the right. A constructor application suffix attaches to the immediately preceding named descriptor. Applying a suffix to an entire callable descriptor requires parentheses. A result with operation type is parenthesised when its effect annotation could be confused with the enclosing declaration's annotation. Callable descriptors can appear as generic arguments subject to kind checking. These productions add no generic kinds.

The bare identifier `_` is nonbinding only in a match payload pattern. Its backtick-escaped form is an ordinary binding name there. Both spellings retain their other lexical meanings outside patterns.

## 4. Declarations, references and scope

### 4.1 Pure values and functions

A declaration `let x = e` is a pure binding of `x` to the value of `e` and has no mutation semantics. A declaration `fn f(p: T) -> U = e` denotes a reusable pure calculation. Name uses resolve to established declarations, and dependencies follow those references independently of source position.

Duplicate declarations in the same scope and unresolved names produce diagnostics. Cyclic pure definitions are subject to the interpretation requirement in Section 7.3.

```pollyaxis
fn square(x: Number) -> Number = x * x
let result = square(base)
let base = 3
```

The reference from `result` to `base` is permitted independently of declaration order, subject to the applicable type and operator contracts. Reversing the two `let` declarations preserves their mathematical dependency.

### 4.2 Nominal axes

`axis identifier = expression` creates a distinct identity. Independently declared axes remain distinct even when their domains, labels, coordinates or lengths happen to agree. References and imports preserve the identity established by the original declaration. The initial description is supplied under Section 5.6.3. Explicit runtime creation through `Dimensions::freshAxis` follows Section 5.8.2. The identity rules are given in Section 6.

### 4.3 Predicates and generic binders

Predicate definitions are pure declarations that denote propositions. Their keywords are `predicate` and `check`. Predicates use explicit generic binders and lexical and module scopes. A free type or axis name in a predicate expression does not create an implicit generic parameter.

Predicate declarations follow the typed parameter and optional generic binder productions in Appendix K.4. Their expression bodies must denote propositions. `check` requests justification as a source item and cannot appear in expression position.

### 4.4 Modules, interfaces and ordinary names

#### 4.4.1 Module definitions and dependencies

A named module has one definition in the resolved programme input. Its name identifies a namespace rather than a filesystem layout or execution order. Matching names do not merge independent source fragments. Dependency versions are resolved before reference interpretation, without selecting competing definitions by search order. Explicitly named modules are declarations at source level, not runtime module values or module functors.

`import M as N` introduces the namespace alias `N`. Without `as`, the last segment of `M` is the alias. `from M import { x, y as z }` imports the selected public references. Its list must be nonempty. Unlisted names are not imported. Imports and re-exports preserve the original entity identity and the representation view exposed by the exporting interface.

A fully qualified reference can name a module in the resolved programme input without an alias. It is an explicit dependency. If its first segment has a lexical binding, lookup starts with that binding. Invalid use as a namespace is diagnosed rather than bypassed. A spelling with distinct possible module or member interpretations is ambiguous. Neither discovery order nor the longest matching prefix resolves that ambiguity.

Namespace imports do not activate all exported symbolic operators in unqualified notation. Section 8 governs their availability and selection.

#### 4.4.2 Public interfaces and representation views

A named module has at most one export list, at any item position. Without that list, its ordinary declarations are private. `export { x, y as z }` names locally defined or explicitly available references. Export names must be unique after normalisation, including entries that name the same origin. Exporting from an unwrapped source unit requires an explicitly named compilation interface.

For an accessible nominal record or variant type `T`, exporting `T` exposes its identity and admitted type and kind interface while hiding its fields and constructors. Exporting `T(..)` also exposes its complete declared representation. Selectively importing `T` receives the view exported by the source. It does not narrow a public representation.

A re-export can narrow a view but cannot reveal a representation hidden by every admitted incoming path. When several expressly admitted paths reach the same origin, the available view is the union of the information those paths legitimately expose.

An exported transparent alias exposes its defining equality, unlike an abstract nominal type that hides its representation. A public signature retains its applicable types, kinds, purity, effects and mathematical obligations. Every referenced type must be meaningful through an exposed identity, an exported transparent description or another admitted abstraction. An inaccessible private dependency is an interface defect unless an applicable abstraction accounts for it.

Function contract modes follow Section 7.2.1. Evidence exports follow Sections 9.3–9.3.1. Importing a predicate definition establishes no evidence for a particular instance.

#### 4.4.3 Lexical lookup and collisions

Declarations and imports are collected for each scope before ordinary lookup. Declaration and import order do not select a meaning. Lookup uses the nearest lexical scope that binds the name. Inner parameters and local definitions can shadow outer ordinary bindings.

Independent duplicate declarations in the same scope are errors. Competing imported origins require qualification or renaming rather than selection by operand type. Two admitted paths to one origin retain one entity.

Types, values and module aliases share one ordinary binding space. Generic and value parameters cannot collide within a declaration's binding context. Record fields and variant constructors belong to their owning type's member space. Capitalisation does not determine a name's category. Section 10.2 prohibits reuse of overlapping quantifier binders.

#### 4.4.4 Static interface cycles

An import cycle does not by itself define a cyclic value or type. Consider a finite alias fragment whose references have passed visibility checks. Let B be the binding positions, O the concrete declaration origins, R(b) the origins declared directly at b, and b → c an admitted import or re-export reference. The reachable origin sets are the least solution of

```math
S(b)=R(b)\cup\bigcup_{b\to c}S(c).
```

A required reference with no reachable origin is unresolved. One origin establishes a unique reference, and several origins establish a conflict. Illegal visibility edges and duplicate concrete declarations are rejected independently. A rootless cycle creates no entity. A diamond of aliases to one declaration retains one origin. An equivalent resolution procedure is permitted. Recursive values and types remain subject to their own formation rules.

#### 4.4.5 Import and observable behaviour

Import establishes interfaces and references without invoking operation bodies, arbitrary initialisers or external services. Validation of pure definitions and obligations from scoped checks do not create external initialisation effects. Observable setup is expressed by an explicit operation under the programme's dependencies. File location and import position add no execution order.

## 5. Values and dimensional structures

### 5.1 Unified family of dimensional values

Pollyaxis has one unified family of dimensional values that supports arbitrary dimensionality. Each dimension carries its own description. A value can combine dimensions identified by nominal identity with dimensions interpreted positionally.

Sections 5.6–5.8 define indexed values and the explicitly imported `Dimensions` interface. `Dimensions::Values::<S,T>` describes the family with structure argument `S` and element argument `T`, subject to Section 12’s kind and formation rules.

Dimensionality can change during execution. An operation’s result description can depend on its inputs and on established changes in dimensional structure. The applicable rules distinguish established incompatibility from unresolved correspondence or interpretation (Sections 6.7.2 and 14).

### 5.2 Distinct kinds of dimensions

Correspondence by identity and correspondence by position are separate capabilities. The former relies on an established dimension identity. The latter relies on the selected operator’s pairing contract. Each applies only under its own contract. The unified family retains whether a dimension is identified, positional or described by both properties.

Dimensional structure supports arbitrary rank. Section 5.6 defines coordinates and dimension occurrences, and Section 5.8 defines observation and creation during execution. Physical descriptor storage is private to the implementation under Section 15.8.

### 5.3 Changing dimensions and preserving meaning

Dimensions can be introduced or changed during execution. A calculation remains applicable when its mathematical meaning survives the change. Otherwise, the incompatibility is reported.

Construction, observation and transformation use the named interfaces in Sections 5.6–5.8 and the correspondence and coverage contracts in Section 6.7. The interfaces use ordinary qualified calls and generic application.

### 5.4 Terms and dimensions of relationships

A relationship can define its own terms and multidimensional structure independently of the dimensionality of its participants.

A relationship’s own terms have mathematical domains, applicable relational conditions and established identities where required. Their values can be independently supplied, derived, jointly constrained, multiply determined or underdetermined. The complete relationship determines the admissible assignments. Ownership of a term assigns it no permanent input or output role.

Term existence, applicability, value determination and evidence are distinct. A relationship is permitted to exist with an undefined or inapplicable term when its conditions admit that configuration. Changes to terms, identities and governing conditions are assessed within the complete collective transformation under Sections 2.1 and 15.4–15.5. Section 6.4 governs identity continuity. Preserving a relationship’s identity does not automatically preserve the identity of each term.

A relationship’s dimensional structure is defined by its mathematical domains, identities, constraints and relationships within the complete semantic configuration. Admissible collective transformations can change that structure. The applicable conditions determine whether the change preserves meaning, changes the permitted configurations, introduces degrees of freedom or loses information.

Ambient dimension, intrinsic dimension, coordinate representation, independent degrees of freedom and the number of related things are distinct where those concepts apply. Non-numeric domains require neither the rank of a vector space nor a geometric interpretation. Section 6.4 governs identity continuity through dimensional change. Dimensional equivalence alone does not establish nominal identity.

The terms and dimensions of relationships are distinct from the indexed dimensional values in Section 5.1.

### 5.5 User-defined records, variants and aliases

A `record` or `variant` declaration introduces a nominal type identity. Independently declared types remain distinct even when their representations agree. Imports preserve the original identity. `alias A = T` names the admitted descriptor on its right without introducing another type identity. Generic arguments satisfy the kind, nominal identity and correspondence rules in Sections 6 and 12–13.

A record is a labelled product with unique NFC field names. Construction supplies each declared field exactly once with a value satisfying its descriptor and mathematical obligations. The order of fields in source changes neither the labelled pure value nor the order of independent effects.

`value.field` selects an accessible declared field. It provides neither method dispatch nor mutation. Record values are immutable. A reference held in a field retains its own validity and change contract.

A variant value carries its type, one constructor tag and its payload. Constructor names are local to the type. Construction uses ordinary calls, including empty calls for nullary constructors. A constructor has the generic binders of its owning type. Distinct constructor tags remain distinct even for equal payloads. Payload order identifies the declared data roles rather than execution order.

An empty record has one value per valid type instantiation. An empty variant has no values. Neither rule introduces a default null value. Type identity does not assign an allocation identity to every ordinary value. The product and sum interpretations do not automatically derive equality operators for payload types.

Section 4.4.2 governs exports that hide a representation. A recursive type requires an admitted formation rule. A cycle of transparent aliases does not establish a type merely because name lookup terminates. These data declarations remain distinct from a relationship’s own terms and identity continuity.

### 5.6 Indexed dimensional descriptions and construction

#### 5.6.1 Occurrences, component domains and joint coordinates

For an indexed dimensional value, let $`J`$ be its dimension occurrences and $`D_j`$ the admitted coordinate domain of occurrence $`j`$. An identified occurrence refers to an established nominal axis. A positional occurrence retains the ordering information required by its operation. A description can carry both properties.

An occurrence is distinct from the axis it references. A value relating one person to another can contain two occurrences of the same axis without identifying the arguments or selecting a diagonal.

The complete coordinate domain is

```math
Q\subseteq\prod_{j\in J}D_j.
```

For element domain $`T`$, the value has mathematical interpretation $`v:Q\to T`$. Its description retains the nominal references, component domains and complete joint condition. The full product is the rectangular case. A proper subset describes ragged or jointly constrained coordinates. Replacing the joint condition with independent component domains or pairwise projections is invalid when the replacement loses that condition.

This account defines indexed values, separately from a relationship’s own terms, intrinsic dimensionality and the other concepts in Section 5.4. It requires no particular storage tuple, enumeration strategy or maximum rank. Symbolic descriptions of occurrences and coordinate domains follow their formation and observation contracts.

An ordered positional domain supplies an enumeration $`e:\mathrm{Fin}(n)\to D`$ that establishes positions and coordinate occurrences. Coordinates need not be numeric. Repeated display labels do not merge distinct occurrences. Lookup by label alone is ambiguous when the domain does not otherwise distinguish the requested occurrence. Each coordinate contract determines its indexing convention rather than assuming a universal base of zero or one.

An absent coordinate, a present value denoting absence in the application, and unresolved membership are distinct. Omission from physical storage does not establish zero, absence or nonmembership. A sparse representation must preserve its declared interpretation.

#### 5.6.2 Rank zero and empty domains

The empty product contains one empty coordinate. The canonical scalar space has rank zero and domain $`\{()\}`$. A product of positive rank with an empty factor has an empty coordinate domain. A restricted space of rank zero can also exclude its empty coordinate. An empty domain supplies no implicit scalar or default value.

#### 5.6.3 Construction and inspection interfaces

The `Dimensions` namespace is an explicit library dependency. Its interfaces describe axes and axis references, dimension occurrences, spaces, coordinate assignments, mappings, domain policies and indexed values. The forms below are ordinary qualified calls rather than reserved keywords. Type and kind formation follows the established rules for structure kinds and results that depend on their inputs. The notation does not introduce arbitrary generics indexed by values.

| Interface | Argument and result contract |
|---|---|
| `axisDescription(domain)` | Supply a valid initial description for an `axis` declaration. The initial domain does not prohibit a later admissible domain change. |
| `identified(axis, domain)` | Associate an existing axis identity with an applicable coordinate domain, without creating an identity. |
| `positional(orderedDomain)` | Supply the explicit positional interpretation and its coordinate enumeration. |
| `scalarSpace()` | Supply the canonical space of rank zero. |
| `product(leftSpace, rightSpace)` | Retain separate occurrences from both descriptions and use the product of their complete coordinate domains. |
| `subspace(space, jointDomain)` | Require the new joint domain to be a subset of the original domain and retain the occurrence descriptions. |
| `generate(space, producer)` | Define a value on exactly that space by $`v(q)=producer(q)`$. The producer is pure and its definedness and result obligations hold over the admitted domain. |
| `spaceOf(value)` | Return the description of that value, rather than a mutable global latest description. |
| `slots(space)` | Return the applicable occurrence description, without inventing an enumeration for a symbolic or unordered family. |
| `domain(space)` | Return its complete joint coordinate domain. |
| `axisOf(slot)` | Return the established axis reference for an identified occurrence. It does not infer an identity for an anonymous positional occurrence. |
| `coordinateDomain(slot)` | Return the occurrence's component coordinate domain. |
| `coordinate(space, bindings)` | Establish an assignment to exactly the required occurrences, with valid component values and membership in the joint domain. |
| `at(value, coordinate)` | Read the element at an admitted complete coordinate. |

The observation contract specifies the symbolic or concrete information established by inspection. Inspection is limited to the semantic information admitted by each interface; physical storage remains private. Enumeration, termination and solver completeness require their own contracts.

For this family, `v[c1,...,cn]` supplies a complete coordinate list in the descriptor’s established presentation order. It requires exactly that number of coordinates and membership in $`Q`$. Indexing neither flattens storage nor performs partial slicing implicitly. On the canonical scalar space, `v[]` reads the scalar.

An unordered or symbolically indexed family of occurrences uses `coordinate(space, bindings)` instead of an invented presentation order. User-defined indexing operations retain their own contracts.

### 5.7 Coordinate transformations

#### 5.7.1 Reindexing through a total backward map

Given $`v:Q\to T`$, a target space with coordinate domain $`U`$, and an admitted total read map $`\rho:U\to Q`$, reindexing is

```math
R_\rho(v)(u)=v(\rho(u)).
```

`reindex(value, targetSpace, backmap)` maps a requested result coordinate to its source coordinate. The source and target descriptions, occurrence references and conversions must satisfy the operation’s contract. `backmap(sourceSpace, targetSpace, readSource)` constructs a candidate map description whose totality and range obligations must be established before admission. A forward map supplies no implicit inverse. Partial or multivalued relations follow the separate contracts in Section 6.7.4.

Reindexing is pure. It does not mutate its source, change every alias of an axis or impose an observable iteration order. Physical copying and sharing remain private where the required observations are preserved.

<a id="figure-body-reindexing-map"></a>

![Reindexing from U through Q to T](figures/figure-5-1.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart TB
  U["U · target coordinate domain"] -->|"ρ · total read map"| Q["Q · source coordinate domain"]
  Q -->|"v"| T["T · element domain"]
  U -->|"Rρ(v)"| T
```

</details>

**Figure 5.1. Reindexing through a total read map.** Reindexing reads through the total map $`\rho`$ from target coordinates to source coordinates. Both routes from $`U`$ to $`T`$ give the same value. Arrows denote mathematical maps.

For the identity read map, $`R_{id}(v)=v`$. If $`\sigma:W\to U`$, then

```math
R_\sigma(R_\rho(v))=R_{\rho\circ\sigma}(v).
```

A bijective read map has an inverse reindexing that recovers the original value. A surjective read map preserves distinctions between all source functions: equality after composition implies equality at every source coordinate.

For the full function space with at least two distinguishable element values, a nonsurjective read map loses distinctions at omitted coordinates. Restricted value contracts can establish stronger results. These properties concern coordinate information; nominal identity, compatible units, evidence transfer and contextual equivalence require their respective justifications.

#### 5.7.2 Distinct operation contracts

| Interface | Defined transformation |
|---|---|
| `reorder(v, slotPermutation)` | Transport the occurrence description and complete joint domain through the specified permutation and its induced coordinate bijection. Retain identified axes; change positional interpretation only as stated by the transformation. |
| `restrict(v, subdomain)` | Require $`U\subseteq Q`$ and read through the inclusion $`U\to Q`$. The coordinate loss is the requested selection. |
| `slice(v, slot, coordinate)` | Fix one component and retain the corresponding fibre of the complete joint domain. An invalid component is rejected. A valid component can have an empty joint fibre. |
| `reshape(v, targetSpace, bijection)` | Require a specified bijection between the complete coordinate domains, in the required read orientation or with a justified inverse. Equal finite cardinalities alone do not select it. |
| `broadcast(v, extraSpace)` | On $`Q\times E`$, define $`w(q,e)=v(q)`$. The additional space and its axis uses are supplied explicitly. |
| `lift(v, extraSpace, rule)` | On $`Q\times E`$, define $`w(q,e)=rule(q,v(q),e)`$ under the pure rule's contract. |
| `extend(v, targetSpace, embedding, initialiser)` | Require an injection $`i:Q\to U`$. Preserve $`w(i(q))=v(q)`$ and initialise each coordinate outside $`i(Q)`$ through the supplied pure rule. |
| `collapse(v, projection)` | For a surjection $`q:Q\to U`$, require $`v`$ to be constant on every fibre. The unique result satisfies $`w(q(x))=v(x)`$. |
| `reduce(v, projection, reducer)` | Combine each fibre under its explicit reducer contract. The contract covers empty fibres, ordering, grouping and nontermination. |
| `interpolate(v, targetSpace, method)` | Use an admitted sampling, geometry, method and boundary contract. This is explicit value synthesis, not inferred coordinate equality. |
| `map(f, v)` | Apply the pure element function pointwise on the same admitted descriptor: $`w(q)=f(v(q))`$. |

Broadcast into an empty additional domain produces an empty value. When the source domain is nonempty, the result does not retain all source distinctions. An extension embedding is injective so that distinct old coordinates cannot demand different preserved values at one new coordinate. A transformation that combines several old coordinates at one new coordinate instead requires an explicit reduction or proof that the value is constant on each fibre.

`collapse` removes a dimension without selection or reduction only when the relevant fibre values agree. It does not select a first representative. The reducer or other chosen contract determines the result for an empty fibre.

Repeated reference to an axis does not implicitly select a diagonal or sum over an occurrence. Diagonals use explicit reindexing. Contractions use explicit joining and reduction over selected occurrences.

Ordering and grouping laws apply to the actual element operation. Associativity over exact real numbers does not justify arbitrary regrouping in finite-precision arithmetic. Operations on text, Boolean values, records and references retain their respective combination contracts.

### 5.8 Dimensional descriptions during execution

#### 5.8.1 Descriptions of values and complete changes

Pure transformations produce values with the descriptions determined by their contracts. A later value can have a different coordinate domain or rank while retaining relevant axis identities. A function generic over dimensions uses the description and obligations of its actual argument, not assumptions fixed by an earlier call.

Live relationships and observable references follow their observation and change contracts. A complete collective change can alter dimensions, values, relationships and evidence together. A partly updated pair of shape and data is not a semantic configuration. Earlier evidence remains tied to its proposition, domain and assumptions unless Section 9.3.1’s applicability or transfer requirements are established.

#### 5.8.2 Fresh runtime axis identities

`Dimensions::freshAxis(description)` creates an identity and returns an admitted `Dimensions::AxisReference`. The description must satisfy the formation conditions for an axis description. At commitment, the resulting identity is fresh relative to established identities in its semantic scope and to other identities created in the same complete transition. Reusing a physical identity representation does not redirect retained references.

The operation uses the `Dimensions::IdentityCreation` effect interface under Section 15.9. Creating an identity differs from adding an occurrence of an existing axis. Pure descriptor copying and reindexing create no identity. Private preparation and rejected proposals publish no axis. The identified contribution and complete commitment determine the occurrence, not the number of internal retries.

Source `axis` declarations follow Section 4.2. The pure `local` grammar contains no axis declaration. `Dimensions::freshAxis` is invoked only in an admitted operation context. Its contract prescribes no allocator, clock or algorithm for generating identifiers.

## 6. Identity, compatibility and correspondence

### 6.1 Three separate judgements

Pollyaxis distinguishes:

1. **Nominal identity:** two references denote an identity established by one axis declaration, one committed `Dimensions::freshAxis` creation, or a recognised reference that preserves identity.
2. **Mathematical or structural compatibility:** two dimension descriptions satisfy a particular operation's applicability rule.
3. **Mathematical correspondence:** the coordinates or positions participating in an operation have a uniquely determined relationship, including any necessary domain policy or explicitly supplied mapping.

Structural compatibility preserves independent nominal identities. Equal names, extents, ranks, element types or coordinate samples are insufficient to establish nominal identity. Combining different coordinate domains requires an applicable domain policy.

### 6.2 Automatic correspondence

Automatic correspondence requires one unambiguous mapping established by the operation’s mathematical requirements. The evidence can come from retained nominal identities with compatible domains or an explicitly positional operation with a unique pairing. Reordering identified dimensions preserves an established identity relationship.

Where several correspondences remain possible, the programme must establish the intended one. Differing coordinate domains require an explicit mapping or domain policy. Coordinate discard, value synthesis, interpolation and selection among alternative mappings require an explicit operation or policy supported by the required evidence.

Section 6.7 defines the identity-exact and positional-exact contracts, uniqueness judgements and coverage policies for `Dimensions`. Other operations supply their own admitted contracts. Equal extents or similar structure alone establish no correspondence by identity.

### 6.3 Dimensional descriptions under an operation contract

An operation’s mathematical contract determines its admissibility and result description. Correspondence by identity remains distinct from correspondence by position. When no unambiguous correspondence is mathematically established, the programme supplies an explicit mapping or domain policy.

The `Dimensions` interfaces in Sections 5.6–5.8 and 6.7 use ordinary calls and follow their stated operation contracts.

### 6.4 Identity of relationships

A relationship occurrence has a nominal identity independent of its current mathematical form, extension and participants. Independently established occurrences remain distinct even when their current conditions and participants are mathematically equivalent. A reference to the same occurrence preserves its identity under the applicable reference rules. Nominal identity, equality of mathematical meaning and structural compatibility are separate judgements. Equal current descriptions do not establish any of these judgements by themselves.

A relationship retains its nominal identity through a proposed collective change only when an applicable, explicitly established identity preservation relation holds for that complete change. The relation is assessed across the starting and resulting configurations and their relationship before atomic commitment.

Its conditions can depend on the relationship kind, mathematical conditions, configuration and admissible evidence. Changes to values, participants, dimensions and governing conditions are assessed under that relation. Reusing an identifier or preserving a similar structure does not establish continuity. No universal structural invariant or exhaustive catalogue of permitted changes is imposed. The nominal axis rule in Section 6.1 does not itself define how a relationship is declared.

### 6.5 Existence and participation in a configuration

Relationship existence, current participation, mathematical satisfaction and observable behaviour are distinct semantic properties. Their mathematical conditions apply to the complete semantic configuration. An identified relationship is permitted to exist without participants when its conditions admit that configuration. Empty participation establishes neither nonexistence nor an empty set of satisfying configurations. Lack of current observable effect does not establish absence.

A change to relationship existence or participation is assessed as part of the complete collective transformation under Sections 2.1 and 15.4–15.5. Retaining its nominal identity requires the identity preservation relation in Section 6.4. The language imposes no universal lifecycle, participant count or fixed topology. Referring to an established identity is distinct from the existence of its relationship in a particular configuration.

### 6.6 Relational identity judgements for related things

Pollyaxis distinguishes nominal identity, mathematical equality, structural isomorphism, observational equivalence and other explicitly defined relational equivalences. Relational information establishes an identity or equivalence judgement only under an applicable mathematical rule with admissible evidence. The conclusion is limited to the judgement established by that rule. Structural resemblance or observational indistinguishability alone does not establish nominal identity.

Objects defined through equivalence classes or other relational conditions have the identity conditions of that construction. Those conditions do not automatically merge independently established nominal identities. Each identity or equivalence judgement applies to its semantic configuration. Changes to supporting relationships or evidence require reassessment under Sections 9 and 15.3–15.5. The separate rules for nominal axes and relationship occurrences in Sections 6.1 and 6.4 continue to apply.


### 6.7 Dimensional correspondence and domain policies

#### 6.7.1 Correspondence information and exact contracts

For an operation $`o`$ in semantic configuration $`C`$, a candidate correspondence retains the participating occurrence mapping, coordinate relations, relevant nominal identities, result domain policy and required conversions. Let $`M(o,C)`$ be the admissible semantic candidates under that contract. Automatic use requires evidence that exactly one candidate applies.

Different derivations of the same mapping are not different mappings. Distinct occurrence correspondences do not become equal because their current element values agree or their domains are empty.

Under the identity-exact pointwise contract, each participating identified occurrence has one unambiguous counterpart referring to the same nominal axis with compatible coordinate interpretation. The complete joint domains agree under that correspondence. The result retains the first operand’s descriptor presentation, with the other operand interpreted through the established map. Operand order here determines presentation only.

Unpaired occurrences, unresolved conversions, repeated occurrences with ambiguous identity pairing and different coordinate coverage do not trigger implicit exact alignment.

Under the positional-exact pointwise contract, finite ordered occurrence presentations have equal rank. Paired coordinate domains have equal extents and established enumerations. For enumerations $`e_L`$ and $`e_R`$, coordinate $`e_L(k)`$ pairs with $`e_R(k)`$. This contract does not expand trailing singleton dimensions implicitly. Broadcasting follows Section 5.7.2. A description combining identified and positional dimensions requires an explicit applicable matching plan.

Repeated use of a nominal axis is permitted. Two occurrences on each side can admit both straight and exchanged pairings. The shared axis identity does not select between them. An explicit occurrence mapping or an operation’s role contract can establish the intended correspondence. A displayed role name does not thereby create a nominal identity.

#### 6.7.2 Uniqueness, ambiguity, incompatibility and unresolved evidence

The correspondence judgement distinguishes the following cases.

| Established information | Judgement |
|---|---|
| One applicable semantic mapping, with every competing candidate excluded or proved equivalent under the operation's correspondence equality | Unique correspondence |
| Two distinct established admissible mappings | Ambiguous correspondence |
| All applicable possibilities excluded | Incompatible correspondence |
| A possible competing mapping or required condition remains unresolved | Unresolved correspondence or uniqueness |

For a finite fragment of occurrences, the reference check collects established and unresolved possible pairings. It examines complete occurrence matchings, coordinate maps and joint conditions. An equivalent matching or constraint procedure can avoid enumeration.

An unresolved edge that cannot belong to a complete candidate does not block a uniqueness proof. Finding one mapping does not establish uniqueness while another remains possible.

A uniqueness proof for symbolic or infinite domains need not enumerate candidates. Solver failure and resource limits establish neither uniqueness nor nonexistence. These correspondence judgements remain distinct from the operator viability rules in Section 8.

#### 6.7.3 Coverage and tagged absence

After an admitted correspondence establishes a common coordinate interpretation, a domain policy specifies the result domain. The constructors of `Dimensions::DomainPolicy` have these contracts:

| Constructor | Result domain |
|---|---|
| `Exact()` | Require equal complete source domains under the correspondence. |
| `Inner()` | Use their complete intersection. |
| `Outer()` | Use their complete union. |
| `Left()` | Use the left domain. |
| `Right()` | Use the right domain. |

A user-defined policy specifies its result domain and justified relations for reading source values. The listed policies are not an exhaustive catalogue of transformations. A mismatch selects none implicitly.

`Dimensions::align(left, right, correspondence, policy)` returns aligned views on the selected domain. Each side provides `Present(value)` where an admitted source value exists and `Absent()` where the selected policy establishes absence. Presence is a tagged sum rather than a numerical sentinel. Unresolved membership and unresolved reads remain unresolved. The interface supplies no implicit zero, empty text, NaN or interpolated value.

`Dimensions::fill(alignedSide, provider)` supplies the explicitly requested values at coordinates established to be absent. A later combination must either accept the presence cases or establish the required complete filling. A present value denoting absence in the application remains distinct from an absent coordinate.

#### 6.7.4 Partial and multivalued relations

An explicit coordinate relation can be partial, one-to-one, one-to-many or many-to-one where its operation permits. The relation establishes neither an inverse nor a unique value transformation. If several source candidates correspond to one result coordinate, the operation requires a uniqueness proof, a result containing a set or multiset, or an explicit selector or reducer. If none corresponds, the selected absence or initialisation contract applies. Unit conversions and coordinate system conversions retain their own obligations.

Exact positional pairing, broadcasting, diagonal selection, contraction and interpolation retain distinct contracts even when an engine reuses the same coordinate mapping mechanism. Programmer-defined operators can combine these capabilities under other admitted contracts without bypassing identity, domain or evidence requirements.

## 7. Functions and generic mathematical requirements

### 7.1 Pure function meaning

Pure `fn` expressions are defined by their signatures, bodies and mathematical dependencies. Functions can accept arbitrary dimension counts. A result description can differ from or depend on its inputs, including their dimensional changes. The meaning of a function call follows these dependencies independently of source order.

### 7.2 Requirements inferred from operations

Mathematical requirements can be inferred from the operations in a function body or stated explicitly. Every application must establish one unambiguous mathematical interpretation. Unestablished obligations remain available for subsequent checking.

A *generic obligation* is a condition carried through a function’s interface that requires concrete evidence for the corresponding argument.

#### 7.2.1 Inferred, complete and partial contracts

A function has an inferred contract, a complete explicit contract or a partial explicit contract.

When no obligation clause is written, the function’s mathematical requirements are inferred from its body and applicable operation contracts. Requirements not established by the signature or applicable local evidence remain in its interface.

A complete explicit contract states the caller’s additional obligations. The definition must be justified under those conditions, the established signature facts and applicable evidence. The checker does not silently append further caller requirements. An incomplete proof of sufficiency remains unresolved rather than establishing a counterexample.

A partial explicit contract states some caller requirements and expressly permits inference of the remainder. Its interface retains both the written conditions and the additional inferred requirements.

The source must distinguish complete and partial annotations. The same rules apply to private and exported definitions. Export preserves the resulting mathematical contract, including its applicable identities, domains, scope and evidence boundaries.

Requirements retain their logical relationships. Clause position creates no checking or execution order. Conditions concerning a collective transformation apply to the complete transformation under Sections 2.1 and 15.5, rather than requiring its contributions to be independently admissible.

### 7.3 Cyclic pure definitions

A cyclic pure declaration requires an established mathematical interpretation before its validity can be determined.

### 7.4 Pure local definitions and callable values

`local { ... } in e` introduces a lexical group of pure value, function, predicate and check items, with result expression `e`. Local bindings are visible throughout the group and its result, subject to recursion validity. Their textual positions do not form an assignment sequence.

Local checks retain their evidence obligations and the applicable classification for static or runtime checking. Enclosing the group in an operation body does not make its bindings effectful. The local production contains no type or fresh axis declarations.

A pure callable descriptor is `fn(T, ...) -> R`. A lambda declares typed parameters, a result descriptor and a pure expression body. It captures lexical bindings rather than bindings supplied later by a caller. Captured references retain their identity and resource validity contracts. Capture alone neither copies the resource nor extends its lifetime.

Named generic functions use explicit instantiation or the established local inference rules. Callable syntax alone adds neither higher-rank polymorphism, implicit partial application nor new generic kinds.

Agreement on sampled arguments does not establish equality of callables.

## 8. Operators, contracts and resolution

### 8.1 Programmer-defined operators

Programmers can define additional meanings for existing operator symbols and introduce new symbols under declared mathematical and dimensional contracts. Each definition describes its applicability and result. Competing meanings require an established, unambiguous mathematical interpretation. Declaration and import order never decide between them.

### 8.2 Visibility, fixity and expression grouping

Operator definitions are scoped to named modules and made available through explicit import or qualification. Fixity is declared, with prefix, infix and postfix uses distinguished. Parentheses are authoritative. Mixed operators without an established grouping relation require explicit parentheses.

Section 3.2 defines operator glyphs and Unicode treatment. Appendix K.4 and Section 4.4 define ordinary qualified names.

### 8.3 Applicability versus invocation preconditions

Operator **applicability** determines whether a definition can be selected for the operand types, dimensions and established mathematical relations. An **invocation precondition** constrains an operation already selected. A precondition depending on a value cannot silently select a different overload. Failure of that precondition does not authorise arbitrary reselection.

Selection establishes the operator meaning. Invocation checking establishes whether that operation is valid for the concrete situation.

### 8.4 Unresolved and competing operator candidates

A candidate whose applicability is established neither true nor false retains an explicit unresolved obligation. When one unresolved candidate remains in a generic definition, its condition can be carried as a caller obligation. At a concrete invocation, that obligation must be discharged before the operation is accepted.

An unqualified occurrence is ambiguous when two viable candidates with non-equivalent meanings remain. This includes the case of one established candidate and one unresolved candidate. The checker cannot select arbitrarily.

Where qualification identifies a declaration, its applicability obligation must still be discharged. An expected result type can constrain generic inference under Section 13 but cannot select an operator.

Ordinary imports and qualified names follow Section 4.4. Declaration and import order do not resolve ambiguity.

## 9. Predicates, constraints and evidence

### 9.1 Predicates denote propositions

A programmer can define pure mathematical predicates using `predicate`. A predicate denotes a proposition through a computation or condition. Whether a particular instance is established true or false is an evidence judgement. `check` requests justification.

`check P` creates an evidence obligation for proposition `P`. Discharge requires admissible evidence under an established justification rule. Boolean evaluation alone is admissible evidence only where such a rule establishes it.

### 9.2 Evidence judgements

Constraint evidence has three distinguishable outcomes:

- **Established true:** admissible evidence justifies the proposition in the relevant scope.
- **Established false:** admissible counterevidence justifies its negation or falsity in the relevant scope.
- **Unresolved:** the available evidence establishes neither outcome.

Failure to establish a proof does not entail falsity. Contradictory evidence is a diagnostic and cannot justify unrelated claims.

### 9.3 Evidence provenance and scope

Evidence identifies its source, scope and justification. Nominal axis declarations establish only identity facts. A checked mapping establishes only the checked properties. A finite sample does not prove a universal statement.

A derivation concludes only what follows from admissible premises and rules. Circular justification cannot discharge an obligation. This includes an operator candidate justifying its own applicability.

A generic assumption is available conditionally during checking and remains a caller obligation. Importing a predicate transfers its definition, not evidence for an arbitrary instance. Evidence is scoped to the proposition, instantiation, domain and state for which it was established.

For a proposed collective change, assessment covers the complete relation between the starting and resulting configurations. Evidence remains applicable while its proposition, assumptions, scope, provenance and justification remain valid. Affected evidence is reconsidered. Unresolved applicability leaves the corresponding obligation unresolved. Operator applicability remains separate from invocation preconditions.

Runtime evidence is admitted only when the applicable language rule classifies the obligation as runtime-checkable.

### 9.3.1 Justification applicability and alternative support

A retained or reused justification identifies its exact proposition and scope, admitted rule or certificate, instantiated premises, relevant definitions, applicability conditions and required provenance. Justifications for the same proposition remain distinct where their grounds or applicability differ. Premises jointly required by one inference remain distinct from alternative sufficient inferences. A representation can share or factor support only when it preserves those meanings, validity and provenance.

A justification is usable only while its assumptions, conclusion, rule and scope remain applicable. Transferring it to a changed proposition, domain, nominal identity or governing condition requires an admitted argument covering the complete collective change. Unaffected evidence can be reused.

Failed or unresolved applicability does not establish falsity. Losing one justification does not invalidate the conclusion when another complete, currently applicable admissible justification remains.

Ungrounded circular support cannot establish a conclusion. A cyclic, inductive or coinductive derivation is admissible only under its soundness rules. One complete, currently applicable admissible justification is sufficient for an ordinary evidence obligation. Enumerating all alternatives is not required.

Contracts requiring completeness, independent sources, absence of solutions or other stronger evidence retain those requirements. Known applicable contradictory evidence follows the diagnostic rules in Section 9.2.

Justification maintenance and reassessment apply to the complete collective transformation under Sections 15.3–15.5. Private maintenance steps establish neither additional semantic configurations nor a universal chronology.

### 9.3.2 Finite positive justification reference account

For this reference fragment, let $`S`$ be a finite set of fully scoped statements in one compatible assumption context. Let $`B_C\subseteq S`$ contain conclusions with independently admitted starting justifications. Let $`R_C`$ contain finitely many checked positive inference instances applicable in assessment context $`C`$. Each instance has a finite premise set within $`S`$ and one conclusion in $`S`$. Applicability includes rule validity, instantiation, scope and side conditions. Unknown applicability establishes neither a rule nor a root.

The grounded closure is defined by

```math
X_0=B_C,\qquad
X_{n+1}=X_n\cup\{q\mid(P\Rightarrow q)\in R_C,\ P\subseteq X_n\}.
```

Each admitted conclusion retains a witness to its starting justification or rule instance. The least fixed point $`X_*`$ contains exactly the conclusions with finite grounded derivations from these roots and rules. The sets increase within finite $`S`$, so there are at most $`|S|`$ strict enlargements.

<a id="figure-body-alternative-justifications"></a>

![Combining joint premises and alternative justifications](figures/figure-9-1.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart TB
  subgraph roots["Admitted starting justifications"]
    a["a"]
    b["b"]
    c["c"]
  end
  subgraph rules["Checked rules applicable in C"]
    ab_rule["{a, b} ⇒ q"]
    c_rule["{c} ⇒ q"]
  end
  a --> ab_rule
  b --> ab_rule
  c --> c_rule
  ab_rule --> q["q"]
  c_rule --> q
```

</details>

**Figure 9.1. Joint premises and alternative justifications.** Finite positive example: $`a`$, $`b`$ and $`c`$ have admitted starting justifications in one compatible assumption context. Each checked rule is applicable in $`C`$. The first derivation of $`q`$ requires both $`a`$ and $`b`$; the second requires $`c`$. Arrows show support dependencies.

Induction on the construction establishes soundness. Induction on finite derivation height establishes completeness for this fragment. An equivalent worklist or parallel procedure is permitted to compute the same closure. The rounds describe a proof procedure rather than stages of programme execution.

A cycle without an admitted root establishes no conclusion through this construction. A correct maintenance procedure preserves that result when a previously applicable root is withdrawn. Absence from this closure establishes that no derivation exists from this particular closed collection. Logical negation and absence of every possible proof require separate justification.

This fragment uses ordinary positive reasoning under the stated premises. Inference sensitive to resources, default negation, recursion that generates rules, and inductive or coinductive certificates require their own admitted rules. The fragment prescribes no universal logic, evidence representation, search order or permanent proof archive.

### 9.4 Checks and diagnostics

An established true fact can discharge the matching obligation. Counterevidence records an established false outcome. Insufficient evidence leaves the check unresolved rather than passed or proved false. Failure of an invocation precondition does not authorise another operator selection.

An unresolved `check` crosses the execution boundary only when its language rule explicitly classifies the obligation as runtime-checkable. An unresolved static-required obligation cannot cross that boundary. The applicable language rule defines the classification and runtime evidence contract for each concrete `check` position.

## 10. Quantification and logical expressions

### 10.1 Quantifiers with explicit domains

Quantifiers use the following source forms:

```pollyaxis
forall x in D: P(x)
exists x in D: P(x)
```

These forms denote pure propositions with ordinary classical quantifier meaning over the explicitly established domain `D`. The bound name has lexical scope in the body. The domain is part of the proposition and its evidence obligation. A finite sample of an unknown or larger domain does not prove a universal statement over that domain.

Mathematically, where the domain is established as a set of values and `P` is a proposition on its members:

```math
\forall x\in D\;P(x) \quad\text{and}\quad \exists x\in D\;P(x)
```

have their usual classical interpretation. Over an established empty domain, the universal proposition is true and the existential proposition is false. Establishing a universal over a finite nonempty domain requires admissible coverage or a valid general proof. An admissible witness can establish an existential.

If the quantified domain changes, earlier justification remains tied to its original domain and conditions. Quantifier meaning does not depend on enumeration strategy.

### 10.2 Nested quantifiers and lexical boundaries

Quantified bodies have explicit lexical boundaries. Parentheses mark whether logical composition belongs inside a quantified body or outside it. The order of nested quantifiers can change meaning and must be preserved. Ambiguous unparenthesised mixed forms are rejected.

A binder cannot shadow an overlapping active quantifier binding with the same name. Disjoint quantified scopes can reuse the name.

### 10.3 Logical connectives and grouping

`not` binds more tightly than `and`, and `and` more tightly than `or`. Repeated `and` and repeated `or` associate to the left in the syntax tree. This association prescribes neither temporal ordering nor short-circuit evaluation.

`implies` is a logical keyword. The form `p implies q` requires two unambiguous operands. Parentheses are required when an implication operand has an unparenthesised binary connective at its outermost level, and for chained implications. Mixing a custom operator with a logical connective also requires parentheses when no grouping relationship is established.

```pollyaxis
not p and q
p or q and r
p implies q
(p and q) implies r
p implies (q or r)
```

The names `p`, `q` and `r` denote pure propositions. The first expression groups as `(not p) and q`, and the second as `p or (q and r)`. The forms `p and q implies r` and `p implies q implies r` require parentheses.

### 10.4 Normative logical AST validity checks

The logical syntax tree distinguishes `Not(P)`, `And(P,Q)`, `Or(P,Q)`, `Implies(P,Q)`, `Forall(name,domain,P)`, `Exists(name,domain,P)` and `Atom(expression)`. The tree retains its parse grouping for these validity checks:

- **Implication grouping:** An implication operand with an unparenthesised binary connective at its outermost level, or a chained implication at that level, violates `E_IMPLICATION_GROUPING`.
- **Quantifier binder shadowing:** A binder name already active in an enclosing quantified body violates `E_BINDER_SHADOW`. A name leaves the active set at the close of that body.
- **Unrelated custom operator grouping:** Mixing an operator and logical connective without a defined grouping relation and without parentheses violates `E_OPERATOR_GROUPING`.
- **Evidence boundary:** `check P` creates an obligation.

The normative diagnostic identifiers in this section are `E_IMPLICATION_GROUPING`, `E_BINDER_SHADOW` and `E_OPERATOR_GROUPING`.

Section 3.4 and Appendix K.4 define quantified body boundaries and their integration with expressions. The AST constraints apply independently of parser representation.

## 11. Expression composition, indexing and generic application

### 11.1 Expression classes and grouping

Expression syntax distinguishes primary expressions, postfix applications, prefix operations, infix operations and proposition forms. Primary expressions include names, literals and parenthesised expressions. Postfix applications include calls, indexing and explicit generic application. Calls and indexing attach tightly. Sections 8 and 10 govern grouping of custom operators and logical expressions.

A reference in a pure expression denotes a mathematical dependency.

### 11.2 Indexing and application are separate

In expression position, square brackets `[]` denote indexing. Generic declaration binders retain the declaration form `fn f[A](...)`.

Explicit generic application has the postfix spelling `::<...>`. The `::` introducer places the following balanced angle brackets in generic argument context.

```pollyaxis
f::<A>(x)
f(x)[A]
f[A](x)
```

The first expression applies generic arguments and calls the resulting expression. The second indexes the call result. The third calls the indexed result. These are distinct parse structures. Their type validity depends on the definition of `f` and the types of the intermediate results.

<a id="figure-body-postfix-structures"></a>

![A call following generic application](figures/figure-11-1a.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart LR
  subgraph parse_1["f::&lt;A&gt;(x)"]
    direction LR
    call1["Call"] ---|"callee"| generic1["Generic application"]
    call1 ---|"argument"| x1["x"]
    generic1 ---|"expression"| f1["f"]
    generic1 ---|"generic argument"| A1["A"]
  end
```

</details>

![Indexing the result of a call](figures/figure-11-1b.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart LR
  subgraph parse_2["f(x)[A]"]
    direction LR
    index2["Indexing"] ---|"indexed expression"| call2["Call"]
    index2 ---|"index"| A2["A"]
    call2 ---|"callee"| f2["f"]
    call2 ---|"argument"| x2["x"]
  end
```

</details>

![Calling the result of indexing](figures/figure-11-1c.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart LR
  subgraph parse_3["f[A](x)"]
    direction LR
    call3["Call"] ---|"callee"| index3["Indexing"]
    call3 ---|"argument"| x3["x"]
    index3 ---|"indexed expression"| f3["f"]
    index3 ---|"index"| A3["A"]
  end
```

</details>

**Figure 11.1. Postfix parse structures.** The three postfix forms have different parse structures. Lines connect each form to its immediate syntactic parts.

`f<A>(x)` is not explicit generic application. Appending `::<A>` to a nongeneric expression still parses as attempted generic application and receives the corresponding semantic rejection. Empty generic argument lists and unbalanced delimiters are syntactically invalid.

### 11.3 Postfix composition and operator precedence

Postfix calls, indexes and explicit generic applications attach in their parsed order, subject to type and kind correctness. Parentheses establish grouping when no precedence relationship is defined. Section 10 supplies the separate logical precedence rules in proposition contexts.

Appendix K.4 defines the integrated grammar, and Section 3.4 defines operator chain validation. Relative precedence for a new operator requires an established declaration or explicit grouping.

### 11.4 Boolean choice and selection by constructor

`if (condition) { a } else { b }` requires an admitted Boolean condition. True selects `a`, and false selects `b`. An unresolved proposition or failed proof search is not false. Both branches must satisfy syntax and type rules and have one established result description under the applicable conversion rules. Their guarded obligations follow their evidence contracts.

Only the selected branch contributes its value and external effects. Speculative evaluation cannot expose effects from the unselected branch. The condition’s dependency does not order unrelated computations.

A `match` case names a visible constructor of the value being matched and binds its payload positions. Each constructor has at most one explicit arm. Pattern positions contain names or the bare wildcard `_`, not arbitrary tests. Each arm has its own payload scope. Nested distinctions use explicit inner `match` or `if` expressions.

An optional default arm covers exactly the constructor tags not named by explicit arms, regardless of its source position. At most one default is permitted. Without it, the cases must cover every constructor exposed by the known public representation. Duplicate constructor arms are errors.

An abstract representation exposes no constructors to clients. An empty match is valid only for a proven empty variant type. A change to the exposed constructor set requires reassessment of exhaustiveness.

Permuting distinct constructor arms preserves selection. This rule gives no priority to overlapping guarded patterns and does not replace the relational outcomes permitted in a semantic configuration.

### 11.5 Traversal and iteration interfaces

Traversal and iteration use callable interfaces with explicit mathematical contracts. For a pure function $`f`$ and an indexed value $`v`$ on an admitted domain $`I`$, pointwise mapping produces $`w`$ with $`w(i)=f(v(i))`$ for every $`i`$ in $`I`$. The domain and identities are retained under their dimensional contracts. The equation imposes no observable traversal order.

Ordered folds and recurrences follow their stated order or predecessor dependence. Reduction over an unordered domain requires the algebraic evidence specified by its contract. Infinite or incompletely known domains retain their query and observation obligations. Sections 5.6–5.8 and 6.7 define dimensional mapping and transformation contracts. Loop syntax and complete enumeration require explicit definitions and guarantees.

## 12. Generic kinds and instantiation

### 12.1 Generic categories

Generic parameters distinguish ordinary types, nominal axis identities, dimensional structures and constructor kinds. Structure kinds accommodate unrestricted dimensionality. Identity, structural compatibility and mathematical correspondence remain separate judgements.

Binder annotations and constructor application spelling follow Section 3.4 and Appendix K.4.

### 12.2 Kind inference at a declaration

In a generic declaration such as `fn f[A](...)`, a parameter’s kind can be inferred from declared types, constructor uses and other established information within the signature. Inference must identify exactly one kind. Otherwise, an explicit annotation is required. Parameter names, source order and unrelated body uses provide no kind information.

An explicit generic application `f::<...>` is checked against the inferred or annotated kinds of the formal generic parameters. Kind checking is separate from the proof of a mathematical predicate and from the rules governing operator selection.

Section 3.4 and Appendix K.4 define annotation positions.

### 12.3 Kinding and argument resolution

Kinding and argument resolution answer separate questions:

1. **Signature kinding** establishes what category of argument each declared generic parameter accepts (Section 12.2).
2. **Generic argument resolution at a call** identifies specific arguments from the call and its admitted immediate expected context (Section 13).

After generic arguments have been classified, operator applicability, axis correspondence and proposition truth are checked independently under Sections 6–9.


## 13. Local inference and boundaries of expected information

### 13.1 Bidirectional resolution at a call

When an invocation omits some or all explicit generic arguments, resolution can use the actual call arguments and an explicitly established expected result type. Resolution is local, deterministic, unambiguous and independent of textual declaration order. It covers ordinary types, nominal axes, dimensional structures and mixed generic parameters.

Generic inference succeeds only from established constraints. Conflicting constraints and unresolved required generic arguments produce diagnostics. Explicit instantiation `::<...>` remains available.

### 13.2 The immediate expression context

Expected information is supplied only by the recognised *immediate expression context*, including:

- An explicit type annotation on the binding whose expression is being checked.
- A function's declared result type for its returned expression.
- A declared function parameter type for the expression supplied directly as the corresponding call argument.

Expected information can include ordinary types, an established nominal axis identity or dimensional structure. An axis identity supplied by a declared parameter must be established by that parameter’s contract. Equal coordinate counts establish no identity. Compatible constraints from the immediate arguments and expected result can be combined where the required correspondence is already established.

Inference is restricted to the recognised immediate expression context. Unrelated expressions, later uses and speculative overloads do not contribute constraints. A later consumer of a pure value cannot retroactively change an earlier resolution.


### 13.3 Interaction with proof and operator resolution

Generic inference identifies generic arguments. Correspondence, operator resolution, invocation preconditions and predicate evidence are separate checks. Expected result information discharges none of those obligations.

### 13.4 Conflicting generic constraints

Generic resolution collects admissible constraints within the immediate expression context defined in Section 13.2. Admission requires one unique, consistent interpretation. Type equality, nominal identity, structural compatibility, correspondence and conversion remain distinct.

Resolution uses only established relations and evidence. Unsupported conversions, correspondences, identities and proofs contribute no constraints. Contradictory constraints and ambiguous instantiations produce distinct diagnostics.

## 14. Static semantics and diagnostics

### 14.1 Validation obligations

The semantic checker preserves these distinctions:

- Names resolve to declarations or produce an unresolved name diagnostic. Duplicate declarations in the same scope produce a diagnostic (Section 4).
- Declared axis identity, compatibility and correspondence are separate judgements (Section 6).
- Applicability is established applicable, inapplicable or unresolved. Competing viable operator meanings remain ambiguous (Section 8).
- Invocation preconditions are checked after operation selection (Section 8).
- Evidence obligations are established true, established false or unresolved (Section 9).
- Logical AST grouping and active quantifier binders satisfy Section 10.
- Indexing in expression position and explicit generic application have distinct parses (Section 11).
- Generic kinds are established from signatures. Arguments at a call are resolved from recognised local evidence (Sections 12–13).

Normative diagnostic identifiers are those explicitly defined by this specification, including the AST identifiers in Section 10.4.

### 14.2 Failure categories

Diagnostics distinguish established falsehood from unresolved proof, competing operator meanings from invocation failures, and syntax invalidity from kind mismatch and failed mathematical contracts. Reordering independent declarations or imports preserves semantic resolution.

Static analysis and execution report structured diagnostics with semantic classifications, relevant source, constraint and evidence provenance, and causal dependencies. They distinguish established failures from incomplete analysis. Contradictory constraints, ambiguous generic instantiations and unresolved mathematical obligations remain separate conditions. Reporting a diagnostic changes neither language validity nor execution semantics.

## 15. Evaluation and execution semantics

### 15.1 Pure evaluation

Reordering independent pure declarations preserves their meaning. Evaluation follows mathematical dependencies. A call denotes the function’s established mathematical result, subject to its operation and evidence constraints.

### 15.2 Runtime and observable language behaviour

The Pollyaxis engine preserves dimensional changes during execution, explicit sequencing and operator invocation semantics. Failure of a selected invocation precondition does not select another overload.

Section 15.9 defines operation and external interfaces, declared result variants and resource boundaries.

### 15.3 Boundary between constraints and runtime checking

Generic obligations remain distinct from established evidence at the execution boundary. An unresolved obligation can cross the boundary only when its Pollyaxis rule classifies it as runtime-checkable. Static-required obligations must be discharged beforehand. Solver failure, timeout and incomplete proof search do not authorise deferral to runtime.

For a runtime-checkable obligation, the applicable rule defines the evidence contract and its scope. A runtime observation establishes a fact only through that contract. Assessment covers the complete proposed collective change and the relation between its starting and resulting configurations before effect.

Existing evidence is retained only while its proposition, assumptions, scope, provenance and justification remain applicable. Affected evidence is reconsidered. Unresolved obligations remain unresolved. The proposed result cannot circularly justify its own admissibility.

### 15.3.1 Concrete dimensional obligations

Kinds, bindings and admissible descriptor formation remain static-required under their respective rules. Concrete finite checks of indexing, rank, membership and identity equality are runtime-checkable when the operation supplies a complete executable check and preserves the proposition, scope and provenance. That check must succeed before the protected read or change takes effect.

Finite correspondence checking is runtime-checkable only under a contract that covers the complete finite candidate set and its conditions. An unknown condition or resource limit does not establish absence. A solver stopping does not make symbolic domain equality or arbitrary quantified obligations decidable at runtime. The operation requires admitted evidence or retains the unresolved outcome permitted by its contract. This classification applies only to the stated dimensional checks.

### 15.4 Nonlinear semantic configurations and collective composition

Pollyaxis semantics use abstract mathematical configurations characterised by properties defined in the language, nominal identities, relationships, constraints and evidence. Admissibility is relative to the applicable configuration. A transformation can change several related structures collectively and alter later admissibility, independence and conflict. Configuration structure and dimensional topology can change during execution. Neither a global execution order nor a fixed graph is imposed.

A collective transformation can be admissible even when some constituent contributions are not independently admissible. Joint admissibility, independence, conflict and composition are distinct mathematical relationships. Nominal identity, evidence and observable behaviour follow their respective rules.

Execution uses collective transitions relative to the current configuration. Each configuration determines its permitted outcomes, and a realised outcome establishes the next configuration. Only the complete collective transition is part of the language’s execution semantics.

Semantic descriptions are built from simple, identified, repeatable contributions through one associative recursive composition mechanism. Repetition produces greater complexity. Collective interpretation and admissibility concern the complete description within the complete mathematical configuration. Identity, evidence, causality, independence and conflict remain distinct. Contextual equivalence governs sound substitution.

Two semantic descriptions are contextually equivalent when substituting one for the other in every applicable programme context preserves observable behaviour and collective admissibility. Contextual equivalence is a congruence for recursive description composition. Distinct valid decompositions can have different intermediate transformations.

### 15.5 Admissibility, independence, conflict and substitution

Pollyaxis distinguishes the following semantic relationships.

| Relationship | Definition | Rule |
|---|---|---|
| Admissibility relative to a configuration | Permission for a proposed transformation or collective family under the complete mathematical configuration | Assessed again when the applicable configuration changes |
| Joint admissibility | Admissibility of a complete family under the applicable configuration | Assessed for the complete family |
| Independence | The independence relation established by the language’s mathematics for applicable transformations | Separation in source text alone establishes no independence |
| Conflict | The conflict relation established by the applicable semantic conditions | Sequential failure and syntactic overlap are not sufficient criteria |
| Composition | Associative recursive formation of a complete semantic description from identified contributions | Regrouping preserves description meaning but creates no execution order |
| Causality | The dependency and causal relationships between contributions and their effects | Independent changes have no imposed total order |
| Contextual equivalence | Preservation of observable behaviour and collective admissibility under substitution in every applicable context | Agreement in one observation is insufficient |

Associative regrouping of the same identified contributions preserves the meaning of description composition. Associativity does not establish commutativity, individual admissibility or topology. Those properties follow their own rules. Identified occurrences remain distinguishable when their multiplicity is observable in the language.

Admissibility is assessed for the complete family in its applicable configuration. Constituents can lack independent admissibility. Nominal identity and evidence follow their own rules. The assessment covers the proposed change, its starting and resulting configurations and the relation between them. Evidence is retained while its proposition, assumptions, scope, provenance and justification remain applicable. Affected evidence is reconsidered, and unresolved proof remains unresolved.

The symbolic description algebra retains identified contributions, constraints, relationships and evidence through associative recursive composition. The complete description is interpreted as a collective relational change in the applicable configuration. Mathematical admissibility and evidential establishment are separate judgements.

Commitment follows establishment of every required condition and applies the complete result as one indivisible semantic transition. An inadmissible or unresolved proposal leaves the established configuration unchanged. Assessment concerns the complete family directly.

### 15.5.1 Relational change contracts for complete descriptions

The complete identified description determines a relation between the starting and proposed resulting configurations. It can constrain related values, participation, a relationship’s own terms, dimensions and governing conditions together. Collective interpretation assesses the contributions jointly, including those that lack an independently admissible transition.

Every preservation condition specified by a contribution remains binding. Per-contribution preservation conditions apply where the construct defines them; they cannot be inferred merely to freeze the subject of another contribution.

Each construct using a change contract defines what is preserved and what variation is permitted. Its rule can express this through explicit relational clauses, a declared semantic boundary or a justified derivation. A complete change can admit several results when its conditions do not determine one. An unspecified preservation rule authorises neither an implicit preference for minimum change nor arbitrary alteration of otherwise unconstrained properties.

Changes to governing conditions and claimed continuity of nominal identity require justification for the complete transformation. Satisfying the starting and resulting configurations alone does not establish permission for the transition. A proposed new condition cannot authorise its own introduction. Section 6.4 governs identity preservation, and Sections 9 and 15.3 govern evidence.

Minimum-change policies, deletion cascades and algorithms for inferring preservation conditions require an explicit language contract that preserves the required semantics.

### 15.6 Execution procedures

An executable procedure must preserve the collective semantic relationships defined in Sections 15.4–15.5 relative to the applicable configuration.

### 15.7 Recursive outcome families relative to a configuration

Execution behaviour is represented by recursive families of admissible collective outcomes relative to the applicable semantic configuration. The representation preserves the distinctions governing collective admissibility, identity, evidence, causality, independence, conflict and contextual equivalence.

Recursive behaviour is interpreted from the complete admissible collective outcomes available in each configuration. It retains the relationships that govern later admissibility and observable behaviour. The applicable contract defines completion. Discharging one obligation does not terminate continuing collective behaviour. A contract over a family of permitted behaviours must distinguish existential satisfaction from universal satisfaction.

Each realised collective outcome is one semantic transition to the next configuration. That configuration determines the next recursive outcome family. Constituent engine operations do not add semantic transitions.

### 15.8 Preservation of relational meaning

A complete mathematical relationship defines the conditions against which an internal representation or decomposition is assessed. The engine can use a representation or decomposition only when it preserves the permitted configurations and the applicable nominal identities, identified occurrences, multiplicities, constraints, evidence, collective admissibility and observations.

A representation fails this requirement if it admits a forbidden configuration, excludes a permitted configuration in a way that changes the language meaning, or loses an applicable observable distinction. Preservation is assessed in the applicable semantic configuration and under contextual equivalence. Equal sets of satisfying configurations alone do not establish preservation of every distinction.

The complete relational conditions govern collective admissibility. An internal representation or decomposition must retain the conditions and observable distinctions needed to assess the complete change. Satisfying weaker conditions does not establish admissibility under the original ones. The resulting observations must satisfy Section 2.1’s permitted behaviour rule.

Source position, argument position and the order of private engine work do not themselves impose an execution order in the language. Their meaning follows the applicable language rules. Section 15.5 distinguishes description composition from execution ordering. Programme ordering follows Sections 1.2 and 2.3.

Several complete collective outcomes can coexist with the unique correspondence, unambiguous operator meaning and unique generic interpretation required by Sections 6, 8 and 13. Each requirement applies to its own judgement. Sections 9 and 14 distinguish incomplete analysis from established inadmissibility.


### 15.8.1 Structural interpretation

Each structural construct defines relationship occurrence identity, participation and the roles, positions, ordering and multiplicities relevant to it. Its account retains information owned by the relationship, dimensional descriptions, governing conditions and evidence. Existence, activity and participation are distinct when the construct’s contract distinguishes them. Construction, activation, reconnection and replacement have their respective meanings. This structural account grants no additional programme introspection facility.

For the fragment describing identified relationships and their participation, the reference account distinguishes relationship occurrences, participation occurrences and targets. Each participation identifies its relationship, target and applicable role or position. Participation indices preserve multiplicity where required without automatically creating nominal identities.

Targets retain their existing value equality or reference identity rules. An occurrence without participants remains representable when its conditions permit that configuration. Symbolic or unresolved participation retains its meaning. It is not replaced by an asserted empty set or an arbitrarily selected unique structure.

An explicit interpretation relation, or an equivalent proved account, connects an engine representation to semantic configurations. Admitted initial representations correspond to admitted initial configurations under their initialisation contract. The representations agree on observations defined by the language.

Each committed complete implementation change corresponds to an admitted and evidenced transition of the complete description and its resulting configuration. Private preparation and failed assessment establish no additional semantic configurations. The correctness account also preserves identity, evidence, causality, independence, conflict, contextual equivalence and completion.

Permitted representations include records, incidence graphs, symbolic relations, carriers with membership and participation relations, and combinations of these, provided preservation is established. Exact structural reconstruction suffices for the covered fragment. An abstraction with established contextual correctness need not reconstruct the structure exactly. Allocation, reuse of physical slots, traversal order and capacity limits do not redefine nominal identity, causality or mathematical admissibility.

Representations of complete relational meaning and claims of query completeness preserve the possibilities required by their contracts. Normal execution can realise one permitted outcome under Section 2.1. The interpretation contract does not require universal enumeration.

### 15.8.2 Structural reference maps and transition correspondence

For the fragment describing identified relationships and participation in a configuration $`C`$, let $`R_C`$ be its relationship occurrences, $`T_C`$ its admitted participation targets, $`P_C`$ the indices distinguishing participation occurrences, and $`L_C`$ the role or position descriptions defined by the applicable constructs. The reference account has the maps

```math
owner_C:P_C\to R_C,\qquad target_C:P_C\to T_C,\qquad role_C:P_C\to L_C.
```

`owner` identifies the relationship to which a participation belongs. It does not make a participant the owner of that relationship. Participation indices are local structural indices unless another rule grants nominal identity. Relabelling preserves the reference view only if it retains roles, targets, multiplicity, applicable ordering and required metadata.

A relationship without incoming participation remains representable when its contract permits. Targets retain their own value equality or reference identity rules. Symbolic or unresolved structure is not replaced by an invented concrete enumeration.

Let $`Rep`$ be the state domain of a particular engine representation and $`Conf`$ the domain of semantic configurations. A correctness account supplies an interpretation relation $`\mathcal I\subseteq Rep\times Conf`$, or an equivalent proved account. For an applicable observation $`q`$ defined by the language, correspondence requires

```math
\mathcal I(s,C)\Longrightarrow Obs_{Rep}(s,q)=Obs_{Lang}(C,q).
```

The relevant language contract defines the observation domain and results, including permitted or unresolved outcomes. Public introspection and observation algorithms require their own language interfaces.

Let $`d`$ be a complete identified description, $`C\Rightarrow_d C'`$ its admitted and evidenced semantic commitment, and $`s\Longrightarrow_d s'`$ an implementation realisation of that complete commitment. The local soundness obligation is

```math
\mathcal I(s,C)\land s\Longrightarrow_d s'
\Longrightarrow
\exists C'.\ C\Rightarrow_d C'\land\mathcal I(s',C').
```

<a id="figure-body-transition-correspondence"></a>

![Correspondence between an implementation commitment and its semantic witness](figures/figure-15-1.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart TB
  subgraph implementation["Implementation realisation"]
    direction LR
    s["s"] ==>|"complete commitment d"| s_prime["s′"]
  end
  subgraph semantics["Semantic commitment"]
    direction LR
    C["C"] ==>|"admitted and evidenced · d"| C_prime["C′ · required witness"]
  end
  s -.-|"I(s,C)"| C
  s_prime -.-|"I(s′,C′)"| C_prime
```

</details>

**Figure 15.1. Implementation and semantic commitments.** Given $`\mathcal I(s,C)`$, a committed implementation change must have a corresponding admitted and evidenced semantic transition for the same complete description $`d`$. Dashed links denote $`\mathcal I`$; $`C'`$ is the required witness.

Correspondence preserves the relevant identities, occurrences, complete conditions, evidence and observations. Private preparation and failed assessment are not committed transitions. Admitted initial representations correspond to admitted initial configurations under their initialisation contract. Continuing behaviour, completion and failure reporting also satisfy their contracts. The local formula alone does not establish contextual conformance.

An encoder and decoder that reconstruct the covered structural view, up to permitted relabelling of local participation indices, provide one sufficient structural argument. A contextually valid abstraction need not supply that reconstruction. Reconstruction alone does not prove preservation during execution.

A representation of the complete relation preserves all possibilities required by its contract. A normal run can still realise one permitted outcome under Section 2.1.

### 15.9 Observable callables, external interfaces and programme entry

#### 15.9.1 Operation declarations

An `operation` declares a callable whose observable behaviour requires an effect contract. Its `effects(...)` annotation names admitted contracts supplied by interfaces. `fn`, pure `let`, predicates and descriptors remain pure. They cannot perform an observable operation by treating its call as pure.

An operation reference can be held when its type permits, but invocation requires an admitted operation context and contract. A parameter with operation type carries the corresponding callable and effect descriptor.

An empty effect annotation establishes neither totality nor equivalence to a pure function. Argument and result dependencies can establish genuine order. Comma position, source position and import order add none. Effect labels alone do not establish independence, conflict freedom, commitment, cancellation or environmental reversibility. Collective operations retain the requirements in Sections 15.4–15.5.1.

#### 15.9.2 External declarations

An external callable’s text literal names a provider entry in the resolved implementation interface. It is neither source code to execute nor a command, and it assumes no ABI. A binding is usable only under its admitted type, effect, representation and resource contract. Its signature alone does not prove provider behaviour.

An `external type` introduces a nominal interface without a Pollyaxis source representation. An address or guessed layout does not thereby become a value of that type. An `external fn` requires an admitted purity and meaning contract under the trust and evidence rules. Other observable services use external operations. The external contract governs callbacks, reentrancy, cancellation, ownership, encoding and representation.

#### 15.9.3 Failure and resource boundaries

Expected application outcomes use declared result variants, which match expressions can handle or propagate. Syntax errors, mathematical incompatibility, unresolved evidence and engine failure retain their separate diagnostic categories. Resource exhaustion need not produce an allocated failure value. A result variant implies no exception unwinding, automatic catch and retry, or overload reselection.

Internal rollback does not erase an observed external action. Such operations require an applicable contract for external commitment. Opaque references and resources retain separate acquisition, release, validity, aliasing and concurrency contracts. Capturing or returning a reference does not extend its validity without an applicable rule. A local name disappearing does not define closure of an external resource.

Ordinary immutable data expose neither an allocator nor a garbage collection scheme. Their storage mechanism does not guarantee deterministic cleanup of external resources.

#### 15.9.4 Entry selection and library dependencies

`entry M::f` selects one admitted callable for an executable root. A library can omit an entry. Multiple directives require explicit selection or a diagnostic rather than selection by file order. Inputs, results, completion and reporting follow the selected entry’s signature and invocation contract. A pure entry retains its result contract, and an operation entry retains its effect contract. A single entry can initiate independent work without imposing a total order.

Command line and environment input, status conversion, service entry and callbacks follow their runner and library contracts. Standard library interfaces are explicit dependencies rather than a hidden wildcard prelude. Literal types and primitives require normative declarations and contracts, including numeric precision, overflow and defaulting where applicable.

Library coverage includes text, scalar data, bytes, numbers, collections, dimensional operations, files, networking, console services and structured errors. The resolved programme identifies its dependency interfaces. A different library version cannot silently replace the identity or evidence assumptions of those dependencies.

## 16. Conformance requirements and examples

### 16.1 Conformance scope

An implementation conforms to a Pollyaxis rule when its accepted source, validation and observable behaviour satisfy that rule.

Sections 16.2–16.10 and 16.12–16.14 state required outcomes under their listed conditions. Schematic examples use supplied declarations and contracts.

### 16.2 Pure names and independence

*Schematic example: `Number` denotes a supplied numeric type with an admitted addition contract.*

```pollyaxis
let answer = twice(seed)
fn twice(x: Number) -> Number = x + x
let seed = 21
```

**Required judgement:** rearranging the declarations preserves their reference dependencies and mathematical interpretation. A duplicate `let seed = ...` in the same scope is invalid. A free name does not create an implicit binding.

### 16.3 Distinct axes and dimensional correspondence

*Example with a supplied admitted coordinate domain `domain`.*

```pollyaxis
import Dimensions as D
axis east = D::axisDescription(domain)
axis west = D::axisDescription(domain)
```

**Required judgement:** the declarations create distinct axis identities even if their descriptors evaluate to equal coordinate sets. Equal extents do not merge those identities. A positional operation can establish a separate correspondence under its contract.

### 16.4 Operator applicability and failure

If two visible meanings of a custom infix symbol remain viable, the occurrence is ambiguous even when one applicability obligation is unresolved. Qualification can select one candidate where supported, but its obligation must still be discharged. Failure of an invocation precondition that depends on a value does not permit selection of another operation.

### 16.5 Logical grouping and binders

| Source fragment | Expected judgement | Reason |
|---|---|---|
| `p implies q` | Valid grouping | Two unambiguous implication operands. |
| `(p and q) implies r` | Valid grouping | Binary antecedent is parenthesised. |
| `p and q implies r` | Invalid | `E_IMPLICATION_GROUPING`. |
| `p implies q implies r` | Invalid | Chained unparenthesised implication. |
| `forall x in A: (p(x) and q(x))` | Permitted grouping | Explicit quantified body. |
| `forall x in A: exists x in B: p(x)` | Invalid overlapping binder | `E_BINDER_SHADOW`. |
| Two independent quantified bodies each binding `x` | Permitted name reuse | Binder scopes do not overlap. |

Establishing the truth of each proposition requires separate evidence. The domains, `p` and `q` denote well-formed expressions under their respective contracts.

### 16.6 Generic calls and indexing

*Schematic example with a supplied type named `Integer`.*

```pollyaxis
fn identity[A](value: A) -> A = value
let left = identity::<Integer>(4)
let right = identity(4)
```

The declaration binder and explicit instantiation suffix occupy distinct positions. The first call supplies a generic argument. The second requires local inference.

*Schematic expressions distinguishing calls, generic application and indexing.*

```pollyaxis
let one = f::<A>(x)
let two = f(x)[A]
let three = f[A](x)
```

The expressions on the right have distinct syntax. Their type validity depends on the declared signatures and indexing contracts.

### 16.7 Immediate expected information

*Example with illustrative declarations `Collection`, `Real`, `empty` and `consume`:*

```pollyaxis
let result: Collection::<Real> = empty()
consume(empty())
```

When `consume` has the directly applicable parameter type `Collection::<Real>`, that type can constrain the expected type of its immediate `empty()` argument. A function’s declared result type can similarly constrain its returned expression. Nominal axis identity and mathematical proof still require their own evidence.

### 16.8 Nonconformance scenarios

Nonconforming behaviour includes:

- Silently replacing a name already declared in the same scope, merging independently declared axes because their lengths or coordinates match, or choosing an arbitrary dimensional alignment.
- Selecting another overload after a precondition fails, treating lack of proof as falsity, or ignoring overlapping quantifier binders.
- Reading `f[A](x)` as explicit generic instantiation, inferring an ambiguous kind from a parameter name, or imposing source order on independent pure definitions.

### 16.9 Constraint resolution and diagnostic conformance

These cases specify the required inference and diagnostic outcomes under Sections 13 and 14.

| Case | Given condition | Required outcome |
|---|---|---|
| LC-01 | A generic call receives a declared parameter type directly for its argument | The immediate expected information can constrain inference, subject to type and kind validity |
| LC-02 | An unrelated later use supplies the only proposed generic interpretation | No retroactive inference from that distant use |
| LC-03 | Two independent nominal axes have identical coordinate descriptions | Identity remains distinct; no fabricated correspondence |
| LC-04 | Local admissible constraints identify one consistent generic interpretation | Use that unique interpretation, subject to remaining separate proof and operation obligations |
| LC-05 | Local constraints contradict one another | Report contradictory constraints with the relevant source, constraint and provenance information |
| LC-06 | More than one consistent generic interpretation remains | Report ambiguous instantiation rather than select arbitrarily |
| LC-07 | Generic arguments resolve but an applicable mathematical proposition remains unproved | Retain an unresolved evidence obligation, distinct from type or kind mismatch and ambiguous instantiation |
| LC-08 | Static analysis or execution establishes a contract failure | Report established failure and its causal dependencies. Identify incomplete analysis separately |

The required outcomes include their semantic classification and provenance.

### 16.10 Collective composition conformance

| Case | Mathematical test situation | Required judgement |
|---|---|---|
| CC-01 | A configuration admits a collective family whose contributions cannot all be admitted separately | Assess the complete family. Do not reject it solely because a chosen sequential decomposition fails |
| CC-02 | The same three identified contributions are associatively regrouped without changing their occurrences | Associativity preserves description meaning under the regrouping |
| CC-03 | The positions of two contributions are exchanged within a description without an established commutativity law | The implementation must not presume the resulting descriptions are equivalent |
| CC-04 | A transformation changes relationships that govern future admissibility | Later admissibility, independence and conflict are evaluated relative to the applicable changed configuration |
| CC-05 | Two descriptions are proposed as substitutes based on one shared observation | Require contextual equivalence. Agreement in one observation is insufficient |
| CC-06 | A collective transformation concerns nominal identities and established evidence | Identity, provenance and applicable observation contracts must be preserved |
| CC-07 | A complete collective change is permitted, but a chosen decomposition has inadmissible intermediate states | Treat the complete change as one transition. Implementation intermediates do not establish semantic configurations |
| CC-08 | A proposed collective change requires a condition on its resulting configuration | Assess the complete relation between the starting and resulting configurations and establish the required evidence before effect, without circular justification |
| CC-09 | A collective change alters a domain or relationship supporting evidence | Retain evidence only while its proposition, assumptions, scope, provenance and justification apply. Reconsider affected evidence and preserve unresolved outcomes |
| CC-10 | A complete result is admissible and every obligation required before effect is discharged | Commit the complete resulting configuration atomically. No constituent change becomes a separate semantic transition |
| CC-11 | A proposed collective result is inadmissible or unresolved | Leave the established configuration unchanged. The proposal establishes no semantic transition or required retry order |
| CC-12 | Assessment produces a mathematical admissibility result, an evidence judgement and an internal engine failure | Keep those outcomes distinct. Do not classify engine failure as mathematical inadmissibility |
| CC-13 | Two symbolic descriptions have the same current observation but different admissibility in an applicable larger context | Current observational agreement alone does not establish contextual equivalence |
| CC-14 | A specified obligation is discharged while other permitted collective behaviour continues | Completion of that obligation is judged by its contract and does not imply termination of the continuing behaviour |


### 16.11 Illustrative relational cases

*Informative mathematical cases applying the cited requirements. Appendix B contains the derivations and supporting literature.*

| Case | Stated conditions | Consequence under the referenced requirement |
|---|---|---|
| Joint information | Boolean values satisfy the complete condition $`x\mathbin{\oplus}y\mathbin{\oplus}z=0`$ | The four permitted triples are `000`, `011`, `101` and `110`. Pairwise projections alone also admit four forbidden triples. Acceptance of one of those additional triples would violate the complete condition, not merely choose another permitted outcome. See Sections 2.1 and 15.8, and Appendix B.3. |
| Collective change | The starting values are $`(4,6)`$, the proposed result is $`(7,3)`$, and the governing condition is $`x+y=10`$ | Both complete assignments satisfy the condition. Neither intermediate assignment changing only one coordinate does. Assess every transition condition and evidence obligation for the complete change. Failure of that sequential decomposition alone does not reject it. See Sections 15.4–15.5 and CC-01, CC-07 and CC-08. |
| Alternative outcomes | A complete configuration permits two collective outcomes | Normal execution can realise either outcome. This permission does not admit ambiguity where a judgement requires a unique operator, correspondence or generic interpretation. See Sections 2.1 and 15.8. |
| Changed evidence | A proposed change alters an assumption supporting previously established evidence | The evidence remains applicable only if its proposition, assumptions, scope, provenance and justification remain valid. Unresolved applicability leaves the obligation unresolved. See Sections 9.3 and 15.3, and CC-09. |
| Source arrangement | Independent pure declarations are rearranged without changing references or contracts | Preserve their dependency interpretation. This rule implies neither commutativity of arbitrary contribution permutations nor loss of order in ordered data. See Sections 2.3 and 15.5, and CC-03. |
| Relationship identity | An identified relationship changes its values, participants, dimensions or governing conditions | Equal current descriptions do not establish identity. Preservation requires the continuity conditions in Section 6.4. Neither unconditional preservation nor unconditional destruction follows. |

### 16.12 Modules and general-purpose conformance


| Conditions | Required outcome |
|---|---|
| Two admitted import paths reach one original axis or type | Preserve its original identity |
| Two distinct origins compete under one imported ordinary name | Report a conflict. Neither import order nor operand type selects an origin |
| A cycle contains aliases but no concrete declaration | Unresolved reference |
| A client has only an abstract view of a type | Reject field access, constructor matching and any re-export exposing the hidden representation |
| Two separately declared records have equal field shapes | Retain distinct nominal types |
| Pure labelled field initialisers are permuted | Preserve the record value and field contracts |
| Distinct constructor match arms are permuted | Preserve selection. Duplicate constructor tags remain invalid |
| A Boolean guard is unresolved | Do not select the false branch by default |
| Import reaches an operation declaration | Do not invoke it merely by importing |
| A pure definition attempts an observable call | Require an admitted operation context rather than treat the call as pure |
| A closure retains a resource reference | Preserve its actual validity contract rather than extend lifetime implicitly |
| Several executable entries are supplied | Require explicit selection or a diagnostic |



### 16.13 Dimensional contract conformance cases


| Conditions | Required outcome |
|---|---|
| An indexed description has a joint domain smaller than its product envelope | Retain the complete domain without inventing coordinates. |
| The same nominal axis appears twice in one value | Retain both occurrences without implicit diagonal selection or summation. |
| A canonical value of rank zero is indexed with no coordinates | Read its one scalar coordinate. An empty domain supplies no default. |
| Two separately declared axes have equal component domains | Preserve distinct identities. |
| One identity-exact correspondence is established and all competing candidates are excluded | Admit that correspondence under the applicable operation contract. |
| A second distinct complete correspondence remains possible but unresolved | Do not claim uniqueness. |
| An unresolved pair edge belongs to no complete candidate | It does not by itself defeat an otherwise established uniqueness argument. |
| Identity-exact alignment encounters unequal complete coverage | Require an explicit domain policy or another admitted operation. |
| Positional-exact pairing encounters different ranks or paired extents | Do not implicitly broadcast trailing singleton dimensions. |
| A total read map is composed with another admitted total map | Follow the reindexing composition equation in Section 5.7.1. |
| A forward map is supplied where a backward read is needed | Require the stated orientation or an admitted inverse. |
| `extend` is requested with a noninjective embedding | Reject that preservation contract unless the transformation is explicitly expressed through another admitted contract. |
| A collapse fibre contains unequal values | Require selection or reduction rather than choose a first value. |
| A nonempty source is broadcast over an empty additional domain | Produce the empty indexed result without claiming all source information is retained. |
| Outer alignment establishes an absent coordinate | Retain `Absent()` without inserting zero, text, NaN or an interpolated value. |
| Membership or a read remains unresolved | Do not classify it as established absence. |
| A finite complete runtime check is required for a read | Establish it before the protected read has effect. |
| Creation of a fresh axis is rejected or only privately prepared | Publish no new language identity. |
| Several fresh axes are committed in one complete change | Each is fresh relative to the established scope and the other creations in that transition. |
| A live dimensional change updates its description, data and evidence | Assess and commit the complete change without exposing a partial pair of shape and data. |

### 16.14 Function contract modes

| Given condition | Required outcome |
|---|---|
| A function has no explicit obligation clause | Infer its requirements and retain those not established locally in the interface. |
| A complete explicit contract covers the body’s requirements under applicable evidence | Check the definition against that declared contract. |
| A complete explicit contract does not establish a required condition | Report established insufficiency or unresolved sufficiency according to the evidence. Do not silently add the condition. |
| A partial explicit contract leaves additional requirements in the body | Retain the written requirements and infer the additional conditions. |
| A function is exported or re-exported | Preserve its resulting contract and the applicable identities, domains, scope and evidence distinctions. |
| A condition concerns a complete collective transformation | Preserve the joint condition rather than impose separate admissibility on its contributions. |

# Appendix A: Source traceability

## A.1 Language rules and design investigations

Each row connects a language rule to the investigations that informed it. The [research index](../research/README.md) gives the design questions. Each numbered link leads to a note with the relevant implementation and sources. See [A.5](#a5-adopted-packages-and-their-normative-locations) for the subjects covered by the adopted rules.

| Specification section | Design investigations and related material |
|---|---|
| [1. Language scope and specification conventions](#1-language-scope-and-specification-conventions) | [06](../research/investigation-06.md), [09](../research/investigation-09.md), [42](../research/investigation-42.md), [43](../research/investigation-43.md), [44](../research/investigation-44.md) · [Standalone execution](#21-standalone-language-execution) |
| [2. Language model and execution](#2-language-model-and-execution) | [06](../research/investigation-06.md), [07](../research/investigation-07.md), [47](../research/investigation-47.md), [48](../research/investigation-48.md), [49](../research/investigation-49.md), [50](../research/investigation-50.md), [51](../research/investigation-51.md), [52](../research/investigation-52.md) · [Standalone execution](#21-standalone-language-execution) · [U-04](#a5-adopted-packages-and-their-normative-locations) |
| [3. Source text, lexical structure and grammar](#3-source-text-lexical-structure-and-grammar) | [06](../research/investigation-06.md), [14](../research/investigation-14.md), [19](../research/investigation-19.md), [21](../research/investigation-21.md), [28](../research/investigation-28.md), [29](../research/investigation-29.md), [32](../research/investigation-32.md), [34](../research/investigation-34.md), [35](../research/investigation-35.md), [36](../research/investigation-36.md) · [U-04](#a5-adopted-packages-and-their-normative-locations) |
| [4. Declarations, references and scope](#4-declarations-references-and-scope) | [06](../research/investigation-06.md), [07](../research/investigation-07.md), [14](../research/investigation-14.md), [19](../research/investigation-19.md), [25](../research/investigation-25.md), [26](../research/investigation-26.md), [28](../research/investigation-28.md) · [U-04](#a5-adopted-packages-and-their-normative-locations) |
| [5. Values and dimensional structures](#5-values-and-dimensional-structures) | [07](../research/investigation-07.md), [09](../research/investigation-09.md), [11](../research/investigation-11.md), [16](../research/investigation-16.md), [36](../research/investigation-36.md) · [U-04](#a5-adopted-packages-and-their-normative-locations) |
| [6. Identity, compatibility and correspondence](#6-identity-compatibility-and-correspondence) | [11](../research/investigation-11.md), [13](../research/investigation-13.md), [14](../research/investigation-14.md), [16](../research/investigation-16.md), [18](../research/investigation-18.md), [25](../research/investigation-25.md) |
| [7. Functions and generic mathematical requirements](#7-functions-and-generic-mathematical-requirements) | [06](../research/investigation-06.md), [07](../research/investigation-07.md), [16](../research/investigation-16.md), [22](../research/investigation-22.md), [23](../research/investigation-23.md), [25](../research/investigation-25.md) · [U-04](#a5-adopted-packages-and-their-normative-locations) · [Contract modes](#721-inferred-complete-and-partial-contracts) |
| [8. Operators, contracts and resolution](#8-operators-contracts-and-resolution) | [18](../research/investigation-18.md), [19](../research/investigation-19.md), [21](../research/investigation-21.md), [22](../research/investigation-22.md), [23](../research/investigation-23.md), [25](../research/investigation-25.md), [37](../research/investigation-37.md) |
| [9. Predicates, constraints and evidence](#9-predicates-constraints-and-evidence) | [25](../research/investigation-25.md), [26](../research/investigation-26.md), [28](../research/investigation-28.md), [29](../research/investigation-29.md), [33](../research/investigation-33.md) · [Standalone execution](#21-standalone-language-execution) |
| [10. Quantification and logical expressions](#10-quantification-and-logical-expressions) | [29](../research/investigation-29.md), [30](../research/investigation-30.md), [32](../research/investigation-32.md), [33](../research/investigation-33.md) |
| [11. Expression composition, indexing and generic application](#11-expression-composition-indexing-and-generic-application) | [19](../research/investigation-19.md), [32](../research/investigation-32.md), [34](../research/investigation-34.md), [35](../research/investigation-35.md) · [U-04](#a5-adopted-packages-and-their-normative-locations) |
| [12. Generic kinds and instantiation](#12-generic-kinds-and-instantiation) | [35](../research/investigation-35.md), [36](../research/investigation-36.md), [37](../research/investigation-37.md) · [U-04](#a5-adopted-packages-and-their-normative-locations) |
| [13. Local inference and boundaries of expected information](#13-local-inference-and-boundaries-of-expected-information) | [25](../research/investigation-25.md), [36](../research/investigation-36.md), [37](../research/investigation-37.md), [38](../research/investigation-38.md), [39](../research/investigation-39.md) |
| [14. Static semantics and diagnostics](#14-static-semantics-and-diagnostics) | [07](../research/investigation-07.md), [13](../research/investigation-13.md), [19](../research/investigation-19.md), [21](../research/investigation-21.md), [23](../research/investigation-23.md), [25](../research/investigation-25.md), [33](../research/investigation-33.md), [35](../research/investigation-35.md), [36](../research/investigation-36.md), [37](../research/investigation-37.md), [40](../research/investigation-40.md) |
| [15. Evaluation and execution semantics](#15-evaluation-and-execution-semantics) | [06](../research/investigation-06.md), [07](../research/investigation-07.md), [16](../research/investigation-16.md), [21](../research/investigation-21.md), [23](../research/investigation-23.md), [25](../research/investigation-25.md), [28](../research/investigation-28.md), [42](../research/investigation-42.md), [43](../research/investigation-43.md), [44](../research/investigation-44.md), [45](../research/investigation-45.md), [46](../research/investigation-46.md), [47](../research/investigation-47.md), [48](../research/investigation-48.md), [49](../research/investigation-49.md), [50](../research/investigation-50.md), [51](../research/investigation-51.md), [52](../research/investigation-52.md) · [Standalone execution](#21-standalone-language-execution) · [U-04](#a5-adopted-packages-and-their-normative-locations) |
| [16. Conformance requirements and examples](#16-conformance-requirements-and-examples) | Sections 4–15 and the [conformance sources](#a3-programming-language-specification-and-conformance-sources) |

## A.2 External research sources by investigation

### Investigation 01

[Dimensions and changing shape](../research/investigation-01.md)

- Iverson, K. E. (1962), *A Programming Language*. Wiley. https://www.ibm.com/history/ken-iverson
- J Software, official language and array documentation. https://www.jsoftware.com/
- Hoyer, S. and Hamman, J. (2017), “xarray: N-D labeled arrays and datasets in Python”, *Journal of Open Research Software* 5(1), 10. https://doi.org/10.5334/jors.148
- xarray, *Computation*. https://docs.xarray.dev/en/stable/user-guide/computation.html
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- NumPy, *Universal functions*. https://numpy.org/doc/stable/reference/ufuncs.html
- Pierce, B. C. (2002), *Types and Programming Languages*. MIT Press. https://mitpress.mit.edu/9780262162098/types-and-programming-languages/

### Investigation 02

[Reusable functions](../research/investigation-02.md)

- Reynolds, J. C. (1983), “Types, Abstraction and Parametric Polymorphism”. https://www.cs.cmu.edu/~crary/819-f09/Reynolds83.pdf
- Pierce, B. C. (2002), *Types and Programming Languages*. MIT Press. https://mitpress.mit.edu/9780262162098/types-and-programming-languages/
- Iverson, K. E. (1962), *A Programming Language*. Wiley. https://www.ibm.com/history/ken-iverson
- J Software, official language and array documentation. https://www.jsoftware.com/
- Hoyer, S. and Hamman, J. (2017), “xarray: N-D labeled arrays and datasets in Python”, *Journal of Open Research Software* 5(1), 10. https://doi.org/10.5334/jors.148
- NumPy, *Universal functions*. https://numpy.org/doc/stable/reference/ufuncs.html
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- Wadler, P. and Blott, S. (1989), “How to Make ad-hoc Polymorphism Less Ad Hoc”. https://doi.org/10.1145/75277.75283
- Brady, E. (2013), “Idris, a General-Purpose Dependently Typed Programming Language: Design and Implementation”. https://doi.org/10.1017/S095679681300018X
- Lamport, L. (1978), “Time, Clocks, and the Ordering of Events in a Distributed System”. https://doi.org/10.1145/359545.359563

### Investigation 03

[Dependencies and effects](../research/investigation-03.md)

- Kahn, G. (1974), “The Semantics of a Simple Language for Parallel Programming”. https://inria.hal.science/inria-00390633
- Arvind and Nikhil, R. S. (1990), “Executing a Program on the MIT Tagged-Token Dataflow Architecture”, *IEEE Transactions on Computers* 39(3), 300–318. https://doi.org/10.1109/12.48862
- Abadi, M., Banerjee, A., Heintze, N. and Riecke, J. G. (1999), “A Core Calculus of Dependency”, POPL 1999, 147–160. https://doi.org/10.1145/292540.292555
- Plotkin, G. and Power, J. (2003), “Algebraic Operations and Generic Effects”, *Applied Categorical Structures* 11(1), 69–94. https://doi.org/10.1023/A:1023064908962
- Benton, N., Cardelli, L. and Fournet, C. (2004), “Modern Concurrency Abstractions for C#”. https://www.microsoft.com/en-us/research/publication/modern-concurrency-abstractions-for-c/
- Lamport, L. (1978), “Time, Clocks, and the Ordering of Events in a Distributed System”. https://doi.org/10.1145/359545.359563
- Bernstein, A. J. (1966), “Analysis of Programs for Parallel Processing”, *IEEE Transactions on Electronic Computers* EC-15(5), 757–763. https://doi.org/10.1109/PGEC.1966.264565
- Hoyer, S. and Hamman, J. (2017), “xarray: N-D labeled arrays and datasets in Python”, *Journal of Open Research Software* 5(1), 10. https://doi.org/10.5334/jors.148

### Investigation 04

[Language fundamentals](../research/investigation-04.md)

- Aho, A. V., Lam, M. S., Sethi, R. and Ullman, J. D. (2006), *Compilers: Principles, Techniques, and Tools*, 2nd ed. Pearson.
- Pierce, B. C. (2002), *Types and Programming Languages*. MIT Press. https://www.cis.upenn.edu/~bcpierce/tapl/
- Harper, R. (2016), *Practical Foundations for Programming Languages*, 2nd ed. Cambridge University Press. https://www.cs.cmu.edu/~rwh/pfpl/
- Hudak, P., Hughes, J., Peyton Jones, S. and Wadler, P. (2007), “A History of Haskell: Being Lazy With Class”. https://doi.org/10.1145/1238844.1238856
- Kahn, G. (1974), “The Semantics of a Simple Language for Parallel Programming”. https://inria.hal.science/inria-00390633
- Iverson, K. E. (1962), *A Programming Language*. Wiley. https://www.jsoftware.com/papers/APL.htm
- Python Software Foundation, *Python Language Reference*. https://docs.python.org/3/reference/

### Investigation 05

[Concrete syntax](../research/investigation-05.md)

- Backus, J. (1978), “Can Programming Be Liberated from the von Neumann Style? A Functional Style and Its Algebra of Programs”, *Communications of the ACM* 21(8), 613–641. https://doi.org/10.1145/359576.359579
- Iverson, K. E. (1962), *A Programming Language*. Wiley. https://www.jsoftware.com/papers/APL.htm
- Slepak, J., Shivers, O. and Manolios, P. (2014), “An Array-Oriented Language with Static Rank Polymorphism”, ESOP 2014, 27–46. https://doi.org/10.1007/978-3-642-54833-8_3
- Plotkin, G. D. (1981), *A Structural Approach to Operational Semantics*. DAIMI FN-19. https://doi.org/10.7146/dpb.v10i19.135239
- Reynolds, J. C. (1983), “Types, Abstraction and Parametric Polymorphism”. https://www.cs.cmu.edu/~crary/819-f09/Reynolds83.pdf
- Wadler, P. (1992), “The Essence of Functional Programming”. https://doi.org/10.1145/143165.143169
- Milner, R., Tofte, M., Harper, R. and MacQueen, D. (1997), *The Definition of Standard ML (Revised)*. MIT Press. https://smlfamily.github.io/sml97-defn.pdf

### Investigation 06

[Notation](../research/investigation-06.md) records the choice of `let` and `fn`. It has no separate external bibliography. The preceding investigation compares alternative forms.

### Investigation 07

[Names and pure definitions](../research/investigation-07.md)

- Reynolds, J. C. (1983), “Types, Abstraction and Parametric Polymorphism”. https://www.cs.cmu.edu/~crary/819-f09/Reynolds83.pdf
- Wadler, P. and Blott, S. (1989), “How to Make ad-hoc Polymorphism Less Ad Hoc”. https://doi.org/10.1145/75277.75283
- Lean, *The Dependent Type Theory of Lean*. https://lean-lang.org/theorem_proving_in_lean4/dependent_type_theory.html
- xarray, *Data Structures*. https://docs.xarray.dev/en/stable/user-guide/data-structures.html

### Investigation 08

[Dimension identity and ordering](../research/investigation-08.md)

- xarray, *Data Structures*. https://docs.xarray.dev/en/stable/user-guide/data-structures.html
- NumPy, *transpose*. https://numpy.org/doc/stable/reference/generated/numpy.transpose.html
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- NumPy, *einsum*. https://numpy.org/doc/stable/reference/generated/numpy.einsum.html

### Investigation 09

[Dimensional types](../research/investigation-09.md)

- xarray, *Data Structures*. https://docs.xarray.dev/en/stable/user-guide/data-structures.html
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- NumPy, *transpose*. https://numpy.org/doc/stable/reference/generated/numpy.transpose.html
- NumPy, *einsum*. https://numpy.org/doc/stable/reference/generated/numpy.einsum.html
- JAX, *Shape polymorphism*. https://docs.jax.dev/en/latest/export/shape_poly.html
- Data APIs Consortium, *Python Array API Standard*. https://data-apis.org/array-api/latest/

### Investigation 10

[Dimensional operators](../research/investigation-10.md)

- xarray, *Data Structures*. https://docs.xarray.dev/en/stable/user-guide/data-structures.html
- xarray, *Computation*. https://docs.xarray.dev/en/stable/user-guide/computation.html
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- NumPy, *einsum*. https://numpy.org/doc/stable/reference/generated/numpy.einsum.html
- NumPy, *transpose*. https://numpy.org/doc/stable/reference/generated/numpy.transpose.html
- Data APIs Consortium, *Python Array API Standard*. https://data-apis.org/array-api/latest/

### Investigation 11

[Correspondence](../research/investigation-11.md)

- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- xarray, *align*. https://docs.xarray.dev/en/stable/generated/xarray.align.html
- xarray, *Computing with Multiple Objects*. https://tutorial.xarray.dev/fundamentals/02.3_aligning_data_objects.html
- NumPy, *einsum*. https://numpy.org/doc/stable/reference/generated/numpy.einsum.html

### Investigation 12

[Domain policies](../research/investigation-12.md)

- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- xarray, *align*. https://docs.xarray.dev/en/stable/generated/xarray.align.html
- xarray, *Data Structures*. https://docs.xarray.dev/en/stable/user-guide/data-structures.html
- NumPy, *einsum*. https://numpy.org/doc/stable/reference/generated/numpy.einsum.html

### Investigation 13

[Nominal and structural identity](../research/investigation-13.md)

- Python Typing Council, *Concepts*. https://typing.python.org/en/latest/spec/concepts.html
- Microsoft, *TypeScript: Type Compatibility*. https://www.typescriptlang.org/docs/handbook/type-compatibility
- xarray, *align*. https://docs.xarray.dev/en/stable/generated/xarray.align.html
- xarray, *Computing with Multiple Objects*. https://tutorial.xarray.dev/fundamentals/02.3_aligning_data_objects.html
- Microsoft, *F# Units of Measure*. https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/units-of-measure

### Investigation 14

[Dimension mappings](../research/investigation-14.md)

- Python Typing Council, *Concepts*. https://typing.python.org/en/latest/spec/concepts.html
- Microsoft, *TypeScript: Type Compatibility*. https://www.typescriptlang.org/docs/handbook/type-compatibility
- xarray, *align*. https://docs.xarray.dev/en/stable/generated/xarray.align.html
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- Microsoft, *F# Units of Measure*. https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/units-of-measure

### Investigation 15

[Generic dimensions](../research/investigation-15.md)

- Reynolds, J. C. (1983), “Types, Abstraction and Parametric Polymorphism”. https://www.cs.cmu.edu/~crary/819-f09/Reynolds83.pdf
- Wadler, P. and Blott, S. (1989), “How to Make ad-hoc Polymorphism Less Ad Hoc”. https://doi.org/10.1145/75277.75283
- Lean, *Dependent Type Theory*. https://lean-lang.org/theorem_proving_in_lean4/dependent_type_theory.html
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- xarray, *Data Structures*. https://docs.xarray.dev/en/stable/user-guide/data-structures.html
- Microsoft, *F# Units of Measure*. https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/units-of-measure

### Investigation 16

[Function constraints](../research/investigation-16.md)

- Reynolds, J. C. (1983), “Types, Abstraction and Parametric Polymorphism”. https://www.cs.cmu.edu/~crary/819-f09/Reynolds83.pdf
- Wadler, P. and Blott, S. (1989), “How to Make ad-hoc Polymorphism Less Ad Hoc”. https://doi.org/10.1145/75277.75283
- GHC User’s Guide, *Functional dependencies*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/functional_dependencies.html
- GHC User’s Guide, *Type families*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/type_families.html
- Rust Reference, *Trait and lifetime bounds*. https://doc.rust-lang.org/reference/trait-bounds.html
- Rust Reference, *Associated items*. https://doc.rust-lang.org/reference/items/associated-items.html
- Julia, *Methods*. https://docs.julialang.org/en/v1/manual/methods/
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- xarray, *Computation*. https://docs.xarray.dev/en/stable/user-guide/computation.html

### Investigation 17

[Operator selection](../research/investigation-17.md)

- Wadler, P. and Blott, S. (1989), “How to Make ad-hoc Polymorphism Less Ad Hoc”. https://doi.org/10.1145/75277.75283
- Rust Reference, *Operator expressions*. https://doc.rust-lang.org/reference/expressions/operator-expr.html
- Rust, `std::ops::Add`. https://doc.rust-lang.org/std/ops/trait.Add.html
- Julia, *Methods*. https://docs.julialang.org/en/v1/manual/methods/
- NumPy, *Broadcasting*. https://numpy.org/doc/stable/user/basics.broadcasting.html
- xarray, *Computation*. https://docs.xarray.dev/en/stable/user-guide/computation.html
- GHC User’s Guide, *Ambiguous types and the ambiguity check*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/ambiguous_types.html

### Investigation 18

[User-defined operators](../research/investigation-18.md)

- Rust Reference, *Operator expressions*. https://doc.rust-lang.org/reference/expressions/operator-expr.html
- Rust Reference, *Implementations*. https://doc.rust-lang.org/reference/items/implementations.html
- Haskell Report, *Declarations*. https://www.haskell.org/onlinereport/decls.html
- Swift, *Advanced Operators*. https://docs.swift.org/latest/documentation/the-swift-programming-language/advancedoperators/
- Swift, *Declarations*. https://docs.swift.org/latest/documentation/the-swift-programming-language/declarations/
- Julia, *Methods*. https://docs.julialang.org/en/v1/manual/methods/
- Wadler, P. and Blott, S. (1989), “How to Make ad-hoc Polymorphism Less Ad Hoc”. https://doi.org/10.1145/75277.75283

### Investigation 19

[Scope and parsing](../research/investigation-19.md)

- Swift, *Advanced Operators*. https://docs.swift.org/latest/documentation/the-swift-programming-language/advancedoperators/
- Haskell 2010 Report, *Fixity Declarations*. https://www.haskell.org/onlinereport/haskell2010/haskellch4.html#x10-820004.4.2
- Rust Reference, *Operator expressions*. https://doc.rust-lang.org/reference/expressions/operator-expr.html
- Rust Reference, *Implementations*. https://doc.rust-lang.org/reference/items/implementations.html
- Julia, *Methods*. https://docs.julialang.org/en/v1/manual/methods/
- Scala 3 Reference, *Operators*. https://docs.scala-lang.org/scala3/reference/changed-features/operators.html

### Investigation 20

[Operator declarations](../research/investigation-20.md)

- Swift, *Advanced Operators*. https://docs.swift.org/latest/documentation/the-swift-programming-language/advancedoperators/
- Haskell 2010 Report, *Fixity Declarations*. https://www.haskell.org/onlinereport/haskell2010/haskellch4.html#x10-820004.4.2
- Rust Reference, *Operator expressions*. https://doc.rust-lang.org/reference/expressions/operator-expr.html
- Julia, *Methods*. https://docs.julialang.org/en/v1/manual/methods/

### Investigation 21

[Operator grammar](../research/investigation-21.md)

- Swift, *Declarations*. https://docs.swift.org/latest/documentation/the-swift-programming-language/declarations/
- Swift, *Advanced Operators*. https://docs.swift.org/latest/documentation/the-swift-programming-language/advancedoperators/
- Haskell 2010 Report, *Declarations*. https://www.haskell.org/onlinereport/haskell2010/haskellch4.html
- Haskell 2010 Report, *Expressions*. https://haskell.foundation/haskell-2010-revised-report/expressions.html
- Agda, *Mixfix Operators*. https://agda.readthedocs.io/en/latest/language/mixfix-operators.html
- Swift, *Lexical Structure*. https://docs.swift.org/latest/documentation/the-swift-programming-language/lexicalstructure/

### Investigation 22

[Contract clauses](../research/investigation-22.md)

- Rust Reference, *Trait and lifetime bounds*. https://doc.rust-lang.org/reference/trait-bounds.html
- Rust Reference, *Implementations*. https://doc.rust-lang.org/reference/items/implementations.html
- Haskell 2010 Report, *Declarations and bindings*. https://www.haskell.org/onlinereport/haskell2010/haskellch4.html
- Swift, *Declarations*. https://docs.swift.org/swift-book/documentation/the-swift-programming-language/declarations/
- Swift, *Advanced Operators*. https://docs.swift.org/swift-book/documentation/the-swift-programming-language/advancedoperators/
- Agda, *Mixfix Operators*. https://agda.readthedocs.io/en/latest/language/mixfix-operators.html

### Investigation 23

[Constraint obligations](../research/investigation-23.md)

- Haskell 2010 Report, *Classes and Types*. https://www.haskell.org/onlinereport/haskell2010/haskellch4.html
- Rust Reference, *Trait and lifetime bounds*. https://doc.rust-lang.org/reference/trait-bounds.html
- Rust Reference, *Implementations*. https://doc.rust-lang.org/reference/items/implementations.html
- Agda, *Instance Arguments*. https://agda.readthedocs.io/en/latest/language/instance-arguments.html
- Swift, *Generics*. https://docs.swift.org/swift-book/documentation/the-swift-programming-language/generics/

### Investigation 24

[Evidence rules](../research/investigation-24.md)

- Haskell 2010 Report, *Classes and Types*. https://www.haskell.org/onlinereport/haskell2010/haskellch4.html
- Rust Reference, *Trait and lifetime bounds*. https://doc.rust-lang.org/reference/trait-bounds.html
- Rust Reference, *Implementations*. https://doc.rust-lang.org/reference/items/implementations.html
- Agda, *Instance Arguments*. https://agda.readthedocs.io/en/latest/language/instance-arguments.html
- Lean, *Propositions and Proofs*. https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/
- Python Typing Council, *Protocols*. https://typing.python.org/en/latest/spec/protocol.html

### Investigation 25

[Proof boundaries](../research/investigation-25.md)

- Lean, *Propositions and Proofs*. https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/
- Lean Language Reference, *Axioms*. https://lean-lang.org/doc/reference/latest/Axioms
- Lean, *Axioms and Computation*. https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/
- Rust Reference, *Trait and lifetime bounds*. https://doc.rust-lang.org/reference/trait-bounds.html

### Investigation 26

[Predicates](../research/investigation-26.md)

- Lean, *Propositions and Proofs*. https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/
- Lean Language Reference, *Axioms*. https://lean-lang.org/doc/reference/latest/Axioms
- Rust Reference, *Trait and lifetime bounds*. https://doc.rust-lang.org/reference/trait-bounds.html
- Rust Reference, *Implementations*. https://doc.rust-lang.org/reference/items/implementations.html
- Dafny Reference Manual. https://dafny.org/dafny/DafnyRef/DafnyRef
- Agda Language Reference. https://agda.readthedocs.io/en/latest/language/index.html

### Investigation 27

[Declaring and checking predicates](../research/investigation-27.md)

- Dafny Reference Manual. https://dafny.org/dafny/DafnyRef/DafnyRef
- Lean, *Propositions and Proofs*. https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/
- Lean, *Axioms and Computation*. https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/
- Agda Language Reference. https://agda.readthedocs.io/en/latest/language/index.html
- SMT-LIB Standard. https://smt-lib.org/language.shtml

### Investigation 28

[Predicate grammar](../research/investigation-28.md)

- Dafny Reference Manual. https://dafny.org/latest/DafnyRef/DafnyRef
- Lean, *Propositions and Proofs*. https://docs.lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/
- Lean Language Reference, *Validating a Lean Proof*. https://lean-lang.org/doc/reference/latest/ValidatingProofs/
- Lean 4.35 release notes. https://lean-lang.org/doc/reference/latest/releases/v4.35.0/
- Agda Language Reference. https://agda.readthedocs.io/en/latest/language/index.html
- SMT-LIB Standard. https://smt-lib.org/language.shtml

### Investigation 29

[Quantifier domains](../research/investigation-29.md)

- Lean, *Quantifiers and Equality*. https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/
- Dafny Reference Manual. https://dafny.org/latest/DafnyRef/DafnyRef
- Lamport, L., *TLA+ Hyperbook*. https://lamport.azurewebsites.net/tla/hyperbook.html
- SMT-LIB Standard. https://smt-lib.org/language.shtml
- xarray, *Computation*. https://docs.xarray.dev/en/stable/user-guide/computation.html

### Investigation 30

[Quantifier scope](../research/investigation-30.md)

- Lean, *Quantifiers and Equality*. https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/
- Dafny Reference Manual. https://dafny.org/latest/DafnyRef/DafnyRef
- SMT-LIB Standard. https://smt-lib.org/language.shtml
- Python Software Foundation, *Operator precedence*. https://docs.python.org/3/reference/expressions.html#operator-precedence

### Investigation 31

[Logical grouping](../research/investigation-31.md)

- Lean, *Propositions and Proofs*. https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/
- Lean, *Quantifiers and Equality*. https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/
- Dafny Reference Manual. https://dafny.org/latest/DafnyRef/DafnyRef
- Python Software Foundation, *Operator precedence*. https://docs.python.org/3/reference/expressions.html#operator-precedence
- SMT-LIB Standard. https://smt-lib.org/language.shtml

### Investigation 32

[Binder shadowing](../research/investigation-32.md)

- Python Software Foundation, *Operator precedence*. https://docs.python.org/3/reference/expressions.html#operator-precedence
- Agda, *Mixfix Operators*. https://agda.readthedocs.io/en/latest/language/mixfix-operators.html
- Lean Language Reference, *Precedence*. https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Precedence/
- SMT-LIB Standard. https://smt-lib.org/language.shtml

### Investigation 33

[Predicate expressions](../research/investigation-33.md)

- Python Software Foundation, *Operator precedence*. https://docs.python.org/3/reference/expressions.html#operator-precedence
- Agda, *Mixfix Operators*. https://agda.readthedocs.io/en/latest/language/mixfix-operators.html
- Lean Language Reference, *Precedence*. https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Precedence/
- SMT-LIB Standard. https://smt-lib.org/language.shtml

### Investigation 34

[Expression grammar](../research/investigation-34.md)

- Python Software Foundation, *Expressions*. https://docs.python.org/3/reference/expressions.html
- Rust Reference, *Expressions*. https://doc.rust-lang.org/reference/expressions.html
- Swift, *Expressions*. https://docs.swift.org/swift-book/documentation/the-swift-programming-language/expressions/
- Agda, *Mixfix Operators*. https://agda.readthedocs.io/en/latest/language/mixfix-operators.html

### Investigation 35

[Explicit instantiation](../research/investigation-35.md)

- Rust Reference, *Paths in expressions*. https://doc.rust-lang.org/reference/paths.html#paths-in-expressions
- Rust Book, *Generic Data Types*. https://doc.rust-lang.org/book/ch10-01-syntax.html
- Python Software Foundation, *Calls*. https://docs.python.org/3/reference/expressions.html#calls
- Swift, *Generic Parameters and Arguments*. https://docs.swift.org/swift-book/documentation/the-swift-programming-language/genericparametersandarguments/

### Investigation 36

[Parameter kinds](../research/investigation-36.md)

- GHC User’s Guide, *Explicitly-kinded quantification*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/kind_signatures.html
- GHC User’s Guide, *Kind polymorphism*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/poly_kinds.html
- Rust Reference, *Generic parameters*. https://doc.rust-lang.org/reference/items/generics.html
- Dunfield, J. and Krishnaswami, N. R. (2019), “Bidirectional Typing”. https://arxiv.org/abs/1908.05839
- Agda, *Implicit Arguments*. https://agda.readthedocs.io/en/latest/language/implicit-arguments.html
- Lean Language Reference, *Universes*. https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/
- GHC User’s Guide, *Datatype promotion (DataKinds)*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/data_kinds.html
- JAX, *Shape polymorphism*. https://docs.jax.dev/en/latest/export/shape_poly.html
- Futhark Language Reference, *Size Types*. https://github.com/diku-dk/futhark/blob/master/docs/language-reference.rst
- Pierce, B. C. (2002), *Types and Programming Languages*. https://www.cis.upenn.edu/~bcpierce/tapl/
- Dreyer, D. (2005), *Understanding and Evolving the ML Module System*. PhD thesis, Carnegie Mellon University. https://www.cs.cmu.edu/~dreyer/thesis.pdf
- Kennedy, A. J. (1996), *Programming Languages and Dimensions*. PhD thesis, University of Cambridge. https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-391.pdf
- Lean 4 Language Reference. https://lean-lang.org/doc/reference/latest/

### Investigation 37

[Argument inference](../research/investigation-37.md)

- Dunfield, J. and Krishnaswami, N. R. (2019), “Bidirectional Typing”. https://arxiv.org/abs/1908.05839
- Pierce, B. C. and Turner, D. N. (2000), “Local Type Inference”, *ACM Transactions on Programming Languages and Systems* 22(1). https://doi.org/10.1145/345099.345100
- GHC User’s Guide, *Visible type application*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/type_applications.html
- Rust Reference, *Generic parameters*. https://doc.rust-lang.org/reference/items/generics.html
- Agda, *Implicit Arguments*. https://agda.readthedocs.io/en/latest/language/implicit-arguments.html

### Investigation 38

[Expected types](../research/investigation-38.md)

- Pierce, B. C. and Turner, D. N. (2000), “Local Type Inference”, *ACM Transactions on Programming Languages and Systems* 22(1). https://doi.org/10.1145/345099.345100
- Dunfield, J. and Krishnaswami, N. R. (2013), “Complete and Easy Bidirectional Typechecking for Higher-Rank Polymorphism”. https://doi.org/10.1145/2500365.2500582
- Dunfield, J. and Krishnaswami, N. R. (2021), “Bidirectional Typing”, *ACM Computing Surveys* 54(5). https://doi.org/10.1145/3450952

### Investigation 39

[Conflicting constraints](../research/investigation-39.md)

- Pierce, B. C. and Turner, D. N. (2000), “Local Type Inference”, *ACM Transactions on Programming Languages and Systems* 22(1). https://doi.org/10.1145/345099.345100
- Dunfield, J. and Krishnaswami, N. R. (2021), “Bidirectional Typing”, *ACM Computing Surveys* 54(5). https://doi.org/10.1145/3450952
- GHC User’s Guide, *Equality constraints*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/equality_constraints.html
- GHC User’s Guide, *Type families*. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/type_families.html
- Rust Reference, *Type coercions*. https://doc.rust-lang.org/reference/type-coercions.html

### Investigation 40

[Diagnostic meaning](../research/investigation-40.md)

- W3C WebAssembly Working Group, *WebAssembly Core Specification*. https://www.w3.org/TR/wasm-core/
- Ecma International, *ECMAScript 2026 Language Specification*. https://tc39.es/ecma262/
- Rust Project, *Rust Compiler Error Index*. https://doc.rust-lang.org/error_codes/error-index.html
- GHC User’s Guide. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/

### Investigation 41

[Nonlinear semantics](../research/investigation-41.md)

- Meseguer, J. (1992), “Conditional Rewriting Logic as a Unified Model of Concurrency”, *Theoretical Computer Science* 96(1), 73–155. https://doi.org/10.1016/0304-3975(92)90182-F
- Ehrig, H. and Rosen, B. K. (1980), “Parallelism and concurrency of graph manipulations”, *Theoretical Computer Science* 11(3), 247–275. https://doi.org/10.1016/0304-3975(80)90016-X
- Pratt, V. R. (1991), “Modeling Concurrency with Geometry”, POPL 1991, 311–322. https://doi.org/10.1145/99583.99625
- van Glabbeek, R. J. and Plotkin, G. D. (2009), “Configuration Structures, Event Structures and Petri Nets”, *Theoretical Computer Science* 410(41), 4111–4159. https://doi.org/10.1016/j.tcs.2009.06.014

### Investigation 42

[Configurations](../research/investigation-42.md)

- Meseguer, J. (1992), “Conditional Rewriting Logic as a Unified Model of Concurrency”, *Theoretical Computer Science* 96(1), 73–155. https://doi.org/10.1016/0304-3975(92)90182-F
- Ehrig, H. and Rosen, B. K. (1980), “Parallelism and concurrency of graph manipulations”, *Theoretical Computer Science* 11(3), 247–275. https://doi.org/10.1016/0304-3975(80)90016-X
- Pratt, V. R. (1991), “Modeling Concurrency with Geometry”, POPL 1991, 311–322. https://doi.org/10.1145/99583.99625
- van Glabbeek, R. J. and Plotkin, G. D. (2009), “Configuration Structures, Event Structures and Petri Nets”, *Theoretical Computer Science* 410(41), 4111–4159. https://doi.org/10.1016/j.tcs.2009.06.014

### Investigation 43

[Collective change](../research/investigation-43.md)

- Meseguer, J. (1992), “Conditional Rewriting Logic as a Unified Model of Concurrency”, *Theoretical Computer Science* 96(1), 73–155. https://doi.org/10.1016/0304-3975(92)90182-F
- Ehrig, H. and Rosen, B. K. (1980), “Parallelism and concurrency of graph manipulations”, *Theoretical Computer Science* 11(3), 247–275. https://doi.org/10.1016/0304-3975(80)90016-X
- Pratt, V. R. (1991), “Modeling Concurrency with Geometry”, POPL 1991, 311–322. https://doi.org/10.1145/99583.99625
- van Glabbeek, R. J. and Plotkin, G. D. (2009), “Configuration Structures, Event Structures and Petri Nets”, *Theoretical Computer Science* 410(41), 4111–4159. https://doi.org/10.1016/j.tcs.2009.06.014

### Investigation 44

[Composition](../research/investigation-44.md)

- Calcagno, C., O’Hearn, P. W. and Yang, H. (2007), “Local Action and Abstract Separation Logic”, LICS 2007, 366–378. https://doi.org/10.1109/LICS.2007.30
- Meseguer, J. (1992), “Conditional Rewriting Logic as a Unified Model of Concurrency”, *Theoretical Computer Science* 96(1), 73–155. https://doi.org/10.1016/0304-3975(92)90182-F
- Ehrig, H. and Rosen, B. K. (1980), “Parallelism and concurrency of graph manipulations”, *Theoretical Computer Science* 11(3), 247–275. https://doi.org/10.1016/0304-3975(80)90016-X
- Pratt, V. R. (1991), “Modeling Concurrency with Geometry”, POPL 1991, 311–322. https://doi.org/10.1145/99583.99625
- van Glabbeek, R. J. and Plotkin, G. D. (2009), “Configuration Structures, Event Structures and Petri Nets”, *Theoretical Computer Science* 410(41), 4111–4159. https://doi.org/10.1016/j.tcs.2009.06.014
- SMT-LIB, *The SMT-LIB Standard*. https://smt-lib.org/language.shtml

### Investigation 45

[Contextual equivalence](../research/investigation-45.md)

- Sangiorgi, D., Kobayashi, N. and Sumii, E. (2007), “Environmental Bisimulations for Higher-Order Languages”, LICS 2007, 293–302.
- Heckel, R., Llabrés, M., Ehrig, H. and Orejas, F. (2002), “Concurrency and loose semantics of open graph transformation systems”, *Mathematical Structures in Computer Science* 12(4), 349–376. https://doi.org/10.1017/S0960129501003553

### Investigation 46

[Execution outcomes](../research/investigation-46.md)

- Winskel, G. and Nielsen, M. (1995), “Models for concurrency”, in *Handbook of Logic in Computer Science*, 1–148. https://doi.org/10.1093/oso/9780198537809.003.0001
- van Glabbeek, R. J. and Plotkin, G. D. (2009), “Configuration Structures, Event Structures and Petri Nets”, *Theoretical Computer Science* 410(41), 4111–4159. https://doi.org/10.1016/j.tcs.2009.06.014
- Pratt, V. R. (1991), “Modeling Concurrency with Geometry”, POPL 1991, 311–322. https://doi.org/10.1145/99583.99625
- Zouari, S. (2026), “Forgetting Event Order in Higher-Dimensional Automata”, LICS 2026, LIPIcs 380, 84:1–84:26. https://doi.org/10.4230/LIPIcs.LICS.2026.84

### Investigation 47

[Execution procedure](../research/investigation-47.md)

- Hutton, G. (2023), “Programming language semantics: It’s easy as 1,2,3”, *Journal of Functional Programming*. https://www.cambridge.org/core/journals/journal-of-functional-programming/article/programming-language-semantics-its-easy-as-123/EC2C046CF94382B3B408036B84475DC7
- Groote, J. F. and Voorhoeve, M. (2007), “Operational semantics for Petri net components”, *Theoretical Computer Science* 379(1–2), 1–19. https://doi.org/10.1016/j.tcs.2007.01.003
- Meseguer, J. (1992), “Conditional Rewriting Logic as a Unified Model of Concurrency”, *Theoretical Computer Science* 96(1), 73–155. https://doi.org/10.1016/0304-3975(92)90182-F
- Ehrig, H. and Rosen, B. K. (1980), “Parallelism and concurrency of graph manipulations”, *Theoretical Computer Science* 11(3), 247–275. https://doi.org/10.1016/0304-3975(80)90016-X
- van Glabbeek, R. J. and Plotkin, G. D. (2009), “Configuration Structures, Event Structures and Petri Nets”, *Theoretical Computer Science* 410(41), 4111–4159. https://doi.org/10.1016/j.tcs.2009.06.014

### Investigation 48

[Runtime conditions](../research/investigation-48.md)

- Lamport, L. (1994), “The Temporal Logic of Actions”, *ACM Transactions on Programming Languages and Systems* 16(3), 872–923. https://doi.org/10.1145/177492.177726
- Winskel, G. and Nielsen, M. (1995), “Models for concurrency”, in *Handbook of Logic in Computer Science*, 1–148. https://doi.org/10.1093/oso/9780198537809.003.0001
- Arbach, Y., Karcher, D. S., Peters, K. and Nestmann, U. (2018), “Dynamic Causality in Event Structures”. https://arxiv.org/abs/1801.02857
- Frühwirth, T. (2018), “Parallelism, concurrency and distribution in constraint handling rules: A survey”, *Theory and Practice of Logic Programming* 18, 759–805.
- Bauer, A., Leucker, M. and Schallhart, C. (2011), “Runtime Verification for LTL and TLTL”, *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14. https://doi.org/10.1145/2000799.2000800
- Gray, J. (1981), “The Transaction Concept: Virtues and Limitations”, VLDB 1981, 144–154.

### Investigation 49

[Evidence after a change](../research/investigation-49.md)

- Lamport, L. (1994), “The Temporal Logic of Actions”, *ACM Transactions on Programming Languages and Systems* 16(3), 872–923. https://doi.org/10.1145/177492.177726
- Calcagno, C., O’Hearn, P. W. and Yang, H. (2007), “Local Action and Abstract Separation Logic”, LICS 2007, 366–378. https://doi.org/10.1109/LICS.2007.30
- Acar, U. A., Blelloch, G. E. and Harper, R. (2006), “Adaptive Functional Programming”, *ACM Transactions on Programming Languages and Systems* 28(6), 990–1034. https://doi.org/10.1145/1186632.1186634

### Investigation 50

[Atomic commitment](../research/investigation-50.md)

- Lamport, L. (1994), “The Temporal Logic of Actions”, *ACM Transactions on Programming Languages and Systems* 16(3), 872–923. https://doi.org/10.1145/177492.177726
- SQLite, *Transaction*. https://www.sqlite.org/lang_transaction.html
- PostgreSQL, *Transactions*. https://www.postgresql.org/docs/current/tutorial-transactions.html
- Herlihy, M. P. and Wing, J. M. (1990), “Linearizability: A Correctness Condition for Concurrent Objects”, *ACM Transactions on Programming Languages and Systems* 12(3), 463–492. https://doi.org/10.1145/78969.78972

### Investigation 51

[Failed assessments](../research/investigation-51.md)

- Meseguer, J. (1992), “Conditional Rewriting Logic as a Unified Model of Concurrency”, *Theoretical Computer Science* 96(1), 73–155. https://doi.org/10.1016/0304-3975(92)90182-F
- Ehrig, H. and Rosen, B. K. (1980), “Parallelism and concurrency of graph manipulations”, *Theoretical Computer Science* 11(3), 247–275. https://doi.org/10.1016/0304-3975(80)90016-X
- van Glabbeek, R. J. and Plotkin, G. D. (2009), “Configuration Structures, Event Structures and Petri Nets”, *Theoretical Computer Science* 410(41), 4111–4159. https://doi.org/10.1016/j.tcs.2009.06.014
- Habel, A., Müller, J. and Plump, D. (2001), “Double-pushout graph transformation revisited”, *Mathematical Structures in Computer Science* 11(5), 637–688. https://doi.org/10.1017/S0960129501003425
- De Nicola, R. and Hennessy, M. (1984), “Testing equivalences for processes”, *Theoretical Computer Science* 34(1–2), 83–133. https://doi.org/10.1016/0304-3975(84)90113-0
- Turi, D. and Rutten, J. (1998), “On the foundations of final coalgebra semantics: non-well-founded sets, partial orders, metric spaces”, *Mathematical Structures in Computer Science* 8(5), 481–540. https://doi.org/10.1017/S0960129598002588

### Investigation 52

[Recursive behaviour](../research/investigation-52.md)

- Meseguer, J. (1992), “Conditional Rewriting Logic as a Unified Model of Concurrency”, *Theoretical Computer Science* 96(1), 73–155. https://doi.org/10.1016/0304-3975(92)90182-F
- Ehrig, H. and Rosen, B. K. (1980), “Parallelism and concurrency of graph manipulations”, *Theoretical Computer Science* 11(3), 247–275. https://doi.org/10.1016/0304-3975(80)90016-X
- van Glabbeek, R. J. and Plotkin, G. D. (2009), “Configuration Structures, Event Structures and Petri Nets”, *Theoretical Computer Science* 410(41), 4111–4159. https://doi.org/10.1016/j.tcs.2009.06.014
- Habel, A., Müller, J. and Plump, D. (2001), “Double-pushout graph transformation revisited”, *Mathematical Structures in Computer Science* 11(5), 637–688. https://doi.org/10.1017/S0960129501003425
- De Nicola, R. and Hennessy, M. (1984), “Testing equivalences for processes”, *Theoretical Computer Science* 34(1–2), 83–133. https://doi.org/10.1016/0304-3975(84)90113-0
- Turi, D. and Rutten, J. (1998), “On the foundations of final coalgebra semantics: non-well-founded sets, partial orders, metric spaces”, *Mathematical Structures in Computer Science* 8(5), 481–540. https://doi.org/10.1017/S0960129598002588
- Turi, D. and Plotkin, G. D. (1997), “Towards a Mathematical Operational Semantics”, LICS 1997, 280–291.
- Pratt, V. R. (1991), “Modeling Concurrency with Geometry”, POPL 1991, 311–322. https://doi.org/10.1145/99583.99625
- SMT-LIB, *The SMT-LIB Standard*. https://smt-lib.org/language.shtml

## A.3 Programming-language specification and conformance sources

- ISO/IEC TR 10176:2003, *Information technology — Guidelines for the preparation of programming language standards*. https://www.iso.org/standard/37765.html
- ISO/IEC Directives, Part 2, *Principles and rules for the structure and drafting of ISO and IEC documents*. https://www.iso.org/directives-and-policies.html
- ISO/IEC TR 10034:1990, *Guidelines for the preparation of conformity clauses in programming language standards*. https://www.iso.org/standard/17996.html
- ISO/TR 9547:1988, *Programming language processors — Test methods — Guidelines for their development and acceptability*. https://www.iso.org/standard/17292.html
- ISO/IEC 14977:1996, *Information technology — Syntactic metalanguage — Extended BNF*. https://www.iso.org/standard/26153.html
- W3C, *QA Framework: Specification Guidelines*. 2005. https://www.w3.org/TR/2005/REC-qaframe-spec-20050817/
- Ecma International, *ECMA-262: ECMAScript 2026 Language Specification*. https://ecma-international.org/publications-and-standards/standards/ecma-262/
- W3C WebAssembly Working Group, *WebAssembly Core Specification*, Release 3.0. https://www.w3.org/TR/wasm-core/
- Rust Project, *The Rust Reference*. https://doc.rust-lang.org/reference/
- Go Project, *The Go Programming Language Specification*. https://go.dev/ref/spec
- Marlow, S. (ed.), *Haskell 2010 Language Report*. https://www.haskell.org/onlinereport/haskell2010/
- Scheme Working Group 1, *Revised7 Report on the Algorithmic Language Scheme*. https://standards.scheme.org/official/r7rs.pdf
- Ada Resource Association, *Ada 2022 Reference Manual*. https://adaic.org/ada-resources/standards/ada22/
- JetBrains, *Kotlin Language Specification*. https://kotlinlang.org/spec/introduction.html
- Python Software Foundation, *Python Language Reference*. https://docs.python.org/3/reference/
- WebAssembly, *Type Soundness*. https://webassembly.github.io/spec/core/appendix/properties.html
- TC39, *Test262*. https://github.com/tc39/test262
- Sewell, P. et al. (2010), “Ott: Effective Tool Support for the Working Semanticist”, *Journal of Functional Programming* 20(1), 71–122. https://doi.org/10.1017/S0956796809990293
- Felleisen, M., Findler, R. B. and Flatt, M. (2009), *Semantics Engineering with PLT Redex*. MIT Press.


## A.4 Relational provisions and research provenance

| Provision | Related public material | Scope |
|---|---|---|
| Section 2.4 | [Order and relationships](../research/relationships.md#p-rel) and [B.1](#b1-direction-of-computation) | The order of work arises from the relationships themselves. Both linear and nonlinear working remain in scope. |
| Section 5.4 | [B.7](#b7-independent-derived-and-jointly-constrained-terms) and [B.8](#b8-relationship-dimensionality) | A relationship’s own terms and dimensional structure. |
| Section 6.4 | [B.4](#b4-identity-form-and-current-arguments) and [B.5](#b5-continuity-through-change) | Relationship identity is independent of its participants. Section 6.4 establishes continuity through an applicable identity preservation relation. |
| Section 15.8 | Sections 2.1, 2.3, 6, 8, 9, 13 and 15.4–15.7; Investigations 39–52 | Application of existing collective interpretation, permitted behaviour, evidence and separate uniqueness requirements to relational representation. |
| Section 15.8.1 | [Interpreting a change](../research/relationships.md#interpreting-a-change) and [B.11](#b11-changing-connectivity-and-computational-structure) | Structural reference account and interpretation contract. Any representation must satisfy semantic preservation. |
| Section 16.11 | The technical clauses cited in each row; derived mathematics in Appendix B | Informative cases. Mathematical consistency, permission for a transition and identity continuity are distinct questions. |
| U-19–U-23 | [B.14](#b14-research-coverage) and [competing definitions](../research/relationships.md#p-r1r2) | Direction of computation (2.5), satisfying configurations (2.6), preservation of relational meaning (15.8), identity and continuity (6.4). Adopted 30 October 2026. |
| U-24–U-27 | [B.14](#b14-research-coverage) and [relational semantics](../research/relationships.md#p-rs) | Existence and participation (6.5), terms and dimensions (5.4) and identity derived from relationships (6.6). Adopted 30 October 2026. |
| U-28 | [B.10](#b10-changes-within-and-to-relationships) and [I.8](#i8-preservation-and-permitted-variation) | Relational change contracts for complete descriptions and explicit preservation conditions (Section 15.5.1). Adopted 31 October 2026. |
| U-29 | [B.11](#b11-changing-connectivity-and-computational-structure) and [I.11](#i11-representation-correctness) | Structural reference account and interpretation contract (Sections 15.8.1–15.8.2). Adopted 31 October 2026. |
| U-30 | [B.12](#b12-reasons-and-evidence-without-universal-chronology) and [F.8](#f8-justification-maintenance-and-transfer) | Scoped justification, alternative support, evidence transfer and the finite positive reference account (Sections 9.3.1–9.3.2). Adopted 31 October 2026. |
| Appendix B | [RS-01–RS-28](#b15-references) and the [notes on relationships](../research/relationships.md) | Informative evidence and candidate analysis. R1-B and R2a-C remain candidates. |

## A.5 Adopted packages and their normative locations

The following table identifies the provisions that govern each design decision. The U numbers are subject identifiers. The dates record when the rules were adopted.

| Decision or reassessment | Normative location | Scope of integration |
|---|---|---|
| [Investigation 26](../research/investigation-26.md) reassessment | Sections 9.1–9.4 | Pure propositions and scoped admissible evidence. The corrected comparison introduces no new proof authority. |
| [Investigation 27](../research/investigation-27.md) | Sections 3.3, 4.3 and 9.1; Appendix K.4 | Dedicated `predicate` declaration and existing `check` evidence contract. |
| [Investigation 47](../research/investigation-47.md) reassessment | Sections 2.1 and 15.4–15.7 | Collective execution through transitions relative to the current configuration. |
| [Investigation 52](../research/investigation-52.md) | Sections 2.1 and 15.4–15.7 | Symbolic collective description algebra, relational interpretation, recursive permitted outcomes and completion under the applicable contract. |
| U-02, adopted 31 October 2026 | Section 3.2 | Complete lexical policy with the prohibition on numeric underscores. |
| U-03/U-12, adopted 31 October 2026 | Sections 3.3–3.5, 10 and 11; Appendix K.4 | Integrated source grammar, quantified scopes, generic and list boundaries, and operator grouping determined by syntax. |
| U-04, adopted 31 October 2026 | Sections 2.2, 3–5, 7.4, 11.4–11.5 and 15.9 | Modules, ordinary data, callable and control expressions, and operation interfaces. |
| U-05/U-06, adopted 31 October 2026 | Sections 4.2, 5.1–5.3, 5.6–5.8, 6.1–6.3, 6.7, 15.3.1 and 16.13 | Indexed dimensional descriptions, interfaces, transformation equations, correspondence and coverage, finite checks and fresh axis creation during execution. |
| U-28, adopted 31 October 2026 | Section 15.5.1 | Relational change for complete descriptions, with explicit preservation and permitted variation. |
| U-29, adopted 31 October 2026 | Sections 15.8.1–15.8.2 | Reference maps for occurrences and participation, and an interpretation contract for structure and complete commitment. |
| U-30, adopted 31 October 2026 | Sections 9.3.1–9.3.2 and 15.3 | Scoped justifications, alternatives, justified transfer and the stated finite positive reference construction. |
| U-07 contract modes, adopted 1 November 2026 | Sections 7.2.1 and 16.14 | Inferred, complete and partial contracts for private and exported definitions. Appendix D defines the adopted source forms and recursion rules. |
| Detailed language rules, adopted 1 November 2026 | Appendices D–K | Functions, recursion, operators, evidence, types, effects, relationships, standard interfaces, integrated grammar and conformance. |
| Unicode 18 profile, adopted 1 November 2026 | Sections 3.2 and K.1 | Unicode 18.0.0 character properties and normalisation for the established lexical rules. |

| Other subject identifiers used in the appendices | Clauses |
| --- | --- |
| U-01 · Effects, resources and provider contracts | [H](#appendix-h-effects-concurrency-and-resources) |
| U-07 · Function contracts and U-08 · Recursion | [D](#appendix-d-function-contracts-and-recursion) |
| U-09 · Operators | [E](#appendix-e-operator-declarations-and-resolution) |
| U-10 · Proof and U-11 · Checking obligations | [F](#appendix-f-proofs-evidence-and-runtime-obligations) |
| U-13 · Type formation, U-14 · Local inference and U-17 · Signature kinds | [G](#appendix-g-types-kinds-and-local-inference) |
| U-15 · Diagnostics | [K.5](#k5-diagnostic-record) and [K.6](#k6-recovery-and-accumulation) |
| U-18 · Collective change | [I.6](#i6-complete-descriptions-and-collective-transitions) and [I.7](#i7-joint-admissibility-independence-and-conflict) |
| U-19–U-30 · Relational subjects | [B.14](#b14-research-coverage) |

The reference constructions apply under their stated assumptions. Appendix B distinguishes candidate R1/R2 mechanisms from the normative rules.

# Appendix B: Relational semantics research

*Informative research. Published findings, derived examples and candidate analyses retain their stated sources and scope. They support the normative definitions without replacing them.*

## B.1 Direction of computation

**Question.** How can a relationship be used when different quantities are known, without giving every related quantity a permanent input or output role?

Kowalski distinguishes a problem’s logical description from control of its solution procedure. In his account of Horn clauses, input and output roles depend on the call. Van Emden and Kowalski establish a corresponding existence result for computations of derivable predicate instances with different arguments supplied. These existence results apply within their specified logical systems; termination of a chosen procedure requires a separate argument [RS-01, “The Procedural Interpretation of Horn Clauses”; RS-02, §4].

Codd describes symmetric use of arguments in relational queries. Byrd demonstrates addition, subtraction and generation through one addition relation. Byrd and Friedman give relational list operations. Hemann and Friedman distinguish the satisfying states from the stream search used to obtain them [RS-03, §1.5; RS-04, §1.3; RS-05, §3.1; RS-06, §§2, 4.2–4.3].

**Derived example.** Over real numbers, the equation $`a+b=c`$ can determine any one value from the other two. Over finite lists, $`\mathrm{append}(u,v,[\mathrm{red},\mathrm{blue}])`$ has the three decompositions

```math
([], [\mathrm{red},\mathrm{blue}]),\quad
([\mathrm{red}], [\mathrm{blue}]),\quad
([\mathrm{red},\mathrm{blue}], []).
```

Entry order belongs to each list's data interpretation; calculation follows the relationships between the lists.

Section 2.5 defines the query contracts needed to compute with a relationship, including any claims about inversion, solver coverage or termination. Section 7 defines the parameters and result of the function construct.

## B.2 One, several or no satisfying configurations

**Question.** What meaning is assigned to the configurations satisfying a relationship, including cases with no result or several results?

Gelfond and Lifschitz define stable sets through a reduct and its least model. Their examples include programmes with no stable set and programmes with two. Their 1988 account reserves its canonical semantics convention for the unique case. Lifschitz’s later account of answer set programming treats stable models as possible solutions and distinguishes default negation from explicit negative information [RS-07, §§2–3; RS-08, “An answer set programming language” and “Representing incomplete information”].

Ceri, Gottlob and Tanca define positive Datalog by its least model and distinguish several treatments of negation, each with its own semantic interpretation [RS-09, §§II-F, VI-B–VI-D].

**Derived checks under the stable set definition.** In this table, `not` denotes default negation in the source formalism, not Pollyaxis’s logical connective.

| Logical programme | Stable sets |
|---|---|
| $`p\leftarrow\mathrm{not}\ p`$ | None |
| $`p\leftarrow\mathrm{not}\ q;\ q\leftarrow\mathrm{not}\ p`$ | $`\{p\}`$ and $`\{q\}`$ |
| The fact $`p`$ | $`\{p\}`$ |
| $`p\leftarrow\mathrm{not}\ p`$, together with the fact $`p`$ | $`\{p\}`$ |

For fixed domains and ordinary conjunctive conditions, adding a condition intersects the existing solution set. The final row shows why that description cannot be transferred unchanged to arbitrary nonmonotonic rules.

Section 2.1 permits several admissible collective outcomes, while Section 13 requires a unique generic instantiation at a use. Sections 9 and 14 distinguish an established absence of solutions from incomplete evidence. Ordering follows the relationships under Section 2.4, independently of their number.

## B.3 Joint structure and pairwise information

**Question.** What must be preserved when joint relational information is represented or decomposed?

Régin’s filtering algorithm uses the complete `alldifferent` constraint. Separate binary checks of arc consistency can retain values that generalised arc consistency removes. Bessière and Van Hentenryck distinguish semantic, operational and algorithmic globality under explicit restrictions on decompositions and auxiliary variables [RS-10, introduction, Figure 1 and Theorem 1; RS-11, §§2–5].

**Worked instance of Régin's example.** With domains $`D_x=D_y=\{a,b\}`$ and $`D_z=\{a,b,c\}`$, requiring distinct values leaves `(a,b,c)` and `(b,a,c)`. The full conjunction of pairwise inequalities has the same solutions, but enforcing arc consistency on each pair alone leaves all original domain values. The two procedures make different deductions from constraints with the same complete solution set.

**Derived example of information loss.** The Boolean condition

```math
x\mathbin{\oplus}y\mathbin{\oplus}z=0
```

allows `000`, `011`, `101` and `110`. Each projection onto two coordinates contains all four binary pairs. Joining those projections admits all eight triples because the parity condition has been lost. Additional structure can preserve that condition in another encoding. The failure of these projections does not show that every binary encoding is inadequate.

<a id="figure-fig-b3-parity-projections"></a>

![The three pairwise projections of the parity relation](figures/figure-B-1.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
%% fig-b3-parity-projections
%% Source: B.3
flowchart TB
  parity["x ⊕ y ⊕ z = 0; 000, 011, 101, 110"]
  xy["Projection onto x,y: 00, 01, 10, 11"]
  xz["Projection onto x,z: 00, 01, 10, 11"]
  yz["Projection onto y,z: 00, 01, 10, 11"]
  join["Join of the three projections: all eight Boolean triples"]
  parity -->|project| xy
  parity -->|project| xz
  parity -->|project| yz
  xy --> join
  xz --> join
  yz --> join
```

</details>

**Figure B.1. Pairwise projections of the parity relation.** Each two-coordinate projection contains all four Boolean pairs. Joining the three projections admits all eight triples and loses the original parity condition. This informative example concerns the stated projections; other encodings can preserve the condition (B.3).

Sections 2.1 and 15.8 require a representation or decomposition to preserve the complete relationship. An implementation cannot justify a forbidden outcome by satisfying a weaker representation.

## B.4 Identity, form and current arguments

**Question.** How is the identity of a relationship distinguished from its current form and the things it relates?

Noy and Rector describe instances of n-ary relations with their own attributes, including cases without a distinguished participant. They distinguish models that identify instances by matching arguments from models that permit separate purchases with identical arguments [RS-12, Pattern 1 and “Anonymous vs named instances in these patterns”].

In OWL 2, different names need not denote different individuals. Naming is distinct from proof of distinctness. The named instance pattern alone does not establish that every name denotes a different individual [RS-13, §4.7].

**Derived distinction.** A formula, its set of satisfying tuples, an identified relationship and a proposition about that relationship answer different questions. Two separately identified agreements may have identical current terms. Conversely, one enduring agreement may have changed terms. Equality of current descriptions alone does not decide occurrence identity.

Section 6.4 defines independent nominal identity for relationship occurrences, separately from equality of mathematical meaning and structural compatibility. Pollyaxis declaration syntax and the scope of axis declarations follow the language's own rules.

## B.5 Continuity through change

**Question.** Which changes preserve a relationship's identity?

Guarino and Guizzardi model relationships as endurants constituted by qualities. Their account distinguishes a nucleus from a dependent shell, permits qualitative change and permits nonessential qualities to appear or disappear. The relationship kind supplies identity conditions and limits compatible with persistence [RS-14, §4]. Guarino, Sales and Guizzardi also describe relators that change qualitatively while remaining the same [RS-15, §3.2].

**Derived cases.** Changing a value assignment, replacing a participant, changing dimensional structure and replacing a governing condition are distinct changes. Keeping $`a+b=c`$ while changing a satisfying assignment preserves that equation. Replacing it with $`a+b+c=d`$ changes the equation. Neither operation alone determines whether a separately identified relationship persists.

A continuous path in a mathematical space does not establish continuity of nominal identity by itself. An unchanged identifier also does not establish that all semantic continuity conditions hold.

Section 6.4 requires identity continuity to be established across the complete collective change. The cited work supplies precedents for identity conditions and structural preservation; Pollyaxis's identity calculus and syntax require their own definitions and justification.

## B.6 Relationships with nothing currently taking part

**Question.** What existence and identity conditions apply when a relationship has no current participation?

Milner's concrete link graphs allow an idle link, defined by having no preimage under the link map. His passage to abstract pure bigraphs forgets concrete node and edge identities and discards idle edges. Idle outer names and idle edges have different roles [RS-16, Definitions 7.1–7.2 and 8.10]. His later survey provides examples of links and changes in linking [RS-17, §§2.2, 3.2–3.3].

**Derived distinction.** An extensional relation with no satisfying tuples, an identified relationship without participants and a relationship about which information is incomplete describe different situations. An empty extension does not prove that a separately identified relationship does not exist. The possibility of an idle link does not require every relationship to persist without participants.

Section 6.5 distinguishes existence, participation, satisfaction and observable behaviour in the applicable configuration. Deletion and persistence follow the relationship kind's conditions.

## B.7 Independent, derived and jointly constrained terms

**Question.** How do a relationship's own terms relate to the quantities it connects?

Rovelli expresses predictions by conditions $`f(q^a;\alpha^j)=0`$, distinguishing partial observables from parameters labelling possible histories. He also describes relations that need not be solvable for either quantity. Parameters in that formalism are not, by that fact alone, attributes of an enduring relationship entity [RS-18, §§II–III].

Strogatz presents the Kuramoto collective quantity

```math
z=re^{i\psi}=\frac{1}{N}\sum_{j=1}^{N}e^{i\theta_j}
```

and the equivalent expression of each oscillator's dynamics using that quantity. In this model, the collective term is derived from phases and also appears in their governing equations. The model uses a shared time parameter and equally weighted all-to-all sinusoidal coupling [RS-19, §§3.1–3.2, equations (3.1)–(3.3)].

**Derived comparisons.** A term can be supplied, computed from other terms or jointly constrained, as in $`u+v=1`$. These cases distinguish available information and applicable conditions rather than assign a universal causal direction. The labelled phase configurations $`(0,\pi)`$ and $`(\pi/2,3\pi/2)`$ both give $`z=0`$. The aggregate does not completely encode the individual configuration.

Section 5.4 defines a relationship’s own terms relative to its configuration. Required identities, domains, conditions, admissible assignments, existence, applicability, determination and evidence remain distinct. Complete collective changes govern changes to terms and conditions, and Section 6.4 governs identity continuity. The clock and coupling topology in the Kuramoto example are properties of that model.

## B.8 Relationship dimensionality

**Question.** How can a relationship have dimensions that need not be carried individually by the things it relates?

**Derived construction.** Let $`v\in\mathbb{R}^{n}`$, and let known row vectors $`u_i^T`$ give scalar linear measurements

```math
x_i=u_i^Tv,\qquad x=Uv.
```

Each measured value is scalar. For $`n>1`$, one scalar measurement cannot determine unrestricted $`v`$. Consistent measurements determine $`v`$ uniquely exactly when $`\ker U=\{0\}`$. In three dimensions, measurements along the first two coordinate directions have rank two. Repeating a direction leaves rank two, while adding an independent third direction gives rank three. These conclusions concern information and identifiability under the linear measurement assumptions. They do not define arising order.

A second derived example uses projection. For a unit vector $`u_i`$, put $`p_i=(u_i\cdot v)u_i`$. Then

```math
\left\|p_i-\frac v2\right\|^2=\frac{\|v\|^2}{4}.
```

For nonzero $`v`$, the points lie on the sphere whose diameter runs from the origin to $`v`$. A finite set of points samples the sphere. For $`v=0`$, the construction degenerates to the origin.

Ambient dimension, intrinsic dimension, participant count and the number of independent free parameters are distinct. Section 5.4 defines relationship dimensionality relative to the applicable configuration and governs its changes through mathematical conditions and complete collective transformations. Coordinate representation and dimensional equivalence do not establish nominal identity. The linear example does not justify unrestricted encoding of a multidimensional value in a scalar.

## B.9 Identity of related things from relationships

**Question.** Under what mathematical conditions can relational information determine the identity or equivalence of a related thing?

Adlam offers a structuralist interpretation of relational observables and uses Yoneda in discussing objects emerging from morphisms. This is a philosophical interpretation, not a theorem identifying every relational pattern with a nominal identity [RS-20, §5]. Yokura states the Yoneda lemma for locally small categories and gives its construction through natural transformations [RS-21, Theorem 1.1 and proof].

**Derived consequence.** In a specified locally small category $`\mathcal C`$, a natural isomorphism

```math
\mathrm{Hom}_{\mathcal C}(-,A)\cong
\mathrm{Hom}_{\mathcal C}(-,B)
```

induces inverse morphisms between $`A`$ and $`B`$, so $`A\cong B`$. This uses the complete representable functors, including their action on morphisms and naturality. It is an isomorphism result, not an inference of nominal identity from a list of neighbours.

Two labelled vertices connected by one undirected edge can be exchanged by an automorphism of their unlabelled structure. That structure alone supplies no invariant distinction selecting one label rather than the other.

Section 6.6 distinguishes nominal identity, mathematical equality, structural isomorphism, observational equivalence and other defined relational equivalences. Each rule establishes its specified judgement: the Yoneda example establishes isomorphism under its stated assumptions. Objects defined by equivalence classes retain the identity conditions of that construction, while separate nominal identities follow their own rules.

## B.10 Changes within and to relationships

**Question.** How are changes of related values, governing conditions and the relationships themselves represented together?

Guarino and Guizzardi distinguish one height relationship from the different comparative statements made true by its qualities. Guarino, Sales and Guizzardi similarly derive different comparisons from one relator according to the values of its qualities [RS-22, §3.1; RS-15, §3.3]. These ontological accounts separate a changing relationship from the predicates currently true of it.

**Derived collective example.** Under $`x+y=10`$, changing $`(4,6)`$ to $`(7,3)`$ preserves the condition. Changing either coordinate alone gives a sum of 13 or 7. Complete assessment needs no admissible intermediate assignment of either kind.

<a id="figure-fig-b10-complete-change"></a>

![Preserving a sum through a joint change](figures/figure-B-2.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
%% fig-b10-complete-change
%% Source: B.10, D.10.8
flowchart TB
  subgraph complete["Proposed complete change"]
    direction LR
    before["(4,6); x+y=10"] -->|complete change| after["(7,3); x+y=10"]
  end
  subgraph isolated["Isolated coordinate changes"]
    direction LR
    x_only["(7,6); x+y=13"]
    y_only["(4,3); x+y=7"]
  end
```

</details>

**Figure B.2. Joint preservation of the complete condition.** The complete change from $`(4,6)`$ to $`(7,3)`$ preserves $`x+y=10`$. Either isolated coordinate change violates that condition. The isolated cases are separate comparisons; complete assessment requires no such intermediate assignment. Transition permission and identity continuity retain their separate judgements (B.10).

If the condition changes to $`x+y+z=12`$, validity of the original and resulting configurations does not establish permission for the change between them. A transition condition may constrain their relationship. The continued identity of a relationship is a further judgement, not a consequence of endpoint consistency.

Sections 2.1 and 15.3–15.7 require complete relational assessment, applicable evidence and atomic commitment. Section 15.5.1 defines preservation and permitted variation for the complete description, including changes whose constituents lack separate admissibility.

## B.11 Changing connectivity and computational structure

**Question.** Which relational computational structures can change, and what does each form of change preserve?

Radul and Sussman’s original report describes propagators communicating through cells that accumulate information [RS-23, §§2–4]. Their revised report provides conditional network construction and recursively expanding networks. Its wiring diagrams do not imply that the computational model requires fixed wiring [RS-24, “Conditional Network Construction” and “Recursion”].

Milner distinguishes placing from linking and describes reactions that change links. In his conference call example, one agent can leave while the others remain connected [RS-17, §§2.1, 3.3].

Construction, activation, connection replacement and reconfiguration preserving identity are distinct operations. Evidence for one does not define the others. Hypergraphs, propagator cell representations and abstract Pollyaxis configurations describe different levels of the system.

Section 15.4 permits changes to configuration structure and dimensional topology. Section 15.8.1 requires a justified representation to retain relationship occurrence identity, participation, applicable roles and multiplicity, and information owned by the relationship. Construction, activation, reconnection and replacement follow their respective contracts. Implementations choose the physical topology and storage layout subject to those preservation requirements.

## B.12 Reasons and evidence without universal chronology

**Question.** How can relevant justification be represented and maintained without using one universal chronology as the explanation of a state?

Radul represents justified values with supporting premises and alternative supports. His overlap anomaly shows that naive support accumulation can retain a premise superseded by other information. The dissertation also distinguishes contingent information from an implicit global worldview selecting believed premises [RS-25, §§4.1–4.2, especially Figure 4-1]. A support record is not automatically exact, minimal or free of global assumptions.

The truthmaking papers address what makes propositions true in their ontology. That is distinct from a proof object, an execution trace or a causal history [RS-22, §2.3; RS-15, §2].

**Derived example.** The value `4` does not identify whether it came from observation, `2 + 2` or `8 / 2`. Justification distinguishes these grounds without placing all unrelated events in a total order. If a required premise ceases to apply, its earlier support does not establish the current conclusion. Alternatives that remain valid must be considered separately.

Sections 9.3.1–9.3.2 and 15.3 define applicability, alternative support and evidence transfer, including the finite positive reference account. The required evidence consists of the applicable grounds for the judgement and can be maintained independently of an exhaustive event history or shared clock.

## B.13 Collective assessment of the candidate definitions

The twelve subjects distinguish relational meaning, identity, admissibility, evidence and execution. Their research does not select one formalism. The analysis below concerns candidate definitions R1 and R2a for [composition and relationship identity](../research/relationships.md#p-r1r2).

### B.13.1 R1: description composition and interpretation

R1-A, R1-B and R1-C are candidate description algebras. R1-B and definitions D1–D8 remain informative proposals; their additional details require adoption as language rules.

Meseguer and Talcott relate proof terms in rewriting logic to an event model with a partial order of causality, including synchronous and asynchronous object computations [RS-26, abstract]. Their work provides a precedent for collective behaviour and partial order. R1's algebra and preservation rule require a separate argument for Pollyaxis.

**Derived algebraic analysis.** Associativity alone does not imply a free semigroup. Freely generated finite nonempty expressions, identified only by associative regrouping, form a free semigroup. Set union is also associative but is additionally idempotent and commutative. It disproves the unrestricted implication. Section 15.5 establishes associativity, with other laws governed separately.

R1 D5 interprets occurrence contents conjunctively, so permuting the same conditions preserves their conjunction. If arrangement or multiplicity is observable, the interpretation or another specified semantic component must retain that information. Conjunction alone does not retain it. Equivalence of rearrangements also requires the contextual criterion in Section 15.4, not just equal result sets in one configuration.

D5’s preservation rule for a complete description keeps unconstrained properties unchanged unless constrained properties determine them. Applying this rule requires precise meanings for being constrained, being determined and remaining unchanged. The collective example rules out conflicting preservation conditions that freeze another contribution’s changes. It does not establish D5 as the only possible rule.

R1-B’s rules for commutation by kind and its preservation rule for complete descriptions remain candidates. Associativity alone does not determine whether the algebra is free, partially commutative or fully commutative. Applicability, observable multiplicity, preservation and contextual congruence retain their distinct requirements.

### B.13.2 R2a: relationship identity and terms

**Candidate status.** Sections 5.4 and 6.4 establish independent relationship identity and terms owned by relationships. R2a-C proposes a particular declaration mechanism, an encoding of contribution kinds and unconditional persistence through participation changes. Those mechanisms remain candidates. R2a-A, R2a-B and R2a-D represent alternatives with different identity and observation choices.

Codd distinguishes argument roles from access paths and describes relations without an intrinsic ordering of their domains. Tuple coordinates identify argument roles rather than a temporal computation sequence [RS-03, §1.3 and footnote 2]. Ordered tuples do not by themselves conflict with Section 2.4. Extensional relations express multidimensional constraints. Whether they also retain independent occurrence identity is a separate question.

A reified representation can retain identity separately from current arguments under its defined identity rules. OWL naming alone does not establish nominal distinctness [RS-12; RS-13]. Retaining all required nominal identities also differs from quotienting by structural equivalence.

The projection in B.8 establishes a geometric condition under its assumptions. It does not show that every related value is determined by its place in a relationship. Rovelli’s implicit relationships and B.2’s examples with multiple outcomes distinguish determination from participation [RS-18, §III; RS-07, §2]. Equal geometry does not establish occurrence identity.

Representations must be assessed for the properties they actually impose. Identity, terms, continuity, participation and observations all constrain a concrete representation. R2a-C remains a recommendation. The rules in Sections 5.4 and 6.4 govern the language.

### B.13.3 R2b: complementary programming formalisms

Jackson, Shlyakhter and Sridharan’s Alloy presentation uses a relational kernel, distinguishes signatures from fields and describes analysis within finite bounds. It is a modelling precedent rather than an unbounded decision procedure [RS-27, slides 6–10].

R2b records Bird, de Moor and Hoogendijk’s calculus of relations for generic programmes, including converse, composition and refinement by inclusion [RS-28, §§5–6, subject to the verification limit in B.15]. A converse relation does not establish that each query has a total inverse function.

Ceri and colleagues distinguish an inflationary consequence operator from a non-inflationary variant with the same least fixed point but potentially different other fixed points [RS-09, §II-F]. Lifschitz’s account of grounded programmes does not extend termination results for finite propositional search to every relational language [RS-08, introduction and grounding discussion]. Radul and Sussman explicitly permit network construction rather than require fixed wiring [RS-24].

**Derived qualification of a source claim.** Guarino, Sales and Guizzardi describe a weight comparison as a total order [RS-15, §3.3]. The strict relation “heavier than” does not compare distinct objects of equal weight. Weight values admit the total order, while the relation induced on objects needs a stated domain and equality interpretation. This distinction leaves intact their separate account of a relator making comparative statements true.

The cited work provides complementary accounts of queries, joint constraints, structural change and enduring identity. The table below relates each subject to its specification provisions and evidence.

## B.14 Research coverage

| Research subject | Applicable specification provisions | Research reference | Source or derivation |
|---|---|---|---|
| B.1 Direction of computation | 2.4, 7, 15.8 | U-19 | RS-01–RS-06; list decomposition |
| B.2 Number and interpretation of satisfying configurations | 2.1, 9, 13.4, 15.7–15.8 | U-20 | RS-07–RS-09; reduct examples |
| B.3 Joint information and decomposition | 2.1, 15.4–15.5, 15.8 | U-21 | RS-10–RS-11; parity projections |
| B.4 Relational identity | 6.4 | U-22 | RS-12–RS-13 |
| B.5 Continuity through change | 6.4, 15.4 | U-23 | RS-14–RS-15; four change cases |
| B.6 No current participation | 6.4–6.5 | U-24 | RS-16–RS-17; distinction between emptiness, existence and participation in a configuration |
| B.7 Origin and interpretation of own terms | 5.4 | U-25 | RS-18–RS-19; aggregate counterexample |
| B.8 Relationship dimensionality | 5.1, 5.4 | U-26 | Linear measurement and projection derivations |
| B.9 Identity derived from relationships | 6.1–6.4 | U-27 | RS-20–RS-21; Yoneda consequence and symmetry |
| B.10 Changes within and to relationships | 2.1, 15.3–15.8 | U-28 with U-18 | RS-15, RS-22; collective example |
| B.11 Changing computational structure | 15.4, 15.8.1 | U-29 | RS-16–RS-17, RS-23–RS-24; structural account and interpretation contract |
| B.12 Justification without universal chronology | 9, 15.3, 15.5 | U-30 with U-10–U-11 | RS-15, RS-22, RS-25 |

Representation choices must preserve source meaning, identity, evidence and observable behaviour across these subjects. The rows follow the research sequence.

## B.15 References

The reference identifiers belong to this appendix. Section locators identify the passages supporting each finding. Publication years refer to the cited works, not later uploads. Online material was consulted on 30 October 2026.

**[RS-01]** Kowalski, R. (1979). ‘Algorithm = Logic + Control’. *Communications of the ACM*, 22(7), pp. 424–436. DOI: https://doi.org/10.1145/359131.359136. Paper: https://csmeyns.github.io/propaganda-everyday/pdf/kowalski-1979-algorithm-logic-control.pdf.

**[RS-02]** van Emden, M.H. and Kowalski, R.A. (1976). ‘The semantics of predicate logic as a programming language’. *Journal of the ACM*, 23(4), pp. 733–742. DOI: https://doi.org/10.1145/321978.321991. Reproduced paper text: https://www.researchgate.net/publication/234779982_The_Semantics_of_Predicate_Logic_as_a_Programming_Language. The paper's printed publication date is October 1976.

**[RS-03]** Codd, E.F. (1970). ‘A relational model of data for large shared data banks’. *Communications of the ACM*, 13(6), pp. 377–387. DOI: https://doi.org/10.1145/362384.362685. Paper: https://db.dobo.sk/wp-content/uploads/2015/11/Codd_1970_A_relational_model.pdf.

**[RS-04]** Byrd, W.E. (2009). *Relational Programming in miniKanren: Techniques, Applications, and Implementations*. PhD thesis, Indiana University. https://scholarworks.iu.edu/iuswrrest/api/core/bitstreams/27f1ebb8-5114-4fa5-b598-dcfaddfd6af5/content. Relevant material: §§1.3, 2.2 and Chapters 5–6.

**[RS-05]** Byrd, W.E. and Friedman, D.P. (2006). ‘From Variadic Functions to Variadic Relations: A miniKanren Perspective’. *Proceedings of the Scheme and Functional Programming Workshop*, pp. 105–117. https://www.schemeworkshop.org/2006/12-byrd.pdf.

**[RS-06]** Hemann, J. and Friedman, D.P. (2013). ‘μKanren: A Minimal Functional Core for Relational Programming’. *Scheme and Functional Programming Workshop 2013*. https://www.schemeworkshop.org/2013/papers/HemannMuKanren2013.pdf.

**[RS-07]** Gelfond, M. and Lifschitz, V. (1988). ‘The stable model semantics for logic programming’. In Kowalski, R. and Bowen, K. (eds), *Proceedings of the Fifth International Conference and Symposium on Logic Programming*. MIT Press, pp. 1070–1080. https://www.cs.utexas.edu/~vl/papers/stable.pdf.

**[RS-08]** Lifschitz, V. (2008). ‘What is answer set programming?’ *Proceedings of the Twenty-Third AAAI Conference on Artificial Intelligence*, pp. 1594–1597. https://www.cs.utexas.edu/~vl/papers/wiasp.pdf.

**[RS-09]** Ceri, S., Gottlob, G. and Tanca, L. (1989). ‘What you always wanted to know about Datalog (and never dared to ask)’. *IEEE Transactions on Knowledge and Data Engineering*, 1(1), pp. 146–166. https://www2.cs.sfu.ca/CourseCentral/721/jim/DatalogPaper.pdf.

**[RS-10]** Régin, J.-C. (1994). ‘A filtering algorithm for constraints of difference in CSPs’. *Proceedings of the Twelfth National Conference on Artificial Intelligence (AAAI-94)*, pp. 362–367. https://cse.unl.edu/~choueiry/Documents/ReginAAAI-1994.pdf. Relevant material: introduction, Figure 1 and Theorem 1.

**[RS-11]** Bessière, C. and Van Hentenryck, P. (2003). ‘To be or not to be … a global constraint’. In Rossi, F. (ed.), *Principles and Practice of Constraint Programming – CP 2003*. LNCS 2833. Springer, pp. 789–794. Author manuscript: https://www.lirmm.fr/~bessiere/Site/stock/cp03-glob.pdf.

**[RS-12]** Noy, N. and Rector, A. (eds) (2006). *Defining N-ary Relations on the Semantic Web*. W3C Working Group Note, 12 April 2006. https://www.w3.org/TR/swbp-n-aryRelations/.

**[RS-13]** Hitzler, P., Krötzsch, M., Parsia, B., Patel-Schneider, P.F. and Rudolph, S. (eds) (2012). *OWL 2 Web Ontology Language Primer, Second Edition*. W3C Recommendation, 11 December 2012. https://www.w3.org/TR/owl2-primer/. Relevant material: §4.7, equality and inequality of individuals.

**[RS-14]** Guarino, N. and Guizzardi, G. (2015). ‘“We need to discuss the Relationship”: Revisiting Relationships as Modeling Constructs’. *Advanced Information Systems Engineering (CAiSE 2015)*. DOI: https://doi.org/10.1007/978-3-319-19069-3_18. Author manuscript: https://ccmi.fit.cvut.cz/wp-content/uploads/2015/04/CAISE2015-V2.9.pdf.

**[RS-15]** Guarino, N., Sales, T.P. and Guizzardi, G. (2018). ‘Reification and truthmaking patterns’. In Trujillo, J. et al. (eds), *Conceptual Modeling – ER 2018*. LNCS 11157. Springer, pp. 151–165. Author manuscript: https://www.loa.istc.cnr.it/wp-content/uploads/2020/03/reification-truthmaking-patterns.pdf.

**[RS-16]** Milner, R. (2005). *Pure Bigraphs*. University of Cambridge Computer Laboratory Technical Report UCAM-CL-TR-614. https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-614.pdf. Relevant material: Definitions 7.1–7.2 and 8.10, and the reaction-system treatment.

**[RS-17]** Milner, R. (2008). ‘Bigraphs and Their Algebra’. *Electronic Notes in Theoretical Computer Science*, 209, pp. 5–19. DOI: https://doi.org/10.1016/j.entcs.2008.04.002. Published paper: https://www.pure.ed.ac.uk/ws/files/15231681/Bigraphs_and_Their_Algebra.pdf.

**[RS-18]** Rovelli, C. (2002). ‘Partial observables’. *Physical Review D*, 65, 124013. DOI: https://doi.org/10.1103/PhysRevD.65.124013. Author manuscript, arXiv:gr-qc/0110035: https://ar5iv.labs.arxiv.org/html/gr-qc/0110035.

**[RS-19]** Strogatz, S.H. (2000). ‘From Kuramoto to Crawford: exploring the onset of synchronization in populations of coupled oscillators’. *Physica D*, 143(1–4), pp. 1–20. https://www.mit.edu/~jadbabai/ESE680/Strogatz_Kuramoto.pdf. Relevant material: §§3.1–3.2 and equations (3.1)–(3.3).

**[RS-20]** Adlam, E. (2025). ‘Relational Observables, Quiddities, and Structural Realism’. Author manuscript, arXiv:2507.20313v1, 27 July 2025. https://arxiv.org/html/2507.20313v1. Relevant material: §§3–5. The structuralist interpretation is attributed to Adlam rather than treated as a mathematical identity theorem.

**[RS-21]** Yokura, S. (2017). ‘A remark on Yoneda’s Lemma’. arXiv:1712.02064. https://arxiv.org/pdf/1712.02064. Relevant material: Theorem 1.1 and its proof.

**[RS-22]** Guarino, N. and Guizzardi, G. (2016). ‘Relationships and events: towards a general theory of reification and truthmaking’. *Advances in Artificial Intelligence: AI\*IA 2016*, pp. 237–249. Author manuscript: https://philarchive.org/archive/GUARAE-2.

**[RS-23]** Radul, A. and Sussman, G.J. (2009). *The Art of the Propagator*. MIT-CSAIL-TR-2009-002, issued 26 January 2009. https://dspace.mit.edu/bitstream/handle/1721.1/44215/MIT-CSAIL-TR-2009-002.pdf. Repository record: https://hdl.handle.net/1721.1/44215.

**[RS-24]** Radul, A. and Sussman, G.J. (n.d.). *Revised Report on the Propagator Model*. MIT-hosted report. https://groups.csail.mit.edu/mac/users/gjs/propagators/. Relevant sections: “Conditional Network Construction”, “Recursion”, “Truth Maintenance Systems” and “Arbitrary Choices”.

**[RS-25]** Radul, A.A. (2009). *Propagation Networks: A Flexible and Expressive Substrate for Computation*. PhD thesis, Massachusetts Institute of Technology. https://groups.csail.mit.edu/genesis/papers/radul%202009.pdf. Relevant material: §§4.1–4.2 and Figure 4-1.

**[RS-26]** Meseguer, J. and Talcott, C. (1999). ‘A Partial Order Event Model for Concurrent Objects’. In Baeten, J.C.M. and Mauw, S. (eds), *CONCUR’99: Concurrency Theory*. LNCS 1664. Springer, pp. 415–430. DOI: https://doi.org/10.1007/3-540-48320-9_29. Publisher record and abstract: https://link.springer.com/chapter/10.1007/3-540-48320-9_29. The claim in B.13.1 is confined to the published abstract.

**[RS-27]** Jackson, D., Shlyakhter, I. and Sridharan, M. (2003). *Alloy: a logical modelling language*. Presentation at ZB 2003, Turku, 4 June. https://people.csail.mit.edu/dnj/talks/zb2003/zb2003.noanim.pdf. Relevant material: slides 6–10. This source is a presentation, not a journal article.

**[RS-28]** Bird, R., de Moor, O. and Hoogendijk, P. (1996). ‘Generic functional programming with types and relations’. *Journal of Functional Programming*, 6(1), pp. 1–28. DOI: https://doi.org/10.1017/S0956796800001556. Author manuscript: https://www.cs.ox.ac.uk/people/richard.bird/online/BirdHoogendijkDeMoor1996Generic.pdf. Relevant material: §§5–6, as reported indirectly in B.13.3. The publication identity was checked; the retrieved manuscript text was garbled and the mathematical passages were not independently rechecked.

### Notes on relationships

**[P-R1R2](../research/relationships.md#p-r1r2)** · [B.13](#b13-collective-assessment-of-the-candidate-definitions) compares the R1 and R2a proposals and considers the complementary formalisms in R2b. The candidate notation remains informative.

**[P-REL](../research/relationships.md#p-rel)** · Sections 2.4, 5.4 and 6.4 describe how relationships give rise to order and how they can have their own terms, dimensional structure and identity. Counting relationships or measuring their density does not establish the order of work.

**[P-RS](../research/relationships.md#p-rs)** · The twelve questions in B.1–B.12 distinguish findings in the cited sources from the examples and derivations used here.


# Appendix C: Glossary and language reference

This appendix locates the definitions used by the specification. The cited clauses control formation, validity and behaviour. Illustrative library names retain that status when used in examples. Section C.5 identifies the terminology and source forms defined by Appendix D.

## C.1 Language terms

| Term | Definition and conditions | Controlling clauses |
|---|---|---|
| Abstract exported type | A nominal type whose public view exposes its identity and admitted interface but hides constructors and fields. | 4.4.2, 5.5 |
| Activation | A construct becoming active under its own contract. It is distinct from constructing an occurrence or changing participation. | 6.5, 15.8.1 |
| Admissibility | Permission for a complete proposed transformation under the relevant mathematical configuration and change contract. Evidence that establishes permission is a separate judgement. | 2.1, 15.5 |
| Admitted evidence | Evidence accepted under an established rule, with an exact proposition, premises, scope, applicability and provenance. | 9.1–9.4 |
| Alias | A reference that retains an existing declaration identity. A transparent type alias also exposes the equality expressed by its definition. | 4.4.1–4.4.3, 5.5 |
| Alternative justification | One complete derivation sufficient for a proposition, distinct from another sufficient derivation. It is not one optional premise within a derivation that requires several premises jointly. | 9.3.1 |
| Ambiguity | More than one non-equivalent interpretation remains where a rule requires a unique interpretation. Operator, correspondence and generic ambiguity have distinct rules. | 6.7.2, 8.4, 13.4 |
| Argument | An expression supplied to a callable or constructor. Argument position identifies its declared role without imposing an order on independent effects. | 7.1, 15.9.1, K.4 |
| Associativity | Preservation of description meaning when the same identified contributions are regrouped. It does not establish commutativity or separate executability. | 15.4–15.5 |
| Axis | A nominal dimension identity established by an axis declaration or an admitted fresh-axis creation. An axis is not the occurrence of that identity in one dimensional descriptor. | 4.2, 5.6.1, 6.1 |
| Backward map | A map from target coordinates to the source coordinates from which their values are read. Ordinary reindexing requires a total map into the source domain. | 5.7.1 |
| Binder | A source construct that introduces a scoped name, such as a generic parameter, value parameter or quantified variable. | 3.4, 4.3–4.4, 10.2, K.4 |
| Boolean choice | Selection between two branches by an admitted true or false Boolean value. Unresolved proof does not select the false branch. | 11.4 |
| Callable | A function or operation value with parameter and result descriptions and its applicable invocation contract. Purity and effects retain their separate categories. | 7.4, 15.9.1 |
| Capture | A lambda's retention of lexical bindings. Capturing a reference neither copies its resource nor extends its validity without a governing rule. | 7.4, 15.9.3 |
| Causality | The dependency and causal relationships established by the applicable language semantics. Source or engine scheduling order does not invent them. | 15.5 |
| Check | An item requesting admissible justification of a proposition. Parsing or encountering the item creates an obligation, not a proof. | 9.1, 10.4 |
| Collective description | A complete symbolic description formed by associative recursive composition of identified contributions. Its interpretation is relative to the applicable configuration. | 2.1, 15.4–15.5 |
| Collective transition | One indivisible language-visible change establishing an admitted resulting configuration. Its contributions need not be independently admissible. | 2.1, 15.4–15.5 |
| Commitment | Establishment of the complete admitted result after all conditions required before effect have been discharged. | 2.1, 15.5 |
| Complete contract | An explicit declaration of the caller requirements. The body must be justified under that contract without silently adding requirements. | 7.2.1 |
| Complete joint domain | The actual admissible coordinate set, including its joint conditions, rather than merely the Cartesian envelope of component domains. | 5.6.1 |
| Completion | Satisfaction of an obligation or observation according to its applicable contract. Completion does not necessarily terminate other continuing behaviour. | 2.1, 15.7 |
| Configuration | The abstract mathematical organisation of language-defined properties, nominal identities, relationships, constraints and evidence relevant to interpretation. | 2.1, 15.4 |
| Conflict | Incompatibility under the applicable semantic conditions. Syntactic overlap or failure of a serial trial alone does not establish it. | 15.5 |
| Constructor | A declared means of forming a value or a type. Variant constructors have type-local names and payload descriptions. Generic type constructors follow their kind rules. | 5.5, 12 |
| Contextual equivalence | Preservation of applicable observations and collective admissibility when one description is substituted for another in every permitted programme context. | 15.4–15.5 |
| Contract | A definition of admitted inputs, mathematical conditions, results and applicable observation or effect responsibilities for a construct. Its exact content follows that construct's clause. | 6.3, 7.2, 8.3, 15.9 |
| Coordinate | An assignment to the dimension occurrences of an indexed space that satisfies its component domains and complete joint condition. | 5.6.1–5.6.3 |
| Correspondence | The operation-specific relation between participating coordinates or positions, including any admitted mapping and domain policy. It is distinct from nominal identity. | 6.1–6.3, 6.7 |
| Cyclic pure definition | A set of pure definitions with a cyclic reference dependence. Its validity requires an established mathematical interpretation. | 7.3 |
| Declaration identity | The identity of the originating declaration preserved through imports and aliases. Equal bodies, names or current values do not merge distinct declarations. | 4.2, 4.4.1–4.4.3 |
| Dependency | A mathematical use of another definition or value, or a dependence established by an effect contract. Textual adjacency creates none. | 2.3–2.4, 4.1 |
| Descriptor | A source or semantic description used to establish a type, kind or dimensional structure under the applicable formation rules. Its spelling alone does not declare a constructor. | 3.4–3.5, 5.6, 12, K.4 |
| Diagnostic | A structured report of a semantic or syntactic condition, with source, constraint, evidence and causal information. Reporting does not change the language rule. | 14 |
| Dimension occurrence | One use or slot of a dimension within a descriptor. Two occurrences can refer to the same nominal axis while retaining separate argument roles. | 5.6.1 |
| Dimensional structure | The admitted description of dimensions relevant to a value or relationship. Indexed spaces and relationship-owned dimensions have distinct accounts. | 5.1, 5.4, 5.6 |
| Discharge | Establishing a required proposition through admissible evidence at the boundary specified by its language rule. | 9, 15.3 |
| Domain policy | An explicit rule determining coordinate coverage for a combination, such as exact, intersection or union coverage. It does not follow from mismatched domains. | 6.7.3 |
| Effect | An observable operation or interaction governed by its operation contract. Effect labels alone do not prove independence or reversible commitment. | 15.9.1–15.9.3 |
| Empty domain | A coordinate domain with no admitted coordinate. It is distinct from canonical rank zero, whose domain contains one empty coordinate. | 5.6.2 |
| Engine | The standalone facility that parses, checks and executes Pollyaxis according to its own semantic machine. Internal implementation choices do not redefine language meaning. | 2.1 |
| Derivability | The existence of an admissible derivation from the stated premises to a conclusion under applicable inference rules. Failure of one search procedure is not a proof of non-derivability in every system. | 9.3–9.3.2 |
| Entry | The explicitly selected callable at an executable root. Multiple entries require a selection or diagnostic. | 15.9.4 |
| Evidence applicability | Whether a justification still concerns the exact proposition, assumptions, identities, domain and context needed by an obligation. | 9.3–9.3.1, 15.3 |
| Evidence transfer | An admitted argument connecting evidence about an earlier proposition or domain to a changed proposition or domain. | 9.3.1 |
| Exact correspondence | A correspondence satisfying the named identity-exact or positional-exact contract, including its complete coverage conditions. | 6.7.1 |
| Expected information | Information supplied by one of the recognised immediate expression contexts for local generic inference. | 13.2 |
| Export | An explicit public reference or representation view made available by a module. Export does not erase mathematical obligations. | 4.4.2 |
| External binding | A declaration naming an admitted provider entry and its type, purity or effect, representation and resource contract. | 15.9.2 |
| Fibre | The source coordinates mapped to a selected target coordinate by a projection. Collapsing a fibre without reduction requires its values to agree. | 5.7.2 |
| Fixity | A declared operator role: prefix, infix or postfix. Fixity and grouping are distinct from mathematical meaning and applicability. | 8.2, 3.4 |
| Formation | Establishment that a source or mathematical object has the requisite binding, type, kind, domain and other well-formedness conditions for its use. | 3–4, 9, 12–14 |
| Fresh identity | A new nominal identity distinct from established identities in scope and other fresh creations in the same complete transition. | 5.8.2 |
| Generic instantiation | Assignment of admitted arguments to explicitly declared generic parameters, either explicitly or through the bounded local inference rules. | 12–13 |
| Generic obligation | A conditional mathematical requirement carried through an interface. It is not evidence for an arbitrary instance. | 7.2, 9.3 |
| Guarded obligation | A condition required in the branch or context in which its guard applies. The guard does not automatically prove a related proposition. | 11.4, 9.3 |
| Identified contribution | A repeatable semantic contribution whose occurrence distinctions are retained where observable during recursive description composition. | 15.4–15.5 |
| Identity continuity | Preservation of a relationship occurrence's identity across a complete change under an established preservation relation. | 6.4 |
| Immutable value | A value whose construction does not mutate an earlier value. A reference contained in the value keeps its own change and lifetime contract. | 5.5 |
| Import | Establishment of scoped references to a supplied module interface. It preserves origin identity and triggers no external initialisation merely by importing. | 4.4.1, 4.4.5 |
| Independence | The relation established by the language's mathematics for the transformations concerned. Separation in source is insufficient evidence. | 15.5 |
| Indexed value | A mathematical function from an admitted joint coordinate domain to an element domain, interpreted together with its descriptor and nominal references. | 5.6.1 |
| Inferred contract | The caller requirements derived from the definition's operations and applicable contracts without a complete handwritten obligation list. | 7.2–7.2.1 |
| Invocation precondition | A condition on an operation already selected. Failure does not select another overload. | 8.3–8.4 |
| Joint admissibility | Admissibility of the complete collective family. It does not require each contribution to be independently admissible. | 15.5 |
| Justification | A derivation or certificate identifying its conclusion, admitted rule, premises, applicability and provenance. | 9.3.1 |
| Kind | The category of an admitted generic argument: ordinary type, nominal axis, dimensional structure or constructor kind under Section 12. | 12 |
| Lexical scope | The source-defined binding region used for reference resolution. It is not selected by a dynamic call stack. | 4.4.3, 7.4 |
| Local inference | Resolution within the recognised immediate expression context, without distant speculative constraints or retroactive changes from later consumers. | 13 |
| Mathematical compatibility | Satisfaction of the particular operation's structural or mathematical conditions. Compatibility does not merge independent identities. | 6.1 |
| Nominal identity | Identity established by the relevant declaration, creation or identity-producing rule and preserved through admitted references. | 4.2, 6.1, 6.4, 6.6 |
| Observation | A language-defined result or distinction that the applicable contract requires an engine representation or behaviour to preserve. | 15.7–15.8.2 |
| Operator applicability | The conditions determining whether an operator definition can be selected for the actual descriptions and established relations. | 8.3 |
| Partial annotation | An explicit contract annotation that states some conditions and permits inference of additional conditions. This term does not mean a partially defined mathematical function. | 7.2.1 |
| Participation | The applicable relation between an identified relationship occurrence and the things it relates, with roles and multiplicity where specified. | 6.5, 15.8.1–15.8.2 |
| Positional dimension | A dimension occurrence interpreted through the explicit order or position contract of an operation. | 5.2, 6.7.1 |
| Private semantic IR | The engine's representation of Pollyaxis semantics between source checking and execution. Its physical format is not prescribed. | 2.1 |
| Programme | Pollyaxis source together with the meaning assigned by its language rules. | 1.3 |
| Proposition | The mathematical statement denoted by a predicate or logical expression. Its meaning is separate from its evidence status. | 9.1–9.2, 10 |
| Provenance | The origins and dependencies needed to identify a declaration, condition or justification and assess its applicable use. | 9.3–9.3.1, 14.2 |
| Pure definition | A declaration of a mathematical value, calculation or proposition without implicit observable effects or mutation. | 4.1, 7.1, 15.1 |
| Query contract | The supplied and requested information, domain, completeness, termination and reporting responsibilities of a particular relational query. | 2.5, 15.7–15.8 |
| Rank zero | The absence of dimension occurrences. The canonical scalar space contains one empty coordinate; a separately restricted rank-zero domain can be empty. | 5.6.2 |
| Re-export | Publication of an already available reference while preserving its origin and respecting the available representation view. | 4.4.2 |
| Relationship occurrence | A relationship with nominal identity independent of its current form, extension or participants. | 6.4 |
| Relationship-owned term | A term belonging to a relationship, with its own admitted domain, applicable conditions and identities where required. It has no compulsory input/output role. | 5.4 |
| Representation correctness | The established account connecting private representations to language configurations and observations, including complete committed changes. | 15.8–15.8.2 |
| Residual requirement | A mathematical condition not discharged by applicable local evidence and retained for the relevant caller or later protected use. | 7.2, 9.3, 15.3 |
| Result description | The declared description of a function's result. It can depend on the inputs and differ from their type or dimensional structure. | 7.1 |
| Runtime-checkable obligation | An obligation whose language rule permits it to cross the execution boundary unresolved under a complete runtime evidence contract. | 2.1, 15.3–15.3.1 |
| Semantic machine | The normative account of Pollyaxis's permitted behaviour, distinct from the engine's private calculation and scheduling mechanisms. | 2.1 |
| Signature | Parameter, generic, result and applicable callable-contract information exposed by a declaration or interface. | 4.4.2, 7, 12, K.4 |
| Static-required obligation | An obligation whose applicable schema or concrete required instance must be established before executable admission under its rule. | 2.1, 15.3 |
| Structural isomorphism | A structure-preserving correspondence under its stated mathematical construction. It does not establish nominal identity by itself. | 6.6 |
| Substitution | Replacement preserving established binding, identity and contextual-equivalence conditions. | 13, 15.4–15.5 |
| Transparent alias | A type name exposing equality to its defining descriptor without creating a new nominal type identity. | 5.5, 4.4.2 |
| Unresolved | An evidence or analysis status in which the applicable truth, falsity or other required conclusion is not established. It is not Boolean false. | 9.2, 14.2 |
| Variant | A nominal tagged sum whose value carries one constructor tag and its declared payload. | 5.5 |
| View | The part of an entity's interface or representation legitimately exposed through a module path. A narrow view cannot reveal information hidden by every admitted path. | 4.4.2 |

## C.2 Keywords and source constructs

The following table covers the core reserved words and source constructs. Sections C.5–C.6 describe the additional contract, operator, proof and relationship forms. Section 3.2.2 gives the complete list of reserved words. Compound forms are grouped when their words share one grammatical construct.

| Word or form | Source role and use | Definition |
|---|---|---|
| `let` | `let name [: descriptor] = expression`; declares a pure value. | 4.1, K.4 |
| `fn` | `fn name[generics](parameters) -> descriptor = expression`; declares a pure function. Also introduces a pure callable descriptor. | 7, K.4 |
| `axis` | `axis name = expression`; establishes a distinct nominal axis. | 4.2 |
| `predicate` | Declares a pure proposition-valued definition with typed parameters and optional explicit generic binders. | 4.3, 9.1 |
| `check` | Creates an obligation to justify its proposition. It is an item, not an expression returning a value. | 9.1, 10.4 |
| `forall` | Universal quantifier over the explicitly supplied domain. | 10.1 |
| `exists` | Existential quantifier over the explicitly supplied domain. | 10.1 |
| `in` | Separates a quantified binder from its domain, or a local group from its result expression. | 7.4, 10, K.4 |
| `not` | Logical negation; tighter binding than `and` and `or`. | 10.3 |
| `and` | Logical conjunction; no implicit short-circuit evaluation. | 10.3 |
| `or` | Logical disjunction; no first-success proof or effect selection is implied. | 10.3 |
| `implies` | Logical implication with the explicit grouping restrictions. | 10.3–10.4 |
| `true`, `false` | Boolean literal tokens. Their use as evidence follows the admitted rule for the proposition concerned. | 3.2.4, 9.1 |
| `module` | Introduces an explicit named module and its brace-delimited body. | 4.4.1, K.4 |
| `import` | Introduces a namespace or selected references from an explicit interface. | 4.4.1 |
| `from` | Introduces the module in a selected import. | 4.4.1, K.4 |
| `as` | Gives an imported or exported reference a local or public alias without creating a new origin. | 4.4.1–4.4.2 |
| `export` | Lists the public references and permitted representation views. | 4.4.2 |
| `record` | Declares a nominal type with labelled fields. | 5.5 |
| `variant` | Declares a nominal type with tagged constructors. | 5.5 |
| `alias` | Declares a transparent type alias. | 5.5 |
| `local` | Introduces pure local declarations followed by `in` and a result expression. | 7.4 |
| `lambda` | Forms a pure callable with typed parameters, result descriptor, expression body and lexical capture. | 7.4 |
| `if`, `else` | Boolean branch selection; `else` also denotes the complement arm of a constructor match. | 11.4 |
| `match`, `case` | Select a disjoint visible variant constructor and bind its payload. Arm order supplies no priority. | 11.4 |
| `operation` | Declares or describes a callable whose observable behaviour carries an effect contract. | 15.9.1 |
| `effects` | Names the admitted effect contracts of an operation or operation descriptor. | 15.9.1 |
| `external` | Introduces an opaque type or a callable tied to an admitted provider interface. | 15.9.2 |
| `type` | Identifies an opaque type in an external declaration. It is not a general type-definition introducer. | 15.9.2, K.4 |
| `entry` | Selects the executable root callable. | 15.9.4 |

| Punctuation or notation | Grammatical role and condition | Definition |
|---|---|---|
| `=` | Separates a declaration or field name from its defining expression. It has no mutation semantics in `let`. | 4.1, K.4 |
| `->` | Introduces a result descriptor or a match-arm result. Its source role is not execution sequencing. | K.4 |
| `:` | Introduces a type/kind annotation or the body boundary of a quantifier. | K.4 |
| `::` | Separates qualified reference segments. | 3.4, K.4 |
| `::<...>` | Explicit generic application; balanced angle brackets and the generic closer rule apply. | 3.2.6, 11.2 |
| Declaration `[A,...]` | Explicit generic binders. | 12, K.4 |
| Expression `[i,...]` | Indexing; not generic instantiation. Zero indices require an applicable indexing contract. | 3.4, 5.6.3, 11.2 |
| `(...)` | Grouping or argument/parameter delimiters in their defined contexts. It does not introduce a tuple or unit value by itself. | 3.4, K.4 |
| `{...}` | A module, local group, record, lambda, branch or match body under its grammatical production. | 3.4–3.5, K.4 |
| `;` | Optional single item separator or required match-arm terminator. It does not sequence independent effects. | 3.4–3.5 |
| `.` | Field selection in the corresponding postfix production. | 5.5, K.4 |
| `T(..)` in an export | Publishes the accessible declared representation of nominal type `T`, not only its identity. | 4.4.2 |
| Backticks | Escape an otherwise valid identifier, including a reserved word. They do not belong to the identifier's name. | 3.2.2 |
| `_` in a match payload | Nonbinding wildcard in that position. Its escaped spelling binds an ordinary name. | 3.5 |
| `//`, `/* ... */`, `///` | Line, nesting block and documentation comments. | 3.2.3 |
| `...` | A recognised punctuation token. In a `requires` clause it is the final inference marker defined in Appendix D. It has no general expression meaning. | 3.2.6, D.1 |

## C.3 Dimensions interface reference

These entries give the argument roles and mathematical results of the dimensional interfaces. The applicable type and library contracts govern their type constructor and provider signatures. `D` below is an explicitly imported alias for `Dimensions`.

| Interface | Arguments, result and requirements | Clause |
|---|---|---|
| `Dimensions::Values::<S,T>` | Unified indexed-value family with structure argument `S` and element argument `T`, under their admitted kinds. | 5.1 |
| `D::axisDescription(domain)` | Produces the admitted initial description for an axis declaration. A later domain change follows its own contract. | 5.6.3 |
| `D::identified(axis,domain)` | Associates an existing axis identity with an applicable coordinate domain. Creates no new identity. | 5.6.3 |
| `D::positional(orderedDomain)` | Supplies the explicit positional interpretation and its coordinate enumeration. | 5.6.3 |
| `D::scalarSpace()` | Supplies the canonical rank-zero space with one empty coordinate. | 5.6.2–5.6.3 |
| `D::product(leftSpace,rightSpace)` | Combines complete domains as a product and retains separate dimension occurrences. | 5.6.3 |
| `D::subspace(space,jointDomain)` | Retains the occurrence descriptions and requires the new joint domain to be a subset of the original. | 5.6.3 |
| `D::generate(space,producer)` | Defines exactly the value `v(q)=producer(q)` on the space's admitted domain. Producer definedness and result conditions hold over that domain. | 5.6.3 |
| `D::spaceOf(value)` | Returns that value's descriptor, rather than a mutable global latest shape. | 5.6.3, 5.8.1 |
| `D::slots(space)` | Returns its occurrence description. Does not invent enumeration for an unordered or symbolic family. | 5.6.3 |
| `D::domain(space)` | Returns the complete joint coordinate domain. | 5.6.3 |
| `D::axisOf(slot)` | Returns the existing axis reference for an identified occurrence. Has no implicit result for a positional slot without identity. | 5.6.3 |
| `D::coordinateDomain(slot)` | Returns that occurrence's component coordinate domain. | 5.6.3 |
| `D::coordinate(space,bindings)` | Establishes one assignment to exactly the required slots, with valid components and joint membership. | 5.6.3 |
| `D::at(value,coordinate)` | Reads the element at an admitted complete coordinate. | 5.6.3 |
| `D::backmap(sourceSpace,targetSpace,readSource)` | Constructs a candidate backward read description. Totality and range require evidence before admission. | 5.7.1 |
| `D::reindex(value,targetSpace,backmap)` | Reads each target coordinate through an admitted total map into the source domain. | 5.7.1 |
| `D::reorder(value,slotPermutation)` | Transports the descriptor and joint domain through the specified occurrence permutation and its coordinate bijection. | 5.7.2 |
| `D::restrict(value,subdomain)` | Reads the explicitly selected subdomain through its inclusion in the source domain. | 5.7.2 |
| `D::slice(value,slot,coordinate)` | Fixes one component and retains precisely the joint-domain fibre. Valid components can have an empty fibre. | 5.7.2 |
| `D::reshape(value,targetSpace,bijection)` | Uses an explicit bijection of complete coordinate domains. Equal element counts do not select one. | 5.7.2 |
| `D::broadcast(value,extraSpace)` | Defines `w(q,e)=v(q)` on the product domain. An empty extra domain produces an empty result. | 5.7.2 |
| `D::lift(value,extraSpace,rule)` | Defines `w(q,e)=rule(q,v(q),e)` under the supplied pure rule's conditions. | 5.7.2 |
| `D::extend(value,targetSpace,embedding,initialiser)` | Requires an injective embedding, preserves every embedded old value and supplies each additional value through the initialiser. | 5.7.2 |
| `D::collapse(value,projection)` | Requires a surjective projection and constant values on each fibre, determining a unique result without selecting a representative. | 5.7.2 |
| `D::reduce(value,projection,reducer)` | Combines fibres under the reducer's explicit grouping, ordering, empty-fibre and completion contract. | 5.7.2 |
| `D::interpolate(value,targetSpace,method)` | Synthesises values under the admitted geometry, sampling, method and boundary conditions. | 5.7.2 |
| `D::map(function,value)` | Applies a pure element function pointwise, preserving the descriptor and complete coordinate domain. | 5.7.2, 11.5 |
| `D::align(left,right,correspondence,policy)` | Forms aligned views on the selected domain, preserving explicit presence or absence and unresolved membership. | 6.7.3 |
| `D::fill(alignedSide,provider)` | Supplies explicitly requested values at coordinates established absent. | 6.7.3 |
| `D::freshAxis(description)` | Observable creation of a fresh axis reference after the complete creation contract is admitted and committed. | 5.8.2 |
| `Dimensions::AxisReference` | The nominal reference returned by fresh-axis creation. | 5.8.2 |
| `Dimensions::IdentityCreation` | The named effect interface governing fresh-axis creation. | 5.8.2, 15.9.1 |
| `Dimensions::DomainPolicy::Exact()` | Requires complete source domains to agree under the established correspondence. | 6.7.3 |
| `Dimensions::DomainPolicy::Inner()` | Selects the complete-domain intersection. | 6.7.3 |
| `Dimensions::DomainPolicy::Outer()` | Selects the complete-domain union. | 6.7.3 |
| `Dimensions::DomainPolicy::Left()` | Selects the left source domain. | 6.7.3 |
| `Dimensions::DomainPolicy::Right()` | Selects the right source domain. | 6.7.3 |
| `Present(value)`, `Absent()` | Alignment result alternatives distinguishing an admitted value from established absence. Unresolved membership is neither alternative by default. | 6.7.3 |

## C.4 Mathematical notation and diagnostics

Mathematical names are local to their defining clauses. The same letter used in an informative example does not acquire a global programme binding.

| Symbol or name | Meaning in its defining clause | Location |
|---|---|---|
| `J`, `D_j` | Dimension occurrences and their component coordinate domains. | 5.6.1 |
| `Q subseteq product D_j` | Complete admitted coordinate domain within its component product. | 5.6.1 |
| `v:Q -> T` | Interpretation of an indexed value as a function to element domain `T`. | 5.6.1 |
| `Fin(n)`, `e:Fin(n) -> D` | Finite positions and their declared correspondence with coordinate occurrences. | 5.6.1 |
| `rho:U -> Q` | Total backward coordinate map used by reindexing. | 5.7.1 |
| `R_rho` | Reindexing operator defined pointwise by composition with `rho`. | 5.7.1 |
| `rho circ sigma` | Composition of coordinate maps. It is not the language's collective description-composition operator. | 5.7.1 |
| `M(o,C)` | Admissible semantic correspondence candidates for operation `o` in configuration `C`. | 6.7.1 |
| `S`, `B_C`, `R_C`, `X_n`, `X_*` | Finite scoped statements, admitted root conclusions, applicable positive inference instances, successive closure approximants and their least closure. | 9.3.2 |
| `forall`, `exists` | Classical universal and existential quantification over the explicit admitted domain. | 10.1 |
| `R_C`, `T_C`, `P_C`, `L_C` | Relationship occurrences, targets, participation indices and role descriptions in the structural reference account. These differ from the local `R_C` in Section 9.3.2. | 15.8.2 |
| `owner_C`, `target_C`, `role_C` | Maps assigning each participation its relationship, target and applicable role or position. | 15.8.2 |
| `Rep`, `Conf` | Domains of a particular private representation and language semantic configurations. | 15.8.2 |
| `I(s,C)` | The interpretation relation connecting private representation `s` to semantic configuration `C`. | 15.8.2 |
| `Obs_Rep`, `Obs_Lang` | The specified observation interpreted in the representation and language respectively. | 15.8.2 |
| `C =>_d C'` | An admitted and evidenced complete semantic commitment of description `d`. | 15.8.2 |
| `s ==>_d s'` | A private implementation's realisation of that complete commitment. | 15.8.2 |
| `E_IMPLICATION_GROUPING` | Invalid unparenthesised implication chaining or mixing under the logical AST rule. | 10.4 |
| `E_BINDER_SHADOW` | Reuse of an overlapping active quantifier binder. | 10.4 |
| `E_OPERATOR_GROUPING` | Missing required grouping between custom and logical operators. | 10.4 |

## C.5 Terms and interfaces for U-07/U-08

The entries in this subsection describe the adopted rules in Appendix D. The controlling clauses determine their exact meaning.

| Term or form | Exact role | Controlling clause |
|---|---|---|
| `requires { P; }` | Complete obligation clause containing proposition `P`. Additional inferred conditions are not silently appended. | D.1 |
| Final `...;` | Explicit permission to infer further requirements in the same clause. | D.1 |
| Requirement occurrence | A scoped proposition with guard, mathematical role, discharge rule, referenced identities and origin. | D.2 |
| Requirement expression | A structured combination preserving conjunction, disjunction, guards, quantifiers and callable references. | D.2 |
| `Gamma`, `Delta`, `E` | Resolved declarations and rules, bound parameter descriptions, and applicable evidence in the checking judgement. | D.2 |
| `Need(e)`, `Pre_h`, `Demand_h` | The generated condition of an expression, the resolved callable precondition, and its admitted argument-demand condition. | D.4.3 |
| `theta`, `sigma` | Capture-avoiding generic and value-argument substitutions, with original nominal references retained. | D.2, D.6.1 |
| `H(v)`, `B(v)`, `T_e` | Required occurrences at an instance, its primitive requirements, and guarded substitution along one contract-reference edge. | D.4.1 |
| `top`, `and`, `or`, `g implies O` | True, conjunction, disjunction and conditional activation in the requirement metalanguage. They do not prescribe a checking order. | D.2 |
| `O_f`, `P_f`, `S_f`, `I_f` | Generated requirements, written conditions, signature facts and final caller condition of function `f`. | D.5 |
| Semantic entailment | A conclusion holds in every admitted interpretation satisfying the premises. Evidence for this semantic claim is a separate derivability judgement. | D.2, D.5 |
| Sufficiency obligation | Derivation showing that an explicit complete contract covers the body's generated conditions. | D.5 |
| Callable contract view | The conditions exposed for use of a callable, checked against its actual requirements and remaining interface rules. | D.6.2 |
| Latent requirement | A callable-body condition retained for invocation rather than asserted when the callable value is formed. | D.4, D.6.2 |
| `recursive (contract) { ... }` | Explicit grouping of pure recursive definitions under one admitted mathematical interpretation. | D.8.1 |
| `D_G`, `Eq_G`, `F_G` | Group interpretation domain, its complete defining equations, and the induced endomap where one is established. | D.8.2 |
| `Select_K`, `equiv_K` | The contract’s interpretation-selection condition and its admissible observation equality. | D.8.2 |
| `A_i`, `coprod_i A_i`, `prec` | Each function’s typed call instances, their tagged joint domain, and its justified descent relation. | D.8.4 |
| `J`, `V_j` in D.8.7 | Finite observation indices and their result domains. These are local symbols, distinct from dimension occurrences in Section 5.6.1. | D.8.7 |
| `Sol(G,K)` | Interpretations satisfying the group equations and the selection condition of contract `K`. | D.8.2 |
| `Recursion::Contract` | Opaque descriptor of one checked recursion interpretation and its observations. | D.8.3 |
| `Recursion::Domain` | Typed domain of complete group interpretations, with its applicable equality. | D.8.2–D.8.3 |
| `Recursion::Descent` | Typed call-instance domain with a well founded descent relation and its evidence. | D.8.4 |
| `Recursion::Lattice` | Complete lattice structure for the group interpretations, with the endomap's formation and monotonicity requirements. | D.8.5 |
| `Recursion::PointedDomain` | Directed-complete interpretation domain with least element and a continuous recursive functional. | D.8.6 |
| `Recursion::ObservationSystem` | Finite observation domains, restriction maps, coherence, equality and completion obligations. | D.8.7 |
| `Recursion::unique(domain)` | Selects the unique satisfying interpretation under the domain's admitted equality. | D.8.8 |
| `Recursion::wellFounded(descent)` | Selects the solution justified by decreasing recursive dependencies. | D.8.4 |
| `Recursion::least(lattice)` | Selects the least fixed point of the admitted monotone endomap. | D.8.5 |
| `Recursion::greatest(lattice)` | Selects the greatest fixed point under the same lattice conditions. | D.8.5 |
| `Recursion::partial(domain)` | Selects the least partial denotation, retaining absence of result and completion distinctions. | D.8.6 |
| `Recursion::productive(observations)` | Selects an admitted coherent object whose required finite observations complete. | D.8.7 |
| Fixed point | An interpretation `a` for which the established endomap satisfies `F(a)=a`. | D.8.2 |
| Least or greatest fixed point | A fixed point selected by the declared mathematical order, not by execution order or solver preference. | D.8.5 |
| Monotonicity | Preservation of the declared order by an endomap. It does not alone establish finite stabilisation on an infinite domain. | D.8.5 |
| Well founded relation | A relation admitting the induction needed to exclude an infinite chain of demanded descents. | D.8.4 |
| Productivity | Completion of every finite observation required by the object's observation contract. It is distinct from emitting an entire infinite object. | D.8.7 |
| Contraction | A self-map satisfying a metric bound with factor strictly below one. Completeness and nonemptiness are required for the stated fixed-point result. | D.8.8 |
| Certified approximation | A result accompanied by an admitted error bound for the exact stated target, domain and metric. | D.8.8 |
| Bottom | The least partial-information element in a declared pointed interpretation. It is not falsehood or a fabricated returned value. | D.8.6 |
| Divergence | Noncompletion established under the applicable execution or observation interpretation. A timeout is not such a proof. | D.8.6 |


## C.6 Additional language terminology

These entries refer to the adopted technical provisions in Appendices D–K. The controlling clauses determine their exact meaning.

| Term or source form | Definition | Controlling clause |
|---|---|---|
| Observation request | A request for a specified observable part of a value under its admitted descriptor. It need not demand every part of an infinite or partially defined object. | D.4.4 |
| Observation route | One sufficient combination of argument observations, guards and obligations for an indicated result observation. Alternative routes are not silently conjoined. | D.4.4 |
| Guard formation | The observations and evidence required for a guard to denote the relevant Boolean or proposition. A guard cannot establish its own prerequisites circularly. | D.4.4 |
| Source interpretation certificate | Evidence connecting the actual resolved equations, descriptors, contracts and observations of a recursive group to a stated interpretation theorem. | D.8.9 |
| Certificate target | The complete scoped content to which a certificate applies. A digest identifies content but does not prove its propositions. | D.8.9, F |
| `group` | Declares a named syntactic grouping class and its left, right or nonassociative source grouping rule. | E |
| `precedence` | Declares a strict tighter-than relationship between named syntax groups. The complete relation is acyclic. | E |
| `operator` | Declares a symbolic callable with explicit fixity, glyph, ordinary name, signature, grouping, applicability and invocation conditions. | E |
| `applies` | States the conditions governing selection of an operator meaning, separately from invocation preconditions. | E |
| Symbol activation | Explicit import of an operator declaration into unqualified symbolic syntax. Ordinary namespace import does not activate every symbol. | E |
| Qualified symbol | A symbolic occurrence restricted to an explicitly named module scope, such as `M::(+)`. Qualification does not discharge applicability. | E |
| Operator equivalence certificate | A scoped argument that substitutions preserve the required meaning, applicability, result, demand, completion and other observable distinctions. | E |
| `proof` | A named conditional derivation whose declared assumptions, target and evidence dependencies are checked under admitted rules. | F |
| `assumes` | Introduces explicitly named conditional premises of a proof schema. It does not declare global facts. | F |
| `proves` | States the proposition a proof schema or external evidence interface must justify. | F |
| `evidence` | A named checked proof step, or an external evidence request with separately admitted authority. | F |
| `by` | Names the proof application offered for a step or check. The application still requires validation. | F |
| `conclude` | Identifies the checked node supplying the proof schema's stated conclusion. | F |
| Trust root | A premise or checker authority explicitly permitted by the applicable trust configuration and retained in the derivation's dependencies. | F |
| Conditional proof | A derivation whose conclusion depends on its named assumptions and can be instantiated only with the corresponding premises. | F |
| `Kind::Type` | The kind of ordinary value types, distinct from axis and structure kinds. | G |
| `Kind::Axis` | The kind of nominal axis arguments. | G |
| `Kind::Structure` | The kind of dimensional structure descriptions. Actual coordinate-domain facts remain separate obligations. | G |
| Constructor kind | A declared mapping between kinds, expressed through `Kind::Arrow`. Constructor application and value application remain separate. | G |
| Occurs check | The check excluding a type or kind variable from its own finite substitution expansion in the first-order unification fragment. | G |
| Strict positivity | The condition that recursive occurrences in an ordinary inductive datatype lie only within admitted covariant constructors and never in a function's argument position. | G |
| `Types::Nu` | A coinductive carrier under an explicitly admitted observation interpretation, not the default meaning of ordinary recursive records or variants. | G |
| `Dimensions::Dynamic` | A structure family retaining each value's actual dimensional descriptor and obligations rather than fixing one shape globally. | G, J |
| Capability | A scoped permission to observe or affect an identified resource according to its current validity and sharing contract. | H |
| External outcome uncertainty | An observed external attempt whose final remote effect is not yet established. It is not evidence that no effect occurred. | H |
| Cancellation request | A request interpreted under the operation's cancellation contract. It cannot erase an already observed action. | H |
| `relation` | Declares a relationship schema under an explicit semantic-kind interface. Creating an identified occurrence is a separate operation. | I |
| `semantics` | Selects the admitted interpretation interface for a relationship schema. It does not select an engine algorithm. | I |
| `term` | Declares a relationship-owned quantity and its descriptor, with any stated defining equation. | I |
| `condition` | Names a complete mathematical constraint within a relationship schema. | I |
| `observation` | Declares an interface for observing a relationship under its admitted result and evidence contract. | I |
| Continuity relation | The explicitly justified relation between complete configurations under which an identified relationship survives a change. | I |
| Query completeness | A claim that the returned result covers all solutions required by the exact stated domain and query semantics. Finding one witness does not establish it. | I |
| Factorisation certificate | An argument that complete outcome relations admit the stated independent projections and recombination while preserving their shared boundary and observations. | I |
| Preservation scope | The exact subjects kept unchanged or permitted to vary by a complete change contract. | I |
| Library interface identity | The resolved version and origin of a module's exposed definitions, contracts and evidence dependencies. | J |
| Runner request | A typed request naming source, specification profile, dependency interfaces, entry, input and observation contract. | J |
| Typed wire value | A value representation carrying an explicit type schema, with exact integer and rational encodings rather than an unqualified machine-number conversion. | J |
| Source span | A half-open byte interval in the original UTF-8 source, with separately defined logical line and column positions. | K |
| Recovery region | A malformed syntactic region retained as invalid while parsing continues at a justified containing boundary. Recovery supplies no invented expression or evidence. | K |
| Capability boundary | A checker's explicit account of the fragment it can assess. Inputs beyond it remain unsupported or unresolved, not accepted by default. | K |
| Rigid parameter | An already bound parameter of the enclosing signature. Call inference preserves its origin and cannot specialise it to satisfy a new expected type. | G.6.1 |
| Inference metavariable | A fresh scoped placeholder introduced to resolve a missing generic argument at this call. Its solution can mention in-scope rigid parameters. | G.6.1 |
| Certificate envelope | A versioned encoding of a scoped target, conditional assumptions and supplied derivation. Decoding it grants no rule or provider authority. | K.5.1 |
| Lossless projection | Equality between a relation and the join of its own projections. This alone does not establish independence of separately specified operations. | I.7 |
| Blocked verification | A test whose required input or capability is unavailable. It records no pass or semantic refutation for the intended check. | K.7 |

## C.7 Library reference

The signatures and conditions below are drawn from Appendix J. The type, evidence and provider contracts in that appendix control their use.

| Interface | Signature or contract recorded in Appendix J | Clause |
|---|---|---|
| `Core::Boolean` | The two values true and false. Unknown evidence is not a third Boolean value. | J.2 |
| `Core::Unit` | One value, represented by the admitted empty record. | J.2 |
| `Core::Scalar` | One Unicode scalar value excluding surrogate code points. | J.2 |
| `Core::Text` | A finite sequence of Unicode scalar values. Content is not implicitly normalised. | J.2 |
| `Core::Byte` | An integer in the closed interval 0 through 255. | J.2 |
| `Core::Bytes` | A finite sequence of bytes. | J.2 |
| `Core::Integer` | Mathematical arbitrary-precision integers. Resource exhaustion is not arithmetic wraparound. | J.2 |
| `Core::Natural` | Nonnegative integers with their admitted constructor and comparison rules. | J.2 |
| `Core::Rational` | Equivalence classes of integer numerator and nonzero denominator, with canonical positive-denominator normal form for reference calculations. | J.2 |
| `Core::Option::<T>` | `Some(value:T)` or `None()`. It carries ordinary data absence, not unresolved proof. | J.2 |
| `Core::Result::<T,E>` | `Ok(value:T)` or `Error(error:E)` for the operation's declared application outcomes. | J.2 |
| `Evidence::Decision` | `Established(certificate)`, `Refuted(counterevidence)` or `Unresolved(obligations)` under a stated proposition and scope. | J.2 |
| `Collections::List::<T>` | The inductive finite list with `Empty()` and `Item(value:T,rest:List<T>)`. | J.2 |
| `Collections::FiniteSet::<T>` | A finite extension under an explicitly supplied equality contract. | J.2 |
| `Collections::FiniteMap::<K,V>` | A finite mapping under its explicit key-equality contract. | J.2 |
| `Evidence::Certificate` | An opaque certificate with the target, scope, rule and provenance schema in Appendix F. | J.2 |
| `Text::length` | `Text -> Natural`; Number of scalar values, not encoded bytes or grapheme clusters. | J.3 |
| `Text::concat` | `(Text,Text) -> Text`; Ordered concatenation of scalar sequences. | J.3 |
| `Text::at` | `(Text,Natural) -> Option<Scalar>`; Zero-based scalar position for this specific interface; out-of-range gives `None`. | J.3 |
| `Text::slice` | `(Text,Natural,Natural) -> Result<Text,RangeError>`; Half-open scalar interval; require start at most end at most length. | J.3 |
| `Text::equal` | `(Text,Text) -> Boolean`; Exact scalar-sequence equality. | J.3 |
| `Text::encodeUtf8` | `Text -> Bytes`; Exact UTF-8 encoding of scalar values. | J.3 |
| `Text::decodeUtf8` | `Bytes -> Result<Text,EncodingError>`; Reject malformed UTF-8; no replacement character is inserted silently. | J.3 |
| `Bytes::length` | `Bytes -> Natural`; Number of bytes. | J.3 |
| `Bytes::at` | `(Bytes,Natural) -> Option<Byte>`; Zero-based byte lookup. | J.3 |
| `Bytes::concat` | `(Bytes,Bytes) -> Bytes`; Ordered byte concatenation. | J.3 |
| `Integer::add`, `subtract`, `multiply` | `(Integer,Integer) -> Integer`; Exact integer operations. | J.3 |
| `Integer::compare` | `(Integer,Integer) -> Ordering`; `Less`, `Equal` or `Greater` under the ordinary integer order. | J.3 |
| `Integer::divide` | `(Integer,Integer) -> Result<Division,ZeroDivisor>`; For nonzero divisor return quotient and remainder under the declared Euclidean law `a=b*q+r`, `0<=r<abs(b)`. | J.3 |
| `Rational::make` | `(Integer,Integer) -> Result<Rational,ZeroDivisor>`; Construct the exact fraction and normalise its representation. | J.3 |
| `Rational::add`, `subtract`, `multiply` | `(Rational,Rational) -> Rational`; Exact rational operations. | J.3 |
| `Rational::divide` | `(Rational,Rational) -> Result<Rational,ZeroDivisor>`; Exact quotient when the second value is nonzero. | J.3 |
| `Rational::compare` | `(Rational,Rational) -> Ordering`; Exact comparison, independent of floating-point rounding. | J.3 |
| `List::length` | `List<T> -> Natural`; Finite inductive length. | J.4 |
| `List::first` | `List<T> -> T`; Requires the exact list to be nonempty. | J.4 |
| `List::headOption` | `List<T> -> Option<T>`; `None` on the empty list and `Some(head)` otherwise. | J.4 |
| `List::tail` | `List<T> -> List<T>`; Requires nonemptiness and returns the strict structural tail. | J.4 |
| `List::map` | `(fn(T)->U,List<T>) -> List<U>`; Preserve list roles and apply the callable to each required element observation. Complete-result observation requires every applicable callback obligation. | J.4 |
| `List::foldLeft` | `(fn(A,T)->A,A,List<T>) -> A`; The named left recurrence defines its predecessor order. The interface does not claim permutation invariance. | J.4 |
| `FiniteSet::make` | `(List<T>,Equality<T>) -> FiniteSet<T>`; Remove duplicates under the supplied admitted equality; preserve no accidental input order as set meaning. | J.4 |
| `FiniteSet::contains` | `(FiniteSet<T>,T) -> Boolean`; Exact finite membership under the retained equality contract. | J.4 |
| `FiniteSet::union`, `intersection` | `(FiniteSet<T>,FiniteSet<T>) -> FiniteSet<T>`; Require compatible equality meanings and return the corresponding exact extension. | J.4 |
| `FiniteMap::lookup` | `(FiniteMap<K,V>,K) -> Option<V>`; Exact lookup under its retained key equality. | J.4 |
| `FiniteMap::insert` | `(FiniteMap<K,V>,K,V) -> FiniteMap<K,V>`; Return a new map replacing the value at an equal key. The old immutable map is unchanged. | J.4 |
| `FiniteMap::remove` | `(FiniteMap<K,V>,K) -> FiniteMap<K,V>`; Return the map without that key. | J.4 |
| `Files::open` | Operation `(Path,OpenMode) -> Result<File,FileError>`; Establish the resource origin, permissions, encoding policy and ownership contract. | J.7 |
| `Files::read` | Operation `(File,Natural) -> Result<Bytes,FileError>`; At most the requested bytes; distinguish end-of-file, application error and provider uncertainty. Preserve the declared cursor/concurrency relation. | J.7 |
| `Files::write` | Operation `(File,Bytes) -> Result<WriteReceipt,FileError>`; Receipt states the actual committed extent and durability guarantee. No implicit all-or-nothing external write. | J.7 |
| `Files::close` | Operation `File -> Result<Unit,FileError>`; On a successful committed close, invalidate further protected uses under the resource contract. Aliases retain the same origin. | J.7 |
| `Network::request` | Operation `(Request,NetworkPolicy) -> NetworkOutcome`; State connection, encoding, authentication and external-attempt semantics; distinguish response, rejection and unknown remote outcome. | J.7 |
| `Console::write` | Operation `Text -> Result<WriteReceipt,ConsoleError>`; External output is observable; local rollback does not erase it. | J.7 |
| `Console::read` | Operation `ReadContract -> Result<Text,ConsoleError>`; State blocking/completion, encoding and cancellation behaviour. | J.7 |
| `Errors::describe` | Pure `ApplicationError -> Text`; Human-readable description without reclassifying a language or engine diagnostic. | J.7 |

# Appendix D: Function contracts and recursion

*Normative rules for U-07 and U-08, adopted 1 November 2026. Section 7.2.1 defines the three contract modes; this appendix specifies their source forms, judgements, recursion interpretations and conformance conditions.*

## D.1 Source forms for mathematical requirements

A requirement clause follows a function's result descriptor, a predicate's parameter list, or a lambda's result descriptor. An operation places it after its effect annotation. A callable descriptor can carry the same clause. Each proposition ends with a semicolon.

```pollyaxis
fn inferred[T](value: T) -> T = Library::prepare(value)

fn complete[T](value: T) -> T
    requires { Conditions::Ready(value); }
    = Library::prepare(value)

fn partial[T](value: T) -> T
    requires { Conditions::Ready(value); ...; }
    = Library::prepare(value)
```

The supplied `Library::prepare` and `Conditions::Ready` declarations determine the examples' types and mathematical conditions. The three forms differ as follows.

| Form | Contract mode | Interpretation |
|---|---|---|
| Clause absent | Inferred | Derive the caller requirements from the definition and applicable interfaces. |
| `requires { P; Q; }` | Complete | The stated conditions and existing signature facts must cover every caller requirement. |
| `requires { P; Q; ...; }` | Partial | Retain the stated conditions and infer the additional requirements. |
| `requires { }` | Complete | No additional caller assumptions beyond the established signature facts are declared. |
| `requires { ...; }` | Partial | No explicit condition is added; infer the remaining requirements. |

`...` is one lexical token. In a requirement clause it is a single final inference marker, not a proposition, a missing expression or an instruction to the engine. It can occur at most once. It must be followed by `;` and the closing brace. Whitespace or a comment can occur between tokens, but cannot split the three dots. `requires` is a reserved word. The existing escaped identifier rule applies.

The distinction between omitted and checked complete annotations has a precedent in Haskell [FC-01]. Explicitly leaving further constraints for inference has a precedent in GHC [FC-02]. The `requires` and `...;` spellings and their integration are adopted Pollyaxis language rules.

Clause order does not order checking or execution. The source positions identify diagnostics. Logical grouping within a proposition, nested quantifier scope and the arguments of a predicate retain their defined meanings.

### D.1.1 Grammar integration

The productions below define the requirement-clause forms within the integrated grammar identified in Section 3.3 and given in Appendix K.4. In a callable descriptor, either every parameter is named or every parameter is unnamed. A named parameter list binds the argument names used by its clause under the existing generic kinds.

```ebnf
obligation-clause ::= "requires", "{", { obligation-entry },
                      [ "...", ";" ], "}" ;
obligation-entry ::= expression, ";" ;

function-declaration ::= "fn", IDENT, [ generic-parameters ],
                         "(", [ parameters ], ")", "->", result-descriptor,
                         [ obligation-clause ], "=", expression ;
predicate-declaration ::= "predicate", IDENT, [ generic-parameters ],
                          "(", [ parameters ], ")",
                          [ obligation-clause ], "=", expression ;
lambda-expression ::= "lambda", "(", [ parameters ], ")", "->", result-descriptor,
                      [ obligation-clause ], "{", expression, "}" ;
operation-declaration ::= "operation", IDENT, [ generic-parameters ],
                         "(", [ parameters ], ")", "->", result-descriptor,
                         effect-annotation, [ obligation-clause ],
                         "=", expression ;
external-declaration ::= "external", "type", IDENT, [ generic-parameters ]
                      | "external", "fn", IDENT, [ generic-parameters ],
                        "(", [ parameters ], ")", "->", result-descriptor,
                        [ obligation-clause ], "=", TEXT
                      | "external", "operation", IDENT, [ generic-parameters ],
                        "(", [ parameters ], ")", "->", result-descriptor,
                        effect-annotation, [ obligation-clause ], "=", TEXT ;

callable-parameters ::= parameters | descriptor-list ;
descriptor ::= named-descriptor | callable-descriptor ;
result-descriptor ::= named-descriptor | unannotated-callable-descriptor ;
callable-descriptor ::= unannotated-callable-descriptor, [ obligation-clause ] ;
unannotated-callable-descriptor ::=
                       "fn", "(", [ callable-parameters ], ")", "->", result-descriptor
                     | "operation", "(", [ callable-parameters ], ")", "->", result-descriptor,
                       effect-annotation ;
generic-argument ::= postfix | callable-descriptor | grouped-callable-descriptor ;
grouped-callable-descriptor ::= "(", callable-descriptor, ")"
                             | "(", grouped-callable-descriptor, ")" ;
```

`named-descriptor` retains the parenthesised `descriptor` alternative in Appendix K.4. The separate `result-descriptor` production excludes an unparenthesised inner requirement clause. A clause at that depth belongs to the enclosing header. Parentheses restore a complete inner descriptor, including its clause. A grouped callable can also be a generic argument. These syntactic rules decide attachment before typing.

A clause belongs to the callable header at the delimiter depth where it occurs. A callable result descriptor containing a clause must be parenthesised. For example, the result of the first declaration below carries its own contract, whereas the second clause belongs to `make`.

```pollyaxis
fn makeConstrained() -> (fn(x: Text) -> Text requires { P(x); }) = factory()
fn make() -> fn(Text) -> Text requires { Ready(); } = factory()
```

Within an unnamed callable parameter list, the descriptors bind no value names. A clause can still refer to surrounding lexical bindings. In a named list, parameter names are bound only within that callable's descriptors and clause. They do not escape into the containing function body. Alpha renaming these binders preserves meaning.

A declaration has at most one clause. An extra clause, an omitted proposition terminator, a nonfinal marker, repeated markers, or an unbalanced delimiter is a syntax error. A marker in a string or comment is ordinary literal or comment content. The clause's opening brace is not a record constructor or the function body. A lambda with a clause has two distinct brace groups.

### D.1.2 Predicate and external boundaries

A predicate's caller requirement governs formation and admitted use of the proposition it denotes. Establishing the proposition requires evidence; `check P` requests that evidence for `P`.

An external callable uses its admitted provider interface as its semantic source. An omitted clause inherits that interface's complete requirements. A partial clause supplements those requirements. A complete clause must be checked against them. Missing provider information is unresolved interface information, not an empty contract. Provider assertions acquire no proof authority from this syntax.

## D.2 Semantic objects and notation

Jones separates predicate qualifications from their supporting evidence in his theory of qualified types [FC-03]. The requirement occurrences, guards and configuration scope below are the Pollyaxis construction.

Let `Gamma` be the resolved declarations and admitted rule interfaces in a lexical context. Let `Delta` be its bound parameters and their established descriptions. Let `E` be applicable evidence, including its assumptions and provenance. These are semantic contexts with implementation-independent representations.

A requirement occurrence records a proposition, its binders and domain, an activation condition, its mathematical role, its controlling discharge rule, referenced declaration identities and the source that generated it. The role distinguishes formation, operator applicability, invocation, result description, recursion interpretation and evidence applicability. The discharge rule determines whether an occurrence is static-required or runtime-checkable and identifies the protected use. A source annotation does not reclassify it.

A *requirement expression* combines these occurrences without losing their logical structure. The following metalanguage describes the relevant forms:

```math
 O ::= \top\mid q\mid(O\land O)\mid(O\lor O)
       \mid(g\Rightarrow O)\mid\forall x\in D.\,O
       \mid\mathsf{Use}(f,\theta,\vec a).
```

`q` is an identified, scoped proposition. `g` is an established formation of a guard, not an assumption that the guard is true. `D` is the exact admitted domain. `theta` substitutes generic arguments and `a` substitutes value arguments. `Use` refers to a callable contract without duplicating its source or making a recursive unfolding infinite. The logical meaning of `and`, `or` and implication is retained. In particular, disjunction is not replaced by selection of the first proof found.

For an environment `eta` assigning values to `Delta`, write `eta satisfies O` for the ordinary interpretation of these logical forms under their domains and admitted contract references. Satisfaction is mathematical. Evidence for it is a separate judgement. A quantified condition on a changed domain is a different scoped condition.

Write

```math
 \Gamma;\Delta;E\vdash e:R\mid O
```

when the expression has result description `R` under the established typing and interpretation rules and `O` contains its remaining mathematical requirements. This judgement is conditional: it does not assert `O`. Name resolution, kind formation, purity, accessible representation and unambiguous interpretation are checked under their own rules. A requirement cannot repair a syntactic or typing defect by declaring a contradictory condition.

`Gamma;Delta;E;P proves Q` denotes an admissible derivation of `Q` conditional on the well formed assumptions `P`. Its certificate or derivation identifies the rule, premises, instantiation and scope required by Section 9. A solver result counts as evidence only through that justification. Contradictory applicable evidence retains its diagnostic status.

## D.3 Clause formation and scope

Generic binders, named value parameters and accessible enclosing bindings are in scope in a clause. Local definitions in the function body are not in scope there. A clause introduces no implicit generic or value parameter. The result descriptor is not a binder named `result`; postconditions require an independently defined construct.

All names and descriptions are resolved before propositions are used as assumptions. Each proposition must have an admitted mathematical meaning. Where evaluating or forming part of a proposition has its own requirement, that requirement must be justified without assuming the ill formed proposition itself.

For finitely many written conditions `P_i`, let `W_i` be their formation requirements. Begin with the clauses whose formation is established from `Gamma`, `Delta` and `E`. A further clause enters the formed set when its `W_i` is derivable using those contexts and the already formed clauses as conditional assumptions. Continue to the least closed set. A separately admitted simultaneous formation certificate can establish a group when its soundness rule justifies doing so. The mere presence of a dependency cycle does not provide that certificate.

For a complete clause, a formation requirement that is not covered remains a declaration obligation. It is not appended silently. For a partial clause, a well formed residual formation requirement can be inferred and retained as an additional caller condition, then used conditionally when forming the written clause. Every added requirement must itself pass the same formation test. A cycle without an independent formation basis remains unresolved.

For example, suppose `HeadEquals(xs,t)` is meaningful only when `Nonempty(xs)`, and `Nonempty` is a total predicate on the sequence descriptor. The complete pair

```pollyaxis
requires {
    HeadEquals(xs, target);
    Nonempty(xs);
}
```

has the same formation conditions after the two clauses are exchanged. The second proposition can establish the first's formation regardless of source position. A complete block containing only `HeadEquals` must establish nonemptiness from some other admitted source. A partial block can retain nonemptiness as an inferred additional condition. No proposition becomes true merely by being well formed.

The formation and conditional sufficiency of an interface are static-required. This classification concerns the validity of the interface schema. A concrete instance of one of its carried conditions follows that condition's own discharge rule. A universally checked generic implication can establish a valid interface while retaining an instance-specific obligation for its callers.

## D.4 Requirement generation

Requirement generation follows resolved semantic structure independently of the engine's traversal schedule. Its input includes each used operation's admitted domain, result, argument-demand and evidence contracts. Those interfaces identify when an argument or observation is needed. Eager evaluation, delayed evaluation, speculation and short-circuiting affect requirements only where an admitted contract defines that behaviour.

For a use whose component `i` is demanded under condition `d_i`, the generated requirement contains `d_i implies O_i`. For ordinary supplied values whose formation is required by the invocation, `d_i` is true. A closure body is not demanded by constructing the closure. A declared delayed operation retains its own demand rule. The reference cases in D.11 state their demand assumptions expressly.

| Construct | Requirement rule |
|---|---|
| Literal or value parameter | Its admitted descriptor and literal rules; no invented capability or caller proposition. |
| Reference to a pure value | The referred definition's requirement at the same instantiation and scope, subject to its demand contract. |
| Reference to a callable | Its formation and capture conditions. Its invocation requirements remain latent. |
| Selected call `h(a)` | Requirements for the callable and demanded arguments, plus its instantiated invocation contract. Applicable generic and operator meanings must already be unambiguous under Sections 8 and 13. |
| Index or symbolic operation | The corresponding resolved operation contract, with exact coordinates, correspondence and result-domain conditions. |
| Record construction | Formation of the labelled result and the requirements of its demanded fields. Labels determine association, not execution order. |
| Field selection | The accessible representation, referred value and selected field contracts. No mutation or arbitrary dereference is inferred. |
| `if (b) { e1 } else { e2 }` | `O_b and ((b=true) implies O_e1) and ((b=false) implies O_e2)`. Both branches still pass structural and type checks. |
| Constructor match | Scrutinee requirements and, for each arm, its requirement guarded by the constructor tag and scoped payload binding. The default guard is the complement of the explicit tag set. |
| Lambda | Check its body under its declared parameter descriptions and mode. Attach the resulting condition to the callable. Creation retains capture validity but does not require all future callers' conditions to be true now. |
| Pure local group | Check every declaration schema and explicit local check. Propagate requirements along references, retaining guards and latent callable conditions. Unused declarations still have valid syntax, types and interpretations. Their bodies do not acquire an effect from textual inclusion. |
| Predicate application | Require its formation and use conditions. Its denoted proposition is not asserted by that operation. |
| Quantified proposition | Form its exact domain and body for the bound descriptor. A body formation requirement is checked for every relevant member. This is distinct from proving the universal or finding an existential witness. |
| Logical connective | Preserve its complete proposition and operand formation. A logical `and` or `or` supplies no implicit evaluation order. |
| `check P` | Retain the evidence obligation for `P` at the position's existing classification. A check contributes no evidence until an admitted justification discharges it. |

When a guard establishes additional evidence, its connection to that evidence must follow an admitted rule. For example, a Boolean `isEmpty` operation justifies `Nonempty` in its false branch only when its interface establishes that connection. An arbitrary Boolean named `valid` has no such authority.

For a local value referenced in an exported obligation, the checker substitutes its admitted definition or retains an equivalent closed binding description. It cannot export a free name that is meaningful only inside the function. Capture-avoiding substitution preserves nominal references. Expanding a mathematical definition does not create a new axis or relationship identity.

### D.4.1 Recursive propagation of requirements

A finite source can generate a recursively described family of obligation instances. Each call-reference edge records the actual substitution and guard. Starting from an entry obligation, retain all primitive requirement occurrences reachable through finite justified expansions of those edges. A symbolic representation can describe the resulting family without enumerating it.

For a finite instance set `V`, base requirement sets `B(v)` and already admitted edge transfer maps `T_e`, the reference equations are

```math
 H(v)=B(v)\cup\bigcup_{e:v\to w}T_e(H(w)).
```

`H` is the least set of required occurrences closed under these equations. The elements are **requirements**, not proved propositions. This least closure does not choose a least fixed point for programme values. If the instance universe is infinite, the same least generated relation is mathematical; finite termination of a saturation procedure requires a separate argument.

A pure cycle with no base requirement adds no requirement through this construction. It still needs a valid recursion interpretation under D.8. If `f` calls `g`, `g` calls `f`, and `g` also requires `P`, the propagated requirement is `P` for both. A provisional empty contract for `f` cannot erase `P` while checking `g`.

A completed explicit contract can be used as a conditional interface during mutual checking only when the joint validation establishes all bodies against those interfaces under the selected recursion rule. Recursive assumptions are not unconditional proofs.

### D.4.2 Simplification and public determinacy

Generation retains the complete symbolic requirement. An engine can simplify it only with an admitted equivalence argument under the recorded scope. The simplified and original conditions must admit the same arguments and preserve required roles, phases and provenance. A stronger sufficient condition is not an equivalent inferred contract merely because it is easier to prove.

Local evidence can discharge a requirement without imposing it on callers. The discharge and its dependencies remain part of the checked definition. If a relevant dependency changes, applicability is reassessed. No requirement is removed merely because a particular execution sample satisfied it.

Equivalent requirement representations can differ syntactically while admitting the same inputs, independently of proof-search order. A canonical weakest formula is optional. Incomplete simplification leaves the original condition intact.

### D.4.3 Inference rules and substitution

The following rules define the requirement component after scope, descriptor formation and unique operation interpretation have been established. `Need(e)` abbreviates the requirement expression returned by the judgement in D.2. A conjunction indexed by an empty collection is true. `Demand_h(i,a)` is the admitted condition under which the use of `h` needs argument `i`, and `Pre_h(a)` is that operation's complete invocation condition. Their domains and scope belong to the resolved interface.

For a selected callable with actual arguments `a_i` and one admitted observation route, the following rule is the single-route special case. Section D.4.4 defines the complete rule when several routes can establish an observation. The demand conditions below include their own formation requirements. The single-route rule is

```math
 \frac{
   \Gamma;\Delta;E\vdash h:F\mid O_h\qquad
   (\Gamma;\Delta;E\vdash a_i:T_i\mid O_i)_{i\in I}
 }{
   \Gamma;\Delta;E\vdash h(\vec a):R[\vec a/\vec x]\mid
   O_h\land\bigwedge_{i\in I}
       (\mathsf{Demand}_h(i,\vec a)\Rightarrow O_i)
       \land\mathsf{Pre}_h(\vec a)
 }.
```

The substituted result description must satisfy the existing result and kind rules. A variable used in a demand condition must be within that interface's scope. A source operand's obligation is not omitted because a particular checker elects not to inspect it. The demand condition must be justified by the operation's meaning.

For a Boolean conditional with branch guards `b=true` and `b=false`, the requirement rule is

```math
 \frac{\Gamma;\Delta;E\vdash b:\mathsf{Boolean}\mid O_b\quad
       \Gamma;\Delta;E,b=\mathsf{true}\vdash e_t:R\mid O_t\quad
       \Gamma;\Delta;E,b=\mathsf{false}\vdash e_f:R\mid O_f}
      {\Gamma;\Delta;E\vdash\mathsf{if}(b,e_t,e_f):R\mid
       O_b\land(b=\mathsf{true}\Rightarrow O_t)
           \land(b=\mathsf{false}\Rightarrow O_f)}.
```

`Boolean` here names the admitted Boolean descriptor in the judgement, not a new implicit library import. Branch assumptions are conditional evidence and do not escape their guards. The equation does not classify a proposition of unresolved truth as a Boolean value. A constructor match uses the same rule with mutually exclusive constructor guards and the constructor's payload substitution.

For a formed lambda with parameters `x:T`, captured environment `c`, and a body checked in mode `m`, let `I` be the contract calculated by D.5. The resulting callable is described semantically by `(body,x,c,I)`. Its creation requirement is the admitted validity condition of its captures. Its invocation requirement at `a` is `I[captured values/c, a/x]`. This tuple is a mathematical description, not an exposed allocation or a prescribed closure layout. The body is checked even when no invocation occurs. The requirement of a future argument is not required to hold at creation.

For a quantified proposition over an admitted exact domain `D`, let `W_D` be the requirement for forming the domain and `W_P(x)` the body's formation requirement. Formation requires

```math
 W_D\land\forall x\in D.\,W_P(x).
```

That condition has the same formation role whether the source proposition uses `forall` or `exists`. Evidence for the truth of the source proposition follows its own universal or existential rule. Discharging `W_P` does not prove `P`.

For a local definition `y=e` whose admitted denotation is used in a residual condition `O`, closing the condition replaces the free local reference with that denotation, or retains an equivalent bound expression. For example, a supplied total function `decorate` and a use of `P(y)` produce `P(decorate(x))` when `y=decorate(x)`. The requirements of `decorate(x)` remain present wherever its value is demanded. Substitution does not discard them. A recursive local group uses D.8 rather than unrestricted textual unfolding.

**Conditional preservation.** Assume the component operation contracts are sound, all required type and scope judgements are established, and each simplification has its stated equivalence evidence. For the acyclic expression fragment above, satisfaction of the generated condition and the applicable evidence requirements establishes every activated primitive obligation. This follows by structural induction. A call uses the induction hypothesis for its demanded components and then its admitted precondition. A conditional selects exactly one branch and its corresponding implication. A lambda carries the induction claim under its parameter binders until invocation. A quantifier applies formation to each member of its exact domain. Local substitution follows the admitted equality of the definition and its denotation. Recursive groups require the separate interpretation theorem of D.8.

The argument establishes requirement preservation under the stated interface and type-rule premises. Soundness of those premises and termination of proof search require their own arguments.

### D.4.4 Observation demand and definedness

A demand describes the information needed to establish an observation, independently of processor scheduling. Let `Obs(T)` be the admitted observation descriptions for descriptor `T`. A request is a pair `(v,q)` with `q` in `Obs(T)` and `v` a value or expression of descriptor `T`. Observation descriptions include complete finite values, a selected record field, a callable's identity and contract, and a finite observation of a productive object where the corresponding descriptor defines those observations.

The judgement `Defined(v,q)` states that the observation has the mathematical result specified by its observation contract. An evidence judgement establishes that fact. A timeout establishes neither its negation nor the absence of its result. Capturing a callable does not request the result of every possible invocation.

An admitted demand interface for callable `h` specifies a family `Routes(h,q)` of sufficient observation routes for each requested result observation `q`. A route consists of a well formed guard, a family of argument requests, applicable invocation conditions and an argument that these requests suffice for the result observation. A family can have a finite representation or a symbolic definition. Several sufficient routes are alternatives, not a prescribed search order. Conditions within one route are jointly required.

For a route `r`, write `Guard_r(a)` for its guard, `Req_r(a)` for its argument requests and `Pre_r(a)` for its applicable protected-use conditions. The exact required condition of the call is

```math
 Need(h(\vec a),q)=Need(h,\mathsf{callable})\land
 \bigvee_{r\in Routes(h,q)}
 \left(Form_r(\vec a)\land Guard_r(\vec a)\land Pre_r(\vec a)
       \land\bigwedge_{(i,p)\in Req_r(\vec a)}Need(a_i,p)\right).
```

`Form_r` includes the requirements for interpreting the route and guard. An empty route family has no established observation. An empty request family demands no argument observation, but leaves its explicit invocation conditions binding. A symbolic disjunction is retained symbolically rather than enumerated or truncated.

<a id="figure-fig-d44-observation-routes"></a>

![Dependencies of demand for an observation of a call](figures/figure-D-1.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
%% fig-d44-observation-routes
%% Source: D.4.4, D.4.4.1
flowchart TB
  call_need["Need(h(a⃗),q): AND"]
  callable_need["Need(h,callable)"]
  route_family["OR over the complete family r ∈ Routes(h,q)"]
  route_r["For each route r: AND"]
  formation["Form_r(a⃗): route and guard formation"]
  guard["Guard_r(a⃗): guard condition"]
  precondition["Pre_r(a⃗): protected-use conditions"]
  arguments["All Need(a_i,p) for (i,p) ∈ Req_r(a⃗)"]
  call_need --> callable_need
  call_need --> route_family
  route_family -->|route schema| route_r
  route_r --> formation
  route_r --> guard
  route_r --> precondition
  route_r --> arguments
```

</details>

**Figure D.1. Logical structure of observation demand.** An established call observation requires $`Need(h,\mathsf{callable})`$ and at least one complete sufficient route. Conditions within each route are conjunctive. The branches show logical dependence and specify no checking or execution order (D.4.4).

The single-route notation `Demand_h(i,a)` in D.4.3 is the special case in which a specified route requests the indicated argument when its admitted demand condition holds. It is not a default rule for every callable. Requirement generation over multiple routes uses the complete alternative family above. The original single-route formula is sufficient only for an interface whose contract establishes that single route as complete for the observation concerned.

#### D.4.4.1 Validating a demand route

Let an argument-information state describe the observations already established for the actual arguments. Its completions are all argument denotations admitted by the particular descriptor and recursion interpretation, consistent with those observations, types, identities and assumptions. The domain includes the partial observations and noncompletion distinctions that the interpretation permits. It is not silently restricted to total returned values.

A route is sound when its formation, guard and premises establish the result under the construct's observation relation and satisfy every protected-use condition activated by that route. Agreement on outputs for all total inputs alone is insufficient. For example, `if (b) { "ok" } else { "ok" }` still requires the Boolean observation of `b` under the conditional rule below. An unavailable observation of `b` supplies neither branch. Replacing that expression with a constant without a preservation argument can change its completion behaviour. For a construct permitting several observations, the route preserves its complete permitted observation relation rather than claiming uniqueness from one permitted result.

A certificate checked under Appendix F establishes this semantic implication over the admitted completions. An internal calculation that speculates beyond a certified route is permitted only when it preserves completion, results, diagnostics, identities, resource validity and observable effects. The caller contract remains the one established by the language rules.

A guard cannot obtain its meaning by assuming the unavailable observation it decides whether to request. Its own observation dependencies form part of `Form_r`. A cycle in those dependencies requires the independently admitted recursion or productivity interpretation in D.8. A guard labelled `ready` supplies no evidence by its name.

#### D.4.4.2 Source-derived observation equations

The following equations define source demand analysis for the stated constructs. `Need(e,q)` is a symbolic condition whose representation can remain symbolic when a finite normal form is unavailable.

| Source construct and requested observation | Observation equation |
|---|---|
| Literal at its admitted complete-value observation | Require its literal and descriptor formation; request no parameter observation. |
| Parameter `x` at observation `q` | Record request `(x,q)`. |
| Record at an observation selecting fields `F` | Require record and selected-field formation and the requests for exactly the observations specified for `F`. Complete-value observation includes every field required by the product interpretation. |
| Field selection `r.f` at `q` | Request the corresponding `f` observation of `r`; retain accessible representation and field validity. |
| Conditional at `q` | Request the Boolean observation of the condition and retain the two routes guarded by its actual values. Each route requests only the selected branch's `q`. Both branches still undergo static formation. |
| Constructor match at `q` | Request the constructor tag and required payload observations. Retain each disjoint arm's route; the default route covers the explicit complement of tags. |
| Closure creation | Request the identity, capture and validity information needed to form the callable. Keep future result observations latent. |
| Closure invocation at `q` | Substitute actual arguments and retained lexical captures into the body's `Need` equation. |
| Named call at `q` | Instantiate the resolved interface's complete route family. |
| Pure local definition | Substitute the resolved binding and its exact observation requests. A local declaration does not acquire a demand from its source position. |
| Logical proposition formation | Require the domain and formation of all logical operands required by the proposition's mathematics. A proof of a Boolean result does not erase an operand's formation requirement. |
| Explicit `check P` | Preserve the check's own activation and discharge rule; a missing proof is not a false Boolean guard. |
| Recursive source group | Form the joint system of observation equations for its resolved declarations and apply the group's admitted interpretation. |
| Observable operation | Use the operation's declared observation, resource and commitment contract. Pure demand analysis cannot remove or reorder an observable operation. |

A source-defined function's interface includes these equations, or an equivalent representation with a checked preservation argument. Closure and callable adaptation preserves both caller preconditions and the permitted result-observation relation. Equality of precondition formulas alone does not establish equality of demand or completion behaviour.

#### D.4.4.3 Composition, export and checking

Substitution along a demand edge replaces formal argument references by the corresponding actual expressions without changing nominal identities. Every generated edge retains its guard, source use and observation descriptor. In the finite positive request fragment, collect the least closure of these guarded edges over the complete group. A worklist terminates when the set of request instances is finite. Symbolic or infinite instances retain their equation system and require the interpretation certificate relevant to their observations.

For a complete callable view, establish that every observation guaranteed under the view's caller conditions has a sound route through the actual callable, and that its result and completion observations satisfy the view. A view cannot hide a possible required divergence, failure or resource demand by retaining only the result type. A partial view retains the actual route family as well as its added written conditions.

An exported interface records the observation vocabulary, complete demand relation, its source or certificate, and the identities and scope on which it depends. A client does not infer a new demand relation from a hidden body. Re-export retains the same relation or a proved view of it. Changing a provider's argument-demand law is an interface change even when parameter and result descriptors remain equal.

For `discard(x) = "ok"`, source analysis can establish a result route with no observation of `x` when the signature, body and explicit invocation contract impose none. For a provider whose contract requires a complete value argument, that argument remains requested even if its implementation ignores it. Passing `lambda () -> T { e }` requests closure formation; a later invocation requests `e` under its own contract. These cases are determined by the source or provider interface, not by a universal eager or lazy execution policy.

#### D.4.4.4 Preservation argument

Assume sound primitive observation interfaces, valid type and binding judgements, and sound certificates for recursive components. Induction on an acyclic source derivation shows that every admitted route establishes its promised observation. The parameter case is its supplied observation. The record and selection cases use their labelled product laws. A conditional uses its established Boolean tag and the selected branch derivation. A call uses capture-avoiding substitution into its interface theorem. A closure retains the induction claim under its parameters until invocation. A local binding uses its admitted defining equality. Recursion is justified by the chosen D.8 theorem, not the induction argument for acyclic syntax.

Completeness requires the represented route family to preserve every observation permitted by the defining semantics. The bounded source reference checks literals, parameters, Boolean choice, direct named calls and explicit conditions with supplied finite interfaces. Its unavailable-input cases distinguish a constant body, an identity body and a conditional whose two branches happen to return the same value. General completeness of route inference requires a derivation covering the claimed source forms. Incomplete analysis retains the symbolic condition or reports unresolved analysis; an equivalent inferred contract must preserve the original admitted inputs.

## D.5 Complete, partial and inferred contract judgements

Let `S_f` be the established facts supplied by a function's signature. Let `P_f` be the conjunction of its well formed written conditions, or true when none is written. Let `O_f` be the generated requirement expression after justified local discharge, including formation and result-description obligations. Discharge may use well formed declared conditions only as tracked conditional assumptions. It must retain the implication from those assumptions to the discharged requirement. A residual requirement cannot supply evidence for its own removal. Let `I_f` be the final caller requirement. Only mathematical conditions permitted to remain conditional enter that interface. Missing declarations, unresolved signature kinds, invalid types and other unconditional schema defects remain declaration obligations; they cannot be exported as promises for a caller to repair.

For a callable with several result observations, read `O_f` and `I_f` as indexed by the requested observation `q`. The equations below hold at each such index and retain the shared signature conditions and explicit caller assumptions. A complete finite result is one observation, not an implicit demand for every future observation of a closure or infinite object. The interface publishes this observation family together with the D.4.4 demand relation.

For the inferred and partial modes:

```math
 I_f=O_f\quad\text{(inferred)},\qquad
 I_f=P_f\land O_f\quad\text{(partial)}.
```

These equations denote logical meaning. Source occurrences, guards, proof dependencies and discharge classifications remain available even where a displayed formula removes redundancy.

For a complete clause:

```math
 I_f=P_f,
 \qquad
 \Gamma;\Delta;E;S_f;P_f\vdash O_f.
```

The implication is the declaration's sufficiency obligation. Establishing it admits the declared interface. An applicable counterexample establishes that it is insufficient. An incomplete proof leaves sufficiency unresolved, not false. The checker must not repair either outcome by silently enlarging `P_f`.

For a supplied body requiring `P(value)` and `Q(value)`, with neither condition established locally or implied by the other:

| Declaration | Final condition or diagnostic |
|---|---|
| No clause | `P(value) and Q(value)` |
| Complete `P` | The obligation `P implies Q` remains to be justified. A counterexample establishes insufficiency. |
| Partial `P` | `P(value) and Q(value)` |
| Complete `P,Q` | Sufficient for those body requirements. |
| Empty complete block | Both body requirements must follow from signature facts or applicable evidence. |

A written condition can deliberately restrict the accepted domain even when the body does not need it. It remains part of a complete or partial interface. The checker does not remove a programmer's explicit requirement merely because it is redundant for execution.

The final contract is checked against the declared result description as well as the operations used by the body. `requires` is a precondition construct. It neither declares a result variable nor invents a general postcondition syntax.

## D.6 Invocations, callable values and exported contracts

Every symbolic term retained in a requirement identifies its resolved origin and bound argument roles. A call displayed as `helper(x)` in two modules denotes different terms when the helpers have different origins. A supplied primitive or predicate interface is available only through its admitted binding. A local binding with the same spelling does not inherit that interface's type, mathematical meaning or proof authority. A checker that does not support the local declaration reports its unsupported interpretation rather than falling back to the familiar primitive.

### D.6.1 Instantiation and discharge

For a resolved call, let `theta` be the unique generic instantiation and `sigma` the capture-avoiding substitution of actual arguments for value parameters. The caller obligation is `sigma(theta(I_f))`. It retains the declaration identities, domains, scoped guards and discharge rules of the originating requirements.

Within a generic definition, an undischarged but well formed condition can be carried according to its contract mode. At a concrete protected use, each activated condition must be established at the boundary required by its controlling rule. A static-required condition is not deferred because it concerns a runtime value. A runtime-checkable condition carries the complete check and evidence contract that permits its discharge there.

A guard need not be proved true to retain a guarded obligation. Before a protected operation contributes a value or effect, either the relevant guard is established inactive or its required condition is discharged. For a collective change, these judgements concern the complete proposed relation. They do not require a sequence of separately valid constituent changes.

### D.6.2 Callable contract views

A callable value carries its invocation requirements with its origin and captured environment. The descriptor `fn(T) -> R` does not erase those requirements or assert that every value of `T` is acceptable. A function taking such an argument can infer a requirement referring to the argument callable's latent contract.

A named descriptor can state an explicit view:

```pollyaxis
fn apply[T, R](
    transform: (fn(item: T) -> R requires { Accepted(item); }),
    value: T
) -> R requires { Accepted(value); }
    = transform(value)
```

For the requirement part of adapting an actual callable `g` to a complete view `V`, establish

```math
 \forall\vec x.\ S_V(\vec x)\land I_V(\vec x)
        \Rightarrow I_g(\vec x).
```

Parameter, result, purity, identity and observation compatibility must also hold under their own rules. The view preserves the observation and completion contracts in Section D.4.4, including conditions needed to determine its guards. The implication requires the view to guarantee every condition demanded by the actual callable. General type subtyping requires separate rules.

A partial view supplements the retained actual contract with its written conditions. When the callable is itself a parameter, retain its latent contract symbolically. A complete view hides additional internal conditions only when their sufficiency proof is established. Reaching the same callable through an alias preserves its origin. A narrowed view is not proof that its contract or the callable's body is equal to another one.

A returned closure retains requirements that depend on captured values. Capturing a nonempty sequence does not establish nonemptiness unless the corresponding evidence is available. A body requirement needed only when the closure is invoked remains latent until that use. Captured reference validity follows the resource contract.

### D.6.3 Exported semantic interface

The semantic interface of an exported callable contains the following information, either directly or through identity-preserving references.

| Information | Required meaning |
|---|---|
| Origin | Original declaration identity and the resolved dependency interface to which it belongs. |
| Binders | Generic binders with their admitted kinds, and value binders with their descriptions. |
| Result | The declared result description and its admitted dependencies on inputs. |
| Callable category | Pure function, predicate or operation, including the operation's existing effect contract. |
| Caller contract | The complete resulting condition, including written and inferred contributions. |
| Observation and demand | The complete admitted observation routes, guard formation, requested argument observations and completion responsibilities defined in Section D.4.4. |
| Obligation occurrences | Role, domain, guard, origin, controlling discharge rule and protected use. |
| Captures | Required lexical values or abstract references and the identities and validity contracts that survive capture. |
| Recursion | The selected interpretation and observation/completion contract where the definition is recursive. |
| Evidence dependencies | Applicable premises and justification references used to discharge conditions locally or establish the exported abstraction. |
| Public view | Which types, predicates and abstract entities clients can name and what the view permits them to observe. |

Implementations can choose the byte format, field order and data structures used to represent this semantic interface. Source mode is retained as declaration provenance, while clients use the complete resulting contract. Both inferred and explicitly annotated exports are permitted.

Every referenced public condition has a meaningful exposed description or admitted abstraction. A private obligation can be represented through an exported predicate or another proved abstraction. For an inferred contract, its replacement preserves the admitted domain. A deliberately narrower explicit complete contract is permitted only after its sufficiency check. Inaccessible names, free local binders or invented domain correspondences are interface defects.

Re-export preserves the originating contract and permitted view, including conditions that an importing module's evidence might discharge locally. Changes to an implementation are checked against its existing complete contract or produce a changed inferred interface. Compatibility with a previously published interface requires comparison of the two interfaces.

## D.7 Diagnostics and declaration conformance

The existing diagnostic representation carries source ranges, semantic category, causal dependencies and evidence provenance. These provisions add no diagnostic spelling. The following distinct outcomes use those established categories.

| Condition | Required report |
|---|---|
| Malformed clause or marker | Syntax invalidity at the relevant token range. |
| Unbound name, wrong kind or invalid parameter scope | The corresponding name or kind defect, not a mathematical falsehood. |
| Clause formation lacks justification | Unresolved formation, with the formation conditions and their dependency cycle where relevant. |
| Complete contract has an admitted counterexample | Established contract insufficiency, identifying the uncovered requirement and the counterexample's scope. |
| Complete contract sufficiency remains unproved | Unresolved sufficiency, not an established counterexample. |
| Two non-equivalent operation meanings remain viable | Operator ambiguity under Section 8. |
| Explicit and inferred conditions have known incompatible evidence | Contradiction in the exact obligation context. |
| Runtime evidence is inapplicable or unavailable | The corresponding unresolved or established failed check; no protected effect. |
| Export refers to an inaccessible dependency | Interface invalidity, with the dependency path. |
| Callable adaptation cannot establish the required implication | Failed or unresolved view compatibility, according to the evidence. |

An inferred contract retains every undischarged condition. An explicit complete contract retains exactly the caller requirements it declares.

## D.8 Cyclic definitions and recursion interpretation

### D.8.1 Recursive groups and source

A recursive group contains pure values, functions, predicates and checks governed by one declared recursion contract:

```pollyaxis
recursive (meaning) {
    fn first(value: Input) -> Output = second(value)
    fn second(value: Input) -> Output = calculate(first, value)
}
```

`meaning` denotes an admitted immutable value of the opaque interface `Recursion::Contract`. Its construction or import identifies the interpretation described below. It supplies a descriptor, which is checked with its schema and provenance before the group is admitted. A symbolic contract parameter can depend on outer parameters under the same conditional and static/runtime rules as other mathematical requirements. The contract establishes the interpretation family for those instances.

The group contributes its declared names to the surrounding module or local scope. Its braces group the joint recursive interpretation; they do not create another namespace or initialise the declarations in order. Duplicate names obey the surrounding scope rules. Generic and function parameters retain their own scopes. The contract cannot obtain its own authority from the values or proofs whose admission it is meant to justify. A `check` item declared within the group retains its own proposition and proof-application obligation. Admission of the recursive interpretation does not discharge that obligation. Its scope and checking position follow Section 9 and Appendix F.6.

```ebnf
recursive-declaration ::= "recursive", "(", expression, ")", "{",
                          recursive-item, [ ";" ],
                          { recursive-item, [ ";" ] }, "}" ;
recursive-item ::= value-declaration | function-declaration
                 | predicate-declaration | check-item ;
```

The `recursive-declaration` production is admitted in `module-item` and `local-item`, and `recursive` is reserved. The direct body of the group admits no imports, exports, operations, type declarations or nested recursion group. An expression inside a group can contain a `local` expression with its own recursive group. References that make a cycle across separately declared groups require a joint contract with an explicit extent containing every declaration in that cyclic component. Each participating header identifies that contract, directly or through an identity-preserving reference. The same generic contract schema used independently does not merge groups by coincidence. The joint contract is checked against the combined equations, domains and observation contracts under D.8.2. Physical file boundaries do not justify separate assumptions.

A cycle outside an explicit group has no implicit least, greatest, lazy or assignment interpretation. Its missing interpretation is reported. An acyclic group can be checked under the supplied contract without making the definitions recursive. Existing acyclic `let`, `fn` and `predicate` declarations require no wrapper.

### D.8.2 Joint equations and semantic carriers

For a group `G`, let `D_G` be the admitted domain of complete interpretations of its declarations. An interpretation assigns values to pure value declarations, functions to function declarations and propositions to predicate instances, preserving their declared types, generic schemas, nominal identities and captures. The domain is supplied by the contract, not selected from an arbitrary host representation.

Let

```math
 \mathsf{Eq}_G(a)
```

mean that interpretation `a` satisfies all of the group's defining equations under their admitted operation meanings and preconditions. Where the bodies induce a total endomap `F_G:D_G -> D_G`, this is `F_G(a)=a`. A general relation can describe equations whose total-endomap premise is unestablished, including partial or multivalued operations.

The contract `K` supplies a selection condition `Select_K(a)` and an observation equality `equiv_K`. Its denotation is the class determined by

```math
 \mathsf{Sol}(G,K)=
 \{a\in D_G\mid\mathsf{Eq}_G(a)\land\mathsf{Select}_K(a)\}.
```

Admission requires an applicable sound interpretation argument and a nonempty solution class unique under the declared observation equality. Equality must preserve the programme observations applicable to the group, including any observable nominal distinctions. An arbitrary quotient cannot make ambiguity disappear. One relation with several permitted results can itself be a single mathematical value; that differs from choosing one of several different meanings for a pure definition.

For an explicitly joint contract spanning several source groups, `G` is the union of the declared extent. Its domain supplies the complete typed interpretation of that union and its equations include every declaration once. All explicit local mathematical conditions remain binding. No component is assumed to have obtained a result while the union is checked. In particular, separate least or greatest selectors are not composed by choosing a source order. The joint contract must specify their combined selection relation and justify its unique observational class.

The proof obligation applies to arguments satisfying the group's stated parameter requirements. The group's external evidence and contract formation are independent of the proposed solution. A fixed-point equation defines the selected meaning; propositions about that meaning require admissible evidence.

### D.8.3 Recursion contract interfaces

`Recursion` is an explicitly imported mathematical interface. Its opaque descriptors retain the typed domains, equations or operator schemas, order or observations where needed, and the applicable evidence references. These are ordinary interface descriptions, not new generic-parameter kinds. Their private encodings are unrestricted under the interpretation rules.

| Constructor | Descriptor supplied | Meaning selected and required premises |
|---|---|---|
| `Recursion::unique(domain)` | Admitted `Recursion::Domain` for the complete group | The unique satisfying interpretation under the descriptor's stated equality. Existence and uniqueness are proved or retained as explicit conditions. |
| `Recursion::wellFounded(descent)` | `Recursion::Descent` describing typed call instances and a well founded relation | The unique solution generated by well founded recursion. Each demanded recursive dependency decreases under that relation. |
| `Recursion::least(lattice)` | `Recursion::Lattice` with a complete lattice and admitted group endomap | The least fixed point. Endomap formation and monotonicity are required. |
| `Recursion::greatest(lattice)` | The same descriptor category | The greatest fixed point, under the same formation and monotonicity conditions. |
| `Recursion::partial(domain)` | `Recursion::PointedDomain` with a pointed directed-complete domain and continuous group endomap | The least partial denotation. Bottom denotes absence of an established returned value in that interpretation, not falsehood or an arbitrary value of the declared result type. |
| `Recursion::productive(observations)` | `Recursion::ObservationSystem` defining coherent finite observations and their completion obligations | The unique observable object justified by the declared guarded or observation-based construction, with every required finite observation productive. |

The mathematical interface signatures are:

```text
unique      : Recursion::Domain            -> Recursion::Contract
wellFounded : Recursion::Descent           -> Recursion::Contract
least       : Recursion::Lattice           -> Recursion::Contract
greatest    : Recursion::Lattice           -> Recursion::Contract
partial     : Recursion::PointedDomain     -> Recursion::Contract
productive  : Recursion::ObservationSystem -> Recursion::Contract
```

These are interface signatures, not external-provider bindings. A descriptor identifies the applicable declaration extent, parameter environment and carrier. A domain descriptor identifies its equality and admitted observations. A descent descriptor adds the tagged argument domain and relation. A lattice descriptor adds its order, arbitrary suprema and infima, and the endomap. A pointed-domain descriptor adds its bottom, directed suprema and continuous functional. An observation descriptor adds the observation index set, result domains, restriction maps and equations. Every supplied map is typed over the identified carrier. Its required laws have scoped evidence or remain explicit undischarged conditions.

Write `Gamma;Delta;E proves K matches G` when the descriptor’s declaration extent, binders and carriers match the resolved group and its equality preserves the group’s applicable observations. Write `Gamma;Delta;E;P proves K sound for G` when the interpretation rule’s hypotheses are justified under the stated argument conditions `P`. Admission requires both judgements. A mismatch of established nominal identities is not repaired by similar carrier sizes. Unknown evidence for a required law leaves the corresponding judgement unresolved.

Each constructor returns `Recursion::Contract`. The descriptor categories above are opaque interface types with the mathematical contents stated in D.8.4–D.8.8. Formation checks match the descriptor to the actual declaration signatures and nominal domains. A descriptor for a text sequence does not validate an unrelated numerical recurrence. No constructor supplies its mathematical premises by naming them. Admitted certificates or the relevant checking procedure must establish them.

The same interface admits another explicitly defined interpretation only through the existing language authority and evidence rules. A user-written field named `sound` or an external provider assertion does not register a new proof rule. Mixed least and greatest recursion in one strongly connected group requires a separately specified nested fixed-point contract; there is no implicit binder priority.

### D.8.4 Well founded recursion

The descent condition follows the established well founded recursion method, also documented in Lean’s recursive-definition reference [FC-04].

Let `A_i` be the admitted argument instances of function `i`, including its generic instantiation. Form the tagged domain

```math
 A=\coprod_i A_i.
```

A descent descriptor supplies a relation `prec` on `A` and evidence that it is well founded. For every demanded recursive use of `j(b)` while defining `i(a)`, establish

```math
 (j,b)\prec(i,a).
```

The body is a total, uniquely interpreted expression when its required smaller results and ordinary operation premises are supplied. Recursive arguments satisfy their callee contracts. Under these conditions, well founded recursion determines each result uniquely. Induction on the same relation validates the result and requirement preservation.

Structural descent on an admitted inductive datatype is one sufficient case. A numerical measure is another, provided its target relation is well founded. Decrease in an arbitrary real-valued score is not sufficient. A dependency can change rank, element type or shape only where the generic and result-description rules admit that change; its termination argument concerns the actual call instance rather than an assumed fixed rank.

A termination claim also accounts for nonrecursive operations performed by the body. Decreasing recursive calls do not prove that an unrelated called solver terminates. If each invocation demands finitely many terminating subcomputations and recursive dependencies decrease, induction establishes finite completion of that invocation. A domain with infinitely many required branches needs its own observation or completion contract.

Mutual calls are checked over the tagged joint domain, not by proving each function terminating while assuming the other already terminates. The argument covers demanded calls through callable parameters, returned closures and admitted external pure interfaces as well as direct named calls. An acyclic graph of visible call spellings is not by itself a termination proof. Where a callback’s completion or recursive behaviour is unknown, its required contract remains an obligation. A complete generic contract is available as an induction hypothesis only on the justified smaller cases.

### D.8.5 Least and greatest fixed points

The following extremal constructions use the Knaster–Tarski theorem. Mathlib gives checked definitions and fixed-point laws for this setting [FC-05].

Let `(D_G,leq)` be a complete lattice and `F_G:D_G -> D_G` be monotone. The selected meanings are

```math
 \mu F_G=\inf\{x\in D_G\mid F_G(x)\leq x\},
 \qquad
 \nu F_G=\sup\{x\in D_G\mid x\leq F_G(x)\}.
```

The declared information or mathematical order governs fixed-point selection independently of programme chronology. Products of admitted component lattices can describe mutual definitions, with the component order retained.

For `mu`, if `a` is the displayed infimum, monotonicity gives `F_G(a) <= a`. Then `F_G(F_G(a)) <= F_G(a)`, so `F_G(a)` is a prefixed point and `a <= F_G(a)`. The two inequalities establish `F_G(a)=a`. Every fixed point belongs to the prefixed set, so `a` is least. The greatest case is the order dual. These arguments establish the selected denotation, not termination of an engine procedure.

In a finite lattice, iteration from bottom for `mu`, or top for `nu`, stabilises after at most `|D_G|-1` strict changes. The bound is on the finite carrier used by the check, not a bound on Pollyaxis dimensionality. An equivalent worklist or parallel calculation is permitted when it returns the same selected point.

For an infinite lattice, monotonicity alone does not guarantee that a finite iteration or even the supremum of its first omega stages is the fixed point. An omega-chain formula requires its continuity hypothesis. Exact finite stabilisation, a symbolic fixed-point proof and an approximation with an error bound are distinct execution results.

For the Boolean identity endomap, both false and true are fixed points. Its least interpretation is false and its greatest interpretation is true. The source contract selects between these meanings. Declaration order and solver preference do not.

### D.8.6 Partial recursion and divergence

Kleene’s continuous fixed-point construction is the basis of this interpretation. Isabelle/HOLCF provides the construction and its fixed-point and leastness proofs [FC-06].

A pointed domain supplies a least element `bottom`, a directed-complete order and an admitted continuous functional. The partial denotation is

```math
 \mathsf{fix}(F)=\sup_{n<\omega}F^n(\bot).
```

The continuity premise justifies this formula. The selected domain defines which finite observations of a nonbottom element count as a returned result. A flat lift of a result set is one example; a domain of partial structured observations is another. Its embedding into the declared result description and its observable distinctions must be explicit.

An equation `f(x)=f(x)` has bottom as its least partial interpretation. It does not produce an arbitrary value. A partial calculation cannot establish a proposition, manufacture a value of an empty type or satisfy an obligation merely because the recursive reference is well typed.

A definition using this interpretation does not promise totality. A context requiring a result must obtain that result under its observation contract. A proved divergence, an established invalid argument, unavailable evidence and engine resource exhaustion remain distinct. A timeout cannot establish divergence or nonexistence of a mathematical fixed point.

### D.8.7 Productive objects

Agda’s coinductive stream examples demonstrate finite observation and guarded definitions. Its documented constructor counterexample also shows why a constructor spelling alone is not a general productivity argument [FC-07].

An observation system specifies a set `J` of finite observations, their result domains `V_j`, restriction maps between observations and the compatibility equations those maps satisfy. An admissible object is a coherent family `(v_j)` satisfying those equations. The descriptor states when two such families have the same applicable observations.

A productive interpretation requires an admitted construction establishing the family and completing every observation requested by its contract. One sufficient rule is that recursive observation dependencies decrease in a well founded relation on finite observations. A guarded coinductive rule can supply another proof when its exact productivity and equality conditions are established. Merely placing a recursive expression inside a constructor or lambda is not a universal productivity proof.

For a stream of text, observation `n` can be its first `n` entries and restriction can discard a suffix. A definition that supplies one head and defers the tail can establish every finite prefix by induction on `n`. Its infinite total object does not have to be emitted before a prefix is available. Prefix position is part of this data contract, not a universal clock for unrelated computations.

A demanded head that depends immediately on the same head has no progress argument from this rule. An operation that filters an infinite object needs evidence that every requested output observation can be produced; structural resemblance to a stream constructor is insufficient.

### D.8.8 Unique solutions and convergent computation

The unique interpretation is justified by a proof that `Sol(G,K)` contains exactly one equivalence class under the declared equality. It need not be obtained by repeatedly evaluating each source definition. For a finite admitted carrier, complete enumeration supplies a reference check. An algebraic certificate or another sound procedure can establish uniqueness without enumeration.

The Banach contraction theorem supplies one sufficient existence and uniqueness argument. The stated hypotheses and approximation bounds have checked counterparts in Mathlib [FC-08]. Let `(D,d)` be a nonempty complete metric space, `F:D -> D`, and `0 <= k < 1`, with

```math
 d(F(x),F(y))\leq k\,d(x,y).
```

Then `F` has a unique fixed point `x_star`. For iterates beginning at an admitted `x_0`, the bounds

```math
 d(x_n,x_\star)\leq\frac{k^n}{1-k}d(x_1,x_0),
 \qquad
 d(x_n,x_\star)\leq\frac{d(x_n,F(x_n))}{1-k}
```

justify the corresponding approximation contracts. A certified result states its metric, error bound and target proposition. The exact fixed point is not replaced by the last iterate merely because successive machine numbers agree. Rounding and arithmetic error must be included when the implementation is not using exact operations.

For `F(x)=1-x` over the real numbers, the fixed point is uniquely `1/2`, but iteration from zero alternates between zero and one. Unique solvability does not justify that iteration.

For `F(x)=(x+2)/2` over the real numbers, the fixed point is `2`. From `x_0=0`, `x_n=2-2^(1-n)`. Every finite iterate differs from `2`, although the sequence converges. An exact symbolic result and a result within an explicit tolerance are different valid observation contracts.

Executable admission of each requested observation requires a realisation procedure and evidence in addition to existence and uniqueness of the interpretation.

### D.8.9 Source equations and interpretation certificates

An interpretation certificate is checked against the actual resolved source group. A declaration of a mathematical domain is not a certificate that an arbitrary body defines an endomap on it.

The source binding descriptor contains the complete declaration extent, originating module and dependency identities, generic and value binders, parameter and result descriptors, the alpha-normalised resolved bodies, explicit contracts, observation equations and the selected interpretation family. An internal identifier or digest can index this descriptor, but equality is defined by its content and established identity rules rather than by an unverified string supplied by a provider.

A certificate contains its target descriptor, the theorem instance used for interpretation, premise certificates, applicable assumptions and domains, result or observation claims, and exact provenance for trusted premises. The certificate can refer to another checked proof. A Boolean field such as `sound = true` has no admissibility meaning.

<a id="figure-fig-d89-interpretation-evidence"></a>

![Evidence connecting source matching with observations](figures/figure-D-2.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
%% fig-d89-interpretation-evidence
%% Source: D.8.2, D.8.3, D.8.8, D.8.9, D.8.9.1, D.8.9.2, D.8.9.4
flowchart TB
  source["Resolved source group G: complete content and selected K"]
  certificate["Interpretation certificate: target, theorem, premises, claims, provenance"]
  matching["K matches G: complete target correspondence"]
  soundness["K sound for G: theorem premises justified"]
  denotation["Sol(G,K): nonempty; one class under equiv_K"]
  realisation["Procedure, evidence and inputs for the requested observation"]
  observation["Requested executable observation"]
  source -->|actual source| matching
  certificate -->|target| matching
  certificate -->|theorem and premises| soundness
  matching -->|required jointly| denotation
  soundness -->|required jointly| denotation
  denotation -->|specified meaning| observation
  realisation -->|required| observation
```

</details>

**Figure D.2. Source, interpretation evidence and requested observations.** Source matching and checking the theorem’s required premises establish the basis for the admitted interpretation. A requested executable observation also needs its realisation procedure and evidence. Arrows show these semantic and evidential dependencies (D.8.2–D.8.3, D.8.8–D.8.9).

#### D.8.9.1 Matching source to a certificate

The matching judgement holds exactly when all of the following conditions hold:

1. Every declaration in the resolved recursive component occurs once in the certificate extent, and no declaration outside the declared joint extent is substituted for it.
2. Every reference in an equation resolves to the same origin as its source occurrence. Alpha renaming changes bound names but not imported, axis, type or relationship identities.
3. The source bodies elaborate to the recorded joint equations under the applicable operation meanings, typed substitutions and observation rules. Elaboration preserves guards, partiality, multiplicity and all explicit contracts.
4. The carrier describes the complete typed interpretations of those declarations. Each supplied mathematical map has the domain and codomain recorded in its theorem premises.
5. The selected equality preserves all observations promised by the source interfaces. A quotient cannot merge an observable nominal distinction.
6. Evidence used to validate the contract does not obtain its own authority from an unchecked result of this same group.

A structural mismatch is a certificate mismatch. An unestablished domain equality, operation interpretation or mathematical premise is unresolved. A reordering that preserves declaration origins and equations preserves this judgement. File order does not provide a selector for a joint interpretation.

Matching compares the complete target content. A fingerprint can locate a candidate certificate but is insufficient by itself. The target encoding distinguishes its constructors, including a sequence, a mathematical set, a rational value and a record whose fields happen to describe a rational. Reordering a set or a mapping's storage entries does not change its mathematical content; changing a sequence order or nominal origin can. Any equality beyond these declared structural rules requires the applicable equivalence argument.

The certificate's interpretation selector must equal the selector matched from source. Every asserted conclusion, including a partial denotation or productivity claim, is checked against the conclusion established by that theorem instance. A valid source fingerprint with a different result assertion is a mismatched certificate. Multiple premise records cannot be collapsed by first-match selection when they assert incompatible descriptor contents in the same scope.

#### D.8.9.2 Interpretation rules

After matching, the checker applies one of the following theorem interfaces. The named premises are part of the certificate target, not obligations silently delegated to the engine.

| Interpretation | Premises to check | Established conclusion |
|---|---|---|
| Well founded | Typed tagged call-instance domain; an admitted well founded relation; a total body functional on smaller results; descent for every demanded recursive dependency, including justified callback uses; callee preconditions and required subordinate completion | Unique result function under the stated argument assumptions; finite completion where the finite-demand premise holds |
| Least | Complete lattice; source-induced total endomap; monotonicity; correspondence between the endomap equations and the source group | The selected denotation is the least fixed point |
| Greatest | The same carrier, endomap and monotonicity premises | The selected denotation is the greatest fixed point |
| Partial | Pointed complete domain; the precise bottom and observation embedding; source-induced continuous functional; equation correspondence | The least partial denotation and its unfolding law; no automatic totality claim |
| Productive | Typed observation index domains; coherent restriction maps; a construction satisfying the source equations; progress for every required finite observation; observational uniqueness | The coherent object and completion of its promised finite observations |
| Unique | A witness of existence or an admitted existence theorem; uniqueness under the declared observation equality; exact correspondence with the source equations | One mathematical denotation; executable observations require their separate realisation claims |

A mixed interpretation uses an independently specified joint theorem with explicit selection. The checker never obtains it by processing separate least and greatest declarations in source order.

#### D.8.9.3 Proof checking rather than universal proof search

`K sound for G` means that the proof kernel in Appendix F verifies the theorem instance and every required premise for the matched group. A checker validates supplied derivations within its declared certificate profile and admitted rule vocabulary. It reports unsupported proof rules and unresolved premises under those boundaries. Proof discovery is a separate capability.

The original reference implementation checks source correspondence for affine rational simultaneous equations; finite inductive structural descent; finite monotone lattice endomaps supplied by a complete table or a checked constructor expression; identity functionals on a supplied flat partial domain; and guarded stream-prefix constructions under the supplied stream observation interface. Each fragment defines its target schema, accepted certificate shape, counterexample route and negative fixtures.

An affine certificate stores the coefficient system extracted from the source operations. Exact row reduction checks consistency, rank and the unique solution where one exists. A structural descent certificate identifies the matched constructor branch and the strict recursive subterm at each recursive call. An unchanged argument fails that certificate even though it is well typed. A finite lattice certificate covers every carrier element and every order comparison required by monotonicity. A productive prefix certificate identifies each recursive observation and its smaller requested prefix; the argument must establish that decrease wherever recursion occurs, including within a lambda.

**Native implementation, 14 November 2026.** The native implementation provides the following source matching, certificate checking and observation procedures under the existing theorem interfaces. See [source matching](../src/lib/pollyaxis/source-recursion.ts) and [interpretation certificates](../src/lib/pollyaxis/recursion-certificates.ts).

- **Exact rational equations.** Polynomial existence and uniqueness certificates retain every original divisor and its definedness conditions. The source extractor preserves the complete joint combinations of `Rational::divide` success and error branches. Existence is checked against the original conditional expression; exact polynomial identities establish the stated uniqueness conclusion. The implemented certificate rule covers its declared rational expression grammar. Further equation theories require their own admitted rules.
- **Finite interpretations.** Exact typed component carriers form a complete joint product. Source equations are checked at every declared input. Unique, least and greatest profiles check their respective fixed-point, order, lattice and monotonicity premises. An explicit opaque contract can select nested mixed least/greatest blocks. Each block covers its declared simultaneous component, and the selected tuple satisfies the original joint equations.
- **Well founded recursion.** Ranked functionals use fixed finite tuples of natural measures derived from integer affine forms, with checked lexicographic descent. A separate interface accepts an independently proved exact well founded relation and call-decrease theorem. Both routes require completion of the demanded body operations. Imported pure callbacks retain their exact admissibility and strict observation laws. Lazy structural-list evaluation and nominal list reconstruction preserve the demanded fields and declared constructor identities.
- **Partial meanings.** A compositional functional grammar over flat lifted result domains and continuous function spaces establishes continuity and the simultaneous least interpretation. Finite demand derivations realise its requested observations. Re-entering the same exact invocation on its active strict demand path can establish bottom under that argument. Changed arguments, unavailable observations, mechanism failures and resource limits retain their own outcomes.
- **Productive streams.** Total state-to-stream steps support computed heads, Boolean and Ordering cases, mutual successors and changing state. Prefix induction establishes completion and coherence of each requested finite observation. The finality premise binds the actual source carrier, constructor laws, recursive formation evidence and transitive type authorities to the canonical final stream. Further observation functors or unbounded head computations require their applicable progress and carrier rules.
- **Generic recurrence.** Rigid, alpha-normalised schemas retain the complete Type, Axis, Structure and higher-kind binder vector. Source substitution and theorem extraction commute for each admitted instantiation that preserves the symbolic recursive instance. Actual closed descriptors are formed and kind checked at observation. A changed recursive generic instance requires a separate transport theorem.
- **Approximation observations.** An explicit source or CLI request selects an independently established exact affine target with a checked contraction factor below one, the joint initial value, a maximum-coordinate metric, nonnegative rational tolerance, calculation limit and exact or fixed-grid arithmetic. A returned rational candidate carries its checked residual and rounding error bound. The ordinary entry conditions remain required, and subsequent exact observations retain the exact target meaning. Exhausted calculation or an unattainable grid tolerance remains unresolved.

Certificate reuse requires unchanged target meaning or an admitted transport argument. A source edit, changed provider interface, changed domain or changed nominal identity invalidates a stale match. A digest mismatch detects changed material; a matching digest is not a substitute for verifying the mathematical premises.

#### D.8.9.4 Soundness boundary

For each accepted reference fragment, the source matching procedure establishes its recorded equation system by structural induction over the supported syntax. The corresponding exact mathematical checker establishes the fragment theorem's premises. Applying the theorem gives the denotation or observation claim in D.8.9.2. The argument is relative to the explicitly supplied primitive interfaces and the proof kernel's rules.

These procedures establish certificate checking for the stated fragments. A further interpretation or source construct requires its own rule and preservation proof before a checker can accept it. Automatic certificate discovery is outside this claim.

The completed native correspondence argument of 16 November 2026 covers every applicable checked pure expression body. Structural induction handles the finite acyclic source grammar; each admitted recursive component uses its exact D.8.9 theorem. The result preserves value and completion, source and nominal identity, the complete D.4.4 observation-demand route family, live source conditions, required evidence origins and the pure effect boundary. Its premises include resolved source, the admitted primitive and evidence interfaces, matching interpretation certificates, executable observation rules and the inputs required by the requested observation. The demand-route completeness result is an explicit dependency. See [the preservation argument](#d444-preservation-argument) and the account of source demand in [K.8.1](#k81-native-implementation-and-verification-16-november-2026).

The same argument establishes a uniform conditional result for every kind-preserving admissible instantiation of the complete rigid binder vector. Capture-avoiding substitution commutes with source elaboration and demand formation at a fixed selected meaning, and preserves the exact joint recursive component. Changing a recursive generic argument requires an independently admitted transport theorem. A changed origin, selected operator meaning or interface revision invalidates the corresponding premise. The recorded proof is a mathematical and inspected implementation argument, supported by source execution and counterexample controls. See the [verification subjects](../research/implementation.md#iv-t).

## D.9 Recursion, changing dimensions and collective behaviour

Interpretation formation is static-required as a conditional schema: the selected family, source scope and necessary logical rules are established before executable admission. Argument-dependent premises are carried through the completed interface. The applicable language rule, not failure of a prover, determines when each concrete premise must be discharged.

A generic recursive family is checked uniformly over its admitted type, axis and structure arguments. A changed argument supplies its actual descriptor. A proof for one finite domain does not silently cover newly introduced coordinates. Existing evidence is reused or transferred only under Sections 9.3 and 15.3. Physical iteration indices, worklist positions and internal approximations do not become nominal domain identities.

A group referring to a live relationship uses that relationship's explicit observation or change contract. Pure recursion does not turn live observation into an untracked read. A collective transformation that changes a domain and its values is assessed as one complete change. Recursive calculation can prepare or establish that relation without publishing its private intermediate approximations.

This appendix defines recursive pure functions and fixed points of mathematical equations. The recursive family of permitted collective outcomes follows Sections 15.4–15.7, including its collective transitions and contracts for continuing behaviour.

## D.10 Worked derivations

### D.10.1 A guarded text operation

Assume an admitted sequence interface with a total Boolean `isEmpty`, a head operation requiring `Nonempty`, and a theorem connecting the false Boolean result to nonemptiness.

```pollyaxis
fn firstOr[T](values: Sequence::<T>, fallback: T) -> T
    requires { }
    = if (Sequences::isEmpty(values)) {
        fallback
    } else {
        Sequences::first(values)
    }
```

The generated invocation requirement of `first` is guarded by `isEmpty(values)=false`. The interface theorem discharges that guarded condition. The body requires no nonempty assumption from the caller, so the empty complete clause is sufficient. Without the theorem, the residual implication remains unresolved or is retained by an inferred or partial contract. The spelling `isEmpty` alone does not discharge it.

### D.10.2 A record changing its element representation

Assume nominal record `Message` has accessible fields `text:Text` and `urgent:Boolean`. A pure `render` that uses only total text and Boolean operations requires neither a numeric capability nor a fixed dimensional count. Mapping it over `Dimensions::Values::<S,Message>` produces `Dimensions::Values::<S,Text>` under the pointwise contract. If rendering requires a text property `P`, the generated condition is

```math
 \forall q\in\mathsf{domain}(\mathsf{spaceOf}(v)).\ P(v(q).text).
```

The condition ranges over the complete current joint domain, with no substitution of coordinate samples, rectangular envelopes or earlier domains.

### D.10.3 Higher-order requirements

For `apply(f,x)=f(x)` with a plain callable descriptor, the residual requirement is `Use(f,x)`. Supplying a callable with requirement `Nonempty(x)` retains that condition. A complete descriptor promising `Nonempty(x)` accepts it because the expected condition entails the actual condition. A descriptor promising no conditions cannot accept that callable unless another admitted fact covers nonemptiness for its whole admitted argument domain.

For an actual callable requiring `Positive(x)` and an expected view requiring `Nonzero(x)`, the counterexample `x=-1` shows that the view is insufficient. Reversing those requirements is safe for this condition because positive implies nonzero. Result and other interface compatibility still require their own checks.

### D.10.4 Mutual recursion on non-numeric data

Assume an admitted finite `List::<Text>` with empty and cons constructors and terminating structural observations. Two functions can alternate while discarding one leading element on each mutual call. The tagged call instance is `(function, list)`, and its measure is the finite list length. Every mutual edge decreases that measure, independently of the source order of the declarations. The base case supplies the declared result directly. Well founded induction proves completion and uniqueness for every finite list.

The argument requires the established finite inductive interpretation of `List`. Recursive type formation remains governed by the type rules.

### D.10.5 Simultaneous equations rather than sequential assignments

Over exact rational values, consider

```math
 x=(y+2)/2,\qquad y=(x+4)/2.
```

Substitution gives `3x=8`, so `x=8/3` and `y=10/3`. The linear coefficient matrix has nonzero determinant `3/4`, establishing uniqueness. Both equations are satisfied by one interpretation. Reordering them preserves it. Neither a source assignment order nor an initial numerical guess belongs to that denotation.

### D.10.6 Distinct fixed-point choices

Let `D` be the powerset of `{red,blue}` ordered by inclusion. For `F(X)=X`, every subset is a fixed point. `least` selects the empty set, `greatest` selects the whole set, and `unique` rejects a claim of a single solution. For `F(X)=X union {red}`, the least point is `{red}` while the greatest remains `{red,blue}`.

The monotonicity and lattice obligations are established on this complete finite domain. The same notation over a different order requires the appropriate new evidence.

<a id="figure-fig-d106-fixed-point-choices"></a>

![Least and greatest fixed points of two maps on a finite powerset](figures/figure-D-3.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
%% fig-d106-fixed-point-choices
%% Source: D.10.6, D.8.5
flowchart BT
  subgraph identity["F(X)=X"]
    direction BT
    a_empty["∅; least; fixed"]
    a_red["{red}; fixed"]
    a_blue["{blue}; fixed"]
    a_both["{red,blue}; greatest; fixed"]
    a_empty --- a_red
    a_empty --- a_blue
    a_red --- a_both
    a_blue --- a_both
  end
  subgraph add_red["F(X)=X ∪ {red}"]
    direction BT
    b_empty["∅"]
    b_red["{red}; least"]
    b_blue["{blue}"]
    b_both["{red,blue}; greatest"]
    b_empty --- b_red
    b_empty --- b_blue
    b_red --- b_both
    b_blue --- b_both
  end
%% Lines denote inclusion upwards. The first map has no unique solution.
```

</details>

**Figure D.3. Fixed-point choices in the stated finite lattice.** The two panels use the powerset of `{red,blue}`, ordered by inclusion. Lines show inclusion upward. For `F(X)=X`, every subset is fixed, with the empty set selected by `least` and the whole set by `greatest`. For `F(X)=X union {red}`, `least` selects `{red}` and `greatest` selects `{red,blue}` (D.10.6).

### D.10.7 Cyclic evidence and predicate meaning

In the finite positive justification account, rules `A implies B` and `B implies A` with no admitted root establish neither conclusion. A recursive *definition* of a proposition using an explicitly admitted greatest-fixed-point interpretation is a different construction. Its denotation follows the fixed-point rule and its premises, not a circular assertion offered as an ordinary proof. The two situations must not share an unqualified true flag.

### D.10.8 Preserving a collective condition

For starting values `(4,6)` and proposed values `(7,3)` under `x+y=10`, the complete endpoint condition holds while either isolated partial change violates it. A contract used to establish the complete change retains that joint condition. Neither requirement propagation nor recursive solver work turns the isolated changes into separately published semantic states. An engine's finite search is not the change's language meaning.

### D.10.9 Complete source fixtures for recursive interpretations

The following source uses explicitly supplied fixture interfaces. `Fixture::TextList` is an inductive finite list with constructors `Empty()` and `Item(value:Text, rest:TextList)`. `finiteTextTailDescent` supplies the tagged call-instance domain and strict tail-length relation described in D.10.4. Its formation is checked against both bodies.

```pollyaxis
module TextRecursion {
    import Recursion
    from Fixture import { Text, TextList, finiteTextTailDescent }
    export { first, second }

    recursive (Recursion::wellFounded(finiteTextTailDescent)) {
        fn first(values: TextList) -> Text requires { } =
            match (values) {
                case TextList::Empty() -> "done";
                case TextList::Item(value, rest) -> second(rest);
            }
        fn second(values: TextList) -> Text requires { } =
            match (values) {
                case TextList::Empty() -> "done";
                case TextList::Item(value, rest) -> first(rest);
            }
    }
}
```

Both empty complete contracts are sufficient because the supplied list formation and descent contract cover every finite input. Each nonempty branch invokes the other function on its strict tail. Replacing `rest` with `values` removes that descent and is not accepted by the supplied certificate.

For the rational example, the supplied `Rational` domain has exact total operations `add` and `half` and admitted constants `two` and `four`. `rationalPairDomain` interprets the two value declarations jointly, with ordinary rational equality.

```pollyaxis
module RationalRecursion {
    import Recursion
    from Fixture import { Rational, add, half, two, four, rationalPairDomain }
    export { left, right }

    recursive (Recursion::unique(rationalPairDomain)) {
        let left: Rational = half(add(right, two))
        let right: Rational = half(add(left, four))
    }
}
```

The unique solution is the pair in D.10.5. The descriptor supplies a domain, not a result assertion. The exact algebraic argument establishes the interpretation before either exported value is reported.

The next fixture supplies a flat partial function domain over text and does not promise a returned text value.

```pollyaxis
module PartialText {
    import Recursion
    from Fixture import { Text, partialTextFunctionDomain }
    export { repeat }

    recursive (Recursion::partial(partialTextFunctionDomain)) {
        fn repeat(value: Text) -> Text = repeat(value)
    }
}
```

Its least partial interpretation is bottom on every argument. The definition's interpretation is established; completion of an invocation is not. This distinction is represented in its exported recursion contract.

For a productive fixture, `Streams::cons` accepts a head and a pure zero-argument tail callable. Its admitted observation contract returns the head without invoking the tail, and invokes that callable only for a requested tail observation. `textStreamObservations` supplies finite text-prefix observations and their coherent restrictions.

```pollyaxis
module ProductiveText {
    import Recursion
    import Streams
    from Fixture import { Text, Stream, textStreamObservations }
    export { repeat }

    recursive (Recursion::productive(textStreamObservations)) {
        fn repeat(value: Text) -> Stream::<Text> =
            Streams::cons(
                value,
                lambda () -> Stream::<Text> { repeat(value) }
            )
    }
}
```

Each requested finite prefix follows by induction on its length using the supplied observation contract and decreasing remaining observation. The contract requires the head to be available before the entire tail is forced.

## D.11 Acceptance cases and proof boundaries

The cases below are the test oracles for the adopted clauses. They are stated independently of an implementation's algorithm.

| Area | Required cases |
|---|---|
| Clause grammar | Omitted, complete, partial and both empty forms; comments and strings containing markers; nested lambda and callable clauses; malformed markers and missing terminators. |
| Scope | Generic and value binders; alpha renaming; captured names; inaccessible body locals; duplicate named callable parameters. |
| Formation | Reordered formation prerequisites; partial inference of a missing formation condition; an unsupported formation cycle; independently justified simultaneous formation. |
| Contract sufficiency | The `P/Q` cases in D.5; an admitted implication; a genuine counterexample; incomplete proof kept unresolved; explicit domain restrictions retained. |
| Guarded use | Selected and unselected branches; constructor tags; missing Boolean-to-proposition connection; complete quantified domains. |
| Higher-order use | Latent requirements survive argument passing and closure return; safe and unsafe contract views; no requirement erasure by aliasing. |
| Recursive requirements | Rooted and rootless cycles; propagation of base conditions; source permutation; distinct requirement propagation and programme fixed points. |
| Fixed points | Zero, one and multiple exact solutions; least versus greatest; a nonmonotone map; finite termination; insufficient evidence on infinite carriers. |
| Term recursion | Structural and mutual descent over text data; invalid descent; nonterminating subordinate operations; explicit partial recursion. |
| Productivity | Every requested finite prefix; immediate observation self-dependence; coherent restrictions; no global termination demand. |
| Convergence | Exact fixed point versus finite iterate; certified tolerance; noncontractive iteration; failure to prove convergence distinct from divergence. |
| Dimensions and identity | Extended domains; repeated nominal axes; unchanged unrelated facts; stale domain evidence; whole collective change. |
| Exports | Complete semantic interface survives alias/re-export; private name leak; compatible abstraction; changed inferred condition is visible. |

The finite reference implementation exercises the stated grammar, declared Boolean atom assignments, finite lattices, typed fixtures and exact rational examples. Its Boolean entailment completeness applies to those declared assignments. Full engine conformance requires verification against the applicable type, evidence, effect and recursion contracts using their actual implementations.


## D.12 Research references

The following sources establish the identified precedents and mathematical results. Pollyaxis defines its own source forms, integration rules and requirement calculus; conformance is assessed against those definitions.

**[FC-01]** Marlow, S. (ed.) (2010). *Haskell 2010 Language Report*, Section 4.4.1, “Type Signatures”. The declared-versus-inferred interface rule and the examples of insufficient constraints. https://www.haskell.org/onlinereport/haskell2010/haskellch4.html

**[FC-02]** GHC contributors. *GHC User’s Guide*, Section 6.11.7.1.3, “Extra-Constraints Wildcard”. One explicit final wildcard permits extra inferred constraints. Its source syntax and restrictions are GHC’s own. https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/partial_type_signatures.html

**[FC-03]** Jones, M. P. (1992). “A theory of qualified types”. *ESOP ’92*, LNCS 582. Author publication record and revised author manuscript. The predicate/evidence separation and parameterised entailment account are used, not a claim of unrestricted inference. https://web.cecs.pdx.edu/~mpj/pubs/esop92.html ; https://web.cecs.pdx.edu/~mpj/pubs/rev-qual-types.pdf

**[FC-04]** Lean contributors. *The Lean Language Reference*, Section 7.6.3, “Well-Founded Recursion”, especially the relation and per-call descent obligations. https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/

**[FC-05]** Mathlib contributors. *Mathlib.Order.FixedPoints*, `OrderHom.lfp`, `OrderHom.gfp`, their fixed-point and extremality theorems, and `fixedPoints.completeLattice`. The classical result is attributed to Knaster and Tarski. https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/FixedPoints.html

**[FC-06]** Regensburger, F., Telfer, A., Huffman, B. and Isabelle contributors. *Isabelle/HOLCF, Theory Fixrec*, “Least fixed point operator”, `fix_def2`, `fix_eq` and `fix_least`. This is a formalisation of Kleene’s theorem for continuous functions on pointed omega complete partial orders. The directed-complete domain premise in D.8.6 suffices for the displayed omega-chain construction. https://isabelle.in.tum.de/library/HOL/HOLCF/Fixrec.html

**[FC-07]** Agda contributors. *Agda Language Reference*, “Coinduction”, particularly coinductive records, `repeat`, and the constructor guardedness counterexample. https://agda.readthedocs.io/en/latest/language/coinduction.html

**[FC-08]** Mathlib contributors. *Mathlib.Topology.MetricSpace.Contracting*, `ContractingWith.fixedPoint`, `fixedPoint_unique`, `dist_le_of_fixedPoint`, `apriori_dist_iterate_fixedPoint_le` and `aposteriori_dist_iterate_fixedPoint_le`. Banach’s theorem and error estimates under their stated metric hypotheses. https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/Contracting.html


# Appendix E: Operator declarations and resolution

*Normative operator rules for U-09, adopted 1 November 2026. Section 8 remains authoritative for the established operator principles.*

## E.1 Declarations, names and glyphs

An operator declaration establishes an ordinary declaration identity, a source glyph and fixity, a grouping contract, an applicability condition, an invocation contract and a defining body. Its ordinary name can be imported, passed as a callable or called through qualification. Activating its glyph is a separate import operation.

```pollyaxis
group Sum associativity left
group Product associativity left
precedence Product above Sum

operator infix "+" as add[A, B, R](left: A, right: B) -> R
    group Sum
    applies { Arithmetic::AdditionMeaning::<A, B, R>(); }
    requires { ...; }
    = Arithmetic::add(left, right)
```

The example assumes explicitly supplied `Arithmetic` interfaces. `AdditionMeaning` identifies the applicability of that operation's mathematical meaning. It is not an invocation precondition used to select whichever operation happens to succeed.

The glyph is written as a text literal in a declaration so that it can be checked before the operator is active. Its decoded contents must be exactly one permitted nonstructural operator spelling under Section 3.2. It is compared after NFC normalisation. A declaration cannot claim a comment delimiter, a structural token or a reserved logical keyword.

`prefix`, `infix` and `postfix` require one, two and one explicit value parameters respectively. The named callable keeps that arity. No implicit operand, receiver, sectioning or partial application is created. A result descriptor can differ from the operand descriptors. Generic parameters and requirements follow Sections 12–13 and Appendix D.

The `applies` block states the operator's applicability conditions. An omitted block denotes true after signature formation. Its conditions use the same proposition formation discipline as written requirements. They do not have a partial-inference marker: selecting a meaning must not depend on a hidden applicability condition discovered only after selection. Conditional generic applicability can remain explicit under Section 8.4. The `requires` block supplies the already selected invocation contract and has the three modes defined in Appendix D.

The operator body must satisfy the pure callable rules. Observable operations use their ordinary operation interfaces and effect contracts.

## E.2 Grouping declarations

A group declaration introduces a grouping identity with one syntactic association: `left`, `right` or `none`. This association determines the parse of repeated infix uses in that group. It establishes no algebraic associativity of the underlying operation.

`precedence A above B` means an unparenthesised occurrence in group `A` binds more tightly than an adjacent relevant occurrence in group `B`. Group identities and edges form a finite directed graph in the resolved programme. The transitive closure supplies the declared strict partial order. An edge from a group to itself, or a directed cycle, is an invalid grouping declaration. Grouping is determined by these relations between named groups.

Two independent grouping declarations with the same display name retain their declaration identities. Imports preserve the origin. A grouping interface exposes the identities and edges needed to interpret an exported operator. A private display name need not become a client binding, but the grouping information used by the operator cannot disappear.

Parentheses delimit a complete operand and override surrounding grouping decisions. For two unparenthesised infix occurrences at the same relevant depth:

| Relation | Grouping |
|---|---|
| Left operator's group is above the right operator's group | Group the left application more tightly. |
| Right group is above the left group | Group the right application more tightly. |
| Same group, both compatible with `left` | Group to the left. |
| Same group, both compatible with `right` | Group to the right. |
| Same group with `none`, or incompatible association declarations | Require parentheses. |
| No order relation between distinct groups | Require parentheses. |

Prefix and postfix uses also have declared groups. Their relation to adjacent uses follows the same partial order. Calls, indexes, fields and generic application retain their fixed syntactic attachment under Section 11; a custom operator cannot split an already formed postfix expression.

The logical grouping rules in Section 10 remain fixed. A custom group has no inferred relation to `not`, `and`, `or` or `implies`. Mixed expressions require explicit parentheses unless a declared grouping relation is admitted by the integrated rule. The adopted form permits relations to the public grouping identities `Logic::Not`, `Logic::And` and `Logic::Or`; it provides no declaration that weakens the special implication-parenthesis rule.

## E.3 Imports and qualification

An ordinary import of `M::add` exposes its callable identity without activating `+`. The explicit import

```pollyaxis
from Arithmetic import { operator add }
```

activates the declared glyph and also supplies the named operator reference. `as` changes the ordinary local name, not the glyph. The declaration's grouping and applicability metadata accompany the import. A namespace import alone does not activate every exported glyph.

A qualified symbolic occurrence has the source form `M::(+)`. For example, `a M::(+) b` restricts the candidate set to exported infix declarations with that glyph in the explicitly resolved module `M`. A qualified glyph does not select between different exported meanings within that set. `M::add(a,b)` identifies the particular named declaration. Both forms retain applicability and invocation obligations.

The module path is resolved using Section 4.4. A lexical binding of its first segment is respected. A name that is not a namespace is diagnosed rather than bypassed by a global search. Re-export preserves origin, visibility and grouping. An ordinary name collision is not resolved by examining operand types.

## E.4 Grammar

```ebnf
group-declaration ::= "group", IDENT, "associativity", association ;
association ::= "left" | "right" | "none" ;
precedence-declaration ::= "precedence", reference-name,
                           "above", reference-name ;
operator-declaration ::= "operator", fixity, TEXT, "as", IDENT,
                         [ generic-parameters ],
                         "(", [ parameters ], ")", "->", result-descriptor,
                         "group", reference-name, [ applicability-clause ],
                         [ obligation-clause ], "=", expression ;
fixity ::= "prefix" | "infix" | "postfix" ;
applicability-clause ::= "applies", "{", { expression, ";" }, "}" ;
qualified-symbol ::= reference-name, "::", "(", SYMBOL, ")" ;
operator ::= SYMBOL | qualified-symbol
           | "not" | "and" | "or" | "implies" ;
import-entry ::= reference-name, [ "as", IDENT ]
               | "operator", reference-name, [ "as", IDENT ] ;
```

The three declaration forms are module items. Their metadata is collected before operator grouping is resolved. A `qualified-symbol` is one operator occurrence in the source grammar; its internal parentheses delimit its spelling rather than an operand. Parenthesised ordinary expressions retain their existing role.

## E.5 Syntactic validation procedure

The parser retains an operator chain and the original token spans. Syntactic resolution uses only visible fixity and grouping interfaces. It does not inspect operand types, runtime values, proof-search success or invocation preconditions.

For a finite chain, form the candidate syntax trees consistent with the possible prefix, infix and postfix roles, the fixed postfix operands, explicit parentheses and the declared grouping constraints. Validate every adjacent unparenthesised operator relation. Quotient duplicate derivations of the same syntax tree. Exactly one remaining tree establishes grouping. No tree means invalid grouping. Several distinct trees mean syntactic ambiguity. The diagnostic identifies the conflicting positions and missing or incompatible relation.

A parser can use chart parsing, precedence-aware parsing or another procedure proved to return the same surviving tree set. Exhaustive tree enumeration provides the finite reference oracle. Uniqueness must hold across all permitted fixity interpretations.

Permuting declarations or import lists does not change the set of visible grouping interfaces, their reachability relation or the surviving syntax trees. That gives a direct permutation test. Reordering operands or changing explicit parentheses is a different programme and is not covered by this invariant.

## E.6 Semantic selection

For a resolved operator occurrence, collect the visible declaration origins allowed by its qualification. Instantiate each candidate only through the established local generic rules. A candidate is excluded only by established incompatibility or false applicability. A candidate with unresolved applicability remains possible.

Let `V` be the surviving candidate set, retaining each candidate's evidence status. Let `d ~ e` mean that an admissible equivalence certificate establishes that `d` and `e` supply the same meaning on this occurrence's admitted domain. Unknown equivalence does not merge candidates.

Selection requires one equivalence class in `V`, together with an applicable representative or the conditional generic case allowed by Section 8.4. If one candidate remains conditionally applicable inside a generic definition, its exact applicability obligation propagates. At a concrete use, the applicable condition must be discharged. Two non-equivalent possible candidates are ambiguous even when only one has established applicability.

Evidence records reached through aliases of one declaration are combined by origin and exact applicability scope before the viable set is formed. An unresolved record contributes no contrary proof to an established record. Established applicability and established inapplicability for that same judgement produce a contradiction diagnostic. Established inapplicability together with an unresolved duplicate excludes the origin. The order of those records has no semantic role. Evidence from different domains or assumption contexts is not combined as if its scopes matched.

Invocation preconditions are checked for the selected meaning. They neither remove competing meanings during selection nor authorise reselection after failure. Expected result information can constrain the candidate's own generic arguments where Section 13 permits, but it cannot select an operator declaration.

## E.7 Equivalence and overlapping declarations

Two independently declared operators can intentionally overlap. The language permits overlap, retains both origins and requires explicit selection or an equivalence proof where the overlap is used. It does not reject an entire module merely because two applicability regions could intersect.

For pure operators, a sufficient equivalence certificate establishes, over the admitted overlap domain, equal applicability, equal caller and observation conditions, equivalent result descriptions, equal result observations, and preservation of observable nominal identities and multiplicity. Equality of a few outputs is not such a certificate. Equal result values with different divergence or argument-demand behaviour are not sufficient.

An equivalence certificate can instead use the general contextual criterion of Section 15.4. The certificate states its domain, assumptions and configuration dependence. It is reconsidered when those change. Source aliases of one origin need no new mathematical equivalence proof because they are references to one declaration.

Syntactic grouping compatibility and semantic equivalence are distinct. Proving two operations extensionally equal does not repair an ambiguous parse with conflicting group declarations.

## E.8 Proof obligations and acceptance cases

The finite syntactic procedure is sound because every admitted tree is checked against every local grouping constraint, and complete because it considers every fixity-compatible tree before eliminating invalid ones. Its result is independent of declaration order because the inputs are origin sets and a relation closure. A more efficient parser must establish correspondence with that oracle.

Selection soundness depends on the applicability and equivalence certificate rules. The procedure records every surviving possible origin, and a completed proof of uniqueness excludes or equates every competitor.

An operator body is checked in its declaring scope under the pure callable and source formation rules. Proof applications retain the originating proof declaration, its type context and their exact instantiated obligations, including when reached through local functions, aliases or returned callables.

For a recursive group within an operator body, the interpretation certificate covers the complete declared recursive extent. Each source `check` item requires separate justification under Appendix F. Recursive observations must satisfy the interpretation and demand contracts of Appendix D. These checks introduce no execution order among independently admissible contributions under Section 15.

Required tests include reuse of one glyph for prefix and infix operators, postfix ambiguity, incomparable groups, precedence cycles, conflicting association, qualified symbols, ordinary import without activation, explicit activation, aliases of one origin, duplicate names, coexisting established and unresolved candidates, failed invocation without reselection, safe equivalence and false equivalence inferred from outputs alone. Declaration and import permutations preserve every semantic outcome.

Haskell's fixity declarations and Swift's declared precedence groups provide language precedents [FP-01, FP-02]. Pollyaxis defines its own partial-order grouping procedure, equivalence criterion and selection judgements, with selection independent of source order.

# Appendix F: Proofs, evidence and runtime obligations

*Normative rules for U-10, U-11 and U-30, adopted 1 November 2026. Section 9's evidence distinctions and finite positive reference account remain in force.*

## F.1 Propositions, certificates and evidence contexts

A proposition is a formed mathematical statement. A certificate is a finite object offered in support of a judgement about that statement. A checked certificate becomes usable evidence only in the scope and assumption context for which its conclusion and rule are applicable.

Let a proposition descriptor contain its logical interpretation, bound variables and domains, resolved declaration identities and configuration references. Equality of printed text is insufficient for equality of descriptors. Alpha-equivalent bound variables can denote the same statement when the domains and all free references agree. Nominal identity is compared by its admitted identity rule.

An evidence context contains independently admitted roots, derived certificates, explicit conditional assumptions and the rule interfaces permitted for that context. Rule and predicate references are resolved through the ordinary lexical and module bindings before authority is checked. An alias of an unadmitted module cannot acquire authority merely by using an admitted module's display name. A derivation's trust basis is the set of external premises on which it actually depends. Unused imported declarations do not enter that set. A certificate's dependencies are conjunctive within one inference and alternative between separately sufficient derivations.

The checking judgement is

```math
 \Gamma;\Delta;A;E\vdash c:P\ [T],
```

where `A` is the set of named conditional assumptions, `c` the certificate, `P` its exact conclusion and `T` the retained external trust dependencies. The judgement establishes a checked derivation of `P` relative to those assumptions and admitted rules.

## F.2 Proof declarations

A proof declaration defines a parameterised certificate. Its `assumes` clauses are named conditional premises, not newly established facts. A proof with remaining assumptions exports a conditional result. It becomes evidence for a particular conclusion only after its arguments and assumptions have been instantiated and justified.

```pollyaxis
proof bothReady[T](value: T)
    assumes { left: P(value); right: Q(value); }
    proves (P(value) and Q(value))
{
    evidence joined: (P(value) and Q(value))
        by Logic::andIntroduction(left, right);
    conclude joined;
}
```

The example assumes formed predicates and the admitted conjunction rule. Proof-step names are collected before lookup. Each `evidence` item declares a conclusion and a rule application with explicitly referenced premises. Source order does not establish a premise. For the ordinary finite derivation fragment, the dependency graph must have a grounded acyclic derivation to each used step. A separate induction or coinduction rule can validate a cyclic presentation only with its own soundness conditions.

A proof body has one `conclude` reference. The referenced conclusion must equal the declaration's `proves` statement under the applicable statement equality. Every declared assumption, conclusion and evidence-step proposition must be well formed and Boolean in the proof declaration's type and lexical scope, even when the proof is unused. Unused steps must pass syntax, binding and formation checks but contribute nothing to the conclusion's trust basis. Logical validity alone does not establish that predicate applications are well formed.

```ebnf
proof-declaration ::= "proof", IDENT, [ generic-parameters ],
                      "(", [ parameters ], ")", [ proof-assumptions ],
                      "proves", expression, "{", { evidence-step },
                      "conclude", reference-name, ";", "}" ;
proof-assumptions ::= "assumes", "{", { proof-assumption }, "}" ;
proof-assumption ::= IDENT, ":", expression, ";" ;
evidence-step ::= "evidence", IDENT, ":", expression,
                  "by", proof-application, ";" ;
proof-application ::= reference-name, [ generic-suffix ],
                      "(", [ expression-list ], ")" ;
check-item ::= "check", expression, [ "by", proof-application ] ;
external-evidence-declaration ::= "external", "evidence", IDENT,
                      [ generic-parameters ], "(", [ parameters ], ")",
                      [ proof-assumptions ], "proves", expression,
                      "=", TEXT ;
```

Proof declarations are module or pure local items. External evidence declarations are module items. The direct body of a recursive term group excludes both forms, preserving the requirement for independent proof authority. A checked proof declaration also serves as a derived inference rule, with its assumptions as premises and its conclusion as the result.

A declaration-wide pass checks the names, scopes, formula shapes, rule arities, premise references and inference validity of every evidence item, including unused items. Semantic derivation of the published conclusion retains only the premises actually used. Its result states the remaining assumption names and their exact statements, as well as the used external trust roots. An established derivation under assumption `P` is a conditional proof, not an unconditional proof of `P`.

The declared assumption schema and the assumptions actually used by a derivation are distinct fields. A proof declaration retains its written premise interface even when its particular conclusion has a derivation that uses fewer premises. Publishing the smaller interface requires a separately checked proof view. The same distinction is retained in the K.5.1 envelope.

A proof application argument preserves its source syntax. A rule requiring an evidence reference cannot accept `not a` by discarding `not` and treating the remainder as reference `a`. An expression-valued certificate argument requires a separately defined rule and type; unsupported argument forms are reported as such.

## F.3 Primitive rules and derived rules

A rule interface specifies the kinds and domains of its parameters, the exact premise schemas, conclusion schema, side conditions, logical interpretation and checker identity. A rule is available either from the fixed kernel theory or from a previously checked derivation. A user declaration named `sound`, `axiom` or `theorem` does not create another primitive rule.

The classical proposition kernel contains the following rule families. Each application checks formation and capture-avoiding substitution before checking the logical step.

| Rule | Required premises and side conditions | Conclusion |
|---|---|---|
| Assumption | The exact named statement occurs in the current conditional assumption context | That statement, retaining its assumption dependency |
| Conjunction introduction | Certificates of `P` and `Q` in compatible contexts | `P and Q` |
| Conjunction elimination | A certificate of `P and Q` and an explicit selected side | The selected conjunct |
| Implication introduction | A checked derivation of `Q` under a fresh conditional assumption `P` | `P implies Q`, discharging that assumption |
| Implication elimination | Certificates of `P implies Q` and `P` | `Q` |
| Disjunction introduction | A certificate of one specified disjunct | The specified disjunction |
| Disjunction elimination | A certificate of `P or Q` and compatible derivations of the same `R` from each named alternative | `R`, discharging the two alternative assumptions |
| Negation introduction | A checked derivation of contradiction under a fresh conditional assumption `P` | `not P`, discharging that assumption |
| Universal introduction | A derivation for an arbitrary fresh variable in its formed domain; the variable is absent from undischarged assumptions except its domain conditions | The universal statement over that exact domain |
| Universal elimination | A universal certificate and a well typed witness with admitted domain membership | The instantiated body |
| Existential introduction | A well typed witness, admitted membership and a certificate of the instantiated body | The existential statement |
| Existential elimination | An existential certificate and a derivation with a fresh witness whose identity does not escape | The witness-independent conclusion |
| Equality rules | Reflexivity, symmetry, transitivity or congruence under the relevant declared equality and its substitution law | The exact resulting equality or substitution conclusion |
| Finite Boolean decision | Complete enumeration of a declared finite Boolean formula and all admitted theory assumptions, with a checked model interpretation | Validity, a countermodel or an inconsistent assumption context for that finite fragment |
| Exact rational arithmetic | Normalised rational expressions and a checked algebraic identity or inequality procedure | The exact arithmetic conclusion |
| Finite domain coverage | Evidence that the inspected elements are the complete domain, plus every required instance or an admitted witness | The corresponding quantified conclusion |

A primitive classical contradiction rule is not a way to use known contradictory external evidence to prove arbitrary claims. Contradictory applicable roots are diagnosed and cannot supply an ordinary derivation. A temporary assumption discharged in a valid negation or classical proof has a different role from a context that claims both a statement and its negation as established facts. Other admitted logics use their own rule interfaces and cannot borrow classical elimination rules without a translation theorem.

For nominal identity, the equality rule must be an identity-producing rule authorised by the nominal system. Equal dimensions, isomorphic structures and equal current values do not satisfy it automatically.

## F.4 Trusted premises and provider authority

An `external evidence` declaration names a provider entry and its expected proposition schema. The resolved execution or checking environment separately specifies which provider roots it permits, their exact versions or digests and their scope. The source declaration requests that authority; it does not grant it.

A provider can return a certificate checked by an admitted kernel rule, in which case the proof depends on that rule and its genuine premises. Alternatively, the environment can expressly admit a trusted premise. The exported evidence retains that trust dependency. An interface cannot erase it by wrapping the premise in a derived proof.

The trust manifest distinguishes logical axioms, mathematical library theorems already checked, external observations with measurement contracts and implementation claims such as provider purity. They have different propositions and applicability conditions. Accepting one supplies no authority for the others.

For a consumer policy with admitted root set `T_allowed`, a proof requiring `T_used` is usable only when every used root is admitted in the required scope. The subset check covers the proof's actual dependencies. Unsupported roots produce a trust-boundary diagnostic.

External observations can establish facts only through their declared observation contract. The contract states the measured object, representation, domain, uncertainty or exactness, and validity conditions. A sampled value cannot become a universal mathematical premise by changing its label.

## F.5 Evidence exports and substitution

An exported proof interface identifies its declaration origin, generic and value parameters, exact assumption and conclusion schemas, admitted logic and rule identifiers, trust roots, applicability conditions and provenance. Its parameter and result descriptions retain nominal and alias identities from the declaring module. At each use, the interface types are formed in their declaration scope and the actual arguments in the caller scope. A matching display name in the caller does not change the proof origin or parameter types. A proof implementation may remain hidden when a public certificate or independently checked theorem interface establishes its conclusion. Importing a predicate definition alone establishes no instance.

Instantiation substitutes actual generic and value arguments without changing free nominal references. Each assumed premise becomes an obligation for the use. A proof under a private type or predicate must expose a meaningful abstraction or a public theorem view. A client cannot be asked to prove an inaccessible private statement with no admitted public meaning.

A wrapper can expose a weaker conclusion through a checked implication. It can require stronger premises explicitly. Neither operation erases the original roots needed by the resulting derivation. Re-export retains the originating proof and permitted view.

## F.6 Static and runtime checking positions

The classification belongs to the language rule generating an obligation. A source annotation changes neither the classification nor its protected use.

<a id="figure-appendix-obligation-boundaries"></a>

![Which obligations can reach execution](figures/figure-F-1.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart TB
    rule["Obligation classification by its language rule"]
    static["Static-required"]
    runtime["Runtime-checkable"]
    static_discharged["Discharged before crossing the execution boundary"]
    static_unresolved["Unresolved: cannot cross the execution boundary"]
    runtime_discharged["Discharged under its rule before the protected use"]
    runtime_unresolved["Unresolved: protected use cannot take effect"]
    rule -->|classifies as| static
    rule -->|classifies as| runtime
    static -->|established| static_discharged
    static -->|unresolved| static_unresolved
    runtime -->|established| runtime_discharged
    runtime -->|unresolved| runtime_unresolved
```

</details>

**Figure F.1. Obligation discharge boundaries.** The generating language rule fixes an obligation's classification and protected use. Static-required obligations must be discharged before crossing the execution boundary; runtime-checkable obligations may cross unresolved only as their rule permits and must be discharged before the protected use. For `g implies P`, sufficient discharge is applicable proof that `g` is inactive or applicable evidence for `P` where `g` is active. Failure to prove `g` does not establish inactivity, and an inactive guard does not repair an unrelated schema defect. The figure shows established and unresolved evidence; the other outcomes retain F.7's diagnostic distinctions (Sections 15.3–15.3.1; F.6–F.7).

| Position | Classification and boundary |
|---|---|
| Lexing, parsing, name resolution and unique syntactic grouping | Static-required. No runtime value repairs invalid source. |
| Signature kinding, type formation, purity and accessible representation | Static-required as schema judgements. |
| Operator meaning and unique generic interpretation | Static-required as interpretation judgements, with the adopted conditional generic applicability case retained. |
| Function contract formation and sufficiency | Static-required conditional schema. Concrete caller premises retain their own classification. |
| Recursive interpretation family, source matching and applicable theorem rule | Static-required schema. Argument-specific theorem premises can be conditional only as permitted by that theorem interface. |
| Proof rule validity and trust-root authority | Static-required for the admitted schema. A runtime certificate still uses an already admitted rule. |
| Finite coordinate membership, indexing and identity equality | Runtime-checkable only under Section 15.3.1's complete executable check. |
| Complete finite correspondence and coverage | Runtime-checkable only when the complete candidate/domain contract is covered and every required condition has an admitted procedure. |
| Boolean branch selection and constructor tags | Runtime observations under their value contracts. Unknown proof status does not select a branch. |
| Obligation inside a selected branch | Retain its guard and original classification. Inactivity can discharge the activation condition, but not an unrelated schema defect. |
| Pure module `check P` | Static-required unless the statement's governing rule expressly supplies a complete runtime check and a protected executable use. Import itself performs no observable check. |
| Pure local `check P` | Activated with its containing expression's contract; its rule determines static or runtime discharge. An unused local function does not perform a future invocation check merely by being declared. |
| Runtime evidence produced by an observable provider | The observation and commitment contract governs its availability and scope. It is checked before the protected use it justifies. |
| Arbitrary quantified or mathematical statement without a complete checking contract | No automatic runtime deferral. Preserve unresolved evidence. |

A predicate interface can expose an admitted decision procedure only with the proposition-to-result correspondence, termination conditions and coverage claim needed by its checking rule. Those guarantees must justify a returned `true` value. A complete finite algorithm can be runtime-checkable on its admitted finite domain; symbolic or infinite domains require their own decision-procedure justification.

## F.7 Guarded obligations and proof status

For a guarded requirement `g implies P`, sufficient discharge is an applicable proof that the guard is inactive or applicable evidence for `P` where the guard is active. A solver's failure to prove `g` is not a proof of inactivity. If the actual Boolean guard is `true`, its true branch is selected; if it is `false`, its false branch is selected. These literal rules are part of the reference checker regressions.

An obligation report distinguishes an established counterexample, an unresolved proof search, an unsupported proof rule, a mismatched certificate and engine failure. An unsupported procedure can leave the mathematical judgement unresolved while providing a separate capability diagnostic. It cannot establish falsehood.

## F.8 Justification maintenance and transfer

For the finite positive reference fragment, use the scoped statement universe and admitted root/rule sets of Section 9.3.2. An implementation can index alternative derivations, but a proposition is grounded only when at least one complete derivation remains applicable.

When roots or rule applicability change, the reference maintenance result is the least grounded closure recomputed from the remaining admitted roots and rule instances. This provides the oracle for an incremental implementation. Removing one derivation does not remove a conclusion with another valid derivation. A surviving cycle without a root establishes no conclusion. Reusing a previously derived node as a new root would be unsound.

For a proposed collective change `(C,d,C')`, a transfer certificate specifies a map of the relevant statement, parameter and identity scopes; correspondence of every used premise; continued validity or justified replacement of every used rule; and the resulting conclusion. Its theorem is checked on the complete relation between `C` and `C'`. No constituent update is required to create a separately valid intermediate evidence state.

For a proof of `forall x in D: P(x)`, transferring to `D'` requires evidence covering the changed domain and predicate interpretation. A subset restriction with preserved interpretation can use universal elimination and introduction. An extension requires coverage of the added elements or a domain-independent theorem. Matching names or old samples do not establish the transfer.

## F.9 Certificate representation and verification

The reference certificate has a version, judgement target, rule origin and revision, typed substitutions, premise references, discharged assumption references, scope/domain/identity references, and required provenance. These are semantic contents. K.5.1 defines the JSON envelope for the bounded propositional profile. A richer rule requires a versioned encoding for its additional typed and scoped data; the propositional envelope does not erase that requirement. JSON object order is not part of proof meaning.

The finite derivation checker resolves premise references, validates every rule application, tracks assumptions and trust dependencies, and checks the stated conclusion. It detects ordinary cycles before accepting a grounded derivation. A proof with shared premises is a graph, not necessarily a duplicated tree. Its acceptance is independent of the order in which the graph's records are serialised.

Soundness follows by induction over a grounded derivation: admitted roots establish their scoped premises; a validated rule instance preserves the truth or judgement interpretation stated by its rule theorem; the conclusion retains the union of actual trust and assumption dependencies. Rules for induction and coinduction supply their own argument when a finite presentation is not acyclic. The admitted rules and roots are premises of this soundness result.

## F.10 Verification cases

Required cases cover exact conclusion mismatch, captured-variable substitution, a witness outside its domain, an escaping existential witness, a forbidden trust root, incompatible scopes, root withdrawal, alternative surviving support, a rootless cycle, changed quantified domains, stale nominal references, and negation preserved from source. Tests of finite truth-table reasoning distinguish invalid implication from inconsistent assumptions and from deliberately incomplete analysis. Certificate serialisation permutations preserve acceptance and trust dependencies.

**Research basis.** Lean's proof-validation and axiom documentation supplies precedents for a small checking boundary and explicit assumptions [FP-03]. The qualified-type/evidence distinction is already supported by FC-03. The source proof form, provider manifest, certificate schema and maintenance integration are Pollyaxis language rules. Section 9.3.2 supplies the adopted finite positive mathematical account.

# Appendix G: Types, kinds and local inference

*Normative rules for U-13, U-14 and U-17, adopted 1 November 2026. The established distinctions between kinds, types, identities, correspondence and proof remain unchanged.*

## G.1 Kind vocabulary

The kind vocabulary consists of `Kind::Type`, `Kind::Axis`, `Kind::Structure` and `Kind::Arrow::<K,L>`. These names belong to the explicitly resolved kind interface. A kind arrow classifies a constructor from arguments of kind `K` to descriptions of kind `L`; it is not a callable value or an execution arrow.

An ordinary data descriptor has kind `Type`. An established nominal axis argument has kind `Axis`. A dimensional description has kind `Structure`. Constructors can accept or return any of these established categories where their declared kind permits. No additional generic category is inferred from a parameter's spelling or a runtime value.

For a kind environment `Xi`, the formation rules are:

```math
 \frac{X:K\in\Xi}{\Xi\vdash X:K},\qquad
 \frac{\Xi\vdash C:K\to L\quad\Xi\vdash A:K}
      {\Xi\vdash C\langle A\rangle:L}.
```

Repeated constructor arguments apply these rules in the written argument roles. Constructor argument order is a type-level role distinction, not evaluation order. A partially applied type constructor retains the remaining arrow kind. A descriptor used as a value parameter or result must ultimately have kind `Type`; a remaining constructor kind cannot be silently treated as a data type.

## G.2 Nominal data and transparent aliases

A nominal record or variant has one declaration origin and its generic arguments. Two applications denote the same nominal type only when the origins agree and their arguments are equal under the equality appropriate to each kind. Equality of axis arguments requires nominal identity. Structure equivalence requires the specified structural judgement rather than equal coordinate counts.

A record's fields form a labelled product. Formation checks unique normalised field names, admitted field types and their dependencies. Construction supplies each field exactly once. A field-selection judgement checks the visible representation, label and descriptor. No width or structural subtyping is introduced between independently declared records.

A variant's constructors form a tagged sum. A constructor is identified by its owning type origin and tag, with payload descriptors in their declared roles. Constructor applications instantiate the owner's generic parameters. Match checking uses the actual visible constructor family and produces disjoint arm contexts. Unknown or hidden constructors cannot be guessed from a value's current payload.

Transparent aliases are expanded for equality using their resolved definitions. The alias-expansion dependency graph must be acyclic. A rootless alias cycle does not create a type. The expansion retains every nominal origin it references. A type's mathematical isomorphism to another type is not a transparent alias unless the source actually defines that equality.

The conversion rule requires an explicit admitted conversion when types are not equal by these rules. A conversion carries its domain, result, identity and evidence conditions. Neither overload preference nor a solver's convenience supplies an implicit conversion.

## G.3 Recursive algebraic data

For a mutually recursive family of records and variants, form its declaration dependency component. Abstract recursive references as variables `X_1,...,X_n` and form the corresponding product/sum functor `F`. The ordinary algebraic interpretation is the least family of finite constructor trees for `F`.

Admission requires strict positivity of each recursive variable. A field or payload directly containing a recursive type is positive. Products and sums preserve positive occurrence. A recursive occurrence in the input of a callable descriptor is negative. An application through another constructor requires its declared and checked positivity information. Unknown variance or a hidden type function is not automatically positive.

The formation algorithm traverses the resolved descriptor graph with polarity, records each recursive occurrence and checks it against the constructor's positivity contract. Cyclic transparent aliases are rejected before this analysis. All bodies in a recursive component are checked together. Reordering the declarations changes neither the component nor the positivity result.

`record Loop { next: Loop }` has no finite inhabitant under this interpretation. Formation alone does not manufacture one. A partial function with result type `Loop` can fail to produce a value under its admitted partial interpretation, but bottom is not an inhabitant presented as a returned `Loop`.

Productive infinite objects have a separate explicit descriptor. The `Types::Nu::<F>` constructor accepts an admitted positive observation functor and denotes its justified final observation object. Its `unfold` interface and equality follow that functor's observation contract and D.8.7. This does not make every ordinary recursive variant coinductive. Conversely, using a productive object does not require emitting its entire infinite structure. Finality or an equivalent unique-observation construction is a formation premise, not a consequence of an arbitrary constructor name.

This choice distinguishes inductive data formation from recursive calculations over the data. U-08's term interpretation remains a separate judgement.

## G.4 Callable descriptors

A callable descriptor contains parameter descriptors, a result descriptor, a pure or operation category, its caller contract, its observation and demand interface, and effects where applicable. Named parameters scope over that descriptor's dependent conditions and result description. Alpha renaming preserves the binding structure.

An unnamed descriptor `fn(T) -> R` permits a value to carry its actual latent contract; it does not promise total applicability to all `T`. A use of that value must preserve the latent requirement. A complete explicit descriptor supplies a checked view. The precondition direction is

```math
 S_V(\vec x)\land I_V(\vec x)\Rightarrow I_g(\vec x).
```

The actual callable must also preserve every result and completion observation promised by the view, as specified in D.4.4. Parameter and result type compatibility, purity, captures, nominal references and effect permissions are checked separately. This rule is not unrestricted structural subtyping of every descriptor.

A pure callable cannot satisfy an operation contract merely by having an empty effect list, and an operation cannot satisfy a pure descriptor by hiding its effect annotation. An effect-free operation may still have an operation-specific completion or resource contract. Any conversion between categories requires an explicit rule proving all relevant observations equivalent.

Named generic functions use their explicit binders and local instantiation rules. A generic function is instantiated before being used as an ordinary first-order callable unless a separately formed polymorphic interface explicitly admits it. Lambda syntax alone does not add higher-rank polymorphism. Ordinary `let` inference is monomorphic; reusable polymorphism is written through generic declarations rather than inferred from arbitrary free type variables.

## G.5 Input-dependent result descriptions

A result descriptor can contain the declaration's generic parameters and the mathematical structure operations admitted by its signature. Its exact domain and shape can also be related to actual input descriptions through carried mathematical conditions. This does not turn every value expression into a new generic kind.

For `Dimensions::Values::<S,T>`, `S` constrains the admitted structure family. Each value retains its exact space, coordinate domain and nominal references. Two values with one admitted structural family do not thereby have equal current coordinate domains. Their combination still requires the operation-specific correspondence and coverage evidence.

The structure `Dimensions::Dynamic` admits a value whose concrete rank or domain is obtained from its value-level descriptor. It is a declared member of the existing `Structure` category, not permission to erase dimensional information. `spaceOf(v)` retains the exact descriptor of `v`. A function generic in `S` cannot replace that descriptor with a shape seen on an earlier call.

A constructor such as `Dimensions::ProductStructure::<S,U>` describes a product family. Its exact resulting domain follows the admitted product operation on the actual spaces. Reductions, restrictions and extensions carry their own result relations rather than equating result type or rank to the input by default.

## G.6 Signature kind inference

For each explicit generic binder without a kind annotation, introduce a fresh kind variable. Traverse only the declared parameter and result descriptors, explicit binder annotations and formed signature contract information. Constructor interfaces contribute their declared kind equations. A field, body arithmetic use or remote consumer does not contribute a kind guess.

Solve the finite equations by first-order unification of the three base kinds and kind arrows, with an occurs check. A disagreement between distinct base kinds is a kind mismatch. An occurs-check failure is an invalid finite kind equation. An unsolved binder kind is unresolved and requires an explicit annotation. The checker does not choose `Type` merely because it is common.

Let `U(C)` be the set of solutions of the generated kind equations. The inference judgement succeeds only when the admitted equations determine one kind for every bound generic parameter, up to renaming of internal solver variables. An arbitrary generalised unsolved kind is not a unique answer under this policy.

The unification algorithm is independent of equation order: each successful substitution represents the same most general solution of the syntactic kind equations, and the final uniqueness check concerns the complete equation set. Type equality beyond this syntactic fragment and mathematical predicates retain their separate proof obligations.

### G.6.1 Bound parameters and inference metavariables

Distinguish a rigid parameter already bound by an enclosing signature from a fresh metavariable introduced to solve a missing argument of the current call. Both have declared kinds and scope identities. Only the fresh metavariable is assigned by this inference procedure. Equal display spellings do not merge the two categories.

For `identity[A](x:A)->A` called with an argument whose established descriptor is the outer parameter `X`, the unique local instantiation is `A=X`. The fact that `X` is abstract does not make that instantiation unresolved. An expected result of `Text` cannot set the outer `X` to `Text`; it requires an already admitted equality or produces the appropriate conflict or unresolved equality judgement. The distinction applies equally to type, nominal axis, structure and constructor arguments.

Fresh metavariable names are scoped to the call. Substitution replaces only those variables and passes the occurs and scope checks. A known symbolic argument can occur in a solution. An unknown descriptor that has not been established is not relabelled as a rigid known argument. The distinction between bound parameters and solvable variables has a precedent in the separate universal and existential variables of bidirectional typing [FP-11]; Pollyaxis retains its own immediate-context boundary.

Every kind annotation and constructor kind is formed from the G.1 vocabulary before unification. An arbitrary name is not a new base kind merely because no equation constrains it.

## G.7 Generic application

Explicit generic arguments use the existing `::<...>` syntax. The rule permits a positional prefix of the declared generic parameters. A full prefix supplies every argument. A shorter prefix leaves the suffix to the same bounded local inference used when the entire suffix is omitted. Supplied arguments are never replaced by a more convenient inference.

The grammar accepts positional generic arguments. Named arguments and default arguments are excluded. `_` retains its identifier meaning outside match patterns and cannot mark an implicit generic hole.

A value-level generic application must obtain every argument needed by its immediate call or expected callable context. A type constructor can remain partially applied only when the surrounding kind position expects its residual constructor kind. This distinction supplies higher-kinded constructor use without creating implicit value partial application.

Too many generic arguments are an arity error. A wrong-kind explicit argument is a kind error. One consistent unresolved suffix is not silently chosen when multiple instantiations remain possible.

## G.8 Local bidirectional checking

The two judgements are synthesis `Gamma |- e => T | C` and checking `Gamma |- e <= T | C`, where `C` is the finite set of local type and generic constraints produced under the admitted immediate context. Their requirement component remains the separate Appendix D judgement.

Recognised expected contexts are an explicit annotation on the current binding, the declared result of the current function or lambda, a declared parameter for its directly supplied call argument, and the common admitted result descriptor of the branches currently being checked. Parentheses preserve the context. A nested call receives only the expected descriptor of the expression position in which that call occurs.

A local value binding is checked in its own declaration context. A later use does not push a new expected type back into that binding. A consumer outside a closure does not retrospectively change a generic choice made in its body. An operator candidate that has not been uniquely selected supplies no speculative expected type for choosing itself.

The reference procedure is:

1. Resolve names and descriptor origins and establish signature kinds.
2. Instantiate the selected callable's explicitly supplied generic prefix and create fresh scoped metavariables for its missing suffix. Retain the caller's already bound parameters as rigid references under G.6.1.
3. Collect constraints from the actual argument descriptions and the one admitted immediate expected result description.
4. Expand acyclic transparent aliases and apply declared constructor equalities. Unify nominal constructor applications only at equal origins. Do not infer argument equality from a noninjective type function.
5. Retain separate obligations for identity, compatibility, correspondence, conversion and evidence. Only an already established relation can contribute to type resolution.
6. Solve the complete local constraint set with an occurs check and the applicable finite equality procedure.
7. Return the unique instantiated interface, an established conflict, established multiple interpretations, or unresolved uniqueness with its residual constraints.

The procedure specifies the dependencies between checks. Implementations can solve independent constraints concurrently or in another order while preserving its result relation and the programme's execution semantics.

## G.9 Outcome classification

`Solved(theta)` requires evidence that `theta` satisfies every constraint and that every other admitted solution is equal under the required argument judgements. `Conflict` requires a checked contradiction. `Ambiguous` requires two distinct admissible solutions. `Unresolved` covers an incomplete equality, proof or uniqueness analysis. The language still requires a unique interpretation at a use; the diagnostic explains why it has not been established.

Pure syntactic first-order constraints can use the complete unification procedure. Constraints involving abstract mathematical structure equality can require certificates. Treating the latter as arbitrary string equality would make inference incomplete and could make it unsound if strings are used to merge nominal identities.

A complete inference run exports its substitution and residual mathematical requirements, not a guessed witness for an unresolved identity or conversion. Error recovery does not install a failed substitution into unrelated declarations.

## G.10 Checking ordinary expressions

Literal checking uses the literal interface in Appendix J. A name synthesises its bound descriptor and retained callable contract. A record constructor checks every field against its declared descriptor and rejects duplicates or omissions. A field selection uses the visible labelled product. A variant application checks its payload under the instantiated owner type. A match checks each payload scope and its exhaustive tag set. A lambda's parameter and result annotations establish its checking context and its body supplies its contract.

A Boolean conditional checks an admitted Boolean condition and both branch descriptions against one established result descriptor. It does not use runtime branch selection to ignore a type defect in the other branch. Its mathematical requirements remain guarded under Appendix D.

Call checking combines G.8 with the operation's independently established applicability and invocation conditions. Generic inference succeeding does not prove those conditions. A pure expression containing an observable invocation fails the purity judgement even when its return descriptor matches.

## G.11 Correctness obligations and cases

For the syntactic kind and nominal-type fragment, soundness follows from checking that every returned substitution satisfies the original equations after capture-avoiding substitution. Completeness follows from the usual decomposition, orientation, substitution and occurs-check invariants over finite first-order terms. The implementation retains an explicit trace of the equations used; mathematical equality extensions require their own soundness result.

The reference test corpus covers kind mismatch, higher-kinded partial constructor use, unresolved binder kind, occurs-check failure, nominal records with identical fields, aliases of one origin, recursive positive and negative occurrences, a rootless alias cycle, overloaded operator ambiguity unaffected by expected result, direct nested expected contexts, remote-use rejection, generic-prefix arity, exact dimensional identities and latent callable requirements.

Bidirectional typing and local type inference supply the relevant checking distinctions [FP-04, FP-05]. Pollyaxis defines the immediate-context boundary. It adopts positive algebraic data and constructor kinds with the recursive-data interpretation, explicit `Nu` interface, generic-prefix policy and generalisation rules stated in this appendix.

# Appendix H: Effects, concurrency and resources

*Normative effect and resource rules for U-01, adopted 1 November 2026. Operation contracts retain configuration-relative collective execution.*

## H.1 Effect interfaces

An effect interface defines a family of observable interactions. It states the affected semantic subjects, required authority and resource validity, admitted relations between starting and resulting configurations, observation labels, required dependencies, commitment conditions, cancellation outcomes and failure reporting. An `effects(...)` annotation names these interfaces; it is not the proof that their preconditions hold.

Let `Eff_d(C,C',o)` be the effect relation of complete description `d`, where `o` is its language-defined observation object. An observation can contain identified events and a partial dependency relation where its contract defines events. It need not be a total trace or carry a global timestamp. Comma order in an annotation creates no dependency.

An operation's complete meaning combines this effect relation with its value, mathematical, evidence and resource conditions. A pure `fn` has no observable action hidden inside that relation. Holding an operation reference is distinct from invoking it.

## H.2 Observable dependencies

A genuine dependency exists when a construct's meaning requires a value, certificate, resource state or declared predecessor observation supplied by another operation. Its source is recorded in the semantic description. Explicit ordering supplied by an operation contract also remains binding.

The execution interface represents ordering requirements as relations between identified semantic occurrences. Transitive closure is a checking operation, not an engine clock. A directed cycle is inconsistent only for a contract that requires a strict precedence relation. A cyclic mathematical relationship is not automatically a temporal-order error.

An implementation can calculate independent conditions concurrently. If it chooses a serial internal schedule, that schedule is not exported as an additional language dependency. Source permutations that preserve declarations, references and explicit relationships preserve the permitted behaviour.

## H.3 Concurrency, independence and conflict

Concurrency means that the programme imposes no dependency forbidding the relevant joint activity. It does not itself prove independence, safe resource sharing or commutativity.

Joint admissibility is the existence of a permitted complete result for the composed description under Appendix I. A family can be jointly admissible while a constituent has no independently admissible result. Such a family is not rejected by a serial trial of its constituents.

Independence requires the factorisation and observation-preservation conditions in I.7. It is stronger than separate textual locations or disjoint variable names. Shared immutable information can be compatible with independence. Distinct names can still refer to one resource or one governing relationship.

Conflict means that the complete applicable joint contract excludes every joint result. An established finite countermodel analysis or a general proof can establish this. Failure of a search procedure leaves conflict unresolved. A possible footprint overlap is information for checking, not itself a conflict theorem.

No default first-arrival, source-order or import-order winner resolves conflict. A policy can define a permitted choice only as an explicit operation or relationship contract. The resulting choice and its evidence become part of the language meaning.

## H.4 Resources and capabilities

A resource reference identifies its original resource and its validity contract. The semantic resource description records its current admitted state and the capabilities needed for each use. Capabilities are explicit permissions or conditions, not arbitrary strings that grant authority when present in source.

A capability can be persistent, exclusive, consumable or divisible only under its interface's algebra. The finite reference resource checker treats a capability descriptor as a carrier with a defined composition relation and a validity predicate. Combining two claims succeeds only when that relation admits the complete combination. An exclusive token cannot be duplicated by copying a variable name. A shareable read permission does not imply a write permission.

Borrowing, release and transfer are operations whose complete relations specify the references and permissions that survive. The language does not infer deterministic cleanup from lexical scope. Capturing or returning a reference preserves the same origin and does not extend its lifetime. A closed resource reference remains a reference to that origin with an invalid use state; recycling a physical slot does not redirect it.

<a id="figure-appendix-resource-origin-after-close"></a>

![Two aliases of a resource before and after close](figures/figure-H-1.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart LR
    subgraph before["Before close"]
        direction TB
        before_a["Alias a"]
        before_b["Alias b"]
        before_resource["Resource R: validity follows its resource contract"]
        before_a -->|origin| before_resource
        before_b -->|origin| before_resource
    end
    subgraph after["After successful close"]
        direction TB
        after_a["Alias a"]
        after_b["Alias b"]
        after_resource["Same resource R: further protected uses invalid"]
        after_a -->|origin| after_resource
        after_b -->|origin| after_resource
    end
    before_resource -->|Files::close: successful committed close| after_resource
```

</details>

**Figure H.1. Resource origin across a successful close.** Illustrative aliases $`a`$ and $`b`$ retain resource origin $`R`$ across a successful committed `Files::close`. Each origin arrow identifies the reference target; the connecting arrow represents the successful close. Validity before close follows the resource contract. After this outcome, further protected uses are invalid under that contract (H.4; J.7).

A resource whose validity depends on time names the clock or temporal relation supplied by its contract. Unknown validity leaves the protected use unresolved.

## H.5 Collective resource changes

Resource admission checks the complete proposed change, including capability consumption, creation, transfer, aliasing and all protected uses. It does not tentatively consume a token, expose that consumption and then roll it back when another constituent fails.

The resource invariant is that each committed result satisfies the resource algebra and the explicit preservation scope of its complete operation. A failed or unresolved proposal creates no committed capability or fresh resource identity. Internal retries do not create additional semantic occurrences.

A collective operation involving several resources can be valid even when changing either alone would violate their joint invariant. Its evidence must cover the whole relation. A per-resource implementation can prepare that result privately only when the complete commitment and observation contract are preserved.

## H.6 Cancellation

A cancellation request is an observable input to a contract that admits cancellation. It is not a statement that the action has already been reversed.

Each cancellable operation defines a cancellation relation between the request, the established configuration, any prepared description and the eventual outcome. The following outcome distinctions are retained where applicable:

- cancellation accepted before effect;
- cancellation requested while an irreversible effect is already committed;
- cancellation completed with stated resource consequences;
- cancellation rejected by the contract;
- cancellation status unresolved.

The admission check for a pending commitment includes the relevant cancellation state. If the cancellation removes permission before commitment, the pending result cannot be committed using stale evidence. If the original action and cancellation are independent or race under a contract permitting several outcomes, the semantic relation specifies those outcomes. A processor timestamp does not supply a missing ordering rule.

Cancelling one observation request does not universally terminate all independent work. A propagation policy must identify the dependent requests, resource ownership and completion obligations affected. Cancellation cannot erase an external observation that has already occurred.

## H.7 External commitment

A provider binding specifies which interactions are private preparation, which are externally observable and which establish an irreversible action. The engine verifies that distinction against the provider contract rather than assuming that a method named `prepare` is private.

An atomic collective commitment that includes external actions requires an admitted joint commitment mechanism for those actions. Local rollback alone cannot provide atomicity across separate services. An unsupported atomic-composition claim is rejected or remains unresolved according to the evidence.

A provider can instead expose an explicit attempt protocol. The admitted attempt is itself an observable semantic action, followed by outcomes such as confirmed, rejected or outcome unknown. If a request may already have reached a remote service, `outcome unknown` does not mean that nothing happened. A later confirmation or reconciliation is another operation under the same occurrence and provider contract. This avoids classifying an already observed external attempt as a privately rejected proposal.

Idempotency and exactly-once claims require explicit provider laws. A retry uses the identity of the original semantic occurrence where that contract requires it. A fresh network request is not automatically equivalent to a retry, and a local counter does not prove that the remote service executed once.

## H.8 Failure and dependent continuation

Expected application outcomes use declared result variants. Mathematical incompatibility, unresolved evidence, invalid source, resource exhaustion and engine failure retain their different diagnostic categories. Returning `Result::Error` is not an exception unwinding policy.

An established failure invalidates only uses whose contracts require the missing result, resource or evidence. Independent computations remain governed by their own contracts. A parent operation can define all-or-nothing completion, partial results or cancellation of dependants, but those policies are explicit. A failure does not silently impose one global stopped state on a continuing programme.

Before commitment, a failed protected condition leaves the proposed complete change unapplied. After an external action, reporting and recovery follow H.7's actual external state. A resource cleanup action is itself checked and can fail or remain unresolved; it is not described as guaranteed solely because an earlier operation failed.

## H.9 Composition and checking procedure

An operation declaration contributes its named effect interfaces and instantiated conditions to the complete description. The checker performs the following semantic checks, in any implementation order preserving their dependencies:

1. Every effect name resolves to an admitted interface and the body uses no undeclared observable capability.
2. Every resource reference and capability has an applicable origin, scope and state.
3. The complete description satisfies its explicit dependency and preservation relations.
4. Its joint effect relation permits the proposed observations and resulting configuration.
5. Every required mathematical and evidence obligation is established at its designated boundary.
6. The proposed commitment and cancellation outcome match the provider guarantees actually available.

The algorithm for a finite relational instance enumerates its admitted complete candidates and checks these conditions. Symbolic or infinite contracts require an admitted certificate or a procedure with a stated completeness claim. An implementation limit produces unresolved analysis or engine failure, not permission to weaken the contract.

The finite provider protocol used in the reference checks is an explicitly supplied instance of H.6–H.7. Its states distinguish private preparation, cancellation, an observed attempt with unknown outcome, confirmation and rejection. Every transition must belong to that instance's relation. A live provider's atomicity, durability and cancellation guarantees require evidence for its actual interface.

## H.10 Verification cases

The reference cases include a jointly valid two-value update with invalid isolated updates, independent effects with no imposed order, aliasing of one exclusive capability through different names, immutable shared information, cancellation before and after commitment, stale permission after a cancellation request, an external attempt with unknown remote outcome, and failure of one dependency while an independent result remains available.

A finite independence test compares complete observation relations and declared boundary preservation. A provider simulation records every observable event, allowing rollback claims to be checked against the actions already observed externally.

Rewriting logic, graph transformation and event/configuration models in Investigations 41–52 supply nonsequential semantic precedents [FP-06]. Transaction research in Investigations 48–50 informs the external-commitment distinction [FP-07]. Pollyaxis defines the resource, cancellation and provider relations stated here.

# Appendix I: Relationships and collective mathematics

*Normative rules for U-18 through U-29, adopted 1 November 2026. The established relationship, identity, preservation and collective-execution provisions remain authoritative. The mathematical carriers below are semantic descriptions, not a required engine storage layout.*

## I.1 Configurations and interpretations

Fix a resolved programme interface `Gamma` with its nominal declarations, mathematical operation meanings, rule authority and effect interfaces. `Conf_Gamma` is the class of formed semantic configurations satisfying those declarations. A configuration interprets the values, dimensional descriptions, identified relationship occurrences, participation, governing conditions, applicable evidence and resource/effect state needed by the programme. A configuration need not supply an observed concrete value for every relational term.

For relationship occurrence `r`, its kind provides a typed term domain and a relation of admitted assignments. An underdetermined term is represented by those remaining assignments, not by an arbitrary selected value. Unknown analysis of that relation remains an evidence status. An absent or inapplicable term is represented by its separate existence/applicability condition, not by an invented null assignment.

A concrete model, symbolic theory or other representation can denote this configuration only through a checked interpretation relation under Section 15.8. Two physical representations can differ while preserving the same semantic configuration. Conversely, equal current values do not establish equal nominal occurrences.

`WellFormed_Gamma(C)` means that all interpreted objects have their admitted types and domains, references preserve their origins, every declared governing condition has its defined interpretation, and every claimed item of evidence has the scope and authority recorded for it. It does not assert that an arbitrary unproved condition is true merely because it occurs in the configuration description.

## I.2 Relation schemas and relationship kinds

A relation schema declares typed parameters, terms and mathematical conditions under an explicitly selected interpretation. Its parameters identify roles in the description, not permanent input/output roles for every query.

```pollyaxis
relation Combined[T](left: T, right: T)
    semantics Relations::Classical
{
    term result: T;
    condition defined: Combining::Related(left, right, result);
}
```

The supplied predicate defines the example's actual mathematics. A schema names a reusable kind; declaring it does not create every relationship occurrence of that kind and does not prove that it has a satisfying assignment.

```ebnf
relation-declaration ::= "relation", IDENT, [ generic-parameters ],
                         "(", [ parameters ], ")",
                         "semantics", reference-name,
                         "{", { relation-item }, "}" ;
relation-item ::= "term", IDENT, ":", descriptor,
                  [ "=", expression ], ";"
                | "condition", IDENT, ":", expression, ";"
                | "observation", IDENT, ":", descriptor, ";" ;
```

Terms and condition labels are unique in their schema scope. Generic parameters, declared parameters and terms are collected before reference resolution. A defining expression for a term adds its equality condition; an omitted expression leaves the term subject to its domain and the other joint conditions. A cyclic collection of term equations is not converted into sequential assignments. Its admitted relationship interpretation determines its assignment relation.

A kind interface specifies formation, its assignment semantics, available observations, occurrence creation and change contracts, participation roles, existence and continuity conditions, and evidence procedures. A source schema's conditions do not create a new inference rule or grant a change authority. A semantic interpretation name must resolve to an admitted kind interface.

The `Relations::Classical` interpretation denotes the assignments satisfying every formed condition over the stated domains. Its conditional formation requirements remain explicit. A finite ground stable-model interface uses its own reduct and model-selection definition. Its declared complete atom universe contains every head and positive or negative body reference, with unique atom identities. A reference outside that universe is a formation error, not an empty model set. This is a different interpretation and cannot replace ordinary `not` by default negation. Other kinds require their declared semantics rather than inheriting one universal solution rule.

## I.3 Nominal occurrence identity and participation

`Relations::create` is an observable creation operation. Its complete contract selects a formed kind instance and establishes a fresh relationship occurrence identity. The identity is fresh relative to established occurrences in scope and the other creations in that same complete commitment. Private preparation creates no published occurrence.

An occurrence reference preserves that origin. A separate creation with equal terms, conditions and participants is a different occurrence. A source alias of one reference is not another creation. A representation can relabel local participation indices only when it preserves every observable distinction and nominal reference.

Participation is a relation from distinguished participation occurrences to relationship occurrences, targets and roles, as in Section 15.8.2. Targets keep their own type, value equality or nominal identity. Repeating a target can retain multiplicity when the kind observes it. A participation index is not automatically a nominal object identity.

The kind defines which roles and cardinalities are admitted. Zero participation is permitted when that kind's conditions admit it. It implies neither nonexistence nor an empty assignment relation. A query that has not established participation does not establish an empty participation relation.

## I.4 Existence, activity, terms and continuity

An occurrence's existence, activity, participation, term applicability, assignment relation and observable state are distinct projections of its kind interpretation. A kind can define creation, suspension, termination and reactivation relations where those operations have a meaning. There is no implicit universal lifecycle connecting every occurrence through the same states.

An operation on an occurrence names its required starting condition, proposed changes and resulting conditions. A reference to an ended occurrence retains its original identity and its resulting reference-validity contract. Reusing its storage does not redirect existing references. An idle occurrence can later gain participation only when its kind's change relation permits that continuation.

Let `Cont_K(C,d,C',r,r')` be the kind's admitted identity-preservation relation for a complete change. Preservation of an existing occurrence requires this relation and its evidence. Equal names, current assignments or geometrical shape do not establish it. The relation can cover changes to terms, participants, domains and governing conditions jointly. It can reject a proposed transfer that would move an identity to an unrelated occurrence.

Terms have their own declared domains and any identity or applicability conditions required by the kind. Preserving the occurrence does not automatically preserve every term's identity. A new term, a changed value of an existing term and a replacement of its governing equation are distinct changes. Their relationship to continuity is explicit in the kind contract.

## I.5 Dimensions and relational queries

An occurrence's dimensional description follows its mathematical term domains and constraints in the applicable configuration. Ambient dimension, coordinate rank, independent degrees of freedom and participant count remain separate. A new participant can add no independent information, and a changed governing relation can change the assignment space without changing participant count.

For nonnumeric domains, the kind defines the relevant structural description and equality. No vector-space rank is inferred. A representation conversion states what assignments, identities, multiplicities and observations it preserves. Pairwise projections require a proof that their recombination preserves the complete relation; the Boolean parity counterexample rejects that assumption in general.

A query contract contains a target relation and configuration scope, supplied bindings or information, requested observations, admitted domains, and its result claim. The result claim is one of the following explicitly selected forms:

| Query claim | Meaning |
|---|---|
| One solution | A returned assignment satisfies the complete relation and supplied information. It asserts neither uniqueness nor completeness. |
| Unique solution | A returned assignment is satisfying and every admitted satisfying assignment has the same requested observation. |
| A collection of solutions | Every returned result is justified; completeness is not asserted. |
| Complete solution representation | The returned finite or symbolic representation denotes exactly all requested satisfying observations. |
| No solution | An admitted proof establishes that the target solution set is empty. |
| Unresolved | The requested claim has not been established, with the residual obligations and search scope retained. |

Let `Sol` be the satisfying assignments under the query's supplied information and let `obs` be its requested observation map. A unique-solution observation requires `Sol` to be nonempty and all values in `{obs(s) | s in Sol}` to agree under the observation's admitted equality. Repeated derivations of the same observation do not establish nonuniqueness. Different hidden assignments can also give one requested observation. Incomplete enumeration of one observation proves neither uniqueness nor completeness. A kind that observes multiplicity or occurrence identity includes that distinction in `obs`; it is not silently deduplicated away.

A query can fix different subsets of quantities without changing the relation schema's meaning. Returning one value from a multivalued query does not establish a mathematical inverse function. Infinite solution sets can have a complete symbolic representation when its equivalence is proved. Otherwise a finite sample remains a sample.

## I.6 Complete descriptions and collective transitions

A contribution occurrence has its original identity, typed content, reference scope, mathematical conditions and observation/effect contract. A description is formed by the one adopted associative recursive composition operation. The source interface uses the ordinary interface `Changes::compose(a,b)` to construct it.

A proposed reference presentation represents finite source descriptions as binary terms over identified occurrences, identified under associative regrouping. This presentation is optional and requires an interpretation that retains every role, arrangement and multiplicity distinction observed by the applicable construct. Associativity alone leaves other algebraic laws and storage choices open; further equations require their own semantic justification.

Let `Meaning_Gamma(C,d,C')` be the complete relational interpretation of description `d`, with its required observation object. This interpretation is formed from the declared source constructs and their kind/operation interfaces. An individual contribution can state a partial condition on the complete change; it need not denote an independently executable transition.

The complete admissibility relation is

```math
 Adm_\Gamma(C,d,C')\iff
 WellFormed_\Gamma(C)\land WellFormed_\Gamma(C')\land
 Meaning_\Gamma(C,d,C')\land Preserve_\Gamma(C,d,C')\land
 Continuity_\Gamma(C,d,C')\land Resource_\Gamma(C,d,C')\land
 Observation_\Gamma(C,d,C').
```

The additional predicates are the instantiated conditions of the complete source construct. They are not unspecified permissions the engine can choose. `Preserve` states its actual preservation scope, `Continuity` its required nominal relations, `Resource` its resource/capability validity and `Observation` its allowed external and result observations. A construct lacking a required preservation or observation definition remains unformed for that use.

Evidence that this relation holds is separate from its mathematical definition. A realised transition `C =>_d C'` requires established admissibility and discharge of every condition required before effect. Its commitment establishes the complete result once. A failed or unresolved proposal leaves the established configuration unchanged, except that an already admitted observable external attempt follows the explicit attempt semantics in H.7 rather than being relabelled as private preparation.

<a id="figure-appendix-complete-commitment"></a>

![Conditions for committing a complete change](figures/figure-I-1.svg)

<details>
<summary>Diagram source · Mermaid</summary>

```text
flowchart TB
    admissibility["Admissibility of (C, d, C′) established"]
    conditions["Every condition required before effect discharged"]
    joint(("∧"))
    start["Starting configuration C"]
    commit["Complete commitment of description d"]
    result["Complete result C′"]
    admissibility -.-> joint
    conditions -.-> joint
    joint -.->|joint requirements| commit
    start --> commit
    commit --> result
```

</details>

**Figure I.1. Requirements for complete commitment.** The dashed arrows show two conditions required jointly for the realised transition `C =>_d C'`. Admissibility is the complete relation defined in I.6. The solid arrows show one semantic commitment of the complete result. A failed or unresolved proposal leaves the established configuration unchanged, subject to H.7's explicit semantics for an already admitted observable external attempt.

A new governing condition in `C'` is part of the proposed result. It cannot authorise its own introduction. The authority and interpretation of the transition are established from the applicable starting context and independently admitted rule or transfer evidence.

## I.7 Joint admissibility, independence and conflict

Joint admissibility concerns the set

```math
 Out_C(d)=\{(C',o)\mid Adm(C,d,C')\text{ and }o\text{ is its admitted observation}\}.
```

Joint admissibility requires this outcome set to be mathematically nonempty. Normal execution can realise one permitted element after evidence is established. A complete analysis must preserve all elements required by its analysis contract.

The strong independence relation is defined through a factorisation of the complete joint relation over an explicitly preserved boundary `B`. A certificate supplies projection and combination maps between `Out_C(d composed e)` and the compatible product of the component outcome relations over `B`. The maps preserve applicable observations, identities, multiplicities, evidence, resource validity and conditions governing subsequent use. Their two round trips preserve the specified contextual observations. Any commutation claim also requires that exchanging the two components preserves the same complete interpretation.

For an exact finite observation view with shared boundary `B` and disjoint private fields `L` and `R`, the factorisation premise is

```math
 J=\{b\cup l\cup r\mid b\cup l\in L_C,\ b\cup r\in R_C\},
```

where `J` is the complete joint outcome relation and `L_C` and `R_C` are independently supplied complete component outcome relations. Every row has exactly its stated fields, and the boundary values agree under their admitted equality. Equality here is a finite relational premise of the stronger independence certificate, not a replacement for identity, effects, continuation or contextual preservation.

Computing `L_C` and `R_C` merely as projections of `J` tests whether that joint relation can be reconstructed from its own projections. It does not establish that the independently specified components have those outcome sets. For instance, `J={(0,0)}` reconstructs from its projections even if each actual component separately permits both `0` and `1`. Their product has four outcomes, so the alleged independence factorisation fails. Empty relations can satisfy a factorisation equation without establishing that any joint outcome exists. Incomplete coverage leaves the factorisation claim unresolved.

This definition compares mathematical relations; it does not require the engine to perform either component first. It is stronger than joint admissibility. A change that is valid only collectively can lack such a factorisation and still be permitted. Source separation or disjoint variable spellings are not an independence proof.

Conflict for a proposed complete combination is the established emptiness of its applicable joint outcome relation. A proper subset of constraints or a failed sequential decomposition cannot prove it. A finite exact model can decide this relation within its declared carrier. An incomplete symbolic analysis returns unresolved conflict or admissibility.

## I.8 Preservation and permitted variation

A complete change construct defines a semantic boundary and an explicit preservation relation. Its conditions can use symbolic scopes, identity maps or justified dependencies rather than a fixed collection of memory addresses. The reference finite view lists the subjects permitted to vary and the equality or preservation condition for the remainder.

Combining contributions combines their actual conditions under the complete construct. It does not automatically attach a frame to each contribution that freezes another contribution's subject. Conversely, omitting a preservation condition does not authorise arbitrary changes to all unmentioned properties. The containing change contract must state the complete permitted variation.

For `x+y=10`, a complete change from `(4,6)` to `(7,3)` is compatible with preservation of the sum. A per-contribution frame insisting that the other variable remain unchanged contradicts that complete change and is not inferred. If a contract explicitly contains such a frame, it remains a real constraint and can make the combination invalid.

Changes to conditions, term domains or identities require their stated transition and transfer rules even when both endpoint configurations are individually satisfying. Endpoint validity alone is not transition permission.

## I.9 Recursive outcome families and completion

Define the permitted continuations of a configuration by its complete admitted outcome relation and the same definition applied to the resulting configurations. This recursive account retains identities, evidence and the causal relations actually specified. It does not replace a collective event with a total trace of its constituents.

An observation contract identifies a predicate on this continuation structure. It states whether it requests an existential permitted observation, a universal property of all permitted behaviours, a finite completed result or continuing interaction. Finishing one request does not assert termination of the whole family.

Fairness, scheduling priorities and bounded response times are not default mathematical conditions. A contract that promises them must state the relevant relation and its evidence or implementation obligation. An engine that produces one permitted result does not thereby prove a universal continuation property.

## I.10 Contextual equivalence and substitution

Let `Contexts(T)` be the formed programme contexts with one hole of the relevant description/interface category and with compatible free references. For descriptions `d` and `e`, contextual equivalence holds when, in every such context and applicable initial configuration, substitution preserves the full observation relation required by the context and the admissibility of its complete changes. Observations include any result, completion, failure, identity, multiplicity, resource or effect distinction the context's contract exposes.

This definition quantifies over admitted contexts. Equal solution sets in one isolated numerical example are insufficient. Two descriptions with the same current output can differ because one changes a condition that governs a later operation. A context observing that later operation distinguishes them.

A substitution theorem establishes congruence for the single recursive description composition and the other formed contexts it covers. A proposed representation optimisation must provide that theorem or a sufficient construct-specific preservation proof. It cannot select a smaller observation vocabulary solely to conceal a difference.

## I.11 Representation correctness

The interpretation relation `I(s,C)` between an implementation representation and a semantic configuration preserves the observations and complete commitments stated in Section 15.8.2. Source matching, evidence validity and continuation/completion obligations remain part of the correctness account.

For the finite structural fragment, a representation records relationship occurrence origins, participation indices, targets, roles, terms, domains, governing conditions and applicable evidence references. A checked encoder/decoder can reconstruct that semantic view up to permitted renaming of local indices. The reconstruction check preserves separate identical-looking occurrences and repeated participation. It does not merge them into a set when multiplicity is observable.

A private implementation transition either preserves the interpreted configuration as preparation or corresponds to one complete admitted commitment. The finite checker rejects a representation that publishes the intermediate `(7,6)` of the collective sum example. A proof about structural reconstruction alone is not a proof of transition correspondence.

## I.12 Verification and research boundaries

The finite reference kernel exhaustively compares satisfying assignment sets, whole-transition relations and encoded structural views on stated finite carriers. It checks zero, one and multiple solutions; parity versus pairwise reconstruction; distinct identities with equal content; idle occurrences; allowed and rejected continuity; changing term domains; complete change versus endpoint validity; and contextual counterexamples exposing future admissibility.

These finite calculations are executable oracles for their stated cases. The formal definitions above cover symbolic domains through their mathematical relations and proof obligations. General solver completeness and contextual-equivalence decidability are outside the scope of these finite tests.

The relational research covers logic/control separation, model-based relation semantics, global constraints, propagator construction and independently identified relationships [FP-06, FP-08]. Appendix B states the findings and limits of the R1/R2 comparisons. Pollyaxis defines the schema syntax and semantic factorisation account, with the optional reference presentation described in Section I.6.

# Appendix J: Standard interfaces and execution protocols

*Normative library and runner definitions for U-04, U-05 and U-06, adopted 1 November 2026. Existing interface names and dimensional equations retain their meanings.*

## J.1 Interface publication and dependency resolution

A published module interface identifies its module origin, interface revision and content digest; exported binding origins and categories; type and kind descriptors; callable contracts; mathematical and evidence rules; effect and resource interfaces; and required dependency interfaces. Its public signature contains no unresolved private name with no admitted abstraction.

A programme input supplies an explicit dependency lock mapping module origins to exact interfaces. Resolution precedes semantic interpretation. A differing library revision cannot silently substitute for the identity, grouping, trust or evidence assumptions in that input. An unavailable dependency is an interface-resolution failure, not an empty module.

Interface references are identity preserving. Two paths to one origin produce one entity. Two origins with matching printed signatures remain distinct until the applicable equality or equivalence rule establishes the required judgement. Export validation checks every reachable public type, predicate, contract, observation and proof dependency rather than only the top-level name list.

The primitive library below is an explicit dependency. Literal bindings are supplied in the resolved language environment, not through a hidden wildcard import. A literal can have the descriptor named by that environment while an unqualified type name still requires ordinary lexical availability.

## J.2 Core values and outcomes

The core interface contains these descriptor families:

| Descriptor | Mathematical meaning |
|---|---|
| `Core::Boolean` | The two values true and false. Unknown evidence is not a third Boolean value. |
| `Core::Unit` | One value, represented by the admitted empty record. |
| `Core::Scalar` | One Unicode scalar value excluding surrogate code points. |
| `Core::Text` | A finite sequence of Unicode scalar values. Content is not implicitly normalised. |
| `Core::Byte` | An integer in the closed interval 0 through 255. |
| `Core::Bytes` | A finite sequence of bytes. |
| `Core::Integer` | Mathematical arbitrary-precision integers. Resource exhaustion is not arithmetic wraparound. |
| `Core::Natural` | Nonnegative integers with their admitted constructor and comparison rules. |
| `Core::Rational` | Equivalence classes of integer numerator and nonzero denominator, with canonical positive-denominator normal form for reference calculations. |
| `Core::Option::<T>` | `Some(value:T)` or `None()`. It carries ordinary data absence, not unresolved proof. |
| `Core::Result::<T,E>` | `Ok(value:T)` or `Error(error:E)` for the operation's declared application outcomes. |
| `Evidence::Decision` | `Established(certificate)`, `Refuted(counterevidence)` or `Unresolved(obligations)` under a stated proposition and scope. |
| `Collections::List::<T>` | The inductive finite list with `Empty()` and `Item(value:T,rest:List<T>)`. |
| `Collections::FiniteSet::<T>` | A finite extension under an explicitly supplied equality contract. |
| `Collections::FiniteMap::<K,V>` | A finite mapping under its explicit key-equality contract. |
| `Evidence::Certificate` | An opaque certificate with the target, scope, rule and provenance schema in Appendix F. |

A numeric literal with an explicit admitted expected descriptor is interpreted under that descriptor's exact literal contract. With no such expectation, the literal environment assigns integer tokens to `Core::Integer` and decimal fractional or exponent tokens to exact `Core::Rational`. Nominal conversions and operator selection retain their separate rules. A leading sign remains an operator, as in Section 3.2.4.

The core has no implicit floating-point replacement for rational or real mathematics. A finite-precision numerical provider declares its format, rounding, exceptional values and algebraic limitations explicitly. An exact real interface can expose symbolic values and certified observations; general equality or arbitrary exact decimal output is not assumed decidable.

## J.3 Text, bytes and numerical operations

The signatures below are mathematical interface signatures. Generic `T`, `K` and `V` have kind `Type`; omitted effects mean a pure interface. Each result law and failure condition belongs to the published signature.

| Interface | Signature | Contract |
|---|---|---|
| `Text::length` | `Text -> Natural` | Number of scalar values, not encoded bytes or grapheme clusters. |
| `Text::concat` | `(Text,Text) -> Text` | Ordered concatenation of scalar sequences. |
| `Text::at` | `(Text,Natural) -> Option<Scalar>` | Zero-based scalar position for this specific interface; out-of-range gives `None`. |
| `Text::slice` | `(Text,Natural,Natural) -> Result<Text,RangeError>` | Half-open scalar interval. Require the start to be no greater than the end, and the end no greater than the length. |
| `Text::equal` | `(Text,Text) -> Boolean` | Exact scalar-sequence equality. |
| `Text::encodeUtf8` | `Text -> Bytes` | Exact UTF-8 encoding of scalar values. |
| `Text::decodeUtf8` | `Bytes -> Result<Text,EncodingError>` | Reject malformed UTF-8; no replacement character is inserted silently. |
| `Bytes::length` | `Bytes -> Natural` | Number of bytes. |
| `Bytes::at` | `(Bytes,Natural) -> Option<Byte>` | Zero-based byte lookup. |
| `Bytes::concat` | `(Bytes,Bytes) -> Bytes` | Ordered byte concatenation. |
| `Integer::add`, `subtract`, `multiply` | `(Integer,Integer) -> Integer` | Exact integer operations. |
| `Integer::compare` | `(Integer,Integer) -> Ordering` | `Less`, `Equal` or `Greater` under the ordinary integer order. |
| `Integer::divide` | `(Integer,Integer) -> Result<Division,ZeroDivisor>` | For nonzero divisor return quotient and remainder under the declared Euclidean law `a=b*q+r`, `0<=r<abs(b)`. |
| `Rational::make` | `(Integer,Integer) -> Result<Rational,ZeroDivisor>` | Construct the exact fraction and normalise its representation. |
| `Rational::add`, `subtract`, `multiply` | `(Rational,Rational) -> Rational` | Exact rational operations. |
| `Rational::divide` | `(Rational,Rational) -> Result<Rational,ZeroDivisor>` | Exact quotient when the second value is nonzero. |
| `Rational::compare` | `(Rational,Rational) -> Ordering` | Exact comparison, independent of floating-point rounding. |

These names do not activate symbolic operators automatically. An explicit arithmetic operator module can export the corresponding declarations under Appendix E. Text concatenation and integer addition remain different declared meanings even if both use `+` in separately activated interfaces.

## J.4 Collections and callable contracts

| Interface | Signature | Contract |
|---|---|---|
| `List::length` | `List<T> -> Natural` | Finite inductive length. |
| `List::first` | `List<T> -> T` | Requires the exact list to be nonempty. |
| `List::headOption` | `List<T> -> Option<T>` | `None` on the empty list and `Some(head)` otherwise. |
| `List::tail` | `List<T> -> List<T>` | Requires nonemptiness and returns the strict structural tail. |
| `List::map` | `(fn(T)->U,List<T>) -> List<U>` | Preserve list roles and apply the callable to each required element observation. Complete-result observation requires every applicable callback obligation. |
| `List::foldLeft` | `(fn(A,T)->A,A,List<T>) -> A` | The named left recurrence defines its predecessor order. The interface does not claim permutation invariance. |
| `FiniteSet::make` | `(List<T>,Equality<T>) -> FiniteSet<T>` | Remove duplicates under the supplied admitted equality; preserve no accidental input order as set meaning. |
| `FiniteSet::contains` | `(FiniteSet<T>,T) -> Boolean` | Exact finite membership under the retained equality contract. |
| `FiniteSet::union`, `intersection` | `(FiniteSet<T>,FiniteSet<T>) -> FiniteSet<T>` | Require compatible equality meanings and return the corresponding exact extension. |
| `FiniteMap::lookup` | `(FiniteMap<K,V>,K) -> Option<V>` | Exact lookup under its retained key equality. |
| `FiniteMap::insert` | `(FiniteMap<K,V>,K,V) -> FiniteMap<K,V>` | Return a new map replacing the value at an equal key. The old immutable map is unchanged. |
| `FiniteMap::remove` | `(FiniteMap<K,V>,K) -> FiniteMap<K,V>` | Return the map without that key. |

`Equality<T>` is an admitted equality interface with its reflexivity, symmetry, transitivity and substitution conditions. Hashing is an implementation mechanism compatible with that equality, not its definition. A nominal reference equality interface compares origin identity rather than display text.

## J.5 Dimensional descriptor families

`Space<S>` carries an admitted exact coordinate description within structural family `S`. `Coordinate<S>` carries a complete assignment to the required occurrences of its exact space. `Values<S,T>` carries an indexed value with element descriptor `T`. The exact space is retained with the value; equal generic family arguments alone do not establish equal runtime domains.

`Slot<S>`, `CoordinateBindings<S>`, `Permutation<S,U>`, `BackMap<U,S>`, `Embedding<S,U>` and `Projection<S,U>` are opaque typed interfaces whose target identities and domain conditions are part of their contracts. The two arguments of `BackMap<U,S>` denote target and source respectively. An `Embedding<S,U>` maps source coordinates forward into the target. Those orientations are not interchangeable.

`AxisReference` retains an established nominal axis identity. A static axis entity can supply an axis argument in its generic role and its admitted reference in a value role. A runtime reference carries its actual identity; matching descriptions do not infer that it equals a static axis.

The following signatures complete the named dimensional surface. `Dynamic` is the structure family defined in G.5. Dependent result conditions retain the exact actual spaces even when their source descriptor uses `Dynamic`.

| Interface | Signature | Exact conditions and result |
|---|---|---|
| `axisDescription` | `Domain<C> -> AxisDescription<C>` | A formed initial coordinate domain; no universal prohibition on later domain change. |
| `identified` | `(AxisReference,Domain<C>) -> Space<Dynamic>` | One identified occurrence retaining that exact axis and coordinate domain. |
| `positional` | `OrderedDomain<C> -> Space<Dynamic>` | One positional occurrence with its admitted coordinate enumeration. |
| `scalarSpace` | `() -> Space<ScalarStructure>` | The singleton empty coordinate domain. |
| `product` | `(Space<S>,Space<U>) -> Space<ProductStructure<S,U>>` | Separate occurrence roles and Cartesian product of the complete domains. |
| `subspace` | `(Space<S>,JointDomain<S>) -> Space<Dynamic>` | Require the selected joint domain to be a subset and retain all occurrence descriptions. |
| `generate` | `(Space<S>,fn(Coordinate<S>)->T) -> Values<S,T>` | For every admitted coordinate, use the producer's corresponding defined result and obligations. |
| `spaceOf` | `Values<S,T> -> Space<S>` | Return the exact descriptor carried by this value. |
| `slots` | `Space<S> -> SlotDescription<S>` | Retain occurrence identities and any ordering. No enumeration of an unordered or symbolic family is invented. |
| `domain` | `Space<S> -> JointDomain<S>` | The complete coordinate relation, not its rectangular envelope. |
| `axisOf` | `Slot<S> -> AxisReference` | Requires an identified occurrence. |
| `coordinateDomain` | `Slot<S> -> DomainDescription` | A typed opaque domain description preserving the coordinate category and its observation interface. |
| `coordinate` | `(Space<S>,CoordinateBindings<S>) -> Coordinate<S>` | Exactly the required roles, valid component values and complete joint membership. |
| `at` | `(Values<S,T>,Coordinate<S>) -> T` | The coordinate belongs to the exact value domain and the read is defined. |
| `backmap` | `(Space<S>,Space<U>,fn(Coordinate<U>)->Coordinate<S>) -> BackMap<U,S>` | The candidate read relation is total and single valued on the target and ranges into the source. Formation is distinct from discharge of those premises. |
| `reindex` | `(Values<S,T>,Space<U>,BackMap<U,S>) -> Values<U,T>` | `result(u)=value(backmap(u))`, with all exact source/target identities retained. |
| `reorder` | `(Values<S,T>,Permutation<S,U>) -> Values<U,T>` | Transport the full domain and occurrences through the admitted permutation and coordinate bijection. |
| `restrict` | `(Values<S,T>,JointDomain<S>) -> Values<Dynamic,T>` | Read through the explicitly selected domain inclusion. |
| `slice` | `(Values<S,T>,Slot<S>,CoordinateComponent) -> Values<Dynamic,T>` | Check the component's actual domain and retain the joint-domain fibre. |
| `reshape` | `(Values<S,T>,Space<U>,Bijection<U,S>) -> Values<U,T>` | The exact complete-domain bijection supplies the read orientation. Equal cardinalities alone do not select it. |
| `broadcast` | `(Values<S,T>,Space<U>) -> Values<ProductStructure<S,U>,T>` | `result(q,e)=value(q)`, including the empty extra-domain case. |
| `lift` | `(Values<S,T>,Space<U>,fn(Coordinate<S>,T,Coordinate<U>)->V) -> Values<ProductStructure<S,U>,V>` | The supplied pure rule defines every required output coordinate. |
| `extend` | `(Values<S,T>,Space<U>,Embedding<S,U>,fn(Coordinate<U>)->T) -> Values<U,T>` | Injective preservation of every old coordinate; initialise exactly the complement of its image. |
| `collapse` | `(Values<S,T>,Projection<S,U>) -> Values<U,T>` | The projection is surjective and the value is constant on every fibre. |
| `reduce` | `(Values<S,T>,Projection<S,U>,Reducer<S,U,T,V>) -> Values<U,V>` | The explicit reducer defines fibre results, empty fibres, grouping, ordering and completion. |
| `interpolate` | `(Values<S,T>,Space<U>,Interpolation<S,U,T,V>) -> Values<U,V>` | The admitted method states sampling, geometry, boundary and synthesis laws. |
| `map` | `(fn(T)->V,Values<S,T>) -> Values<S,V>` | Preserve the exact space and apply the element function pointwise. |
| `align` | `(Values<S,T>,Values<U,V>,Correspondence<S,U>,DomainPolicy) -> Alignment<T,V>` | Establish the exact selected result domain and tagged `Present` or `Absent` views. |
| `fill` | `(AlignedSide<S,T>,fn(Coordinate<S>)->T) -> Values<S,T>` | Call the provider only at coordinates established absent; preserve admitted present values. |
| `freshAxis` | `AxisDescription<C> -> AxisReference`, operation with `IdentityCreation` | Commit a fresh identity under the complete creation contract. |

A `DomainDescription` or `CoordinateComponent` preserves its hidden type witness and admits only its stated observation and checking operations. It is not an untyped escape allowing arbitrary values to be inserted into a coordinate. A compatible typed view requires the corresponding evidence.

`DomainPolicy` has the already adopted `Exact`, `Inner`, `Outer`, `Left` and `Right` constructors. A user-defined policy supplies its result-domain and read laws. `Present(value)` and `Absent()` represent established data presence. Unresolved membership remains an unresolved checking result rather than either constructor.

## J.6 Pure mathematical and relationship interfaces

`Recursion` exposes the native contract constructors and descriptor families in D.8.3, with their source-matching and certificate requirements in D.8.9. `Types::Nu` exposes the native observation formation conditions in G.3.

`Relations::solve` takes an immutable relation description, supplied information, requested observations and a `QueryContract`; it returns the query outcomes in I.5. Its pure meaning and completion claim depend on the selected query contract. `Relations::observe` over a live occurrence is an operation with the occurrence's observation effect contract.

`Relations::create`, `change`, `suspend`, `terminate` and `reactivate` are exposed only for kinds that define those operations. Each takes an occurrence or kind reference, typed proposed content and the applicable evidence context, and returns a declared result variant. The existence of a library name is not a universal lifecycle permission.

`Changes::contribute` forms an identified symbolic contribution under a declared source construct. `Changes::compose` is the one associative recursive description-composition interface. `Changes::assess` returns established admissible with a certificate, established inadmissible with counterevidence, or unresolved. `Changes::commit` is an operation that revalidates the required scope and atomically establishes the complete result. A stale assessment certificate is not reused without its applicability check.

## J.7 External services and resource interfaces

| Interface | Signature and category | Provider responsibility |
|---|---|---|
| `Files::open` | Operation `(Path,OpenMode) -> Result<File,FileError>` | Establish the resource origin, permissions, encoding policy and ownership contract. |
| `Files::read` | Operation `(File,Natural) -> Result<Bytes,FileError>` | At most the requested bytes; distinguish end-of-file, application error and provider uncertainty. Preserve the declared cursor/concurrency relation. |
| `Files::write` | Operation `(File,Bytes) -> Result<WriteReceipt,FileError>` | Receipt states the actual committed extent and durability guarantee. No implicit all-or-nothing external write. |
| `Files::close` | Operation `File -> Result<Unit,FileError>` | On a successful committed close, invalidate further protected uses under the resource contract. Aliases retain the same origin. |
| `Network::request` | Operation `(Request,NetworkPolicy) -> NetworkOutcome` | State connection, encoding, authentication and external-attempt semantics; distinguish response, rejection and unknown remote outcome. |
| `Console::write` | Operation `Text -> Result<WriteReceipt,ConsoleError>` | External output is observable; local rollback does not erase it. |
| `Console::read` | Operation `ReadContract -> Result<Text,ConsoleError>` | State blocking/completion, encoding and cancellation behaviour. |
| `Errors::describe` | Pure `ApplicationError -> Text` | Human-readable description without reclassifying a language or engine diagnostic. |

`Path`, `Request`, policies, receipts and error families are nominal interfaces with explicitly published representations or opaque observation contracts. Provider strings in source resolve through the provider manifest; they are not commands or URLs to execute. An external binding includes ABI-independent value representation, callback/reentrancy rules, resource validity and evidence authority. The wire protocol specifies those independently of host-language object layout.

## J.8 Entry and observation protocol

An executable request identifies the specification profile, source and dependency digests, selected entry origin, argument representations, admitted provider interfaces, trust policy and the requested observation/completion contract. A library request can omit an entry. Several source `entry` directives require an explicit selection or a diagnostic.

The request is validated before execution against the entry's type, contract, effects and resource permissions. Input decoding creates no nominal identity merely by repeating a name. References are resolved through authorised handles with their origin and validity metadata.

A session can carry several independent observation requests. Each response identifies the request and one of these outcomes: a justified completed result; a continuing admitted interaction with its observation handle; established invalidity; unresolved required evidence; a declared application failure; a cancellation outcome; or engine failure. The response does not infer that every other request has stopped.

The runner uses a versioned tagged encoding. Finite records and variants include their type origin and field/tag roles. Integers use exact decimal strings, rationals use exact numerator/denominator pairs, bytes use an explicitly named binary encoding, and text retains its scalar content. Infinite objects, exact real observations and live resources use typed handles and observation contracts. JSON field order is not semantic.

### J.8.1 Finite scalar wire profile

The executable finite value profile uses these exact objects:

| Descriptor | Required object fields | Validation |
|---|---|---|
| Boolean | `type="Boolean"`, `value` | `value` is a JSON Boolean, not the integer zero or one. |
| Integer | `type="Integer"`, `decimal` | Decimal text matches `0` or an optional minus followed by a nonzero digit and further digits. No `-0`, leading zeroes or implicit machine-number conversion. |
| Rational | `type="Rational"`, `numerator`, `denominator` | Canonical integer text; denominator is positive; numerator and denominator are reduced. Zero is `0/1`. |
| Text | `type="Text"`, `value` | The decoded text contains only Unicode scalar values. An isolated surrogate is rejected. |
| Bytes | `type="Bytes"`, `hex` | An even-length sequence of lowercase hexadecimal digits. |

No additional fields are accepted in these objects. An unknown type tag is an unsupported encoding profile, not a request for coercion. A record, variant, resource or infinite object needs its separately published typed schema and authority; it is not covered by this five-constructor codec. JSON member uniqueness and scalar-text checks are performed before interpreting the object. RFC 8259 records the interoperability problems of duplicate members and unpaired surrogate escapes [FP-10].

A command-line adapter assigns process status `0` for a completed requested result, `2` for invalid input/source, `3` for unresolved required evidence, `4` for provider or engine failure and `5` for completed cancellation. These numbers belong to the adapter protocol. A continuing service reports through its session protocol.

## J.9 Reproducibility and conformance

A run record retains the exact source, resolved interface digests, entry and observation contract, provider/trust profiles, checker and engine versions, expected and actual results, and the certificate or diagnostic references needed to reproduce the claim. Sensitive provider credentials are not copied into public evidence records.

Library conformance checks compare each operation against its stated result and failure relation. Finite exact reference tests cover text indexing/UTF-8 rejection, Euclidean division, collection equality, dimensional transformations and identity preservation. Provider simulations test uncertain external outcomes and cancellation. Real service guarantees require evidence for the applicable provider interface.

**Research basis.** The adopted module and library boundaries supply the requirements. Haskell's published language/library separation and the [specification sources](#a3-programming-language-specification-and-conformance-sources) support explicit interfaces [FP-01]. The exact standard-library surface, descriptor packaging, literal defaults and runner protocol here are adopted language rules. Provider behaviour remains separately evidenced.

# Appendix K: Integrated grammar, diagnostics and conformance

*Normative integrated grammar, diagnostic and conformance rules for U-02, U-03, U-12 and U-15, adopted 1 November 2026. The integrated grammar includes Appendices D–J.*

## K.1 Source profile and lexical productions

The lexical profile is the adopted Unicode 18.0.0 profile. The scanner consumes release-specific `UnicodeData.txt`, `DerivedCoreProperties.txt` and `DerivedNormalizationProps.txt`. Full normalisation verification also uses that release's `NormalizationTest.txt`. A manifest records the source URLs, exact bytes and SHA-256 digests, with the release information and licence notice retained. The loader validates that manifest before using the tables. Missing inputs block that check; they do not activate a fallback to the host's installed Unicode database.

The setup tool obtains those files from the explicit `18.0.0` directory, or validates supplied copies. It publishes the manifest only after the required inputs pass its release and integrity checks. Normal verification performs no network fetch. A locally recorded digest detects later alteration but is not a publisher signature or proof of authentic provenance. Normalisation and identifier references are pinned to the Unicode 18.0.0 revisions [FP-09, FP-12].

The lexical grammar uses these definitions:

```ebnf
ascii-digit ::= "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" ;
hex-digit ::= ascii-digit | "a" | "b" | "c" | "d" | "e" | "f"
                         | "A" | "B" | "C" | "D" | "E" | "F" ;
decimal-integer ::= ascii-digit, { ascii-digit } ;
binary-integer ::= ( "0b" | "0B" ), ( "0" | "1" ), { "0" | "1" } ;
octal-integer ::= ( "0o" | "0O" ), octal-digit, { octal-digit } ;
hex-integer ::= ( "0x" | "0X" ), hex-digit, { hex-digit } ;
exponent ::= ( "e" | "E" ), [ "+" | "-" ], ascii-digit, { ascii-digit } ;
decimal-number ::= decimal-integer,
                   [ ".", ascii-digit, { ascii-digit } ], [ exponent ] ;
identifier ::= identifier-start, { identifier-continue } ;
escaped-identifier ::= "`", identifier, "`" ;
```

`octal-digit` is an ASCII digit from zero to seven. `identifier-start` is underscore or Unicode 18 `XID_Start`, excluding default-ignorable characters. `identifier-continue` is Unicode 18 `XID_Continue` with the same exclusion. The full normalised identifier is then compared with the reserved-word table. Escaping changes its source category, not its normalised name.

A numeric token followed immediately by a character that would continue an identifier or numeral is malformed when the combined token violates the numeric grammar. This catches underscores, invalid radix digits and attached suffixes rather than silently splitting them. The longest-token rule still gives `1..3` three tokens with no fractional token.

Text and scalar literals follow Section 3.2.5 exactly. Escape decoding checks the admitted escape list, one to six hex digits in `u{...}`, the scalar range and surrogate exclusion. A scalar literal must decode to one scalar. Raw text uses its matching hash delimiter, and raw physical line endings are converted as specified. Contents are not normalised as identifiers.

The operator scanner takes the longest permitted glyph sequence independent of imported definitions. It recognises comments and structural punctuation before accepting them as operators. Nonspacing marks can extend a permitted mathematical glyph but cannot start an arbitrary operator. Forbidden controls and default-ignorable glyphs retain the adopted errors. Generic closing `>` handling is restricted to the syntactic generic context.

## K.2 Source locations

A source object retains the original UTF-8 bytes and an index connecting byte offsets to logical line and Unicode scalar columns. CRLF is one logical newline while retaining its two original bytes. A diagnostic span is a half-open byte interval `[start,end)` in a named source object, with the corresponding logical line/column pair for display.

Tokens retain original spelling, normalised identifier or operator spelling where applicable, decoded literal value and their original span. Normalisation never rewrites the source buffer used by diagnostics. An escaped identifier's span includes its backticks while its semantic name does not.

Malformed UTF-8 is a lexical error at the original byte range. Recovery does not replace bad bytes with an invented identifier. Documentation comments can be retained as separate source records; they create no execution or proof instruction.

## K.3 Keyword and contextual-word integration

The adopted integrated profile adds `requires`, `recursive`, `operator`, `prefix`, `infix`, `postfix`, `group`, `associativity`, `precedence`, `above`, `applies`, `proof`, `assumes`, `proves`, `evidence`, `by`, `conclude`, `relation`, `semantics`, `term`, `condition` and `observation` in the grammatical roles defined by the integrated grammar in Section K.4.

`left`, `right` and `none` are contextual association words in a grouping declaration. They remain ordinary identifiers elsewhere, including operand parameter names. The parser validates their exact spelling in the association position. This distinction prevents the operator example's parameters from becoming illegal merely because the grouping vocabulary uses the same words.

The adopted integrated profile includes the new reserved words. A tool records the specification profile it parsed. Legacy profiles retain their original reserved-word sets and must be identified as such.

## K.4 Integrated grammar

The following single grammar defines the adopted source productions. Each nonterminal has one controlling production. The notation is the EBNF defined in Section 3.3. Static rules for association words, fixity arity, scope, types, operator grouping, proof authority and evidence remain separate.

```ebnf
source ::= { source-item, [ ";" ] }, EOF ;

item ::= value-declaration | function-declaration | axis-declaration
       | predicate-declaration | check-item ;

value-declaration ::= "let", IDENT, [ ":", descriptor ], "=", expression ;

function-declaration ::= "fn", IDENT, [ generic-parameters ],
                         "(", [ parameters ], ")", "->", result-descriptor,
                         [ obligation-clause ], "=", expression ;

axis-declaration ::= "axis", IDENT, "=", expression ;

predicate-declaration ::= "predicate", IDENT, [ generic-parameters ],
                          "(", [ parameters ], ")",
                          [ obligation-clause ], "=", expression ;

check-item ::= "check", expression, [ "by", proof-application ] ;

parameters ::= parameter, { ",", parameter }, [ "," ] ;

parameter ::= IDENT, ":", descriptor ;

generic-parameters ::= "[", generic-parameter,
                       { ",", generic-parameter }, [ "," ], "]" ;

generic-parameter ::= IDENT, [ ":", descriptor ] ;

descriptor ::= named-descriptor | callable-descriptor ;

descriptor-atom ::= reference-name | "(", descriptor, ")" ;

reference-name ::= IDENT, { "::", IDENT } ;

expression ::= local-expression | quantified-expression | operator-chain ;

quantified-expression ::= quantifier, IDENT, "in", operator-chain,
                          ":", quantified-body ;

quantifier ::= "forall" | "exists" ;

quantified-body ::= quantified-expression | { "not" }, postfix ;

operator-chain ::= { operator }, postfix,
                   { operator, { operator }, postfix }, { operator } ;

operator ::= SYMBOL | qualified-symbol
           | "not" | "and" | "or" | "implies" ;

postfix ::= primary, { postfix-suffix } ;

primary ::= reference-name | literal | "(", expression, ")"
          | record-expression | lambda-expression | if-expression | match-expression ;

postfix-suffix ::= call-suffix | index-suffix | generic-suffix | field-suffix ;

call-suffix ::= "(", [ expression-list ], ")" ;

index-suffix ::= "[", [ expression-list ], "]" ;

expression-list ::= expression, { ",", expression }, [ "," ] ;

generic-suffix ::= "::", "<", generic-argument,
                   { ",", generic-argument }, [ "," ], ">" ;

generic-argument ::= postfix | callable-descriptor | grouped-callable-descriptor ;

literal ::= NUMBER | TEXT | SCALAR | "true" | "false" ;

source-item ::= module-declaration | entry-declaration | module-item ;

module-declaration ::= "module", reference-name, "{", module-body, "}" ;

module-body ::= { module-item, [ ";" ] } ;

module-item ::= item | import-declaration | export-declaration
              | record-declaration | variant-declaration | alias-declaration
              | operation-declaration | external-declaration
              | recursive-declaration
              | group-declaration
              | precedence-declaration
              | operator-declaration
              | proof-declaration
              | external-evidence-declaration
              | relation-declaration ;

import-declaration ::= "import", reference-name, [ "as", IDENT ]
                     | "from", reference-name, "import", "{", import-list, "}" ;

import-list ::= import-entry, { ",", import-entry }, [ "," ] ;

import-entry ::= reference-name, [ "as", IDENT ]
               | "operator", reference-name, [ "as", IDENT ] ;

export-declaration ::= "export", "{", [ export-list ], "}" ;

export-list ::= export-entry, { ",", export-entry }, [ "," ] ;

export-entry ::= reference-name, [ "(", "..", ")" ], [ "as", IDENT ] ;

record-declaration ::= "record", IDENT, [ generic-parameters ],
                       "{", [ field-list ], "}" ;

field-list ::= field, { ",", field }, [ "," ] ;

field ::= IDENT, ":", descriptor ;

variant-declaration ::= "variant", IDENT, [ generic-parameters ],
                        "{", [ constructor-list ], "}" ;

constructor-list ::= constructor, { ",", constructor }, [ "," ] ;

constructor ::= IDENT, "(", [ parameters ], ")" ;

alias-declaration ::= "alias", IDENT, [ generic-parameters ], "=", descriptor ;

operation-declaration ::= "operation", IDENT, [ generic-parameters ],
                         "(", [ parameters ], ")", "->", result-descriptor,
                         effect-annotation, [ obligation-clause ],
                         "=", expression ;

effect-annotation ::= "effects", "(", [ effect-list ], ")" ;

effect-list ::= reference-name, { ",", reference-name }, [ "," ] ;

external-declaration ::= "external", "type", IDENT, [ generic-parameters ]
                      | "external", "fn", IDENT, [ generic-parameters ],
                        "(", [ parameters ], ")", "->", result-descriptor,
                        [ obligation-clause ], "=", TEXT
                      | "external", "operation", IDENT, [ generic-parameters ],
                        "(", [ parameters ], ")", "->", result-descriptor,
                        effect-annotation, [ obligation-clause ], "=", TEXT ;

entry-declaration ::= "entry", reference-name ;

local-expression ::= "local", "{", { local-item, [ ";" ] }, "}",
                     "in", expression ;

local-item ::= value-declaration | function-declaration
             | predicate-declaration | check-item
              | recursive-declaration
              | proof-declaration ;

lambda-expression ::= "lambda", "(", [ parameters ], ")", "->", result-descriptor,
                      [ obligation-clause ], "{", expression, "}" ;

if-expression ::= "if", "(", expression, ")", "{", expression, "}",
                  "else", "{", expression, "}" ;

match-expression ::= "match", "(", expression, ")", "{", { match-arm }, "}" ;

match-arm ::= "case", reference-name, "(", [ pattern-bindings ], ")",
              "->", expression, ";"
            | "else", "->", expression, ";" ;

pattern-bindings ::= pattern-binding, { ",", pattern-binding }, [ "," ] ;

pattern-binding ::= IDENT ;

record-expression ::= named-descriptor, "{", [ field-initialisers ], "}" ;

field-initialisers ::= field-initialiser, { ",", field-initialiser }, [ "," ] ;

field-initialiser ::= IDENT, "=", expression ;

field-suffix ::= ".", IDENT ;

named-descriptor ::= descriptor-atom, { generic-suffix } ;

callable-descriptor ::= unannotated-callable-descriptor, [ obligation-clause ] ;

descriptor-list ::= descriptor, { ",", descriptor }, [ "," ] ;

obligation-clause ::= "requires", "{", { obligation-entry },
                      [ "...", ";" ], "}" ;

obligation-entry ::= expression, ";" ;

callable-parameters ::= parameters | descriptor-list ;

result-descriptor ::= named-descriptor | unannotated-callable-descriptor ;

unannotated-callable-descriptor ::=
                       "fn", "(", [ callable-parameters ], ")", "->", result-descriptor
                     | "operation", "(", [ callable-parameters ], ")", "->", result-descriptor,
                       effect-annotation ;

grouped-callable-descriptor ::= "(", callable-descriptor, ")"
                             | "(", grouped-callable-descriptor, ")" ;

recursive-declaration ::= "recursive", "(", expression, ")", "{",
                          recursive-item, [ ";" ],
                          { recursive-item, [ ";" ] }, "}" ;

recursive-item ::= value-declaration | function-declaration
                 | predicate-declaration | check-item ;

group-declaration ::= "group", IDENT, "associativity", association ;

association ::= IDENT ;

precedence-declaration ::= "precedence", reference-name, "above", reference-name ;

operator-declaration ::= "operator", fixity, TEXT, "as", IDENT,
                         [ generic-parameters ], "(", [ parameters ], ")", "->",
                         result-descriptor, "group", reference-name,
                         [ applicability-clause ], [ obligation-clause ], "=", expression ;

fixity ::= "prefix" | "infix" | "postfix" ;

applicability-clause ::= "applies", "{", { obligation-entry }, "}" ;

qualified-symbol ::= reference-name, "::", "(", SYMBOL, ")" ;

proof-declaration ::= "proof", IDENT, [ generic-parameters ],
                      "(", [ parameters ], ")", [ proof-assumptions ],
                      "proves", expression, "{", { evidence-step },
                      "conclude", reference-name, ";", "}" ;

proof-assumptions ::= "assumes", "{", { proof-assumption }, "}" ;

proof-assumption ::= IDENT, ":", expression, ";" ;

evidence-step ::= "evidence", IDENT, ":", expression,
                  "by", proof-application, ";" ;

proof-application ::= reference-name, [ generic-suffix ],
                      "(", [ expression-list ], ")" ;

relation-declaration ::= "relation", IDENT, [ generic-parameters ],
                        "(", [ parameters ], ")", "semantics", reference-name,
                        "{", { relation-item }, "}" ;

relation-item ::= term-declaration | condition-declaration | observation-declaration ;

external-evidence-declaration ::= "external", "evidence", IDENT,
                      [ generic-parameters ], "(", [ parameters ], ")",
                      [ proof-assumptions ], "proves", expression, "=", TEXT ;

term-declaration ::= "term", IDENT, ":", descriptor, [ "=", expression ], ";" ;

condition-declaration ::= "condition", IDENT, ":", expression, ";" ;

observation-declaration ::= "observation", IDENT, ":", descriptor, ";" ;

```

A grammar-reference check verifies that every nonterminal on a right-hand side is defined or belongs to the declared lexical terminal set. It also detects duplicate controlling productions. Grammatical unambiguity requires a separate argument.

The reference parser preserves an explicit ambiguity result. Semantic name or type information cannot choose between syntax trees where the source requires unique grouping. Operator-chain resolution uses E.5 rather than relying on an Earley parser's or host parser's arbitrary first result.

## K.5 Diagnostic record

The diagnostic encoding contains:

| Field | Meaning |
|---|---|
| `schema` | Diagnostic format version. |
| `profile` | Identified specification profile and source-interface revisions. |
| `code` | Stable rule-specific identifier; the existing logical AST identifiers retain their spellings. |
| `phase` | Lexical, syntax, binding, kind, type, applicability, contract, evidence, recursion, effect, execution or engine. |
| `judgement` | Established invalidity, established contradiction, established ambiguity, unresolved judgement or separate engine failure, as applicable. |
| `primary` | Exact source object and byte span. |
| `related` | Other source spans with their roles, not an invented chronological order. |
| `message` | A factual description of the failed or unresolved condition. |
| `obligations` | The exact residual proposition/constraint descriptors and classifications. |
| `evidence` | Certificate, counterexample and provenance references actually used. |
| `dependencies` | The conditions or diagnostics on which this result causally depends. |
| `capability` | An optional separate unsupported-analysis or resource-limit description. |

A missing checker capability is reported separately from any unresolved mathematical judgement. Test records retain both outcomes. Resource exhaustion likewise leaves unsatisfiability unresolved unless an independent certificate establishes it.

Diagnostic ordering in a user interface can be deterministic by source location. That display order does not become a language dependency. Diagnostics carry enough structured data to distinguish `P` from `not P`, literal Boolean guards from unknown propositions and unrelated same-named module declarations.

### K.5.1 Finite propositional certificate encoding

The bounded certificate profile is `pollyaxis.finite-proof/1`. Its envelope has exactly `schema`, `profile`, `scope`, `conclusion`, `assumptions`, `target` and `nodes`. `profile` identifies the language profile under which the certificate is checked. `scope` and the exact target statement are compared with the consuming check's independently supplied context.

A formula is a JSON array: `["true"]`, `["atom", origin]`, `["not", P]`, or `[connective, P, Q]`, where the binary connective is `and`, `or` or `implies`. An atom's resolved meaning is supplied by the finite model interface. This profile does not encode unrestricted quantifiers, typed binders or arbitrary predicate programmes.

`assumptions` maps distinct labels to exact formulas. Each node has exactly `id`, `rule`, `conclusion`, `premises` and `root`. Premises are node references; `root` is a conditional-assumption or trusted-premise label only for its corresponding rule and is null for derived steps. The supported rules are assumption, admitted trusted premise, truth, conjunction introduction and elimination, implication elimination, and complete finite Boolean inference. Unknown rules are unsupported rather than accepted as unchecked strings.

The consumer supplies the allowed trusted roots and the expected assumption context independently of the payload. Exact agreement of scope, profile, conclusion and assumptions is checked before derivation. A node with a trusted label is usable only when that label denotes the admitted statement in the consumer's context. An exported result retains the actually used conditional assumptions and trust dependencies. Copying the envelope into a context without them does not make the proof unconditional.

UTF-8 and JSON structure are validated before semantic checking. Duplicate object members, nonfinite JSON numbers, malformed formula arities, unknown fields and isolated surrogates are rejected. Array order retains premise roles where the rule distinguishes them; the order of node records is irrelevant after reference resolution. K.5's diagnostic record reports malformed representation separately from unresolved or refuted mathematics. A fuller certificate profile must define its extra substitutions, domains and rule data explicitly.

## K.6 Recovery and accumulation

Lexical recovery preserves the original source and reports the exact malformed token or byte range. An unclosed raw literal or comment can prevent reliable tokenisation of the remainder; the tool reports that boundary rather than claiming to have validated the unseen remainder.

Syntactic recovery operates at a grammar-established enclosing scope. It can synchronise on a valid item boundary at that scope's delimiter depth, an explicit terminator or the matching end delimiter. A new item keyword does not repair an unmatched delimiter. A `fn` token inside a result descriptor is not a new declaration boundary.

A recovered region is represented as an invalid source node with its span. The checker does not infer a missing expression, insert a default truth value or install declarations from a region it has not parsed. Independent well-formed declarations can still be analysed where their required bindings do not depend on the invalid region. A dependent diagnostic points back to that region instead of inventing a second mathematical failure.

A diagnostic budget limits reporting work, not language validity. Reaching it records truncated analysis and the unchecked scope. Removing a reported error does not certify declarations that were never checked.

## K.7 Executable conformance records

Every reference test records a stable test identifier, exact clause or rule, test category, input source or mathematical data, supplied fixture interfaces, expected outcome, actual outcome, assertion result and checker version. Source and fixture hashes make the claim reproducible. A permutation test also records the transformed input and the semantic invariant being compared.

The reference package separates these evidence categories:

1. Lexical and structural parser checks.
2. Source-derived scope, formula, contract and certificate checks in the stated supported fragment.
3. Complete finite mathematical reference calculations.
4. Exact symbolic calculations over a specified arithmetic domain.
5. Mathematical proof arguments whose premises and scope are written in the specification.
6. Unexecuted or unresolved general proof and engine-conformance obligations.

A verification record distinguishes `passed`, `failed` and `blocked`. `Blocked` means a prerequisite such as the pinned character data was unavailable and the intended check did not execute. It is included in the unverified scope and is not counted as a successful assertion. An unsupported source fragment is recorded separately from mathematical falsehood. A regression proving that the checker rejects an unsupported input verifies that rejection only.

Each verification claim identifies its category and the profile actually processed. Finite lattice results, recursive source correctness, parsing, nominal validity and effect conformance require evidence for their respective rules.

## K.8 Reference verification coverage

The original reference package contains declared checking fragments for all eight work areas. The evidence categories in K.7 distinguish executed checks from blocked dependencies. U-07 regressions come from parsed source and include negation, Boolean constants and module permutations. U-08 source/certificate cases bind equations and recursion patterns to the actual syntax and reject stale or mismatched claims. Operators use exact finite parse/selection models with declaration permutations. Evidence checks preserve rule authority and alternative grounded support. Type/kind checks use finite syntactic equations and nominal origins. Effect and relational checks compare complete finite outcome relations. Library checks use the explicitly stated exact laws. Diagnostic checks verify spans, classification and deterministic representation.

The original verification compared the reference source and regression assertions with the corrected source checker and independent checks. The report preserved failed results and their original test conditions. Documentation coverage, implemented checker coverage and proof of the complete language are distinct claims.

### K.8.1 Native implementation and verification, 16 November 2026

This account describes the checks on the engine in Laboratory version 29 using specification 0.32.4 and TypeScript source profile 0.32.1. The findings below have that historical scope. Links point to the corresponding subjects in Build 42. They identify the implementation for inspection. They do not reproduce the earlier verification runs or establish conformance for a later build.

**[Encoding and lexical processing](../src/lib/pollyaxis/lexer.ts).** The decoder and scanner preserve original bytes, scalar positions, the initial BOM convention, token extent and invalid-source coverage. Malformed request bytes are rejected before replacement decoding, and request identity retains the exact malformed host string where no valid source encoding exists. Verification covers the complete Unicode scalar carrier, the stated UTF-8 byte classes, identifier positions, supplied canonical-normalisation vectors, reserved spellings and generated comment, numeral, literal and operator families. The accompanying progress and position arguments establish the inspected mechanisms under their admitted Unicode and runtime premises. The original publisher comparison for the confusables table was a separate check. See the [table provenance](../src/lib/pollyaxis/unicode18-data/confusables-extracted-manifest.json).

**[Grammar, binding and grouping](../src/lib/pollyaxis/grammar-parser.ts).** The parser retains the controlling K.4 productions, complete grouping alternatives, contextual generic closers and original source spans. Recovery uses the actual source, module, local, recursive and relationship contexts. Damaged names retain their original causes through lookup, imports, types, contracts and proofs; valid recovered members do not make the damaged source executable. Namespace paths preserve origins and ambiguity, and qualified glyphs follow their lexical binders. Delayed arguments and captures retain caller context through demand analysis and execution. Independent EBNF interpretation, derivation checks, recovery controls and actual source executions support the recorded correspondence arguments.

**[Modules, values, libraries and entry interfaces](../src/lib/pollyaxis/execution-interfaces.ts).** Module closure preserves exact origins, revisions, dependency locks and admitted representation paths. Reexports, aliases and constructor views retain their original owner, specialisation and nested callable conditions. Ordinary records, variants, local expressions, callable values and operation references preserve their checked descriptors and invocation routes through execution. The adopted arithmetic, text, bytes and collection interfaces are checked against independent exact carriers and their stated procedure invariants. Entry selection preserves actual source directives and locked dependency origins. A separate typed profile supports equality references, finite sets and finite maps while retaining the existing scalar wire objects. Authenticated callable handles keep their evaluator, instance, category, effects and scope.

**[Dimensional construction and transformation](../src/lib/pollyaxis/dimensions.ts).** The source and native interfaces preserve complete joint domains, occurrence roles, exact spaces and nominal references through construction, coordinate access and the adopted transformations. The preservation arguments cover backward-map identity, composition, inverse and information conditions, pointwise mapping, reorder, restriction, slice, broadcast, lift, extension, collapse, reduction and interpolation under their stated premises. Deferred reads recheck the consuming scope and required method or domain evidence. Complete observations traverse retained finite container payloads, and external children retain their original admission conditions during transfer. Axes created by commitment require their exact published kind and type throughout the retained dimensional graph. Fresh identity becomes visible through complete semantic commitment.

**[Correspondence through collective execution](../src/lib/pollyaxis/correspondence.ts).** Actual source execution carries exact mappings, uniqueness and ambiguity, complete domain coverage, tagged presence or absence and applicable proof support through the adopted assessment and commitment route. The corrected source interface uses the binary `Changes::compose` contract. Complete result observations retain contained dimensional obligations, and commitment publishes the assessed whole configuration once after its required checks. The conditional preservation argument follows complete publication and observation events; source controls include jointly admissible changes whose proper partial changes fail, changing participation, parity, changed joint domains and changed evidence. At the date of this account, the earlier qualification on dimensional correspondence still required reconciliation.

**[Source demand and callable contracts](../src/lib/pollyaxis/observation-demand.ts).** The completed argument establishes both soundness of represented observation routes and retention of every route permitted by the adopted source equations. It preserves guards, requested argument observations, protected-use conditions, alternatives and conjunctions. Capture-avoiding substitution retains binders, nominal origins and lexical environments; recursive components use their independently checked interpretations. The implementation preserves inferred, complete and partial interfaces, simultaneous clause formation, exact finite quantified conditions, guarded source and provider views, retained callback conditions, callable-coordinate invocation and grounded local evidence. Direct and retained partial observations share their admitted demand laws. Activated operations complete under their effect boundary before captured results escape into pure callables. The argument retains its typing, binding, purity, primitive-law, recursion and evidence premises.

**[Recursive interpretation](../src/lib/pollyaxis/source-recursion.ts).** The native profiles in D.8.9.3 connect the extended equation, finite, ranked, continuous, productive, generic and approximation procedures to exact source extraction, checked theorem premises and requested observations. Complete targets retain declaration extent, captures, selected operators, descriptors, equations and source conditions. Live observation authority remains attached to the immutable checked interpretation. The investigation used source and mathematical arguments, independent oracles and controls that initially failed.

**[Operator, proof and recursion integration](../src/lib/pollyaxis/source-operators.ts).** Selected operator identity and invocation conditions remain present through imported and local helpers, returned callables, proof aliases and recursive certificates. Dependency analysis follows the authenticated selected application; recursive components retain exact extent, independent evidence and active source checks. Invocation-sensitive recursive state preserves distinct calls, and source check activation follows the applicable guard. The uniform generic and pure-body correspondence results are stated in D.8.9.4. Their evidence includes the final checked pure-expression dispatch mapping, actual source execution cases, targeted regressions after the final evidence-transfer corrections and a focused source typecheck.

As of 16 November, further theory-specific proof procedures and programme-wide proof integration remained open. The checks on recursive data, diagnostics, collective behaviour and representation also had outstanding obligations. The resource and provider corrections had been verified locally. Acceptance of a live provider requires the intended implementation, admitted profiles and bindings, configuration, authorised resources and observed service guarantees.

### K.8.2 Inspecting the implementation

The later comparison on 29 November 2026 matched all 6,712 advisory mappings with the original Unicode file after normalisation. The [published table](../src/lib/pollyaxis/unicode18-data/confusables-extracted.txt) retains its separate extraction identity. The scope of the dimensional correspondence result was also reconciled on 29 November. It covers the specified contracts and coverage policies in [Section 6.7](#67-dimensional-correspondence-and-domain-policies). The direct component-table procedure remains finite.

**[IV-R](../research/implementation.md#iv-r)** · Follow the [formation of observation demands](../src/lib/pollyaxis/observation-demand.ts), [function contracts](../src/lib/pollyaxis/contracts.ts) and [interpretation of recursion](../src/lib/pollyaxis/source-recursion.ts). The dependencies of the correspondence argument are stated in D.4.4 and D.8.9.

**[IV-T](../research/implementation.md#iv-t)** · The table links each verification subject to the corresponding implementation. The [source checks](../tools/verify.mjs) exercise the grammar, version, starter programmes, seating checks and image queries. Their results apply to those examples.

## K.9 Cross-section consistency

The consistency pass checks terminology and source profiles, introduced keywords, grammar definitions, section references, named library arities, contract-mode status, exact nominal origins, proof-versus-proposition distinctions, partial versus complete annotations, partial recursion versus partial annotations, and protected-use timing. It also checks every worked source block against the appropriate structural parser or labels it as a supplied-interface schematic.

Appendices D–K contain the eight technical subjects, with their definitions indexed in the [glossary](#appendix-c-glossary-and-language-reference). Mathematical obligations remain unresolved until the required evidence establishes completion.

## K.10 Research references for the adopted extensions

These sources are mathematical or language-design precedents. The exact Pollyaxis source forms and integration rules are adopted project-specific definitions. See [the design investigations](../research/README.md) and [academic references](../research/sources.md) for the sources by subject.

**[FP-01]** Marlow, S. (ed.) (2010), *Haskell 2010 Language Report*, Chapters 3–5 and the language/library interface. Fixity, signatures, expression meaning and modules. https://www.haskell.org/onlinereport/haskell2010/

**[FP-02]** Swift project, *The Swift Programming Language*, “Advanced Operators” and “Declarations”. Explicit operator/fixity and precedence-group mechanisms. https://docs.swift.org/swift-book/documentation/the-swift-programming-language/advancedoperators/ ; https://docs.swift.org/swift-book/documentation/the-swift-programming-language/declarations/

**[FP-03]** Lean contributors, *Lean Language Reference*, “Validating a Lean Proof” and “Axioms”; *Theorem Proving in Lean*, “Propositions and Proofs”. Proof-checking and assumption boundaries, not a Pollyaxis backend. https://lean-lang.org/doc/reference/latest/ValidatingProofs/ ; https://lean-lang.org/doc/reference/latest/Axioms/ ; https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/

**[FP-04]** Dunfield, J. and Krishnaswami, N. R. (2021), “Bidirectional Typing”, *ACM Computing Surveys* 54(5). DOI 10.1145/3450952. Author manuscript: https://arxiv.org/abs/1908.05839

**[FP-05]** Pierce, B. C. and Turner, D. N. (2000), “Local Type Inference”, *ACM Transactions on Programming Languages and Systems* 22(1). DOI 10.1145/345099.345100.

**[FP-06]** The original publications and exact claim boundaries retained in Investigations 41–52 and Appendix B: Meseguer (1992), conditional rewriting logic; Ehrig and Rosen (1980), graph concurrency; Pratt (1991), geometric concurrency; van Glabbeek and Plotkin (2009), configuration structures. These precedents do not identify source order with semantic order or prove the proposed Pollyaxis algebra.

**[FP-07]** Gray, J. (1981), “The Transaction Concept: Virtues and Limitations”, *VLDB*, pp. 144–154; the primary transaction and atomicity sources retained in Investigations 48–50. External effects require the actual provider's guarantees.

**[FP-08]** The source-checked relational record in Appendix B: Kowalski (1979); van Emden and Kowalski (1976); Codd (1970); Régin (1994); Radul and Sussman (2009); the relationship-identity and continuity sources RS-12–RS-17. Their domains and limitations remain those stated in that record.

**[FP-09]** Unicode Consortium, *Unicode Character Database 18.0.0* and UAX #15, *Unicode Normalization Forms*, Unicode 18.0.0, revision 58. Property tables, canonical normalisation and the specified normalisation conformance test. https://www.unicode.org/Public/18.0.0/ucd/ ; https://www.unicode.org/reports/tr15/tr15-58.html

**[FP-10]** Bray, T. (2017), RFC 8259, *The JavaScript Object Notation (JSON) Data Interchange Format*. Used only as a data-encoding precedent, not a language execution model. https://www.rfc-editor.org/rfc/rfc8259


**[FP-11]** Dunfield, J. and Krishnaswami, N. R. (2013). “Complete and Easy Bidirectional Typechecking for Higher-Rank Polymorphism.” ICFP 2013. DOI 10.1145/2500365.2500582. Sections 3.1–3.3 distinguish bound universal variables from solvable existential variables and retain scope conditions. This supports that distinction, not adoption of the paper's higher-rank calculus or its ordered algorithmic context as programme execution order. https://research.cs.queensu.ca/home/jana/papers/bidir/Dunfield13_bidir.pdf

**[FP-12]** Unicode Consortium. UAX #31, *Unicode Identifiers and Syntax*, Unicode 18.0.0, revision 45. Identifier properties and explicit profile restrictions, including the Default Ignorable Exclusion Profile. https://www.unicode.org/reports/tr31/tr31-45.html
