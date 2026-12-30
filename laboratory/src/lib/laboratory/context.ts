import { fileURLToPath } from "node:url";
import { loadUnicode18, type Unicode18Tables } from "../pollyaxis/unicode18.ts";
import { executionInterfaces } from "../pollyaxis/execution-interfaces.ts";
import type { InterfaceEnvironment } from "../pollyaxis/interfaces.ts";

export type LaboratoryContext = { tables: Unicode18Tables; environment: InterfaceEnvironment };
let tables: Unicode18Tables | undefined;
export function laboratoryContext(): LaboratoryContext {
  tables ??= loadUnicode18(fileURLToPath(new URL("../pollyaxis/unicode18-data/", import.meta.url)));
  return { tables, environment: executionInterfaces() };
}
