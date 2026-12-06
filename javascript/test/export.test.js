// `checkExport`: one export, checked on its own. `Composed` is what cronch-protocol's kernel composition forms for
// `theorem obligation : 1 + 1 = 2 := rfl` once it is in kernel form: the construction is declared last, as a
// definition of its goal's type, named `sha256_<content hash>`. `Forged` is the same composition for `True`'s proof
// claimed for `1 + 1 = 2`. Lean 4.35's `leanchecker --from-export` accepts the first and refuses the second with
// "declaration type mismatch".

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { gunzipSync } from "node:zlib";
import { instantiate } from "../index.js";

const lean = await instantiate(
	readFileSync(new URL("../lean.wasm", import.meta.url)),
);
const fixture = (name) =>
	gunzipSync(
		readFileSync(new URL(`fixtures/${name}.ndjson.gz`, import.meta.url)),
	).toString("utf8");

const construction =
	"sha256_af99c6a80d0b98e5560f23f95528120389526dea2a2ada267ea75bca844247a4";

test("a composed export is accepted, and its construction reported", async () => {
	const checked = await lean.checkExport(fixture("Composed"));
	assert.equal(checked.result, "accepted", checked.reason);
	const names = checked.declarations.flatMap((d) => d.names);
	assert.ok(names.includes(construction));
});

test("a term claimed for another type is refused", async () => {
	const checked = await lean.checkExport(fixture("Forged"));
	assert.equal(checked.result, "refused");
	// nanoda reports it by failing the check that the value's type is the declared type.
	assert.match(checked.reason, /def_eq/);
});

// `check` refuses `cheat` as an axiom it doesn't permit. `checkExport` leaves axioms to its caller: it checks the
// export, and reports that `obligation` rests on `cheat`.
test("an export's own axioms are checked, and reported rather than refused", async () => {
	const checked = await lean.checkExport(fixture("Axiom"));
	assert.equal(checked.result, "accepted", checked.reason);
	const obligation = checked.declarations.find((d) =>
		d.names.includes("obligation"),
	);
	assert.ok(obligation.axioms.includes("cheat"), `${obligation.axioms}`);
});

// `Literal` composes `theorem obligation : "ab".length = 2 := rfl`. Lean 4.35's `leanchecker --from-export`
// refuses it ("unknown constant 'String.ofList'", since it adds declarations before the built-ins a literal
// unfolds to); cronch-protocol's `tools/lean4/Check.lean` and nanoda accept it.
test("a composed export with a string literal is accepted", async () => {
	const checked = await lean.checkExport(fixture("Literal"));
	assert.equal(checked.result, "accepted", checked.reason);
});
