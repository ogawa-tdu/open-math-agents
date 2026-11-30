// Run with Node.js. The terminal donor has signed constant term -1.
// Each zero row has one or two children leading to donors, and an optional
// frozen boundary factor. All path choices at branching vertices are tested.
const terminal = { majorant: 1n, signed: -1n, weight: 1n, lengths: [0], path: 0 };
const levels = [[terminal]];
let tests = 0;
for (let size = 1; size <= 4; size++) {
  const trees = [];
  function addRoot(children) {
    for (const cofactor of [2n, 4n]) {
      for (const boundary of [1n, 5n]) {
        const multiplier = cofactor * boundary;
        const product = key => children.reduce((value, child) => value * child[key], multiplier);
        const majorant = product("majorant") + 1n;
        const signed = product("signed") - 1n;
        const weight = product("weight");
        for (let chosen = 0; chosen < children.length; chosen++) {
          const lengths = [];
          let path;
          for (const [index, child] of children.entries()) {
            if (index === chosen) path = lengths.length + child.path;
            lengths.push(...child.lengths);
          }
          lengths[path]++;
          let numerator = weight;
          let denominator = 1n;
          for (const length of lengths) {
            const power = 2n ** BigInt(length);
            numerator *= 2n * power - 1n;
            denominator *= power;
          }
          if (majorant * denominator > numerator || signed > majorant || signed < -majorant) {
            throw new Error("Signed or path bound failed");
          }
          trees.push({ majorant, signed, weight, lengths, path });
          tests++;
        }
      }
    }
  }
  for (const only of levels[size - 1]) addRoot([only]);
  for (let leftSize = 0; leftSize < size; leftSize++) {
    for (const left of levels[leftSize]) {
      for (const right of levels[size - 1 - leftSize]) addRoot([left, right]);
    }
  }
  levels.push(trees);
}
let sharpMajorant = 1n;
for (let length = 0; length <= 64; length++) {
  if (sharpMajorant !== 2n ** BigInt(length + 1) - 1n) throw new Error("Sharp chain failed");
  sharpMajorant = 2n * sharpMajorant + 1n;
}
console.log({ tests, bySize: levels.map(level => level.length) });
