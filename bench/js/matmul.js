function matmul(a, b) {
  const n = a.length, m = b.length, p = b[0].length;
  const out = Array.from({ length: n }, () => new Array(p).fill(0));
  for (let i = 0; i < n; i++) for (let j = 0; j < p; j++) { let s = 0; for (let k = 0; k < m; k++) s += a[i][k] * b[k][j]; out[i][j] = s; }
  return out;
}
const n = 220;
const a = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i * j % 7) + 0.5));
const b = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i + j) % 5 - 1));
const c = matmul(a, b);
let t = 0; for (let i = 0; i < n; i++) t += c[i][i];
console.log(t.toFixed(1), c[3][5].toFixed(1));
