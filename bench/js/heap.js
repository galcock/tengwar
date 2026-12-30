class Heap {
  constructor() { this.a = []; }
  push(x) { const a = this.a; let i = a.length; a.push(x); while (i > 0) { const p = (i - 1) >> 1; if (a[p][0] < x[0] || (a[p][0] === x[0] && a[p][1] <= x[1])) break; a[i] = a[p]; i = p; } a[i] = x; }
  pop() { const a = this.a, r = a[0], x = a.pop(); const n = a.length; if (n) { let i = 0; for (;;) { let c = 2 * i + 1; if (c >= n) break; if (c + 1 < n && (a[c + 1][0] < a[c][0] || (a[c + 1][0] === a[c][0] && a[c + 1][1] < a[c][1]))) c++; if (x[0] < a[c][0] || (x[0] === a[c][0] && x[1] <= a[c][1])) break; a[i] = a[c]; i = c; } a[i] = x; } return r; }
}
const n = 60000, edges = Array.from({ length: n }, () => []);
for (let i = 0; i < n; i++) { for (let k = 1; k < 6; k++) edges[i].push([(i * k * 31 + 7 * k) % n, (i * k) % 97 + 1]); edges[i].push([(i + 1) % n, 50]); }
const dist = new Array(n).fill(1e9); dist[0] = 0;
const h = new Heap(); h.push([0, 0]);
while (h.a.length) { const [d, u] = h.pop(); if (d > dist[u]) continue; for (const [v, w] of edges[u]) { const nd = d + w; if (nd < dist[v]) { dist[v] = nd; h.push([nd, v]); } } }
console.log(dist.reduce((a, b) => a + b, 0));
