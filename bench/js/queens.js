function solve(n) {
  const cols = new Set(), up = new Set(), down = new Set();
  function place(r) {
    if (r === n) return 1;
    let total = 0;
    for (let c = 0; c < n; c++) {
      if (cols.has(c) || up.has(r + c) || down.has(r - c)) continue;
      cols.add(c); up.add(r + c); down.add(r - c);
      total += place(r + 1);
      cols.delete(c); up.delete(r + c); down.delete(r - c);
    }
    return total;
  }
  return place(0);
}
console.log(solve(9));
