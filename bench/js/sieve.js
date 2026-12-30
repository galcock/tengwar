function sieve(n) {
  const flags = new Array(n + 1).fill(true);
  flags[0] = flags[1] = false;
  for (let i = 2; i * i <= n; i++) if (flags[i]) for (let j = i * i; j <= n; j += i) flags[j] = false;
  let c = 0;
  for (const f of flags) if (f) c++;
  return c;
}
console.log(sieve(5_000_000));
