function lcs(a, b) {
  const dp = Array.from({ length: a.length + 1 }, () => new Array(b.length + 1).fill(0));
  for (let i = 1; i <= a.length; i++) for (let j = 1; j <= b.length; j++)
    dp[i][j] = a[i - 1] === b[j - 1] ? dp[i - 1][j - 1] + 1 : Math.max(dp[i - 1][j], dp[i][j - 1]);
  return dp[a.length][b.length];
}
let x = "", y = "";
for (let i = 0; i < 2500; i++) { x += String.fromCharCode(97 + i * i % 23); y += String.fromCharCode(97 + i * 7 % 19); }
console.log(lcs(x, y));
