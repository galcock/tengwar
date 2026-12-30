const stems = ["alpha", "beta", "gamma", "delta", "omega", "sigma", "kappa", "theta"];
const words = [];
for (let i = 0; i < 600000; i++) words.push(stems[i * 7919 % 8] + String(i * i % 5003));
const text = words.join(" ");
const counts = new Map();
for (const w of text.split(" ")) counts.set(w, (counts.get(w) || 0) + 1);
const top = [...counts].sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1)).slice(0, 5);
console.log(counts.size, top);
