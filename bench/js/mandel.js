function mandel(w, h, limit) {
  let inside = 0;
  for (let py = 0; py < h; py++) {
    const y0 = py / h * 2.4 - 1.2;
    for (let px = 0; px < w; px++) {
      const x0 = px / w * 3.2 - 2.2;
      let x = 0, y = 0, i = 0;
      while (x * x + y * y <= 4 && i < limit) { const t = x * x - y * y + x0; y = 2 * x * y + y0; x = t; i++; }
      if (i === limit) inside++;
    }
  }
  return inside;
}
console.log(mandel(500, 400, 150));
