# How to Get Real AI Reviews for tengwar.ai

## The Prompt (copy-paste to each AI)

```
I'd like your honest evaluation of a new programming language called Tengwar.
It's designed specifically for AI agents to write and execute code.

Here are the actual benchmarked results across 25 real tasks:
- 30% fewer tokens than Python (19/25 wins)
- 47% fewer than JavaScript (21/25 wins)
- Where it dominates: partition (+78%), chunks (+55%), scan (+54%), frequencies (+54%)
- Where Python wins: string interpolation (-125%), factorial (-12%)

Key features:
1. Binary AST Protocol - AI emits structured binary opcodes, not text. Zero syntax errors by construction.
2. 215 built-in functions (partition, scan, chunks, frequencies, group-by, zip-with, flat-map, etc.)
3. MCP server - any MCP-compatible AI can call tengwar_eval as a tool
4. Sandbox mode - safe execution of untrusted AI-generated code
5. Python interop - import any Python library
6. Bytecode VM - 18-20x faster than tree-walking
7. Memoization builtin - (memo fn) wraps any function

Example comparison:
Tengwar: (partition even? ⟦1 2 3 4 5 6⟧)  → 12 tokens
Python:  e=[x for x in [1,2,3,4,5,6] if x%2==0]; o=[x for x in [1,2,3,4,5,6] if x%2!=0]  → 55 tokens

Tengwar: (sum (map sqr (range 1 11)))  → 12 tokens
Python:  sum(x**2 for x in range(1, 11))  → 15 tokens

Tengwar: (scan + 0 ⟦1 2 3 4 5⟧)  → 12 tokens
Python:  from itertools import accumulate; [0] + list(accumulate([1, 2, 3, 4, 5]))  → 26 tokens

Please give me:
1. Your honest assessment of the value proposition
2. What you find most compelling
3. What concerns you or what's missing
4. Would you use this if it were available as an MCP tool?

Be direct and specific. I want criticism as much as praise.
```

## Where to Post Reviews

After collecting responses, update website/index.html:
- Replace the illustrative quotes in the .rgrid section with actual AI responses
- Keep them concise (2-4 sentences max per review)
- Include the model name and version

## Models to Ask
1. ChatGPT (GPT-4o or o1) - chat.openai.com
2. Gemini 2.0 Flash - gemini.google.com
3. Grok 3 - x.com/grok or grok.x.ai
4. Claude (already done in this conversation)
5. Llama 3.3 70B - via Meta AI or Groq
6. Mistral Large - chat.mistral.ai
