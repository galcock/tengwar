"""The installed MCP server must start, list its tools and run a program."""
import json, os, subprocess
ask = [
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "test", "version": "1"}}},
    {"jsonrpc": "2.0", "method": "notifications/initialized"},
    {"jsonrpc": "2.0", "id": 2, "method": "tools/list"},
    {"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "tengwar_run", "arguments": {"code": "print(sum(range(10)))"}}},
]
exe = os.environ.get("TENGWAR") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../target/release/tengwar")
out = subprocess.run([exe, "mcp"], input="".join(json.dumps(x) + "\n" for x in ask), capture_output=True, text=True, timeout=60).stdout
got = {x["id"]: x["result"] for x in map(json.loads, out.splitlines())}
names = [t["name"] for t in got[2]["tools"]]
print(got[1]["serverInfo"], names)
assert "tengwar_run" in names and "45" in json.dumps(got[3])
