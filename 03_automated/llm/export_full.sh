#!/usr/bin/env bash
# Render a Claude Code session transcript (JSONL) as a complete plain-text log:
# every user message, assistant message, tool call with its full input, and
# tool result (with outputs that Claude Code spilled to a file inlined).
#
# Usage: llm/export_full.sh [SESSION.jsonl] [OUT.txt]
# Defaults: the most recently modified transcript for this project, and
#           llm/conversation_full.txt.
#
# Transcripts live in ~/.claude/projects/<escaped cwd>/<session-id>.jsonl.
set -euo pipefail
proj="$HOME/.claude/projects/$(pwd | sed 's/[^A-Za-z0-9]/-/g')"
src="${1:-$(ls -t "$proj"/*.jsonl | head -1)}"
out="${2:-llm/conversation_full.txt}"

jq -r '
  def hr: "----------------------------------------------------------------";
  def stamp: (.timestamp // "") | .[0:19] | sub("T"; " ");
  select(.type == "user" or .type == "assistant")
  | . as $rec
  | ($rec.message.content | if type == "string" then [{type:"text", text:.}] else . end)
  | .[]
  | if .type == "text" then
      (if $rec.type == "user" then "\n" + hr + "\n[" + ($rec|stamp) + "] USER\n" + hr + "\n" + .text
       else "\n[" + ($rec|stamp) + "] ASSISTANT\n" + .text end)
    elif .type == "tool_use" then
      "\n[" + ($rec|stamp) + "] TOOL CALL " + .name + "\n" + (.input | tojson | fromjson | to_entries | map("  " + .key + ": " + (.value|tostring)) | join("\n"))
    elif .type == "tool_result" then
      "\n[" + ($rec|stamp) + "] TOOL RESULT" + (if .is_error then " (error)" else "" end) + "\n"
      + (.content | if type == "string" then . else map(.text // "") | join("\n") end)
    else empty end
' "$src" \
| awk '
  # Inline outputs that Claude Code persisted to a file instead of the chat.
  /^Full output saved to: / { f=$0; sub(/^Full output saved to: /, "", f);
    if ((getline line < f) >= 0) { print "<<inlined from " f ">>"; print line;
      while ((getline line < f) > 0) print line; close(f); print "<<end " f ">>" }
    else print $0; next }
  { print }
' > "$out"
echo "wrote $out ($(wc -l < "$out") lines) from $src"
