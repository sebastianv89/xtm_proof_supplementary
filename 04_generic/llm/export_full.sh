#!/usr/bin/env bash
# Render a Claude Code session transcript (JSONL) as a plain-text log.
#
# Usage: llm/export_full.sh [-a] [-brief] [SESSION.jsonl] [OUT.txt]
#
#   default   complete log: every user message, assistant message, tool call
#             with its full input, and tool result (with outputs that Claude
#             Code spilled to a file inlined).  Written to OUT.txt, which
#             defaults to llm/conversation_full.txt.
#   -brief    abbreviated log in the style of /export: messages in full, one
#             line per tool call, the first lines of each result.  OUT.txt
#             defaults to llm/conversation.txt.
#   -a        append: only render the records that are newer than the last
#             timestamp already present in OUT.txt, and append them to it,
#             instead of overwriting the file.  (Timestamps are at second
#             granularity, so the file must contain a stamped line.)
#   -since T  like -a, but take the cut-off T (YYYY-MM-DDTHH:MM:SS) from the
#             command line, e.g. to extend a file written by /export.
#
# SESSION.jsonl defaults to the most recently modified transcript for this
# project.  Transcripts live in ~/.claude/projects/<escaped cwd>/<id>.jsonl
# and always contain the whole session, including everything before a
# context compaction; the built-in /export stops at the first compaction.
set -euo pipefail

append=0 brief=0 since_arg=""
while [ $# -gt 0 ]; do
  case "$1" in
    -a) append=1; shift ;;
    -brief) brief=1; shift ;;
    -since) append=1; since_arg="$2"; shift 2 ;;
    -h|-help|--help) sed -n '2,24p' "$0"; exit 0 ;;
    *) break ;;
  esac
done

proj="$HOME/.claude/projects/$(pwd | sed 's/[^A-Za-z0-9]/-/g')"
src="${1:-$(ls -t "$proj"/*.jsonl | head -1)}"
if [ $brief = 1 ]; then out="${2:-llm/conversation.txt}"; else out="${2:-llm/conversation_full.txt}"; fi

# records strictly after this timestamp are rendered (append mode)
since="$since_arg"
if [ $append = 1 ] && [ -z "$since" ] && [ -s "$out" ]; then
  since="$(grep -oE '^\[[0-9]{4}-[0-9]{2}-[0-9]{2} [0-9]{2}:[0-9]{2}:[0-9]{2}\]' "$out" | tail -1 | tr -d '[]' | tr ' ' T)"
  if [ -z "$since" ]; then
    echo "$out has no timestamped lines; cannot append (run without -a)" >&2; exit 1
  fi
fi

render() {
  jq -r --arg since "$since" --argjson brief "$brief" '
    def hr: "----------------------------------------------------------------";
    def stamp: (.timestamp // "") | .[0:19] | sub("T"; " ");
    # the argument that identifies a tool call, for the one-line form
    def mainarg: (.input.command // .input.phrase // .input.file_path // .input.pattern
                  // .input.prompt // .input.query // .input.file // .input.url
                  // (.input | tojson)) | tostring;
    def firstline: split("\n") | map(select(length > 0)) | (.[0] // "");
    def trunc($n): if length > $n then .[0:$n] + "…" else . end;
    def head($n): split("\n") | if length > $n then .[0:$n] + ["  ... (" + ((length - $n)|tostring) + " more lines)"] else . end | join("\n");
    select(.type == "user" or .type == "assistant")
    | select($since == "" or ((.timestamp // "")[0:19] > $since))
    | . as $rec
    | ($rec.message.content | if type == "string" then [{type:"text", text:.}] else . end)
    | .[]
    | if .type == "text" then
        (if $rec.type == "user" then "\n" + hr + "\n[" + ($rec|stamp) + "] USER\n" + hr + "\n" + .text
         else "\n[" + ($rec|stamp) + "] ASSISTANT\n" + .text end)
      elif .type == "tool_use" then
        if $brief == 1 then
          "\n[" + ($rec|stamp) + "] " + .name + "(" + (mainarg | firstline | trunc(100)) + ")"
        else
          "\n[" + ($rec|stamp) + "] TOOL CALL " + .name + "\n"
          + (.input | tojson | fromjson | to_entries | map("  " + .key + ": " + (.value|tostring)) | join("\n"))
        end
      elif .type == "tool_result" then
        (.content | if type == "string" then . else map(.text // "") | join("\n") end) as $body
        | if $brief == 1 then
            "  ⎿  " + (if .is_error then "(error) " else "" end) + ($body | head(3) | gsub("\n"; "\n     "))
          else
            "\n[" + ($rec|stamp) + "] TOOL RESULT" + (if .is_error then " (error)" else "" end) + "\n" + $body
          end
      else empty end
  ' "$src"
}

inline_spill() {
  awk '
    # Inline outputs that Claude Code persisted to a file instead of the chat.
    /^Full output saved to: / { f=$0; sub(/^Full output saved to: /, "", f);
      if ((getline line < f) >= 0) { print "<<inlined from " f ">>"; print line;
        while ((getline line < f) > 0) print line; close(f); print "<<end " f ">>" }
      else print $0; next }
    { print }
  '
}

if [ $brief = 1 ]; then filter=cat; else filter=inline_spill; fi

if [ $append = 1 ]; then
  n0=$(grep -c '' "$out" 2>/dev/null || echo 0)
  render | $filter >> "$out"
  echo "appended $(( $(grep -c '' "$out") - n0 )) lines (records after $since) to $out from $src"
else
  render | $filter > "$out"
  echo "wrote $out ($(grep -c '' "$out") lines) from $src"
fi
