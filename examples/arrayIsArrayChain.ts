/**
 * `Array.isArray` narrowing where the scrutinee is a field-access *path*
 * (`m.content`) rather than a bare variable, inside an `&&` condition.
 *
 * The role test runs first. The subsequent array test justifies reading
 * the array payload of `m.content` inside the branch.
 *
 * Mirrors mastra's `sanitizeOrphanedToolPairs`, where
 * `if (current.role === 'assistant' && Array.isArray(current.content))` reads
 * `current.content` (a path) in the body.
 */

//@ backend dafny

interface Part {
  type: string;
}

interface Msg {
  role: string;
  content: string | Part[];
}

export function countAssistantParts(msgs: Msg[]): number {
  //@ verify
  //@ type i nat
  //@ ensures \result >= 0
  let n = 0;
  for (let i = 0; i < msgs.length; i = i + 1) {
    //@ invariant i <= msgs.length
    //@ invariant n >= 0
    //@ decreases msgs.length - i
    const m = msgs[i]!;
    if (m.role === 'assistant' && Array.isArray(m.content)) {
      n = n + m.content.length;
    }
  }
  return n;
}
