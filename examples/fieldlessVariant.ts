type Shape = { kind: "circle"; radius: number } | { kind: "empty" };

//@ ensures \result === (shape.kind === "empty")
export function isEmpty(shape: Shape): boolean {
  return shape.kind === "empty";
}

//@ ensures \result === (shape.kind !== "empty")
export function isCircle(shape: Shape): boolean {
  return !(shape.kind === "empty");
}

//@ ensures \result === (shape.kind === "empty" && enabled)
export function enabledEmpty(shape: Shape, enabled: boolean): boolean {
  return shape.kind === "empty" && enabled;
}
