/-
  Simp and grind lemmas for Std.HashMap operations in LemmaScript proofs.
-/
import Velvet

namespace LemmaScript

@[simp]
theorem hashmap_getElem?_insert_self [BEq α] [Hashable α] [LawfulBEq α]
    {m : Std.HashMap α β} {k : α} {v : β} :
    (m.insert k v).get? k = some v := by
  show (m.insert k v)[k]? = some v
  simp

@[simp]
theorem hashmap_getElem?_insert_ne [BEq α] [Hashable α] [LawfulBEq α]
    {m : Std.HashMap α β} {k a : α} {v : β} (h : k ≠ a) :
    (m.insert k v).get? a = m.get? a := by
  show (m.insert k v)[a]? = m[a]?
  rw [Std.HashMap.getElem?_insert]
  simp [h]

@[simp]
theorem hashmap_get!_insert_self [BEq α] [Hashable α] [LawfulBEq α] [Inhabited β]
    {m : Std.HashMap α β} {k : α} {v : β} :
    (m.insert k v).get! k = v := by
  show (m.insert k v)[k]! = v
  simp

@[simp]
theorem hashmap_get!_insert_ne [BEq α] [Hashable α] [LawfulBEq α] [Inhabited β]
    {m : Std.HashMap α β} {k a : α} {v : β} (h : k ≠ a) :
    (m.insert k v).get! a = m.get! a := by
  show (m.insert k v)[a]! = m[a]!
  rw [Std.HashMap.getElem!_insert]
  simp [h]

theorem hashmap_contains_of_get?_some [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α β} {k : α} {v : β} (h : m.get? k = some v) :
    m.contains k = true := by
  have h' : m[k]? = some v := h
  grind

theorem hashmap_get!_of_get?_some [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Inhabited β]
    {m : Std.HashMap α β} {k : α} {v : β} (h : m.get? k = some v) :
    m.get! k = v := by
  have h' : m[k]? = some v := h
  show m[k]! = v
  grind

@[simp]
theorem hashmap_get?_empty [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {k : α} :
    (∅ : Std.HashMap α β).get? k = none := by
  show (∅ : Std.HashMap α β)[k]? = none
  simp

theorem hashmap_get?_eq_some_get! [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Inhabited β]
    {m : Std.HashMap α β} {k : α} (h : m.contains k = true) :
    m.get? k = some m[k]! := by
  show m[k]? = some m[k]!
  grind

end LemmaScript
