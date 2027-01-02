import Refinement.TypeScript.Source
import Rules.HexRange

namespace OpenASL.Geometry
open TypeScript Play

def functions := typescriptBindings% "packages/engine/src/hex/geometry.ts"
  ["cubeDistance","DIRECTIONS","cubeNeighbors"]

private def host : Host
  | "Math.abs", [.num x] => some (.num x.natAbs)
  | _, _ => none

def scope := (machine host 24).bindings
  [("Math",.object [("abs",.external "Math.abs"),("max",.external "Math.max")])] functions

def point (q r s : Int) : Value := .object [("s",.num s),("r",.num r),("q",.num q)]

def encode (a : Hex) := point a.q a.r (-a.q-a.r)

def distance (a b : Hex) : Option Value := do
  let code ← (← scope).lookup "cubeDistance"
  (machine host 32).apply code [encode a,encode b]

def neighbors (a : Hex) : Option Value := do
  let code ← (← scope).lookup "cubeNeighbors"
  (machine host 32).apply code [encode a]

private def greater (a b : Value) : Option Value := do
  let .bool larger ← Value.binary ">" b a | none
  return if larger then b else a

private theorem larger (x y : Nat) :
    greater (.num x) (.num y) = some (.num (max x y : Nat)) := by
  change some (if decide ((x : Int) < (y : Int)) then Value.num y else Value.num x) = _
  by_cases h : x < y
  · simp [h,Nat.max_eq_right (Nat.le_of_lt h)]
  · simp [h,Nat.max_eq_left (Nat.le_of_not_gt h)]

private theorem max3 (x y z : Nat) :
    (machine host 24).apply (.external "Math.max") [.num x,.num y,.num z] =
      some (.num (max (max x y) z : Nat)) := by
  change ((greater (.num x) (.num y)).bind fun a => (greater a (.num z)).bind some) = _
  rw [larger,Option.some_bind,larger]
  rfl

theorem distance_exact (a b : Hex) : distance a b = some (.num (a.distance b)) := by
  ts_rw (max3 (a.q - b.q).natAbs (a.r - b.r).natAbs ((-a.q - a.r) - (-b.q - b.r)).natAbs)
  have third : ((-a.q - a.r) - (-b.q - b.r)).natAbs = ((a.q - b.q) + (a.r - b.r)).natAbs := by omega
  rw [third,Hex.distance_comm]
  rfl

theorem shortest (a b : Hex) (n : Nat) (answer : distance a b = some (.num n)) :
    a.Walk b n ∧ ∀ k, a.Walk b k → n ≤ k := by
  rw [distance_exact] at answer
  have eq : n = a.distance b := by simp at answer; omega
  subst n
  exact ⟨Hex.shortest_walk _ _,fun _ => Hex.distance_le_of_walk⟩

/-- The order of the engine's six vectors, expressed in axial coordinates. -/
def directions : List Hex.Direction := [.northWest,.northEast,.east,.southEast,.southWest,.west]

private def add (a : Hex) (dq dr ds : Int) := point (a.q+dq) (a.r+dr) (-a.q-a.r+ds)

private theorem add_eq (a : Hex) (dq dr ds : Int) (h : dq + dr + ds = 0) :
    add a dq dr ds = encode ⟨a.q+dq,a.r+dr⟩ := by
  have third : -a.q-a.r+ds = -(a.q+dq) - (a.r+dr) := by omega
  unfold add encode
  rw [third]

set_option maxHeartbeats 1500000 in
theorem neighbors_exact (a : Hex) :
    neighbors a = some (.array (directions.map (fun d => encode (a.neighbor d)))) := by
  change some (Value.array [add a 0 (-1) 1,add a 1 (-1) 0,add a 1 0 (-1),
    add a 0 1 (-1),add a (-1) 1 0,add a (-1) 0 1]) = _
  rw [add_eq a 0 (-1) 1 (by decide),add_eq a 1 (-1) 0 (by decide),add_eq a 1 0 (-1) (by decide),
      add_eq a 0 1 (-1) (by decide),add_eq a (-1) 1 0 (by decide),add_eq a (-1) 0 1 (by decide)]
  simp [directions,Hex.neighbor,Int.sub_eq_add_neg]

def toCube := typescript% "packages/engine/src/hex/geometry.ts" "offsetToCube"
def toOffset := typescript% "packages/engine/src/hex/geometry.ts" "cubeToOffset"

def place (col : Nat) (row : Int) :=
  (machine closed 24).run [] toCube [.object [("col",.num col),("row",.num row)], .str "odd-q"]

def offset (col : Nat) (r : Int) :=
  (machine closed 24).run [] toOffset [encode ⟨col,r⟩,.str "odd-q"]

private theorem evenPart (col : Nat) :
    (col : Int) - (col % 2 : Nat) = (((col / 2) * 2 : Nat) : Int) := by omega

private theorem halfEven (m : Nat) (i : Int) :
    Value.binary "-" (.num i) (.ratio (m * 2) 1) = some (.num (i - m)) := by
  change (do
    guard ((m * 2) % 2 == 0)
    return Value.num (i - ((m * 2) / 2 : Nat))) = _
  simp [guard]

private theorem addHalf (m : Nat) (i : Int) :
    Value.binary "+" (.num i) (.ratio (m * 2) 1) = some (.num (i + m)) := by
  change (do
    guard ((m * 2) % 2 == 0)
    return Value.num (i + ((m * 2) / 2 : Nat))) = _
  simp [guard]

theorem placement (col : Nat) (row : Int) :
    place col row = some (encode ⟨col,row - (col / 2 : Nat)⟩) := by
  ts_rw (evenPart col)
  ts_rw (halfEven (col/2) row)
  rfl

theorem readback (col : Nat) (r : Int) :
    offset col r = some (.object [("row",.num (r + (col / 2 : Nat))),("col",.num col)]) := by
  ts_rw (evenPart col)
  ts_rw (addHalf (col/2) r)
  rfl

def locate := typescript% "packages/rules/src/common/map.ts" "placedOffset"

def placed (width height : Nat) (col row : Int) : Option Value :=
  let sheet := Value.object [("columns",.num width),("rows",.num height)]
  let b := Value.object [("x",.num 0),("y",.num 0)]
  (machine closed 32).run [("GEO",sheet)] locate [b,.num col,.num row]

theorem unrotated (width height : Nat) (col row : Int) :
    placed width height col row = some (.object [("row",.num row),("col",.num col)]) := by
  change some (Value.object [("row",.num (0 * (height:Int) + row)),
    ("col",.num (0 * ((width:Int)-1) + col))]) = _
  simp

def boardCube (width height col : Nat) (row : Int) : Option Value := do
  let addr ← placed width height col row
  (machine closed 24).run [] toCube [addr,.str "odd-q"]

theorem on_board (width height col : Nat) (row : Int) :
    boardCube width height col row = some (encode ⟨col,row - (col / 2 : Nat)⟩) := by
  unfold boardCube
  rw [unrotated]
  exact placement col row

def measure := typescript% "packages/rules/src/common/map.ts" "method:HexGridMap:distance"

def positions (get : String → Hex) : Host
  | "hex", [.str id] => some (.object [("cube",encode (get id))])
  | key,args => host key args

def mapDistance (get : String → Hex) (start finish : String) : Option Value := do
  let map := Value.object [("hex",.external "hex"),("hidden",.dict [])]
  (machine (positions get) 55).run (("this",map) :: (← scope)) measure [.str start,.str finish]

private theorem inPlay (test : Bool) :
    (match (Value.bool test).truth with
      | true => some (Value.bool false)
      | false => some (.bool test)) =
      some (.bool false) := by cases test <;> rfl

set_option maxHeartbeats 1500000 in
/-- All named sites resolve to on-board hexes with an empty hidden index. -/
theorem map_distance (get : String → Hex) (start finish : String) :
    mapDistance get start finish = some (.num ((get start).distance (get finish))) := by
  ts_rw (inPlay (!(start == finish)))
  let a := get start
  let b := get finish
  ts_rw (max3 (a.q - b.q).natAbs (a.r - b.r).natAbs ((-a.q - a.r) - (-b.q - b.r)).natAbs)
  have third : ((-a.q - a.r) - (-b.q - b.r)).natAbs = ((a.q - b.q) + (a.r - b.r)).natAbs := by omega
  rw [third,Hex.distance_comm]
  rfl

end OpenASL.Geometry
