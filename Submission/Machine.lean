import Frontier.CostModel

/-!
Directed shortest paths by Dijkstra (1959). The priority queue keeps one
minimum per contiguous vertex block, with block width chosen by integer squares.
Formalization author: emre9690.
-/

namespace BlockedSSSP

open Frontier.RAM

namespace Code

def word := WExpr.var
def num := WExpr.lit
def get := WExpr.load
def val := VExpr.load

scoped infixl:65 " +ʷ " => WExpr.add
scoped infixl:70 " *ʷ " => WExpr.mul
scoped infixl:70 " /ʷ " => WExpr.div
scoped infix:50 " <ʷ " => WExpr.lt
scoped infix:50 " =ʷ " => WExpr.eq

def seq : List Stmt → Stmt
  | [] => .skip
  | [stmt] => stmt
  | stmt :: next :: rest => .seq stmt (seq (next :: rest))

def n := word "n"
def m := word "m"
def source := word "s"
def width := word "width"
def one := num 1
def zero := num 0

def inc (x : String) : Stmt := .wset x (word x +ʷ one)

def widthBody : Stmt := inc "width"

def chooseWidth : Stmt :=
  .seq (.wset "width" one) (.while (width *ʷ width <ʷ n) widthBody)

def edge := word "edge"
def vertex := word "vertex"
def block := word "block"
def candidate := word "candidate"
def best := word "best"
def target := word "target"
def cost := VExpr.var "cost"

def buildEdge : Stmt := seq [
  .wset "target" (get "src" edge),
  .wstore "next" edge (get "head" target),
  .wstore "head" target (edge +ʷ one),
  inc "edge"]

def buildAdjacency : Stmt := seq [
  .walloc "head" n,
  .walloc "next" m,
  .wset "edge" zero,
  .while (edge <ʷ m) buildEdge]

def allocateQueue : Stmt := seq [
  .walloc "reach" n,
  .valloc "dist" n,
  .walloc "settled" n,
  .walloc "minimum" width,
  .wset "block" zero]

def fillBlock : Stmt := seq [.wstore "minimum" block n, inc "block"]

def seedQueue : Stmt := seq [
  .wstore "reach" source one,
  .wstore "minimum" (source /ʷ width) source,
  .wset "running" one]

def setup : Stmt := seq [
  chooseWidth,
  buildAdjacency,
  allocateQueue,
  .while (block <ʷ width) fillBlock,
  seedQueue]

def improveBest : Stmt :=
  .ite (best =ʷ n)
    (.wset "best" candidate)
    (seq [
      .vle "order" (val "dist" candidate) (val "dist" best),
      .ite (word "order") (.wset "best" candidate) .skip])

def scanBlock : Stmt := seq [
  .wset "candidate" (get "minimum" block),
  .ite (candidate <ʷ n) improveBest .skip,
  inc "block"]

def chooseVertex : Stmt := seq [
  .wset "best" n,
  .wset "block" zero,
  .while (block <ʷ width) scanBlock,
  .wset "vertex" best]

def scanVertex : Stmt := seq [
  .ite (candidate <ʷ n)
    (.ite (get "reach" candidate)
      (.ite (get "settled" candidate) .skip improveBest)
      .skip)
    .skip,
  inc "candidate"]

def settle : Stmt := seq [
  .wstore "settled" vertex one,
  .wset "block" (vertex /ʷ width),
  .wset "candidate" (block *ʷ width),
  .wset "best" n,
  .while (candidate <ʷ (block +ʷ one) *ʷ width) scanVertex,
  .wstore "minimum" block best]

def decrease : Stmt := seq [
  .vstore "dist" target cost,
  .wstore "reach" target one,
  .wset "block" (target /ʷ width),
  .wset "best" (get "minimum" block),
  .wset "candidate" target,
  improveBest,
  .wstore "minimum" block best]

def relaxKnown : Stmt := seq [
  .vle "order" (val "dist" target) cost,
  .ite (word "order") .skip decrease]

def relaxOpen : Stmt := seq [
  .vset "cost" (.add (val "dist" vertex) (val "w" edge)),
  .ite (get "reach" target) relaxKnown decrease]

def relax : Stmt := seq [
  .wset "edge" (WExpr.sub (word "cursor") one),
  .wset "target" (get "dst" edge),
  .ite (get "settled" target) .skip relaxOpen,
  .wset "cursor" (get "next" edge)]

def iteration : Stmt := seq [
  chooseVertex,
  .ite (vertex =ʷ n) (.wset "running" zero) (seq [
    settle,
    .wset "cursor" (get "head" vertex),
    .while (word "cursor") relax])]

end Code

def program : Program where
  body := .seq Code.setup (.while (.var "running") Code.iteration)
  wordExp := 1

end BlockedSSSP
