import SpikeGrid
import SpikeList
namespace Tetra.Spike
open Pattern
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
def testBatch0 : List Pattern := [
  top 0 0 0 0 1 2,
  top 0 0 0 0 1 3,
  top 0 0 0 1 2 3,
  top 0 0 1 0 1 2,
  top 0 0 1 0 1 3,
  top 0 0 1 0 2 3,
  top 0 0 1 1 2 3,
  top 0 0 3 0 1 2]
theorem testBatch0Ok : testBatch0.all test = true := by decide +kernel
def testBatch8 : List Pattern := [
  top 0 0 3 0 1 3,
  top 0 0 3 1 2 3,
  top 0 1 2 0 1 2,
  top 0 1 2 0 1 3,
  top 0 1 3 0 1 2,
  top 0 1 3 0 1 3,
  top 0 1 3 0 2 3,
  top 0 3 3 0 1 2]
theorem testBatch8Ok : testBatch8.all test = true := by decide +kernel
def testBatch16 : List Pattern := [
  top 0 3 3 0 1 3,
  top 0 3 3 1 2 3,
  top 3 3 3 0 1 2,
  top 3 3 3 0 1 3,
  pair 0 0 0 1 0 1,
  pair 0 0 0 1 0 2,
  pair 0 0 0 1 0 3,
  pair 0 0 0 1 1 2]
theorem testBatch16Ok : testBatch16.all test = true := by decide +kernel
def testBatch24 : List Pattern := [
  pair 0 0 0 1 1 3,
  pair 0 0 0 1 2 3,
  pair 0 0 0 3 0 1,
  pair 0 0 0 3 0 3,
  pair 0 0 0 3 1 2,
  pair 0 0 0 3 1 3,
  pair 0 0 1 2 0 1,
  pair 0 0 1 2 0 3]
theorem testBatch24Ok : testBatch24.all test = true := by decide +kernel
def testBatch32 : List Pattern := [
  pair 0 0 1 2 1 2,
  pair 0 0 1 2 1 3,
  pair 0 0 1 3 0 1,
  pair 0 0 1 3 0 2,
  pair 0 0 1 3 0 3,
  pair 0 0 1 3 1 2,
  pair 0 0 1 3 1 3,
  pair 0 0 1 3 2 3]
theorem testBatch32Ok : testBatch32.all test = true := by decide +kernel
def testBatch40 : List Pattern := [
  pair 0 1 0 1 0 1,
  pair 0 1 0 1 0 2,
  pair 0 1 0 1 0 3,
  pair 0 1 0 1 2 3,
  pair 0 1 0 2 0 1,
  pair 0 1 0 2 0 2,
  pair 0 1 0 2 0 3,
  pair 0 1 0 2 1 2]
theorem testBatch40Ok : testBatch40.all test = true := by decide +kernel
def testBatch48 : List Pattern := [
  pair 0 1 0 2 1 3,
  pair 0 1 0 2 2 3,
  pair 0 1 0 3 1 2,
  pair 0 1 0 3 1 3,
  pair 0 1 0 3 2 3,
  pair 0 1 2 3 0 1,
  pair 0 1 2 3 0 2,
  pair 0 1 2 3 0 3]
theorem testBatch48Ok : testBatch48.all test = true := by decide +kernel
def testBatch56 : List Pattern := [
  pair 0 1 2 3 2 3,
  pair 0 3 0 1 0 1,
  pair 0 3 0 1 0 2,
  pair 0 3 0 1 0 3,
  pair 0 3 0 1 1 2,
  pair 0 3 0 1 1 3,
  pair 0 3 0 1 2 3,
  pair 0 3 0 3 0 1]
theorem testBatch56Ok : testBatch56.all test = true := by decide +kernel
def testBatch64 : List Pattern := [
  pair 0 3 0 3 0 3,
  pair 0 3 0 3 1 2,
  pair 0 3 0 3 1 3,
  pair 0 3 1 2 0 1,
  pair 0 3 1 2 0 3,
  pair 0 3 1 2 1 2,
  pair 0 3 1 2 1 3,
  pair 0 3 1 3 0 1]
theorem testBatch64Ok : testBatch64.all test = true := by decide +kernel
def testBatch72 : List Pattern := [
  pair 0 3 1 3 0 2,
  pair 0 3 1 3 0 3,
  pair 0 3 1 3 1 2,
  pair 0 3 1 3 1 3,
  pair 0 3 1 3 2 3,
  pair 3 3 0 1 0 1,
  pair 3 3 0 1 0 2,
  pair 3 3 0 1 0 3]
theorem testBatch72Ok : testBatch72.all test = true := by decide +kernel
def testBatch80 : List Pattern := [
  pair 3 3 0 1 2 3,
  pair 3 3 0 3 0 1,
  pair 3 3 0 3 0 3,
  pair 3 3 0 3 1 2,
  pair 3 3 0 3 1 3,
  middle3 0 0 0 1 2 0,
  middle3 0 0 0 1 2 1,
  middle3 0 0 0 1 2 3]
theorem testBatch80Ok : testBatch80.all test = true := by decide +kernel
def testBatch88 : List Pattern := [
  middle3 0 0 0 1 3 0,
  middle3 0 0 0 1 3 1,
  middle3 0 0 0 1 3 2,
  middle3 0 0 0 1 3 3,
  middle3 0 0 1 2 3 0,
  middle3 0 0 1 2 3 1,
  middle3 0 0 1 2 3 3,
  middle3 0 1 0 1 2 0]
theorem testBatch88Ok : testBatch88.all test = true := by decide +kernel
def testBatch96 : List Pattern := [
  middle3 0 1 0 1 2 2,
  middle3 0 1 0 1 2 3,
  middle3 0 1 0 1 3 2,
  middle3 0 1 0 1 3 3,
  middle3 0 1 0 2 3 1,
  middle3 0 1 0 2 3 2,
  middle3 0 1 0 2 3 3,
  middle3 0 3 0 1 2 0]
theorem testBatch96Ok : testBatch96.all test = true := by decide +kernel
def testBatch104 : List Pattern := [
  middle3 0 3 0 1 2 1,
  middle3 0 3 0 1 2 3,
  middle3 0 3 0 1 3 0,
  middle3 0 3 0 1 3 1,
  middle3 0 3 0 1 3 2,
  middle3 0 3 0 1 3 3,
  middle3 0 3 1 2 3 0,
  middle3 0 3 1 2 3 1]
theorem testBatch104Ok : testBatch104.all test = true := by decide +kernel
def testBatch112 : List Pattern := [
  middle3 0 3 1 2 3 3,
  middle3 3 3 0 1 2 0,
  middle3 3 3 0 1 2 3,
  middle3 3 3 0 1 3 0,
  middle3 3 3 0 1 3 2,
  middle3 3 3 0 1 3 3,
  twins 0 0 1 0 1 0,
  twins 0 0 1 0 1 1]
theorem testBatch112Ok : testBatch112.all test = true := by decide +kernel
def testBatch120 : List Pattern := [
  twins 0 0 1 0 1 2,
  twins 0 0 1 0 1 3,
  twins 0 0 1 0 2 0,
  twins 0 0 1 0 2 1,
  twins 0 0 1 0 2 3,
  twins 0 0 1 0 3 1,
  twins 0 0 1 0 3 2,
  twins 0 0 1 0 3 3]
theorem testBatch120Ok : testBatch120.all test = true := by decide +kernel
def testBatch128 : List Pattern := [
  twins 0 0 1 1 2 0,
  twins 0 0 1 1 2 1,
  twins 0 0 1 1 2 2,
  twins 0 0 1 1 2 3,
  twins 0 0 1 1 3 0,
  twins 0 0 1 1 3 2,
  twins 0 0 1 1 3 3,
  twins 0 0 1 2 3 0]
theorem testBatch128Ok : testBatch128.all test = true := by decide +kernel
def testBatch136 : List Pattern := [
  twins 0 0 1 2 3 1,
  twins 0 0 1 2 3 2,
  twins 0 0 1 2 3 3,
  twins 0 0 3 0 3 0,
  twins 0 0 3 0 3 1,
  twins 0 0 3 0 3 3,
  twins 0 0 3 1 2 1,
  twins 0 0 3 1 2 3]
theorem testBatch136Ok : testBatch136.all test = true := by decide +kernel
def testBatch144 : List Pattern := [
  twins 0 0 3 1 3 1,
  twins 0 0 3 1 3 2,
  twins 0 1 2 1 2 0,
  twins 0 1 2 1 2 1,
  twins 0 1 2 1 2 3,
  twins 0 1 2 1 3 0,
  twins 0 1 2 1 3 2,
  twins 0 1 2 1 3 3]
theorem testBatch144Ok : testBatch144.all test = true := by decide +kernel
def testBatch152 : List Pattern := [
  twins 0 1 3 1 3 0,
  twins 0 1 3 1 3 2,
  twins 0 1 3 1 3 3,
  twins 0 1 3 2 3 0,
  twins 0 1 3 2 3 1,
  twins 0 1 3 2 3 3,
  twins 3 0 1 0 1 0,
  twins 3 0 1 0 1 2]
theorem testBatch152Ok : testBatch152.all test = true := by decide +kernel
def testBatch160 : List Pattern := [
  twins 3 0 1 0 1 3,
  twins 3 0 1 0 2 0,
  twins 3 0 1 0 2 1,
  twins 3 0 1 0 2 3,
  twins 3 0 1 0 3 0,
  twins 3 0 1 0 3 1,
  twins 3 0 1 0 3 2,
  twins 3 0 1 0 3 3]
theorem testBatch160Ok : testBatch160.all test = true := by decide +kernel
def testBatch168 : List Pattern := [
  twins 3 0 1 2 3 0,
  twins 3 0 1 2 3 2,
  twins 3 0 1 2 3 3,
  twins 3 0 3 0 3 0,
  twins 3 0 3 0 3 1,
  twins 3 0 3 0 3 3,
  twins 3 0 3 1 3 0,
  twins 3 0 3 1 3 2]
theorem testBatch168Ok : testBatch168.all test = true := by decide +kernel
def testBatch176 : List Pattern := [
  twins 3 0 3 1 3 3]
theorem testBatch176Ok : testBatch176.all test = true := by decide +kernel
theorem testSuccess : regularList.all test = true := by
  change (testBatch0 ++ testBatch8 ++ testBatch16 ++ testBatch24 ++ testBatch32 ++ testBatch40 ++ testBatch48 ++ testBatch56 ++ testBatch64 ++ testBatch72 ++ testBatch80 ++ testBatch88 ++ testBatch96 ++ testBatch104 ++ testBatch112 ++ testBatch120 ++ testBatch128 ++ testBatch136 ++ testBatch144 ++ testBatch152 ++ testBatch160 ++ testBatch168 ++ testBatch176).all test = true
  simp only [List.all_append, testBatch0Ok,testBatch8Ok,testBatch16Ok,testBatch24Ok,testBatch32Ok,testBatch40Ok,testBatch48Ok,testBatch56Ok,testBatch64Ok,testBatch72Ok,testBatch80Ok,testBatch88Ok,testBatch96Ok,testBatch104Ok,testBatch112Ok,testBatch120Ok,testBatch128Ok,testBatch136Ok,testBatch144Ok,testBatch152Ok,testBatch160Ok,testBatch168Ok,testBatch176Ok, Bool.true_and]
#print axioms testSuccess
def testCutBatch0 : List Pattern := [
  pair 0 1 0 3 0 1,
  pair 0 1 0 3 0 2]
theorem testCutBatch0Ok : testCutBatch0.all testCut = true := by decide +kernel
def testCutBatch2 : List Pattern := [
  pair 0 1 0 3 0 3,
  twins 0 0 1 0 3 0]
theorem testCutBatch2Ok : testCutBatch2.all testCut = true := by decide +kernel
def testCutBatch4 : List Pattern := [
  twins 0 0 1 1 3 1,
  twins 0 0 3 1 2 0]
theorem testCutBatch4Ok : testCutBatch4.all testCut = true := by decide +kernel
def testCutBatch6 : List Pattern := [
  twins 0 0 3 1 3 0,
  twins 0 1 2 1 3 1]
theorem testCutBatch6Ok : testCutBatch6.all testCut = true := by decide +kernel
def testCutBatch8 : List Pattern := [
  twins 0 1 3 1 3 1]
theorem testCutBatch8Ok : testCutBatch8.all testCut = true := by decide +kernel
theorem testCutSuccess : splitList.all testCut = true := by
  change (testCutBatch0 ++ testCutBatch2 ++ testCutBatch4 ++ testCutBatch6 ++ testCutBatch8).all testCut = true
  simp only [List.all_append, testCutBatch0Ok,testCutBatch2Ok,testCutBatch4Ok,testCutBatch6Ok,testCutBatch8Ok, Bool.true_and]
#print axioms testCutSuccess
end Tetra.Spike
