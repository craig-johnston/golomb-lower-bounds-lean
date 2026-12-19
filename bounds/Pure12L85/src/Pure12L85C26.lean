import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210092 : CertTree := (.conflictDup 6 8 8 10)
theorem t210092_ok : checkTreeNode 12 85 16 [2,9,1,0,8,6,13,5,15,3,4] [] [] t210092 = true := by
  decide +kernel
def t210091 : CertTree := (.conflictDup 2 5 5 8)
theorem t210091_ok : checkTreeNode 12 85 16 [2,9,1,15,8,6,13,5,0,3,4] [] [] t210091 = true := by
  decide +kernel
def t210090 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210090_ok : checkTreeNode 12 85 16 [2,9,1,0,8,6,13,5,0,3,4] [15] [] t210090 = true := by
  decide +kernel
def t207663 : CertTree := (.branch false t210090 [(3,t210091),(8,t210092)])
theorem t207663_ok : checkTreeNode 12 85 15 [2,9,1,0,8,6,13,5,0,3,4] [] [] t207663 = true := by
  dsimp only [t207663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210090_ok,t210091_ok,t210092_ok]
  decide +kernel
def t200854 : CertTree := (.dual 10000 [(769,p 0x44839868a41842082102),(2308,p 0x111ce6122106)] [])
theorem t200854_ok : checkTreeNode 12 85 14 [2,9,1,0,8,6,0,5,13,3,4] [] [] t200854 = true := by
  decide +kernel
def t200853 : CertTree := (.advance 4 6 t207663)
theorem t200853_ok : checkTreeNode 12 85 14 [2,9,1,0,8,6,13,5,0,3,4] [] [] t200853 = true := by
  dsimp only [t200853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207663_ok]
  decide +kernel
def t200852 : CertTree := (.conflictDup 2 4 4 6)
theorem t200852_ok : checkTreeNode 12 85 14 [2,9,1,13,8,6,0,5,0,3,4] [] [] t200852 = true := by
  decide +kernel
def t200851 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200851_ok : checkTreeNode 12 85 14 [2,9,1,0,8,6,0,5,0,3,4] [13] [] t200851 = true := by
  decide +kernel
def t184954 : CertTree := (.branch false t200851 [(3,t200852),(6,t200853),(8,t200854)])
theorem t184954_ok : checkTreeNode 12 85 13 [2,9,1,0,8,6,0,5,0,3,4] [] [] t184954 = true := by
  dsimp only [t184954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200851_ok,t200852_ok,t200853_ok,t200854_ok]
  decide +kernel
def t155792 : CertTree := (.advance 0 3 t184954)
theorem t155792_ok : checkTreeNode 12 85 12 [2,9,1,0,8,6,0,5,0,3,4] [] [] t155792 = true := by
  dsimp only [t155792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184954_ok]
  decide +kernel
def t115684 : CertTree := (.advance 0 2 t155792)
theorem t115684_ok : checkTreeNode 12 85 11 [2,9,1,0,8,6,0,5,0,3,4] [] [] t115684 = true := by
  dsimp only [t115684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155792_ok]
  decide +kernel
def t115683 : CertTree := (.conflictDup 5 7 8 11)
theorem t115683_ok : checkTreeNode 12 85 11 [2,0,1,0,5,8,9,6,10,3,4] [] [] t115683 = true := by
  decide +kernel
def t115682 : CertTree := (.conflictDup 3 5 6 8)
theorem t115682_ok : checkTreeNode 12 85 11 [2,0,1,10,5,8,9,6,0,3,4] [] [] t115682 = true := by
  decide +kernel
def t115681 : CertTree := (.conflictDup 0 3 4 6)
theorem t115681_ok : checkTreeNode 12 85 11 [2,10,1,0,5,8,9,6,0,3,4] [] [] t115681 = true := by
  decide +kernel
def t115680 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115680_ok : checkTreeNode 12 85 11 [2,0,1,0,5,8,9,6,0,3,4] [10] [] t115680 = true := by
  decide +kernel
def t76394 : CertTree := (.conflictDup 4 6 7 9)
theorem t76394_ok : checkTreeNode 12 85 10 [2,0,1,0,8,6,0,5,9,3,4] [] [] t76394 = true := by
  decide +kernel
def t76393 : CertTree := (.conflictDup 4 6 6 8)
theorem t76393_ok : checkTreeNode 12 85 10 [2,0,1,0,8,6,9,5,0,3,4] [] [] t76393 = true := by
  decide +kernel
def t76392 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76392_ok : checkTreeNode 12 85 10 [2,0,1,9,8,6,0,5,0,3,4] [] [] t76392 = true := by
  decide +kernel
def t76391 : CertTree := (.advance 1 3 t115684)
theorem t76391_ok : checkTreeNode 12 85 10 [2,9,1,0,8,6,0,5,0,3,4] [] [] t76391 = true := by
  dsimp only [t76391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115684_ok]
  decide +kernel
def t76390 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76390_ok : checkTreeNode 12 85 10 [2,0,1,0,8,6,0,5,0,3,4] [9] [] t76390 = true := by
  decide +kernel
def t76389 : CertTree := (.conflictDup 4 6 7 9)
theorem t76389_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,0,5,9,3,4] [] [] t76389 = true := by
  decide +kernel
def t76388 : CertTree := (.conflictDup 4 6 6 8)
theorem t76388_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,9,5,0,3,4] [] [] t76388 = true := by
  decide +kernel
def t76387 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76387_ok : checkTreeNode 12 85 10 [2,0,1,9,6,8,0,5,0,3,4] [] [] t76387 = true := by
  decide +kernel
def t76386 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468c41852082902),(2,p 0x94a439ce)] [])
theorem t76386_ok : checkTreeNode 12 85 10 [2,9,1,0,6,8,0,5,0,3,4] [] [] t76386 = true := by
  decide +kernel
def t76385 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76385_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,0,5,0,3,4] [9] [] t76385 = true := by
  decide +kernel
def t76384 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76384_ok : checkTreeNode 12 85 10 [2,0,1,0,6,0,5,8,9,3,4] [] [] t76384 = true := by
  decide +kernel
def t76383 : CertTree := (.dual 10000 [(833,p 0x2e5a502d2714930f1c83162882),(834,p 0x25290e1882)] [])
theorem t76383_ok : checkTreeNode 12 85 10 [2,0,1,0,6,9,5,8,0,3,4] [] [] t76383 = true := by
  decide +kernel
def t76382 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76382_ok : checkTreeNode 12 85 10 [2,0,1,9,6,0,5,8,0,3,4] [] [] t76382 = true := by
  decide +kernel
def t76381 : CertTree := (.dual 16 [(1,p 0x5cb4a0524e44831468c41852082902),(1,p 0x5cb4a0524e44831458a41842082102),(2,p 0x318c)] [])
theorem t76381_ok : checkTreeNode 12 85 10 [2,9,1,0,6,0,5,8,0,3,4] [] [] t76381 = true := by
  decide +kernel
def t76380 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76380_ok : checkTreeNode 12 85 10 [2,0,1,0,6,0,5,8,0,3,4] [9] [] t76380 = true := by
  decide +kernel
def t76379 : CertTree := (.dual 10001 [(196,p 0x1724e610728f1883162882),(196,p 0x1320e610728d1483122082),(784,p 0x1320e60e728d1483122082),(197,p 0x1120e60e728b1483121882),(392,p 0x20e70e1882)] [])
theorem t76379_ok : checkTreeNode 12 85 10 [2,0,1,0,8,5,0,6,9,3,4] [] [] t76379 = true := by
  decide +kernel
def t76378 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2614929120831a3082),(303,p 0xb94940910830e1882),(1060,p 0x14948910830e1882)] [])
theorem t76378_ok : checkTreeNode 12 85 10 [2,0,1,0,8,5,9,6,0,3,4] [] [] t76378 = true := by
  decide +kernel
def t76377 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76377_ok : checkTreeNode 12 85 10 [2,0,1,9,8,5,0,6,0,3,4] [] [] t76377 = true := by
  decide +kernel
def t76376 : CertTree := (.dual 8 [(1,p 0x5cb4a0890730739468c41842082102),(2,p 0x94a439ce),(1,p 0x39ce)] [])
theorem t76376_ok : checkTreeNode 12 85 10 [2,9,1,0,8,5,0,6,0,3,4] [] [] t76376 = true := by
  decide +kernel
def t76375 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76375_ok : checkTreeNode 12 85 10 [2,0,1,0,8,5,0,6,0,3,4] [9] [] t76375 = true := by
  decide +kernel
def t76374 : CertTree := (.dual 10000 [(769,p 0x1320e610728d1883122082),(385,p 0x1120e60e728d1083122082),(384,p 0x1120e60e728910830e1882),(385,p 0x78e730910830e1882)] [])
theorem t76374_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,0,8,9,3,4] [] [] t76374 = true := by
  decide +kernel
def t76373 : CertTree := (.dual 10002 [(625,p 0x5cb4a05a4e2d2616929120831a3082),(313,p 0x29290e1882),(625,p 0xe1882)] [])
theorem t76373_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,9,8,0,3,4] [] [] t76373 = true := by
  decide +kernel
def t76372 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76372_ok : checkTreeNode 12 85 10 [2,0,1,9,6,5,0,8,0,3,4] [] [] t76372 = true := by
  decide +kernel
def t76371 : CertTree := (.conflictDup 0 2 4 6)
theorem t76371_ok : checkTreeNode 12 85 10 [2,9,1,0,6,5,0,8,0,3,4] [] [] t76371 = true := by
  decide +kernel
def t76370 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76370_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,0,8,0,3,4] [9] [] t76370 = true := by
  decide +kernel
def t76369 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76369_ok : checkTreeNode 12 85 10 [2,0,1,0,5,0,8,6,9,3,4] [] [] t76369 = true := by
  decide +kernel
def t76368 : CertTree := (.conflictDup 4 6 6 8)
theorem t76368_ok : checkTreeNode 12 85 10 [2,0,1,0,5,9,8,6,0,3,4] [] [] t76368 = true := by
  decide +kernel
def t76367 : CertTree := (.conflictDup 3 5 6 8)
theorem t76367_ok : checkTreeNode 12 85 10 [2,0,1,9,5,0,8,6,0,3,4] [] [] t76367 = true := by
  decide +kernel
def t76366 : CertTree := (.dual 16 [(1,p 0x5cb4a0524e44831468c41852082902),(1,p 0x5cb4a0524e44831458a41842082102),(2,p 0x318c)] [])
theorem t76366_ok : checkTreeNode 12 85 10 [2,9,1,0,5,0,8,6,0,3,4] [] [] t76366 = true := by
  decide +kernel
def t76365 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76365_ok : checkTreeNode 12 85 10 [2,0,1,0,5,0,8,6,0,3,4] [9] [] t76365 = true := by
  decide +kernel
def t76364 : CertTree := (.dual 10001 [(196,p 0x1724e610728f1883162882),(196,p 0x1320e610728d1483122082),(784,p 0x1320e60e728d1483122082),(197,p 0x1120e60e728b1483121882),(392,p 0x20e70e1882)] [])
theorem t76364_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,0,6,9,3,4] [] [] t76364 = true := by
  decide +kernel
def t76363 : CertTree := (.branch false t115680 [(1,t115681),(3,t115682),(8,t115683)])
theorem t76363_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,9,6,0,3,4] [] [] t76363 = true := by
  dsimp only [t76363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115680_ok,t115681_ok,t115682_ok,t115683_ok]
  decide +kernel
def t76362 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76362_ok : checkTreeNode 12 85 10 [2,0,1,9,5,8,0,6,0,3,4] [] [] t76362 = true := by
  decide +kernel
def t76361 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468c41852082902),(2,p 0x94a439ce)] [])
theorem t76361_ok : checkTreeNode 12 85 10 [2,9,1,0,5,8,0,6,0,3,4] [] [] t76361 = true := by
  decide +kernel
def t76360 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76360_ok : checkTreeNode 12 85 10 [2,0,1,0,5,8,0,6,0,3,4] [9] [] t76360 = true := by
  decide +kernel
def t76359 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76359_ok : checkTreeNode 12 85 10 [2,0,1,0,5,0,6,8,9,3,4] [] [] t76359 = true := by
  decide +kernel
def t76358 : CertTree := (.conflictDup 4 6 6 8)
theorem t76358_ok : checkTreeNode 12 85 10 [2,0,1,0,5,9,6,8,0,3,4] [] [] t76358 = true := by
  decide +kernel
def t76357 : CertTree := (.conflictDup 3 5 6 8)
theorem t76357_ok : checkTreeNode 12 85 10 [2,0,1,9,5,0,6,8,0,3,4] [] [] t76357 = true := by
  decide +kernel
def t76356 : CertTree := (.dual 10001 [(769,p 0x5cb4a05a4e44831468c41852082902),(385,p 0x5cb4a0524e44831458a41842082102),(1538,p 0x318c)] [])
theorem t76356_ok : checkTreeNode 12 85 10 [2,9,1,0,5,0,6,8,0,3,4] [] [] t76356 = true := by
  decide +kernel
def t76355 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76355_ok : checkTreeNode 12 85 10 [2,0,1,0,5,0,6,8,0,3,4] [9] [] t76355 = true := by
  decide +kernel
def t76354 : CertTree := (.dual 11 [(1,p 0x1320e60e728d1483122082),(1,p 0x1120e60e728b14830e1882)] [])
theorem t76354_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,0,8,9,3,4] [] [] t76354 = true := by
  decide +kernel
def t76353 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t76353_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,9,8,0,3,4] [] [] t76353 = true := by
  decide +kernel
def t76352 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76352_ok : checkTreeNode 12 85 10 [2,0,1,9,5,6,0,8,0,3,4] [] [] t76352 = true := by
  decide +kernel
def t76351 : CertTree := (.conflictDup 0 2 4 6)
theorem t76351_ok : checkTreeNode 12 85 10 [2,9,1,0,5,6,0,8,0,3,4] [] [] t76351 = true := by
  decide +kernel
def t76350 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76350_ok : checkTreeNode 12 85 10 [2,0,1,0,5,6,0,8,0,3,4] [9] [] t76350 = true := by
  decide +kernel
def t41211 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t41211_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,0,5,8,3,4] [] [] t41211 = true := by
  decide +kernel
def t41210 : CertTree := (.dual 20 [(1,p 0xb96940b49c524c44d1883122082),(1,p 0x5cb4a04a4e44d1883122082),(2,p 0x4a5234910830e1882)] [])
theorem t41210_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,8,5,0,3,4] [] [] t41210 = true := by
  decide +kernel
def t41209 : CertTree := (.branch false t76390 [(1,t76391),(3,t76392),(6,t76393),(8,t76394)])
theorem t41209_ok : checkTreeNode 12 85 9 [2,0,1,0,8,6,0,5,0,3,4] [] [] t41209 = true := by
  dsimp only [t41209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76390_ok,t76391_ok,t76392_ok,t76393_ok,t76394_ok]
  decide +kernel
def t41208 : CertTree := (.dual 10000 [(60,p 0xb96941320e61e39481ca3162882),(181,p 0xb96941320e61e39481ca3122082),(964,p 0xb96941320e61e314814a3122082),(60,p 0xb94941320e61e314814a3122082),(181,p 0xb92941120e61e314814a3122082),(120,p 0xb4a488e730d14a4122082),(121,p 0x25292239cc14a50e1882)] [])
theorem t41208_ok : checkTreeNode 12 85 9 [2,0,1,8,0,6,0,5,0,3,4] [] [] t41208 = true := by
  decide +kernel
def t41207 : CertTree := (.dual 10 [(1,p 0xb96941120e61a58a41842082102),(2,p 0x52524473986922106),(2,p 0x294a)] [])
theorem t41207_ok : checkTreeNode 12 85 9 [2,8,1,0,0,6,0,5,0,3,4] [] [] t41207 = true := by
  decide +kernel
def t41206 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41206_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,0,5,0,3,4] [8] [] t41206 = true := by
  decide +kernel
def t41205 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t41205_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,0,5,8,3,4] [] [] t41205 = true := by
  decide +kernel
def t41204 : CertTree := (.dual 20 [(2,p 0xb96940b49c990628d1883162882),(1,p 0x18c60e1882)] [])
theorem t41204_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,8,5,0,3,4] [] [] t41204 = true := by
  decide +kernel
def t41203 : CertTree := (.branch false t76385 [(1,t76386),(3,t76387),(6,t76388),(8,t76389)])
theorem t41203_ok : checkTreeNode 12 85 9 [2,0,1,0,6,8,0,5,0,3,4] [] [] t41203 = true := by
  dsimp only [t41203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76385_ok,t76386_ok,t76387_ok,t76388_ok,t76389_ok]
  decide +kernel
def t41202 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41202_ok : checkTreeNode 12 85 9 [2,0,1,8,6,0,0,5,0,3,4] [] [] t41202 = true := by
  decide +kernel
def t41201 : CertTree := (.dual 20 [(1,p 0xb96941544831468c41852082902),(2,p 0x5cb4a089e318a2c520c2104),(6,p 0x1e318c)] [])
theorem t41201_ok : checkTreeNode 12 85 9 [2,8,1,0,6,0,0,5,0,3,4] [] [] t41201 = true := by
  decide +kernel
def t41200 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41200_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,0,5,0,3,4] [8] [] t41200 = true := by
  decide +kernel
def t41199 : CertTree := (.dual 50 [(1,p 0x5cb41ca90628f1c83162882),(2,p 0x5ca41c78e628b1483121882),(6,p 0x4c841c78e628b14830e1882),(2,p 0x4c841c78c628910830e1882)] [])
theorem t41199_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,5,0,8,3,4] [] [] t41199 = true := by
  decide +kernel
def t41198 : CertTree := (.branch false t76380 [(1,t76381),(3,t76382),(5,t76383),(8,t76384)])
theorem t41198_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,5,8,0,3,4] [] [] t41198 = true := by
  dsimp only [t41198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76380_ok,t76381_ok,t76382_ok,t76383_ok,t76384_ok]
  decide +kernel
def t41197 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t41197_ok : checkTreeNode 12 85 9 [2,0,1,0,6,8,5,0,0,3,4] [] [] t41197 = true := by
  decide +kernel
def t41196 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41196_ok : checkTreeNode 12 85 9 [2,0,1,8,6,0,5,0,0,3,4] [] [] t41196 = true := by
  decide +kernel
def t41195 : CertTree := (.dual 10 [(1,p 0xba6420e3c731458a41842082102),(2,p 0x2e890838f18c5122106),(3,p 0x4210)] [])
theorem t41195_ok : checkTreeNode 12 85 9 [2,8,1,0,6,0,5,0,0,3,4] [] [] t41195 = true := by
  decide +kernel
def t41194 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41194_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,5,0,0,3,4] [8] [] t41194 = true := by
  decide +kernel
def t41193 : CertTree := (.dual 10002 [(311,p 0x2e49cc44f1883162882),(75,p 0x2a41cc3cd1483122082),(634,p 0x2641cc3cd1483122082),(112,p 0x2639cc3cb1483122082),(74,p 0x2639cc3cb14830e1882),(249,p 0x1e39cc3c910830e1882),(75,p 0x1e39cc34910830e1882),(174,p 0x1e39cc18a50e1882),(75,p 0x39ce18a50e1882)] [])
theorem t41193_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,0,6,8,3,4] [] [] t41193 = true := by
  decide +kernel
def t41192 : CertTree := (.dual 20 [(1,p 0xb96940b49c524c44d1883122082),(1,p 0x5cb4a04a4e44d1883122082),(2,p 0x4a5234910830e1882)] [])
theorem t41192_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,8,6,0,3,4] [] [] t41192 = true := by
  decide +kernel
def t41191 : CertTree := (.branch false t76375 [(1,t76376),(3,t76377),(6,t76378),(8,t76379)])
theorem t41191_ok : checkTreeNode 12 85 9 [2,0,1,0,8,5,0,6,0,3,4] [] [] t41191 = true := by
  dsimp only [t41191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76375_ok,t76376_ok,t76377_ok,t76378_ok,t76379_ok]
  decide +kernel
def t41190 : CertTree := (.dual 10000 [(60,p 0xb96941320e61e39481ca3162882),(181,p 0xb96941320e61e39481ca3122082),(964,p 0xb96941320e61e314814a3122082),(60,p 0xb94941320e61e314814a3122082),(181,p 0xb92941120e61e314814a3122082),(120,p 0xb4a488e730d14a4122082),(121,p 0x25292239cc14a50e1882)] [])
theorem t41190_ok : checkTreeNode 12 85 9 [2,0,1,8,0,5,0,6,0,3,4] [] [] t41190 = true := by
  decide +kernel
def t41189 : CertTree := (.dual 10 [(1,p 0xb96941120e61a58a41842082102),(2,p 0x52524473986922106),(2,p 0x294a)] [])
theorem t41189_ok : checkTreeNode 12 85 9 [2,8,1,0,0,5,0,6,0,3,4] [] [] t41189 = true := by
  decide +kernel
def t41188 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41188_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,0,6,0,3,4] [8] [] t41188 = true := by
  decide +kernel
def t41187 : CertTree := (.conflictDup 4 6 8 10)
theorem t41187_ok : checkTreeNode 12 85 9 [2,0,1,0,6,5,0,0,8,3,4] [] [] t41187 = true := by
  decide +kernel
def t41186 : CertTree := (.branch false t76370 [(1,t76371),(3,t76372),(6,t76373),(8,t76374)])
theorem t41186_ok : checkTreeNode 12 85 9 [2,0,1,0,6,5,0,8,0,3,4] [] [] t41186 = true := by
  dsimp only [t41186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76370_ok,t76371_ok,t76372_ok,t76373_ok,t76374_ok]
  decide +kernel
def t41185 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t41185_ok : checkTreeNode 12 85 9 [2,0,1,0,6,5,8,0,0,3,4] [] [] t41185 = true := by
  decide +kernel
def t41184 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41184_ok : checkTreeNode 12 85 9 [2,0,1,8,6,5,0,0,0,3,4] [] [] t41184 = true := by
  decide +kernel
def t41183 : CertTree := (.conflictDup 0 3 4 6)
theorem t41183_ok : checkTreeNode 12 85 9 [2,8,1,0,6,5,0,0,0,3,4] [] [] t41183 = true := by
  decide +kernel
def t41182 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41182_ok : checkTreeNode 12 85 9 [2,0,1,0,6,5,0,0,0,3,4] [8] [] t41182 = true := by
  decide +kernel
def t41181 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t41181_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,0,6,8,3,4] [] [] t41181 = true := by
  decide +kernel
def t41180 : CertTree := (.branch false t76365 [(1,t76366),(3,t76367),(5,t76368),(8,t76369)])
theorem t41180_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,8,6,0,3,4] [] [] t41180 = true := by
  dsimp only [t41180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76365_ok,t76366_ok,t76367_ok,t76368_ok,t76369_ok]
  decide +kernel
def t41179 : CertTree := (.branch false t76360 [(1,t76361),(3,t76362),(6,t76363),(8,t76364)])
theorem t41179_ok : checkTreeNode 12 85 9 [2,0,1,0,5,8,0,6,0,3,4] [] [] t41179 = true := by
  dsimp only [t41179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76360_ok,t76361_ok,t76362_ok,t76363_ok,t76364_ok]
  decide +kernel
def t41178 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41178_ok : checkTreeNode 12 85 9 [2,0,1,8,5,0,0,6,0,3,4] [] [] t41178 = true := by
  decide +kernel
def t41177 : CertTree := (.dual 10 [(1,p 0xb96941544831468c41852082902),(1,p 0xa4a489a318a)] [])
theorem t41177_ok : checkTreeNode 12 85 9 [2,8,1,0,5,0,0,6,0,3,4] [] [] t41177 = true := by
  decide +kernel
def t41176 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41176_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,0,6,0,3,4] [8] [] t41176 = true := by
  decide +kernel
def t41175 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t41175_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,6,0,8,3,4] [] [] t41175 = true := by
  decide +kernel
def t41174 : CertTree := (.branch false t76355 [(1,t76356),(3,t76357),(5,t76358),(8,t76359)])
theorem t41174_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,6,8,0,3,4] [] [] t41174 = true := by
  dsimp only [t41174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76355_ok,t76356_ok,t76357_ok,t76358_ok,t76359_ok]
  decide +kernel
def t41173 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t41173_ok : checkTreeNode 12 85 9 [2,0,1,0,5,8,6,0,0,3,4] [] [] t41173 = true := by
  decide +kernel
def t41172 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41172_ok : checkTreeNode 12 85 9 [2,0,1,8,5,0,6,0,0,3,4] [] [] t41172 = true := by
  decide +kernel
def t41171 : CertTree := (.dual 10004 [(455,p 0xbae5a0e44831468c41852082902),(909,p 0xba6420e3c731458a41842082102),(2272,p 0x4c8420318c),(455,p 0x8420318c)] [])
theorem t41171_ok : checkTreeNode 12 85 9 [2,8,1,0,5,0,6,0,0,3,4] [] [] t41171 = true := by
  decide +kernel
def t41170 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41170_ok : checkTreeNode 12 85 9 [2,0,1,0,5,0,6,0,0,3,4] [8] [] t41170 = true := by
  decide +kernel
def t41169 : CertTree := (.conflictDup 4 6 8 10)
theorem t41169_ok : checkTreeNode 12 85 9 [2,0,1,0,5,6,0,0,8,3,4] [] [] t41169 = true := by
  decide +kernel
def t41168 : CertTree := (.branch false t76350 [(1,t76351),(3,t76352),(6,t76353),(8,t76354)])
theorem t41168_ok : checkTreeNode 12 85 9 [2,0,1,0,5,6,0,8,0,3,4] [] [] t41168 = true := by
  dsimp only [t41168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76350_ok,t76351_ok,t76352_ok,t76353_ok,t76354_ok]
  decide +kernel
def t41167 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t41167_ok : checkTreeNode 12 85 9 [2,0,1,0,5,6,8,0,0,3,4] [] [] t41167 = true := by
  decide +kernel
def t41166 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41166_ok : checkTreeNode 12 85 9 [2,0,1,8,5,6,0,0,0,3,4] [] [] t41166 = true := by
  decide +kernel
def t41165 : CertTree := (.conflictDup 0 3 4 6)
theorem t41165_ok : checkTreeNode 12 85 9 [2,8,1,0,5,6,0,0,0,3,4] [] [] t41165 = true := by
  decide +kernel
def t41164 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41164_ok : checkTreeNode 12 85 9 [2,0,1,0,5,6,0,0,0,3,4] [8] [] t41164 = true := by
  decide +kernel
def t20255 : CertTree := (.branch false t41206 [(1,t41207),(3,t41208),(4,t41209),(6,t41210),(8,t41211)])
theorem t20255_ok : checkTreeNode 12 85 8 [2,0,1,0,0,6,0,5,0,3,4] [] [] t20255 = true := by
  dsimp only [t20255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41206_ok,t41207_ok,t41208_ok,t41209_ok,t41210_ok,t41211_ok]
  decide +kernel
def t20254 : CertTree := (.branch false t41200 [(1,t41201),(3,t41202),(5,t41203),(6,t41204),(8,t41205)])
theorem t20254_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,0,5,0,3,4] [] [] t20254 = true := by
  dsimp only [t20254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41200_ok,t41201_ok,t41202_ok,t41203_ok,t41204_ok,t41205_ok]
  decide +kernel
def t20253 : CertTree := (.branch false t41194 [(1,t41195),(3,t41196),(5,t41197),(7,t41198),(8,t41199)])
theorem t20253_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,5,0,0,3,4] [] [] t20253 = true := by
  dsimp only [t20253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41194_ok,t41195_ok,t41196_ok,t41197_ok,t41198_ok,t41199_ok]
  decide +kernel
def t20252 : CertTree := (.branch false t41188 [(1,t41189),(3,t41190),(4,t41191),(6,t41192),(8,t41193)])
theorem t20252_ok : checkTreeNode 12 85 8 [2,0,1,0,0,5,0,6,0,3,4] [] [] t20252 = true := by
  dsimp only [t20252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41188_ok,t41189_ok,t41190_ok,t41191_ok,t41192_ok,t41193_ok]
  decide +kernel
def t20251 : CertTree := (.branch false t41182 [(1,t41183),(3,t41184),(6,t41185),(7,t41186),(8,t41187)])
theorem t20251_ok : checkTreeNode 12 85 8 [2,0,1,0,6,5,0,0,0,3,4] [] [] t20251 = true := by
  dsimp only [t20251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41182_ok,t41183_ok,t41184_ok,t41185_ok,t41186_ok,t41187_ok]
  decide +kernel
def t20250 : CertTree := (.branch false t41176 [(1,t41177),(3,t41178),(5,t41179),(6,t41180),(8,t41181)])
theorem t20250_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,0,6,0,3,4] [] [] t20250 = true := by
  dsimp only [t20250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41176_ok,t41177_ok,t41178_ok,t41179_ok,t41180_ok,t41181_ok]
  decide +kernel
def t20249 : CertTree := (.branch false t41170 [(1,t41171),(3,t41172),(5,t41173),(7,t41174),(8,t41175)])
theorem t20249_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,6,0,0,3,4] [] [] t20249 = true := by
  dsimp only [t20249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41170_ok,t41171_ok,t41172_ok,t41173_ok,t41174_ok,t41175_ok]
  decide +kernel
def t20248 : CertTree := (.branch false t41164 [(1,t41165),(3,t41166),(6,t41167),(7,t41168),(8,t41169)])
theorem t20248_ok : checkTreeNode 12 85 8 [2,0,1,0,5,6,0,0,0,3,4] [] [] t20248 = true := by
  dsimp only [t20248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41164_ok,t41165_ok,t41166_ok,t41167_ok,t41168_ok,t41169_ok]
  decide +kernel
def t9259 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t9259_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,0,5,6,3,4] [] [] t9259 = true := by
  decide +kernel
def t9258 : CertTree := (.dual 10003 [(606,p 0x172d2816939344f1883162882),(455,p 0x172d2814939144b1483122082),(303,p 0x12948f2c910830e1882),(303,p 0xf14a50e1882)] [])
theorem t9258_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,6,5,0,3,4] [] [] t9258 = true := by
  decide +kernel
def t9257 : CertTree := (.advance 9 11 t20255)
theorem t9257_ok : checkTreeNode 12 85 7 [2,0,1,0,0,6,0,5,0,3,4] [] [] t9257 = true := by
  dsimp only [t9257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20255_ok]
  decide +kernel
def t9256 : CertTree := (.advance 9 11 t20254)
theorem t9256_ok : checkTreeNode 12 85 7 [2,0,1,0,6,0,0,5,0,3,4] [] [] t9256 = true := by
  dsimp only [t9256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20254_ok]
  decide +kernel
def t9255 : CertTree := (.conflictDup 2 4 9 11)
theorem t9255_ok : checkTreeNode 12 85 7 [2,0,1,6,0,0,0,5,0,3,4] [] [] t9255 = true := by
  decide +kernel
def t9254 : CertTree := (.conflictDup 1 3 9 11)
theorem t9254_ok : checkTreeNode 12 85 7 [2,6,1,0,0,0,0,5,0,3,4] [] [] t9254 = true := by
  decide +kernel
def t9253 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t9253_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,0,5,0,3,4] [6] [] t9253 = true := by
  decide +kernel
def t9252 : CertTree := (.dual 10001 [(714,p 0xb9683913cd1883122082),(715,p 0xa90838f3cb14830e1882),(714,p 0x10840f34910830e1882)] [])
theorem t9252_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,5,0,6,3,4] [] [] t9252 = true := by
  decide +kernel
def t9251 : CertTree := (.dual 10003 [(606,p 0x172d2816939344f1883162882),(455,p 0x172d2814939144b1483122082),(303,p 0x12948f2c910830e1882),(303,p 0xf14a50e1882)] [])
theorem t9251_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,5,6,0,3,4] [] [] t9251 = true := by
  decide +kernel
def t9250 : CertTree := (.dual 10001 [(625,p 0x175cb41c520c44f1c83162882),(313,p 0x1744841c420c34910830e1882),(312,p 0xba2420e34910830e1882),(313,p 0xaa2420e34910830e1882),(312,p 0x2a421034910830e1882)] [])
theorem t9250_ok : checkTreeNode 12 85 7 [2,0,1,0,0,6,5,0,0,3,4] [] [] t9250 = true := by
  decide +kernel
def t9249 : CertTree := (.advance 9 11 t20253)
theorem t9249_ok : checkTreeNode 12 85 7 [2,0,1,0,6,0,5,0,0,3,4] [] [] t9249 = true := by
  dsimp only [t9249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20253_ok]
  decide +kernel
def t9248 : CertTree := (.conflictDup 2 4 9 11)
theorem t9248_ok : checkTreeNode 12 85 7 [2,0,1,6,0,0,5,0,0,3,4] [] [] t9248 = true := by
  decide +kernel
def t9247 : CertTree := (.conflictDup 1 3 9 11)
theorem t9247_ok : checkTreeNode 12 85 7 [2,6,1,0,0,0,5,0,0,3,4] [] [] t9247 = true := by
  decide +kernel
def t9246 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t9246_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,5,0,0,3,4] [6] [] t9246 = true := by
  decide +kernel
def t9245 : CertTree := (.dual 10003 [(109,p 0xbae59cc54f1c831a3082),(108,p 0xba641cc3cd1883122082),(870,p 0xba641cc3cd1483122082),(761,p 0x99e39cc3c910830e1882)] [])
theorem t9245_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,0,6,3,4] [] [] t9245 = true := by
  decide +kernel
def t9244 : CertTree := (.advance 9 11 t20252)
theorem t9244_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,6,0,3,4] [] [] t9244 = true := by
  dsimp only [t9244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20252_ok]
  decide +kernel
def t9243 : CertTree := (.dual 10001 [(625,p 0x175cb41c520c44f1c83162882),(313,p 0x1744841c420c34910830e1882),(312,p 0xba2420e34910830e1882),(313,p 0xaa2420e34910830e1882),(312,p 0x2a421034910830e1882)] [])
theorem t9243_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,6,0,0,3,4] [] [] t9243 = true := by
  decide +kernel
def t9242 : CertTree := (.advance 9 11 t20251)
theorem t9242_ok : checkTreeNode 12 85 7 [2,0,1,0,6,5,0,0,0,3,4] [] [] t9242 = true := by
  dsimp only [t9242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20251_ok]
  decide +kernel
def t9241 : CertTree := (.conflictDup 2 4 9 11)
theorem t9241_ok : checkTreeNode 12 85 7 [2,0,1,6,0,5,0,0,0,3,4] [] [] t9241 = true := by
  decide +kernel
def t9240 : CertTree := (.conflictDup 1 3 9 11)
theorem t9240_ok : checkTreeNode 12 85 7 [2,6,1,0,0,5,0,0,0,3,4] [] [] t9240 = true := by
  decide +kernel
def t9239 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t9239_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,0,0,3,4] [6] [] t9239 = true := by
  decide +kernel
def t9238 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t9238_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,0,6,3,4] [] [] t9238 = true := by
  decide +kernel
def t9237 : CertTree := (.advance 9 11 t20250)
theorem t9237_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,6,0,3,4] [] [] t9237 = true := by
  dsimp only [t9237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20250_ok]
  decide +kernel
def t9236 : CertTree := (.advance 9 11 t20249)
theorem t9236_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,6,0,0,3,4] [] [] t9236 = true := by
  dsimp only [t9236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20249_ok]
  decide +kernel
def t9235 : CertTree := (.advance 9 11 t20248)
theorem t9235_ok : checkTreeNode 12 85 7 [2,0,1,0,5,6,0,0,0,3,4] [] [] t9235 = true := by
  dsimp only [t9235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20248_ok]
  decide +kernel
def t9234 : CertTree := (.conflictDup 2 4 9 11)
theorem t9234_ok : checkTreeNode 12 85 7 [2,0,1,6,5,0,0,0,0,3,4] [] [] t9234 = true := by
  decide +kernel
def t9233 : CertTree := (.conflictDup 1 3 9 11)
theorem t9233_ok : checkTreeNode 12 85 7 [2,6,1,0,5,0,0,0,0,3,4] [] [] t9233 = true := by
  decide +kernel
def t9232 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9232_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,0,0,3,4] [6] [] t9232 = true := by
  decide +kernel
def t3653 : CertTree := (.dual 4 [(1,p 0x1544f34b14830e1882),(1,p 0x1e318c)] [])
theorem t3653_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,0,5,3,4] [] [] t3653 = true := by
  decide +kernel
def t3652 : CertTree := (.branch false t9253 [(1,t9254),(3,t9255),(4,t9256),(5,t9257),(6,t9258),(8,t9259)])
theorem t3652_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,5,0,3,4] [] [] t3652 = true := by
  dsimp only [t3652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9253_ok,t9254_ok,t9255_ok,t9256_ok,t9257_ok,t9258_ok,t9259_ok]
  decide +kernel
def t3651 : CertTree := (.branch false t9246 [(1,t9247),(3,t9248),(4,t9249),(5,t9250),(7,t9251),(8,t9252)])
theorem t3651_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,5,0,0,3,4] [] [] t3651 = true := by
  dsimp only [t3651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9246_ok,t9247_ok,t9248_ok,t9249_ok,t9250_ok,t9251_ok,t9252_ok]
  decide +kernel
def t3650 : CertTree := (.branch false t9239 [(1,t9240),(3,t9241),(4,t9242),(6,t9243),(7,t9244),(8,t9245)])
theorem t3650_ok : checkTreeNode 12 85 6 [2,0,1,0,0,5,0,0,0,3,4] [] [] t3650 = true := by
  dsimp only [t3650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9239_ok,t9240_ok,t9241_ok,t9242_ok,t9243_ok,t9244_ok,t9245_ok]
  decide +kernel
def t3649 : CertTree := (.branch false t9232 [(1,t9233),(3,t9234),(5,t9235),(6,t9236),(7,t9237),(8,t9238)])
theorem t3649_ok : checkTreeNode 12 85 6 [2,0,1,0,5,0,0,0,0,3,4] [] [] t3649 = true := by
  dsimp only [t3649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9232_ok,t9233_ok,t9234_ok,t9235_ok,t9236_ok,t9237_ok,t9238_ok]
  decide +kernel
def t3648 : CertTree := (.dual 9999 [(312,p 0x2ebaa89e394818a3162882),(626,p 0x2eba689e314814a3122082),(624,p 0x2eaa289a314814a3122082),(625,p 0x1e318c),(626,p 0x39ce)] [])
theorem t3648_ok : checkTreeNode 12 85 6 [2,0,1,5,0,0,0,0,0,3,4] [] [] t3648 = true := by
  decide +kernel
def t3647 : CertTree := (.conflictDup 0 2 9 11)
theorem t3647_ok : checkTreeNode 12 85 6 [2,5,1,0,0,0,0,0,0,3,4] [] [] t3647 = true := by
  decide +kernel
def t3646 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t3646_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,0,0,3,4] [5] [] t3646 = true := by
  decide +kernel
def t1141 : CertTree := (.branch false t3646 [(1,t3647),(3,t3648),(4,t3649),(5,t3650),(6,t3651),(7,t3652),(8,t3653)])
theorem t1141_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,0,0,0,3,4] [] [] t1141 = true := by
  dsimp only [t1141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3646_ok,t3647_ok,t3648_ok,t3649_ok,t3650_ok,t3651_ok,t3652_ok,t3653_ok]
  decide +kernel
def t1140 : CertTree := (.dual 10001 [(59,p 0x172d6a16b4975d344f1c83162882),(353,p 0x172d6a16b4975d33cf1883162882),(117,p 0x172d6a16b4975533cf1883122082),(59,p 0x172d6a16b4974cf3cd1883122082),(530,p 0x172d6a16b4954cf3cb14830e1882),(882,p 0x172d6a16b4933cf34910830e1882)] [])
theorem t1140_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,0,0,4,3,0] [] [] t1140 = true := by
  decide +kernel
def t1139 : CertTree := (.dual 10000 [(1146,p 0x172d6a2e5a504d144d1483122082),(104,p 0x172d6a2e5a504d144b1483122082),(208,p 0x172d6a2e5a504513cb1483122082),(105,p 0xb96b51134b10840e1882),(208,p 0xb96b50d14a50e1882)] [])
theorem t1139_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,0,4,0,3,0] [] [] t1139 = true := by
  decide +kernel
def t1138 : CertTree := (.dual 10002 [(39,p 0x172d6a2eb96839344f1c83162882),(581,p 0x172d6a2eb96839344f1883162882),(39,p 0x172d6a2eb94839144f1883162882),(194,p 0x172d6a2ea9283913cb1483122082),(775,p 0x172d6a2e890838f34910830e1882),(116,p 0x172d6a10840d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t1138_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,4,0,0,3,0] [] [] t1138 = true := by
  decide +kernel
def t1137 : CertTree := (.dual 10000 [(172,p 0x172d6a2ebae51cc44f1c831a3082),(690,p 0x172d6a2eba641cc44d1883122082),(517,p 0x172d6a2e9a239cc34910830e1882),(173,p 0x172d6a2e8a239cc34910830e1882),(172,p 0x172d6a2a8a239cc34910830e1882),(173,p 0x172d6a2a89e39cc34910830e1882)] [])
theorem t1137_ok : checkTreeNode 12 85 5 [2,0,1,0,0,4,0,0,0,3,0] [] [] t1137 = true := by
  decide +kernel
def t1136 : CertTree := (.dual 10000 [(323,p 0x172d6a2ebae890628d1883162882),(322,p 0x172d6a2ebaa890628d1883162082),(323,p 0x172d6a2eaa288e628b14830e1882),(645,p 0x172d6a2e9a278e628b14830e1882),(161,p 0x2e5ad45513cd18c50e1882),(161,p 0xb96b5113cd18c50e1882)] [])
theorem t1136_ok : checkTreeNode 12 85 5 [2,0,1,0,4,0,0,0,0,3,0] [] [] t1136 = true := by
  decide +kernel
def t1135 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394818a3162882),(1,p 0x172d6a2eba689e314814a3122082),(2,p 0xb96b5175d144f18a4122082),(3,p 0xb96b5174513cd14a40e1882),(1,p 0xb96b5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t1135_ok : checkTreeNode 12 85 5 [2,0,1,4,0,0,0,0,0,3,0] [] [] t1135 = true := by
  decide +kernel
def t1134 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a278c41852082902),(1,p 0x172d6a2eba689e68a41842082102),(2,p 0x172d6a2eba289e68841842082102),(3,p 0x172d6a2e8a279a2908),(1,p 0x5cb5a889e6962108),(15,p 0x5ad6)] [])
theorem t1134_ok : checkTreeNode 12 85 5 [2,4,1,0,0,0,0,0,0,3,0] [] [] t1134 = true := by
  decide +kernel
def t1133 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f1883162882),(1,p 0x2e5ad45d74d13cd1483122082),(2,p 0x2e5ad45d74513cd1083122082),(3,p 0xb96b5174513cd14840e1882),(1,p 0x2e5ad444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t1133_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,0,0,0,3,0] [4] [] t1133 = true := by
  decide +kernel
def t251 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeba689e31062cb),(1,p 0x5cb5a8bae9a279a2906249),(2,p 0x5cb5a8bae8a279a2106249),(3,p 0x172d6a2e8a279a29081c7),(1,p 0x5cb5a889e6962108145),(15,p 0x16b583)] [])
theorem t251_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,0,0,0,2,0] [3] [] t251 = true := by
  decide +kernel
def t249 : CertTree := (.branch false t1133 [(1,t1134),(3,t1135),(4,t1136),(5,t1137),(6,t1138),(7,t1139),(8,t1140),(10,t1141)])
theorem t249_ok : checkTreeNode 12 85 4 [2,0,1,0,0,0,0,0,0,3,0] [] [] t249 = true := by
  dsimp only [t249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1133_ok,t1134_ok,t1135_ok,t1136_ok,t1137_ok,t1138_ok,t1139_ok,t1140_ok,t1141_ok]
  decide +kernel
end Pure12L85
