import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t76424 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76424_ok : checkTreeNode 12 85 10 [2,0,1,0,7,4,0,6,9,5,3] [] [] t76424 = true := by
  decide +kernel
def t76423 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2614929120831a3082),(303,p 0xb94940910830e1882),(1060,p 0x14948910830e1882)] [])
theorem t76423_ok : checkTreeNode 12 85 10 [2,0,1,0,7,4,9,6,0,5,3] [] [] t76423 = true := by
  decide +kernel
def t76422 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76422_ok : checkTreeNode 12 85 10 [2,0,1,9,7,4,0,6,0,5,3] [] [] t76422 = true := by
  decide +kernel
def t76421 : CertTree := (.conflictDup 0 2 4 6)
theorem t76421_ok : checkTreeNode 12 85 10 [2,9,1,0,7,4,0,6,0,5,3] [] [] t76421 = true := by
  decide +kernel
def t76420 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76420_ok : checkTreeNode 12 85 10 [2,0,1,0,7,4,0,6,0,5,3] [9] [] t76420 = true := by
  decide +kernel
def t76419 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76419_ok : checkTreeNode 12 85 10 [2,0,1,0,6,4,0,7,9,5,3] [] [] t76419 = true := by
  decide +kernel
def t76418 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2614929120831a3082),(303,p 0xb94940910830e1882),(1060,p 0x14948910830e1882)] [])
theorem t76418_ok : checkTreeNode 12 85 10 [2,0,1,0,6,4,9,7,0,5,3] [] [] t76418 = true := by
  decide +kernel
def t76417 : CertTree := (.conflictDup 2 4 4 6)
theorem t76417_ok : checkTreeNode 12 85 10 [2,0,1,9,6,4,0,7,0,5,3] [] [] t76417 = true := by
  decide +kernel
def t76416 : CertTree := (.conflictDup 1 3 4 6)
theorem t76416_ok : checkTreeNode 12 85 10 [2,9,1,0,6,4,0,7,0,5,3] [] [] t76416 = true := by
  decide +kernel
def t76415 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76415_ok : checkTreeNode 12 85 10 [2,0,1,0,6,4,0,7,0,5,3] [9] [] t76415 = true := by
  decide +kernel
def t76414 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76414_ok : checkTreeNode 12 85 10 [2,0,1,0,4,0,7,6,9,5,3] [] [] t76414 = true := by
  decide +kernel
def t76413 : CertTree := (.conflictDup 4 6 6 8)
theorem t76413_ok : checkTreeNode 12 85 10 [2,0,1,0,4,9,7,6,0,5,3] [] [] t76413 = true := by
  decide +kernel
def t76412 : CertTree := (.conflictDup 3 5 6 8)
theorem t76412_ok : checkTreeNode 12 85 10 [2,0,1,9,4,0,7,6,0,5,3] [] [] t76412 = true := by
  decide +kernel
def t76411 : CertTree := (.dual 9997 [(882,p 0x5cb4a05a4e44831468c41852082902),(294,p 0x172d2812939120c5162906),(1177,p 0x318c)] [])
theorem t76411_ok : checkTreeNode 12 85 10 [2,9,1,0,4,0,7,6,0,5,3] [] [] t76411 = true := by
  decide +kernel
def t76410 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76410_ok : checkTreeNode 12 85 10 [2,0,1,0,4,0,7,6,0,5,3] [9] [] t76410 = true := by
  decide +kernel
def t76409 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76409_ok : checkTreeNode 12 85 10 [2,0,1,0,4,7,0,6,9,5,3] [] [] t76409 = true := by
  decide +kernel
def t76408 : CertTree := (.dual 10002 [(625,p 0x5cb4a05a4e2d2616929120831a3082),(313,p 0x29290e1882),(625,p 0xe1882)] [])
theorem t76408_ok : checkTreeNode 12 85 10 [2,0,1,0,4,7,9,6,0,5,3] [] [] t76408 = true := by
  decide +kernel
def t76407 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76407_ok : checkTreeNode 12 85 10 [2,0,1,9,4,7,0,6,0,5,3] [] [] t76407 = true := by
  decide +kernel
def t76406 : CertTree := (.conflictDup 0 2 4 6)
theorem t76406_ok : checkTreeNode 12 85 10 [2,9,1,0,4,7,0,6,0,5,3] [] [] t76406 = true := by
  decide +kernel
def t76405 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76405_ok : checkTreeNode 12 85 10 [2,0,1,0,4,7,0,6,0,5,3] [9] [] t76405 = true := by
  decide +kernel
def t76404 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t76404_ok : checkTreeNode 12 85 10 [2,0,1,0,4,0,6,7,9,5,3] [] [] t76404 = true := by
  decide +kernel
def t76403 : CertTree := (.conflictDup 4 6 6 8)
theorem t76403_ok : checkTreeNode 12 85 10 [2,0,1,0,4,9,6,7,0,5,3] [] [] t76403 = true := by
  decide +kernel
def t76402 : CertTree := (.conflictDup 3 5 6 8)
theorem t76402_ok : checkTreeNode 12 85 10 [2,0,1,9,4,0,6,7,0,5,3] [] [] t76402 = true := by
  decide +kernel
def t76401 : CertTree := (.dual 9997 [(882,p 0x5cb4a05a4e44831468c41852082902),(294,p 0x172d2812939120c5162906),(1177,p 0x318c)] [])
theorem t76401_ok : checkTreeNode 12 85 10 [2,9,1,0,4,0,6,7,0,5,3] [] [] t76401 = true := by
  decide +kernel
def t76400 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76400_ok : checkTreeNode 12 85 10 [2,0,1,0,4,0,6,7,0,5,3] [9] [] t76400 = true := by
  decide +kernel
def t76399 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76399_ok : checkTreeNode 12 85 10 [2,0,1,0,4,6,0,7,9,5,3] [] [] t76399 = true := by
  decide +kernel
def t76398 : CertTree := (.dual 10002 [(625,p 0x5cb4a05a4e2d2616929120831a3082),(313,p 0x29290e1882),(625,p 0xe1882)] [])
theorem t76398_ok : checkTreeNode 12 85 10 [2,0,1,0,4,6,9,7,0,5,3] [] [] t76398 = true := by
  decide +kernel
def t76397 : CertTree := (.conflictDup 2 4 4 6)
theorem t76397_ok : checkTreeNode 12 85 10 [2,0,1,9,4,6,0,7,0,5,3] [] [] t76397 = true := by
  decide +kernel
def t76396 : CertTree := (.conflictDup 1 3 4 6)
theorem t76396_ok : checkTreeNode 12 85 10 [2,9,1,0,4,6,0,7,0,5,3] [] [] t76396 = true := by
  decide +kernel
def t76395 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76395_ok : checkTreeNode 12 85 10 [2,0,1,0,4,6,0,7,0,5,3] [9] [] t76395 = true := by
  decide +kernel
def t41217 : CertTree := (.branch false t76420 [(1,t76421),(3,t76422),(6,t76423),(8,t76424)])
theorem t41217_ok : checkTreeNode 12 85 9 [2,0,1,0,7,4,0,6,0,5,3] [] [] t41217 = true := by
  dsimp only [t41217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76420_ok,t76421_ok,t76422_ok,t76423_ok,t76424_ok]
  decide +kernel
def t41216 : CertTree := (.branch false t76415 [(1,t76416),(3,t76417),(6,t76418),(8,t76419)])
theorem t41216_ok : checkTreeNode 12 85 9 [2,0,1,0,6,4,0,7,0,5,3] [] [] t41216 = true := by
  dsimp only [t41216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76415_ok,t76416_ok,t76417_ok,t76418_ok,t76419_ok]
  decide +kernel
def t41215 : CertTree := (.branch false t76410 [(1,t76411),(3,t76412),(5,t76413),(8,t76414)])
theorem t41215_ok : checkTreeNode 12 85 9 [2,0,1,0,4,0,7,6,0,5,3] [] [] t41215 = true := by
  dsimp only [t41215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76410_ok,t76411_ok,t76412_ok,t76413_ok,t76414_ok]
  decide +kernel
def t41214 : CertTree := (.branch false t76405 [(1,t76406),(3,t76407),(6,t76408),(8,t76409)])
theorem t41214_ok : checkTreeNode 12 85 9 [2,0,1,0,4,7,0,6,0,5,3] [] [] t41214 = true := by
  dsimp only [t41214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76405_ok,t76406_ok,t76407_ok,t76408_ok,t76409_ok]
  decide +kernel
def t41213 : CertTree := (.branch false t76400 [(1,t76401),(3,t76402),(5,t76403),(8,t76404)])
theorem t41213_ok : checkTreeNode 12 85 9 [2,0,1,0,4,0,6,7,0,5,3] [] [] t41213 = true := by
  dsimp only [t41213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76400_ok,t76401_ok,t76402_ok,t76403_ok,t76404_ok]
  decide +kernel
def t41212 : CertTree := (.branch false t76395 [(1,t76396),(3,t76397),(6,t76398),(8,t76399)])
theorem t41212_ok : checkTreeNode 12 85 9 [2,0,1,0,4,6,0,7,0,5,3] [] [] t41212 = true := by
  dsimp only [t41212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76395_ok,t76396_ok,t76397_ok,t76398_ok,t76399_ok]
  decide +kernel
def t20309 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t20309_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,0,6,7,5,3] [] [] t20309 = true := by
  decide +kernel
def t20308 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(1,p 0x2e4a503c910830e1882),(1,p 0x2c910830e1882)] [])
theorem t20308_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,7,6,0,5,3] [] [] t20308 = true := by
  decide +kernel
def t20307 : CertTree := (.advance 9 11 t41217)
theorem t20307_ok : checkTreeNode 12 85 8 [2,0,1,0,7,4,0,6,0,5,3] [] [] t20307 = true := by
  dsimp only [t20307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41217_ok]
  decide +kernel
def t20306 : CertTree := (.conflictDup 2 4 9 11)
theorem t20306_ok : checkTreeNode 12 85 8 [2,0,1,7,0,4,0,6,0,5,3] [] [] t20306 = true := by
  decide +kernel
def t20305 : CertTree := (.conflictDup 1 3 9 11)
theorem t20305_ok : checkTreeNode 12 85 8 [2,7,1,0,0,4,0,6,0,5,3] [] [] t20305 = true := by
  decide +kernel
def t20304 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20304_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,0,6,0,5,3] [7] [] t20304 = true := by
  decide +kernel
def t20303 : CertTree := (.dual 100 [(5,p 0x5cb41c5a0c44f1c831a3082),(1,p 0x4c841c420c3cd1883122082),(1,p 0x26420e3c910830e1882),(9,p 0x26420e34910830e1882),(1,p 0x421034910830e1882)] [])
theorem t20303_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,6,0,7,5,3] [] [] t20303 = true := by
  decide +kernel
def t20302 : CertTree := (.dual 10001 [(227,p 0xb96940b49c5a4c45120831e3882),(455,p 0xb96940b49c524c44d1883122082),(568,p 0x2e4a503c910830e1882),(568,p 0x2c910830e1882)] [])
theorem t20302_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,6,7,0,5,3] [] [] t20302 = true := by
  decide +kernel
def t20301 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t20301_ok : checkTreeNode 12 85 8 [2,0,1,0,7,4,6,0,0,5,3] [] [] t20301 = true := by
  decide +kernel
def t20300 : CertTree := (.conflictDup 2 4 9 11)
theorem t20300_ok : checkTreeNode 12 85 8 [2,0,1,7,0,4,6,0,0,5,3] [] [] t20300 = true := by
  decide +kernel
def t20299 : CertTree := (.conflictDup 1 3 9 11)
theorem t20299_ok : checkTreeNode 12 85 8 [2,7,1,0,0,4,6,0,0,5,3] [] [] t20299 = true := by
  decide +kernel
def t20298 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t20298_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,6,0,0,5,3] [7] [] t20298 = true := by
  decide +kernel
def t20297 : CertTree := (.dual 10007 [(78,p 0x5d72ce616728f1c831a3082),(232,p 0x5d320e60e728d1883121882),(620,p 0x5d120e60e728d1883121882),(233,p 0x5d120e60e728b14830e1882),(1008,p 0x4cf1ce60e728910830e1882)] [])
theorem t20297_ok : checkTreeNode 12 85 8 [2,0,1,0,6,4,0,0,7,5,3] [] [] t20297 = true := by
  decide +kernel
def t20296 : CertTree := (.advance 9 11 t41216)
theorem t20296_ok : checkTreeNode 12 85 8 [2,0,1,0,6,4,0,7,0,5,3] [] [] t20296 = true := by
  dsimp only [t20296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41216_ok]
  decide +kernel
def t20295 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t20295_ok : checkTreeNode 12 85 8 [2,0,1,0,6,4,7,0,0,5,3] [] [] t20295 = true := by
  decide +kernel
def t20294 : CertTree := (.conflictDup 2 4 9 11)
theorem t20294_ok : checkTreeNode 12 85 8 [2,0,1,7,6,4,0,0,0,5,3] [] [] t20294 = true := by
  decide +kernel
def t20293 : CertTree := (.conflictDup 1 3 9 11)
theorem t20293_ok : checkTreeNode 12 85 8 [2,7,1,0,6,4,0,0,0,5,3] [] [] t20293 = true := by
  decide +kernel
def t20292 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t20292_ok : checkTreeNode 12 85 8 [2,0,1,0,6,4,0,0,0,5,3] [7] [] t20292 = true := by
  decide +kernel
def t20291 : CertTree := (.dual 10002 [(311,p 0x2e49cc44f1883162882),(75,p 0x2a41cc3cd1483122082),(634,p 0x2641cc3cd1483122082),(112,p 0x2639cc3cb1483122082),(74,p 0x2639cc3cb14830e1882),(249,p 0x1e39cc3c910830e1882),(75,p 0x1e39cc34910830e1882),(174,p 0x1e39cc18a50e1882),(75,p 0x39ce18a50e1882)] [])
theorem t20291_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,0,5,7,6,3] [] [] t20291 = true := by
  decide +kernel
def t20290 : CertTree := (.dual 10001 [(227,p 0xb96940b49c5a4c45120831e3882),(455,p 0xb96940b49c524c44d1883122082),(568,p 0x2e4a503c910830e1882),(568,p 0x2c910830e1882)] [])
theorem t20290_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,7,5,0,6,3] [] [] t20290 = true := by
  decide +kernel
def t20289 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20289_ok : checkTreeNode 12 85 8 [2,0,1,0,7,4,0,5,0,6,3] [] [] t20289 = true := by
  decide +kernel
def t20288 : CertTree := (.dual 10000 [(60,p 0xb96941320e61e39481ca3162882),(181,p 0xb96941320e61e39481ca3122082),(964,p 0xb96941320e61e314814a3122082),(60,p 0xb94941320e61e314814a3122082),(181,p 0xb92941120e61e314814a3122082),(120,p 0xb4a488e730d14a4122082),(121,p 0x25292239cc14a50e1882)] [])
theorem t20288_ok : checkTreeNode 12 85 8 [2,0,1,7,0,4,0,5,0,6,3] [] [] t20288 = true := by
  decide +kernel
def t20287 : CertTree := (.conflictDup 0 2 9 11)
theorem t20287_ok : checkTreeNode 12 85 8 [2,7,1,0,0,4,0,5,0,6,3] [] [] t20287 = true := by
  decide +kernel
def t20286 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20286_ok : checkTreeNode 12 85 8 [2,0,1,0,0,4,0,5,0,6,3] [7] [] t20286 = true := by
  decide +kernel
def t20285 : CertTree := (.dual 10001 [(196,p 0x2e990628f1883162882),(196,p 0x26890628d1483122082),(784,p 0x2688e628d1483122082),(197,p 0x2288e628b1483121882),(392,p 0x44d18c50e1882),(196,p 0x318c)] [])
theorem t20285_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,0,6,7,5,3] [] [] t20285 = true := by
  decide +kernel
def t20284 : CertTree := (.advance 9 11 t41215)
theorem t20284_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,7,6,0,5,3] [] [] t20284 = true := by
  dsimp only [t20284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41215_ok]
  decide +kernel
def t20283 : CertTree := (.advance 9 11 t41214)
theorem t20283_ok : checkTreeNode 12 85 8 [2,0,1,0,4,7,0,6,0,5,3] [] [] t20283 = true := by
  dsimp only [t20283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41214_ok]
  decide +kernel
def t20282 : CertTree := (.conflictDup 2 4 9 11)
theorem t20282_ok : checkTreeNode 12 85 8 [2,0,1,7,4,0,0,6,0,5,3] [] [] t20282 = true := by
  decide +kernel
def t20281 : CertTree := (.conflictDup 1 3 9 11)
theorem t20281_ok : checkTreeNode 12 85 8 [2,7,1,0,4,0,0,6,0,5,3] [] [] t20281 = true := by
  decide +kernel
def t20280 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20280_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,0,6,0,5,3] [7] [] t20280 = true := by
  decide +kernel
def t20279 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20279_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,6,0,7,5,3] [] [] t20279 = true := by
  decide +kernel
def t20278 : CertTree := (.advance 9 11 t41213)
theorem t20278_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,6,7,0,5,3] [] [] t20278 = true := by
  dsimp only [t20278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41213_ok]
  decide +kernel
def t20277 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t20277_ok : checkTreeNode 12 85 8 [2,0,1,0,4,7,6,0,0,5,3] [] [] t20277 = true := by
  decide +kernel
def t20276 : CertTree := (.conflictDup 2 4 9 11)
theorem t20276_ok : checkTreeNode 12 85 8 [2,0,1,7,4,0,6,0,0,5,3] [] [] t20276 = true := by
  decide +kernel
def t20275 : CertTree := (.conflictDup 1 3 9 11)
theorem t20275_ok : checkTreeNode 12 85 8 [2,7,1,0,4,0,6,0,0,5,3] [] [] t20275 = true := by
  decide +kernel
def t20274 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20274_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,6,0,0,5,3] [7] [] t20274 = true := by
  decide +kernel
def t20273 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t20273_ok : checkTreeNode 12 85 8 [2,0,1,0,4,6,0,0,7,5,3] [] [] t20273 = true := by
  decide +kernel
def t20272 : CertTree := (.advance 9 11 t41212)
theorem t20272_ok : checkTreeNode 12 85 8 [2,0,1,0,4,6,0,7,0,5,3] [] [] t20272 = true := by
  dsimp only [t20272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41212_ok]
  decide +kernel
def t20271 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t20271_ok : checkTreeNode 12 85 8 [2,0,1,0,4,6,7,0,0,5,3] [] [] t20271 = true := by
  decide +kernel
def t20270 : CertTree := (.conflictDup 2 4 9 11)
theorem t20270_ok : checkTreeNode 12 85 8 [2,0,1,7,4,6,0,0,0,5,3] [] [] t20270 = true := by
  decide +kernel
def t20269 : CertTree := (.conflictDup 1 3 9 11)
theorem t20269_ok : checkTreeNode 12 85 8 [2,7,1,0,4,6,0,0,0,5,3] [] [] t20269 = true := by
  decide +kernel
def t20268 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t20268_ok : checkTreeNode 12 85 8 [2,0,1,0,4,6,0,0,0,5,3] [7] [] t20268 = true := by
  decide +kernel
def t20267 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t20267_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,0,5,7,6,3] [] [] t20267 = true := by
  decide +kernel
def t20266 : CertTree := (.dual 5001 [(435,p 0xb96940b49c990628f1883162882),(54,p 0xb94940949c890628b14830e1882),(326,p 0x4a5218c60e1882)] [])
theorem t20266_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,7,5,0,6,3] [] [] t20266 = true := by
  decide +kernel
def t20265 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20265_ok : checkTreeNode 12 85 8 [2,0,1,0,4,7,0,5,0,6,3] [] [] t20265 = true := by
  decide +kernel
def t20264 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t20264_ok : checkTreeNode 12 85 8 [2,0,1,7,4,0,0,5,0,6,3] [] [] t20264 = true := by
  decide +kernel
def t20263 : CertTree := (.conflictDup 0 2 9 11)
theorem t20263_ok : checkTreeNode 12 85 8 [2,7,1,0,4,0,0,5,0,6,3] [] [] t20263 = true := by
  decide +kernel
def t20262 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20262_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,0,5,0,6,3] [7] [] t20262 = true := by
  decide +kernel
def t20261 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20261_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,5,0,7,6,3] [] [] t20261 = true := by
  decide +kernel
def t20260 : CertTree := (.dual 5001 [(435,p 0xb96940b49c990628f1883162882),(54,p 0xb94940949c890628b14830e1882),(326,p 0x4a5218c60e1882)] [])
theorem t20260_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,5,7,0,6,3] [] [] t20260 = true := by
  decide +kernel
def t20259 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t20259_ok : checkTreeNode 12 85 8 [2,0,1,0,4,7,5,0,0,6,3] [] [] t20259 = true := by
  decide +kernel
def t20258 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t20258_ok : checkTreeNode 12 85 8 [2,0,1,7,4,0,5,0,0,6,3] [] [] t20258 = true := by
  decide +kernel
def t20257 : CertTree := (.conflictDup 0 2 9 11)
theorem t20257_ok : checkTreeNode 12 85 8 [2,7,1,0,4,0,5,0,0,6,3] [] [] t20257 = true := by
  decide +kernel
def t20256 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20256_ok : checkTreeNode 12 85 8 [2,0,1,0,4,0,5,0,0,6,3] [7] [] t20256 = true := by
  decide +kernel
def t9308 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t9308_ok : checkTreeNode 12 85 7 [2,0,1,0,0,4,0,0,6,5,3] [] [] t9308 = true := by
  decide +kernel
def t9307 : CertTree := (.branch false t20304 [(1,t20305),(3,t20306),(4,t20307),(6,t20308),(8,t20309)])
theorem t9307_ok : checkTreeNode 12 85 7 [2,0,1,0,0,4,0,6,0,5,3] [] [] t9307 = true := by
  dsimp only [t9307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20304_ok,t20305_ok,t20306_ok,t20307_ok,t20308_ok,t20309_ok]
  decide +kernel
def t9306 : CertTree := (.branch false t20298 [(1,t20299),(3,t20300),(4,t20301),(7,t20302),(8,t20303)])
theorem t9306_ok : checkTreeNode 12 85 7 [2,0,1,0,0,4,6,0,0,5,3] [] [] t9306 = true := by
  dsimp only [t9306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20298_ok,t20299_ok,t20300_ok,t20301_ok,t20302_ok,t20303_ok]
  decide +kernel
def t9305 : CertTree := (.branch false t20292 [(1,t20293),(3,t20294),(6,t20295),(7,t20296),(8,t20297)])
theorem t9305_ok : checkTreeNode 12 85 7 [2,0,1,0,6,4,0,0,0,5,3] [] [] t9305 = true := by
  dsimp only [t9305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20292_ok,t20293_ok,t20294_ok,t20295_ok,t20296_ok,t20297_ok]
  decide +kernel
def t9304 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t9304_ok : checkTreeNode 12 85 7 [2,0,1,6,0,4,0,0,0,5,3] [] [] t9304 = true := by
  decide +kernel
def t9303 : CertTree := (.conflictDup 0 2 9 11)
theorem t9303_ok : checkTreeNode 12 85 7 [2,6,1,0,0,4,0,0,0,5,3] [] [] t9303 = true := by
  decide +kernel
def t9302 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t9302_ok : checkTreeNode 12 85 7 [2,0,1,0,0,4,0,0,0,5,3] [6] [] t9302 = true := by
  decide +kernel
def t9301 : CertTree := (.branch false t20286 [(1,t20287),(3,t20288),(4,t20289),(6,t20290),(8,t20291)])
theorem t9301_ok : checkTreeNode 12 85 7 [2,0,1,0,0,4,0,5,0,6,3] [] [] t9301 = true := by
  dsimp only [t9301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20286_ok,t20287_ok,t20288_ok,t20289_ok,t20290_ok,t20291_ok]
  decide +kernel
def t9300 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t9300_ok : checkTreeNode 12 85 7 [2,0,1,0,0,4,0,5,6,0,3] [] [] t9300 = true := by
  decide +kernel
def t9299 : CertTree := (.dual 10000 [(714,p 0x2eb96940b49c4a4c44f1883162882),(953,p 0xbaa4a5034910830e1882),(238,p 0x16a50b10840a1082)] [])
theorem t9299_ok : checkTreeNode 12 85 7 [2,0,1,0,0,4,6,5,0,0,3] [] [] t9299 = true := by
  decide +kernel
def t9298 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9298_ok : checkTreeNode 12 85 7 [2,0,1,0,6,4,0,5,0,0,3] [] [] t9298 = true := by
  decide +kernel
def t9297 : CertTree := (.dual 10003 [(1429,p 0x2eb96941320e61e314818a3122082),(714,p 0x16a50f1ce60a1082)] [])
theorem t9297_ok : checkTreeNode 12 85 7 [2,0,1,6,0,4,0,5,0,0,3] [] [] t9297 = true := by
  decide +kernel
def t9296 : CertTree := (.dual 10002 [(385,p 0x2eb96941324e62268c41862083102),(256,p 0x2eb96941320e61e68a41842082102),(1026,p 0xbae4a504473986922106),(769,p 0x2e4a524473986922106),(256,p 0x5c94a4294a)] [])
theorem t9296_ok : checkTreeNode 12 85 7 [2,6,1,0,0,4,0,5,0,0,3] [] [] t9296 = true := by
  decide +kernel
def t9295 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t9295_ok : checkTreeNode 12 85 7 [2,0,1,0,0,4,0,5,0,0,3] [6] [] t9295 = true := by
  decide +kernel
def t9294 : CertTree := (.conflictDup 4 6 9 11)
theorem t9294_ok : checkTreeNode 12 85 7 [2,0,1,0,5,4,0,0,0,6,3] [] [] t9294 = true := by
  decide +kernel
def t9293 : CertTree := (.dual 10000 [(222,p 0x2e5a925d728e612728f1c831a3082),(222,p 0x2e5a925d324e610728d1883162082),(445,p 0x2e5a925d320e60e728d1883121882),(444,p 0x2e5a924cf1ce60e728b14830e1882),(556,p 0x2e5a924cf1ce60e1882)] [])
theorem t9293_ok : checkTreeNode 12 85 7 [2,0,1,0,5,4,0,0,6,0,3] [] [] t9293 = true := by
  decide +kernel
def t9292 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9292_ok : checkTreeNode 12 85 7 [2,0,1,0,5,4,0,6,0,0,3] [] [] t9292 = true := by
  decide +kernel
def t9291 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9291_ok : checkTreeNode 12 85 7 [2,0,1,0,5,4,6,0,0,0,3] [] [] t9291 = true := by
  decide +kernel
def t9290 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t9290_ok : checkTreeNode 12 85 7 [2,0,1,6,5,4,0,0,0,0,3] [] [] t9290 = true := by
  decide +kernel
def t9289 : CertTree := (.conflictDup 0 3 4 6)
theorem t9289_ok : checkTreeNode 12 85 7 [2,6,1,0,5,4,0,0,0,0,3] [] [] t9289 = true := by
  decide +kernel
def t9288 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t9288_ok : checkTreeNode 12 85 7 [2,0,1,0,5,4,0,0,0,0,3] [6] [] t9288 = true := by
  decide +kernel
def t9287 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t9287_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,0,0,6,5,3] [] [] t9287 = true := by
  decide +kernel
def t9286 : CertTree := (.branch false t20280 [(1,t20281),(3,t20282),(5,t20283),(6,t20284),(8,t20285)])
theorem t9286_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,0,6,0,5,3] [] [] t9286 = true := by
  dsimp only [t9286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20280_ok,t20281_ok,t20282_ok,t20283_ok,t20284_ok,t20285_ok]
  decide +kernel
def t9285 : CertTree := (.branch false t20274 [(1,t20275),(3,t20276),(5,t20277),(7,t20278),(8,t20279)])
theorem t9285_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,6,0,0,5,3] [] [] t9285 = true := by
  dsimp only [t9285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20274_ok,t20275_ok,t20276_ok,t20277_ok,t20278_ok,t20279_ok]
  decide +kernel
def t9284 : CertTree := (.branch false t20268 [(1,t20269),(3,t20270),(6,t20271),(7,t20272),(8,t20273)])
theorem t9284_ok : checkTreeNode 12 85 7 [2,0,1,0,4,6,0,0,0,5,3] [] [] t9284 = true := by
  dsimp only [t9284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20268_ok,t20269_ok,t20270_ok,t20271_ok,t20272_ok,t20273_ok]
  decide +kernel
def t9283 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t9283_ok : checkTreeNode 12 85 7 [2,0,1,6,4,0,0,0,0,5,3] [] [] t9283 = true := by
  decide +kernel
def t9282 : CertTree := (.conflictDup 0 2 9 11)
theorem t9282_ok : checkTreeNode 12 85 7 [2,6,1,0,4,0,0,0,0,5,3] [] [] t9282 = true := by
  decide +kernel
def t9281 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9281_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,0,0,0,5,3] [6] [] t9281 = true := by
  decide +kernel
def t9280 : CertTree := (.branch false t20262 [(1,t20263),(3,t20264),(5,t20265),(6,t20266),(8,t20267)])
theorem t9280_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,0,5,0,6,3] [] [] t9280 = true := by
  dsimp only [t9280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20262_ok,t20263_ok,t20264_ok,t20265_ok,t20266_ok,t20267_ok]
  decide +kernel
def t9279 : CertTree := (.dual 10002 [(556,p 0x2e5a922d482e992628d1883162882),(277,p 0x2e5a922d4826990628d1883162882),(278,p 0x2e5a922d482678c628b14830e1882),(556,p 0x5cb52479a318a10840e1882)] [])
theorem t9279_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,0,5,6,0,3] [] [] t9279 = true := by
  decide +kernel
def t9278 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9278_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,6,5,0,0,3] [] [] t9278 = true := by
  decide +kernel
def t9277 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9277_ok : checkTreeNode 12 85 7 [2,0,1,0,4,6,0,5,0,0,3] [] [] t9277 = true := by
  decide +kernel
def t9276 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t9276_ok : checkTreeNode 12 85 7 [2,0,1,6,4,0,0,5,0,0,3] [] [] t9276 = true := by
  decide +kernel
def t9275 : CertTree := (.dual 20 [(2,p 0x2eb96941344831468a41852082902),(2,p 0xb92948f3463142108),(1,p 0x5c94a479a318a),(1,p 0x5c94a439ce),(2,p 0x94a439ce)] [])
theorem t9275_ok : checkTreeNode 12 85 7 [2,6,1,0,4,0,0,5,0,0,3] [] [] t9275 = true := by
  decide +kernel
def t9274 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t9274_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,0,5,0,0,3] [6] [] t9274 = true := by
  decide +kernel
def t9273 : CertTree := (.branch false t20256 [(1,t20257),(3,t20258),(5,t20259),(7,t20260),(8,t20261)])
theorem t9273_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,5,0,0,6,3] [] [] t9273 = true := by
  dsimp only [t9273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20256_ok,t20257_ok,t20258_ok,t20259_ok,t20260_ok,t20261_ok]
  decide +kernel
def t9272 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9272_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,5,0,6,0,3] [] [] t9272 = true := by
  decide +kernel
def t9271 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9271_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,5,6,0,0,3] [] [] t9271 = true := by
  decide +kernel
def t9270 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9270_ok : checkTreeNode 12 85 7 [2,0,1,0,4,6,5,0,0,0,3] [] [] t9270 = true := by
  decide +kernel
def t9269 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t9269_ok : checkTreeNode 12 85 7 [2,0,1,6,4,0,5,0,0,0,3] [] [] t9269 = true := by
  decide +kernel
def t9268 : CertTree := (.dual 10001 [(833,p 0x2eba64a0e44731458a41852082102),(834,p 0x2eba64a0e44731458841842082102),(1666,p 0x174c8420318c)] [])
theorem t9268_ok : checkTreeNode 12 85 7 [2,6,1,0,4,0,5,0,0,0,3] [] [] t9268 = true := by
  decide +kernel
def t9267 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9267_ok : checkTreeNode 12 85 7 [2,0,1,0,4,0,5,0,0,0,3] [6] [] t9267 = true := by
  decide +kernel
def t9266 : CertTree := (.conflictDup 4 6 9 11)
theorem t9266_ok : checkTreeNode 12 85 7 [2,0,1,0,4,5,0,0,0,6,3] [] [] t9266 = true := by
  decide +kernel
def t9265 : CertTree := (.dual 10000 [(222,p 0x2e5a925d728e612728f1c831a3082),(222,p 0x2e5a925d324e610728d1883162082),(445,p 0x2e5a925d320e60e728d1883121882),(444,p 0x2e5a924cf1ce60e728b14830e1882),(556,p 0x2e5a924cf1ce60e1882)] [])
theorem t9265_ok : checkTreeNode 12 85 7 [2,0,1,0,4,5,0,0,6,0,3] [] [] t9265 = true := by
  decide +kernel
def t9264 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9264_ok : checkTreeNode 12 85 7 [2,0,1,0,4,5,0,6,0,0,3] [] [] t9264 = true := by
  decide +kernel
def t9263 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9263_ok : checkTreeNode 12 85 7 [2,0,1,0,4,5,6,0,0,0,3] [] [] t9263 = true := by
  decide +kernel
def t9262 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t9262_ok : checkTreeNode 12 85 7 [2,0,1,6,4,5,0,0,0,0,3] [] [] t9262 = true := by
  decide +kernel
def t9261 : CertTree := (.conflictDup 0 3 4 6)
theorem t9261_ok : checkTreeNode 12 85 7 [2,6,1,0,4,5,0,0,0,0,3] [] [] t9261 = true := by
  decide +kernel
def t9260 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t9260_ok : checkTreeNode 12 85 7 [2,0,1,0,4,5,0,0,0,0,3] [6] [] t9260 = true := by
  decide +kernel
def t3669 : CertTree := (.branch false t9302 [(1,t9303),(3,t9304),(4,t9305),(6,t9306),(7,t9307),(8,t9308)])
theorem t3669_ok : checkTreeNode 12 85 6 [2,0,1,0,0,4,0,0,0,5,3] [] [] t3669 = true := by
  dsimp only [t3669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9302_ok,t9303_ok,t9304_ok,t9305_ok,t9306_ok,t9307_ok,t9308_ok]
  decide +kernel
def t3668 : CertTree := (.dual 10 [(1,p 0x5cb524ba649cc3cd1883122082),(1,p 0x5cb52499e39cc3c910830e1882)] [])
theorem t3668_ok : checkTreeNode 12 85 6 [2,0,1,0,0,4,0,0,5,0,3] [] [] t3668 = true := by
  decide +kernel
def t3667 : CertTree := (.branch false t9295 [(1,t9296),(3,t9297),(4,t9298),(6,t9299),(8,t9300),(9,t9301)])
theorem t3667_ok : checkTreeNode 12 85 6 [2,0,1,0,0,4,0,5,0,0,3] [] [] t3667 = true := by
  dsimp only [t3667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9295_ok,t9296_ok,t9297_ok,t9298_ok,t9299_ok,t9300_ok,t9301_ok]
  decide +kernel
def t3666 : CertTree := (.dual 10000 [(588,p 0x5d75cb41c5a0c44f1c831a2882),(588,p 0x2eba2420e34910830e1882),(589,p 0x2eaa2420e34910830e1882)] [])
theorem t3666_ok : checkTreeNode 12 85 6 [2,0,1,0,0,4,5,0,0,0,3] [] [] t3666 = true := by
  decide +kernel
def t3665 : CertTree := (.branch false t9288 [(1,t9289),(3,t9290),(6,t9291),(7,t9292),(8,t9293),(9,t9294)])
theorem t3665_ok : checkTreeNode 12 85 6 [2,0,1,0,5,4,0,0,0,0,3] [] [] t3665 = true := by
  dsimp only [t3665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9288_ok,t9289_ok,t9290_ok,t9291_ok,t9292_ok,t9293_ok,t9294_ok]
  decide +kernel
def t3664 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t3664_ok : checkTreeNode 12 85 6 [2,0,1,5,0,4,0,0,0,0,3] [] [] t3664 = true := by
  decide +kernel
def t3663 : CertTree := (.dual 10002 [(1053,p 0x5d75d320e61e68a41842082102),(131,p 0x175534473986922106),(132,p 0x174d34473986922106),(263,p 0x174d33c73986922106),(789,p 0x174d13c73986922106),(395,p 0x174d13c7398314a),(132,p 0x154c8420314a)] [])
theorem t3663_ok : checkTreeNode 12 85 6 [2,5,1,0,0,4,0,0,0,0,3] [] [] t3663 = true := by
  decide +kernel
def t3662 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t3662_ok : checkTreeNode 12 85 6 [2,0,1,0,0,4,0,0,0,0,3] [5] [] t3662 = true := by
  decide +kernel
def t3661 : CertTree := (.branch false t9281 [(1,t9282),(3,t9283),(5,t9284),(6,t9285),(7,t9286),(8,t9287)])
theorem t3661_ok : checkTreeNode 12 85 6 [2,0,1,0,4,0,0,0,0,5,3] [] [] t3661 = true := by
  dsimp only [t3661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9281_ok,t9282_ok,t9283_ok,t9284_ok,t9285_ok,t9286_ok,t9287_ok]
  decide +kernel
def t3660 : CertTree := (.dual 80 [(4,p 0x5cb524baa990628d1883162882),(1,p 0x5cb524ba678e628b14830e1882),(1,p 0x5cb524aa678e628b14830e1882),(1,p 0x5cb524aa278e628b14830e1882),(7,p 0x5cb5249a278e628b14830e1882),(2,p 0xb96a4933cd18c50e1882)] [])
theorem t3660_ok : checkTreeNode 12 85 6 [2,0,1,0,4,0,0,0,5,0,3] [] [] t3660 = true := by
  decide +kernel
def t3659 : CertTree := (.branch false t9274 [(1,t9275),(3,t9276),(5,t9277),(6,t9278),(8,t9279),(9,t9280)])
theorem t3659_ok : checkTreeNode 12 85 6 [2,0,1,0,4,0,0,5,0,0,3] [] [] t3659 = true := by
  dsimp only [t3659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9274_ok,t9275_ok,t9276_ok,t9277_ok,t9278_ok,t9279_ok,t9280_ok]
  decide +kernel
def t3658 : CertTree := (.branch false t9267 [(1,t9268),(3,t9269),(5,t9270),(7,t9271),(8,t9272),(9,t9273)])
theorem t3658_ok : checkTreeNode 12 85 6 [2,0,1,0,4,0,5,0,0,0,3] [] [] t3658 = true := by
  dsimp only [t3658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9267_ok,t9268_ok,t9269_ok,t9270_ok,t9271_ok,t9272_ok,t9273_ok]
  decide +kernel
def t3657 : CertTree := (.branch false t9260 [(1,t9261),(3,t9262),(6,t9263),(7,t9264),(8,t9265),(9,t9266)])
theorem t3657_ok : checkTreeNode 12 85 6 [2,0,1,0,4,5,0,0,0,0,3] [] [] t3657 = true := by
  dsimp only [t3657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9260_ok,t9261_ok,t9262_ok,t9263_ok,t9264_ok,t9265_ok,t9266_ok]
  decide +kernel
def t3656 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t3656_ok : checkTreeNode 12 85 6 [2,0,1,5,4,0,0,0,0,0,3] [] [] t3656 = true := by
  decide +kernel
def t3655 : CertTree := (.dual 10001 [(556,p 0x5d75d344831468c41852082902),(555,p 0x5d74d33c731458a41852082902),(1111,p 0xba689e318c),(2222,p 0xaa689e318c)] [])
theorem t3655_ok : checkTreeNode 12 85 6 [2,5,1,0,4,0,0,0,0,0,3] [] [] t3655 = true := by
  decide +kernel
def t3654 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t3654_ok : checkTreeNode 12 85 6 [2,0,1,0,4,0,0,0,0,0,3] [5] [] t3654 = true := by
  decide +kernel
def t1146 : CertTree := (.branch false t3662 [(1,t3663),(3,t3664),(4,t3665),(6,t3666),(7,t3667),(8,t3668),(9,t3669)])
theorem t1146_ok : checkTreeNode 12 85 5 [2,0,1,0,0,4,0,0,0,0,3] [] [] t1146 = true := by
  dsimp only [t1146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3662_ok,t3663_ok,t3664_ok,t3665_ok,t3666_ok,t3667_ok,t3668_ok,t3669_ok]
  decide +kernel
def t1145 : CertTree := (.branch false t3654 [(1,t3655),(3,t3656),(5,t3657),(6,t3658),(7,t3659),(8,t3660),(9,t3661)])
theorem t1145_ok : checkTreeNode 12 85 5 [2,0,1,0,4,0,0,0,0,0,3] [] [] t1145 = true := by
  dsimp only [t1145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3654_ok,t3655_ok,t3656_ok,t3657_ok,t3658_ok,t3659_ok,t3660_ok,t3661_ok]
  decide +kernel
end Pure12L85
