import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t76541 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76541_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,0,7,9,2,4] [] [] t76541 = true := by
  decide +kernel
def t76540 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2614929120831a3082),(303,p 0xb94940910830e1882),(1060,p 0x14948910830e1882)] [])
theorem t76540_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,9,7,0,2,4] [] [] t76540 = true := by
  decide +kernel
def t76539 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76539_ok : checkTreeNode 12 85 10 [3,0,1,9,8,5,0,7,0,2,4] [] [] t76539 = true := by
  decide +kernel
def t76538 : CertTree := (.conflictDup 0 3 4 6)
theorem t76538_ok : checkTreeNode 12 85 10 [3,9,1,0,8,5,0,7,0,2,4] [] [] t76538 = true := by
  decide +kernel
def t76537 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76537_ok : checkTreeNode 12 85 10 [3,0,1,0,8,5,0,7,0,2,4] [9] [] t76537 = true := by
  decide +kernel
def t76536 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76536_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,0,8,9,2,4] [] [] t76536 = true := by
  decide +kernel
def t76535 : CertTree := (.dual 10006 [(417,p 0x5cb4a05a4e2d2616929120831e3882),(1250,p 0x16948910830e1882)] [])
theorem t76535_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,9,8,0,2,4] [] [] t76535 = true := by
  decide +kernel
def t76534 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76534_ok : checkTreeNode 12 85 10 [3,0,1,9,7,5,0,8,0,2,4] [] [] t76534 = true := by
  decide +kernel
def t76533 : CertTree := (.conflictDup 0 2 4 6)
theorem t76533_ok : checkTreeNode 12 85 10 [3,9,1,0,7,5,0,8,0,2,4] [] [] t76533 = true := by
  decide +kernel
def t76532 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76532_ok : checkTreeNode 12 85 10 [3,0,1,0,7,5,0,8,0,2,4] [9] [] t76532 = true := by
  decide +kernel
def t41322 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t41322_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,0,7,8,2,4] [] [] t41322 = true := by
  decide +kernel
def t41321 : CertTree := (.dual 10004 [(217,p 0xb96940b49c524c44f1c83162882),(653,p 0xb96940b49c4a4c44d1883122082),(1087,p 0x4a5234910830e1882)] [])
theorem t41321_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,8,7,0,2,4] [] [] t41321 = true := by
  decide +kernel
def t41320 : CertTree := (.branch false t76537 [(1,t76538),(3,t76539),(6,t76540),(8,t76541)])
theorem t41320_ok : checkTreeNode 12 85 9 [3,0,1,0,8,5,0,7,0,2,4] [] [] t41320 = true := by
  dsimp only [t41320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76537_ok,t76538_ok,t76539_ok,t76540_ok,t76541_ok]
  decide +kernel
def t41319 : CertTree := (.dual 10000 [(60,p 0xb96941320e61e39481ca3162882),(181,p 0xb96941320e61e39481ca3122082),(964,p 0xb96941320e61e314814a3122082),(60,p 0xb94941320e61e314814a3122082),(181,p 0xb92941120e61e314814a3122082),(120,p 0xb4a488e730d14a4122082),(121,p 0x25292239cc14a50e1882)] [])
theorem t41319_ok : checkTreeNode 12 85 9 [3,0,1,8,0,5,0,7,0,2,4] [] [] t41319 = true := by
  decide +kernel
def t41318 : CertTree := (.dual 10 [(1,p 0xb96941120e61a58a41842082102),(2,p 0x52524473986922106),(2,p 0x294a)] [])
theorem t41318_ok : checkTreeNode 12 85 9 [3,8,1,0,0,5,0,7,0,2,4] [] [] t41318 = true := by
  decide +kernel
def t41317 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41317_ok : checkTreeNode 12 85 9 [3,0,1,0,0,5,0,7,0,2,4] [8] [] t41317 = true := by
  decide +kernel
def t41316 : CertTree := (.dual 16 [(3,p 0x5d11ce60e728b14830e1882),(1,p 0x44f1ce60e728b14830e1882)] [])
theorem t41316_ok : checkTreeNode 12 85 9 [3,0,1,0,7,5,0,0,8,2,4] [] [] t41316 = true := by
  decide +kernel
def t41315 : CertTree := (.branch false t76532 [(1,t76533),(3,t76534),(6,t76535),(8,t76536)])
theorem t41315_ok : checkTreeNode 12 85 9 [3,0,1,0,7,5,0,8,0,2,4] [] [] t41315 = true := by
  dsimp only [t41315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76532_ok,t76533_ok,t76534_ok,t76535_ok,t76536_ok]
  decide +kernel
def t41314 : CertTree := (.dual 10001 [(227,p 0xbae5a0e250610828f1c83162882),(228,p 0xbae5a0e250610828f1883162882),(227,p 0xbae5a0e210610828f1883162882),(1136,p 0x2e890838910830e1882)] [])
theorem t41314_ok : checkTreeNode 12 85 9 [3,0,1,0,7,5,8,0,0,2,4] [] [] t41314 = true := by
  decide +kernel
def t41313 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41313_ok : checkTreeNode 12 85 9 [3,0,1,8,7,5,0,0,0,2,4] [] [] t41313 = true := by
  decide +kernel
def t41312 : CertTree := (.conflictDup 0 3 4 6)
theorem t41312_ok : checkTreeNode 12 85 9 [3,8,1,0,7,5,0,0,0,2,4] [] [] t41312 = true := by
  decide +kernel
def t41311 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41311_ok : checkTreeNode 12 85 9 [3,0,1,0,7,5,0,0,0,2,4] [8] [] t41311 = true := by
  decide +kernel
def t41310 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41310_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,7,0,8,2,4] [] [] t41310 = true := by
  decide +kernel
def t41309 : CertTree := (.dual 9 [(1,p 0xb96940b49c890628d1883162082),(1,p 0x63181884)] [])
theorem t41309_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,7,8,0,2,4] [] [] t41309 = true := by
  decide +kernel
def t41308 : CertTree := (.dual 10001 [(227,p 0xbae5a0e250610828f1c83162882),(228,p 0xbae5a0e250610828f1883162882),(227,p 0xbae5a0e210610828f1883162882),(1136,p 0x2e890838910830e1882)] [])
theorem t41308_ok : checkTreeNode 12 85 9 [3,0,1,0,5,8,7,0,0,2,4] [] [] t41308 = true := by
  decide +kernel
def t41307 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41307_ok : checkTreeNode 12 85 9 [3,0,1,8,5,0,7,0,0,2,4] [] [] t41307 = true := by
  decide +kernel
def t41306 : CertTree := (.dual 10002 [(667,p 0xbae5a0e44831468c41852082902),(666,p 0x5d121071e398a2c520c2104),(2000,p 0x4c8420318c)] [])
theorem t41306_ok : checkTreeNode 12 85 9 [3,8,1,0,5,0,7,0,0,2,4] [] [] t41306 = true := by
  decide +kernel
def t41305 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41305_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,7,0,0,2,4] [8] [] t41305 = true := by
  decide +kernel
def t41304 : CertTree := (.dual 16 [(3,p 0x5d11ce60e728b14830e1882),(1,p 0x44f1ce60e728b14830e1882)] [])
theorem t41304_ok : checkTreeNode 12 85 9 [3,0,1,0,5,7,0,0,8,2,4] [] [] t41304 = true := by
  decide +kernel
def t41303 : CertTree := (.dual 10001 [(909,p 0xb96941520e610728d1883162082),(455,p 0xb94941120e60e728b14830e1882),(454,p 0x4a521ce70e1882)] [])
theorem t41303_ok : checkTreeNode 12 85 9 [3,0,1,0,5,7,0,8,0,2,4] [] [] t41303 = true := by
  decide +kernel
def t41302 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t41302_ok : checkTreeNode 12 85 9 [3,0,1,0,5,7,8,0,0,2,4] [] [] t41302 = true := by
  decide +kernel
def t41301 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41301_ok : checkTreeNode 12 85 9 [3,0,1,8,5,7,0,0,0,2,4] [] [] t41301 = true := by
  decide +kernel
def t41300 : CertTree := (.conflictDup 0 3 4 6)
theorem t41300_ok : checkTreeNode 12 85 9 [3,8,1,0,5,7,0,0,0,2,4] [] [] t41300 = true := by
  decide +kernel
def t41299 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41299_ok : checkTreeNode 12 85 9 [3,0,1,0,5,7,0,0,0,2,4] [8] [] t41299 = true := by
  decide +kernel
def t20384 : CertTree := (.dual 10004 [(132,p 0xbae59cc54f1c831a3082),(131,p 0xbae59cc44d1883122082),(790,p 0xba641cc3cd1483122082),(789,p 0x89e39cc34910830e1882)] [])
theorem t20384_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,0,0,7,2,4] [] [] t20384 = true := by
  decide +kernel
def t20383 : CertTree := (.branch false t41317 [(1,t41318),(3,t41319),(4,t41320),(6,t41321),(8,t41322)])
theorem t20383_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,0,7,0,2,4] [] [] t20383 = true := by
  dsimp only [t20383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41317_ok,t41318_ok,t41319_ok,t41320_ok,t41321_ok,t41322_ok]
  decide +kernel
def t20382 : CertTree := (.dual 10002 [(192,p 0x175cb41c5a0c44f1c831a3082),(193,p 0x175cb41c520c44f1c831a3082),(192,p 0x175cb41c520c44f1c83162882),(1154,p 0xba2420e34910830e1882)] [])
theorem t20382_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,7,0,0,2,4] [] [] t20382 = true := by
  decide +kernel
def t20381 : CertTree := (.branch false t41311 [(1,t41312),(3,t41313),(6,t41314),(7,t41315),(8,t41316)])
theorem t20381_ok : checkTreeNode 12 85 8 [3,0,1,0,7,5,0,0,0,2,4] [] [] t20381 = true := by
  dsimp only [t20381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41311_ok,t41312_ok,t41313_ok,t41314_ok,t41315_ok,t41316_ok]
  decide +kernel
def t20380 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t20380_ok : checkTreeNode 12 85 8 [3,0,1,7,0,5,0,0,0,2,4] [] [] t20380 = true := by
  decide +kernel
def t20379 : CertTree := (.dual 10000 [(3333,p 0x5d13c73986922106),(3334,p 0x111ce7162108)] [])
theorem t20379_ok : checkTreeNode 12 85 8 [3,7,1,0,0,5,0,0,0,2,4] [] [] t20379 = true := by
  decide +kernel
def t20378 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t20378_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,0,0,0,2,4] [7] [] t20378 = true := by
  decide +kernel
def t20377 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t20377_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,0,0,7,2,4] [] [] t20377 = true := by
  decide +kernel
def t20376 : CertTree := (.dual 10001 [(435,p 0x172d282e890628d1883162882),(435,p 0x172d282a890628d1883162082),(434,p 0x172d282288e628b14830e1882),(435,p 0x3cd18c50e1882)] [])
theorem t20376_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,0,7,0,2,4] [] [] t20376 = true := by
  decide +kernel
def t20375 : CertTree := (.branch false t41305 [(1,t41306),(3,t41307),(5,t41308),(7,t41309),(8,t41310)])
theorem t20375_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,7,0,0,2,4] [] [] t20375 = true := by
  dsimp only [t20375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41305_ok,t41306_ok,t41307_ok,t41308_ok,t41309_ok,t41310_ok]
  decide +kernel
def t20374 : CertTree := (.branch false t41299 [(1,t41300),(3,t41301),(6,t41302),(7,t41303),(8,t41304)])
theorem t20374_ok : checkTreeNode 12 85 8 [3,0,1,0,5,7,0,0,0,2,4] [] [] t20374 = true := by
  dsimp only [t20374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41299_ok,t41300_ok,t41301_ok,t41302_ok,t41303_ok,t41304_ok]
  decide +kernel
def t20373 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t20373_ok : checkTreeNode 12 85 8 [3,0,1,7,5,0,0,0,0,2,4] [] [] t20373 = true := by
  decide +kernel
def t20372 : CertTree := (.dual 8 [(1,p 0x175513c731458a41852082102),(1,p 0x4d13c63182108),(2,p 0x2689e318c),(1,p 0x89e318c)] [])
theorem t20372_ok : checkTreeNode 12 85 8 [3,7,1,0,5,0,0,0,0,2,4] [] [] t20372 = true := by
  decide +kernel
def t20371 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t20371_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,0,0,0,2,4] [7] [] t20371 = true := by
  decide +kernel
def t9380 : CertTree := (.branch false t20378 [(1,t20379),(3,t20380),(4,t20381),(6,t20382),(7,t20383),(8,t20384)])
theorem t9380_ok : checkTreeNode 12 85 7 [3,0,1,0,0,5,0,0,0,2,4] [] [] t9380 = true := by
  dsimp only [t9380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20378_ok,t20379_ok,t20380_ok,t20381_ok,t20382_ok,t20383_ok,t20384_ok]
  decide +kernel
def t9379 : CertTree := (.branch false t20371 [(1,t20372),(3,t20373),(5,t20374),(6,t20375),(7,t20376),(8,t20377)])
theorem t9379_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,0,0,0,2,4] [] [] t9379 = true := by
  dsimp only [t9379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20371_ok,t20372_ok,t20373_ok,t20374_ok,t20375_ok,t20376_ok,t20377_ok]
  decide +kernel
def t3709 : CertTree := (.dual 10001 [(714,p 0x175513cd1883122082),(476,p 0x174cf3cb14830e1882),(239,p 0x1344f3cb14830e1882),(714,p 0x113cf34910830e1882)] [])
theorem t3709_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,0,5,2,4] [] [] t3709 = true := by
  decide +kernel
def t3708 : CertTree := (.dual 10002 [(909,p 0x2e5a5055144d1883122082),(455,p 0x2e5a504513cb1483122082),(454,p 0x3cd14a50e1882)] [])
theorem t3708_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,5,0,2,4] [] [] t3708 = true := by
  decide +kernel
def t3707 : CertTree := (.dual 40 [(1,p 0x2eb96839544f1c83162882),(2,p 0x2eb96839144d1883162882),(3,p 0x2e890838f34910830e1882),(1,p 0x2a890838f34910830e1882)] [])
theorem t3707_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,5,0,0,2,4] [] [] t3707 = true := by
  decide +kernel
def t3706 : CertTree := (.advance 9 11 t9380)
theorem t3706_ok : checkTreeNode 12 85 6 [3,0,1,0,0,5,0,0,0,2,4] [] [] t3706 = true := by
  dsimp only [t3706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9380_ok]
  decide +kernel
def t3705 : CertTree := (.advance 9 11 t9379)
theorem t3705_ok : checkTreeNode 12 85 6 [3,0,1,0,5,0,0,0,0,2,4] [] [] t3705 = true := by
  dsimp only [t3705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9379_ok]
  decide +kernel
def t3704 : CertTree := (.conflictDup 2 4 9 11)
theorem t3704_ok : checkTreeNode 12 85 6 [3,0,1,5,0,0,0,0,0,2,4] [] [] t3704 = true := by
  decide +kernel
def t3703 : CertTree := (.conflictDup 1 3 9 11)
theorem t3703_ok : checkTreeNode 12 85 6 [3,5,1,0,0,0,0,0,0,2,4] [] [] t3703 = true := by
  decide +kernel
def t3702 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t3702_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,0,0,2,4] [5] [] t3702 = true := by
  decide +kernel
def t1159 : CertTree := (.branch false t3702 [(1,t3703),(3,t3704),(4,t3705),(5,t3706),(6,t3707),(7,t3708),(8,t3709)])
theorem t1159_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,0,0,0,2,4] [] [] t1159 = true := by
  dsimp only [t1159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3702_ok,t3703_ok,t3704_ok,t3705_ok,t3706_ok,t3707_ok,t3708_ok,t3709_ok]
  decide +kernel
def t1158 : CertTree := (.dual 10001 [(59,p 0x172d6a16b4975d344f1c83162882),(353,p 0x172d6a16b4975d33cf1883162882),(117,p 0x172d6a16b4975533cf1883122082),(59,p 0x172d6a16b4974cf3cd1883122082),(530,p 0x172d6a16b4954cf3cb14830e1882),(882,p 0x172d6a16b4933cf34910830e1882)] [])
theorem t1158_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,0,0,4,2,0] [] [] t1158 = true := by
  decide +kernel
def t1157 : CertTree := (.dual 10000 [(1146,p 0x172d6a2e5a504d144d1483122082),(104,p 0x172d6a2e5a504d144b1483122082),(208,p 0x172d6a2e5a504513cb1483122082),(105,p 0xb96b51134b10840e1882),(208,p 0xb96b50d14a50e1882)] [])
theorem t1157_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,0,4,0,2,0] [] [] t1157 = true := by
  decide +kernel
def t1156 : CertTree := (.dual 10002 [(39,p 0x172d6a2eb96839344f1c83162882),(581,p 0x172d6a2eb96839344f1883162882),(39,p 0x172d6a2eb94839144f1883162882),(194,p 0x172d6a2ea9283913cb1483122082),(775,p 0x172d6a2e890838f34910830e1882),(116,p 0x172d6a10840d14a50e1882),(78,p 0xb5ac294a)] [])
theorem t1156_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,4,0,0,2,0] [] [] t1156 = true := by
  decide +kernel
def t1155 : CertTree := (.dual 10000 [(172,p 0x172d6a2ebae51cc44f1c831a3082),(690,p 0x172d6a2eba641cc44d1883122082),(517,p 0x172d6a2e9a239cc34910830e1882),(173,p 0x172d6a2e8a239cc34910830e1882),(172,p 0x172d6a2a8a239cc34910830e1882),(173,p 0x172d6a2a89e39cc34910830e1882)] [])
theorem t1155_ok : checkTreeNode 12 85 5 [3,0,1,0,0,4,0,0,0,2,0] [] [] t1155 = true := by
  decide +kernel
def t1154 : CertTree := (.dual 10000 [(323,p 0x172d6a2ebae890628d1883162882),(322,p 0x172d6a2ebaa890628d1883162082),(323,p 0x172d6a2eaa288e628b14830e1882),(645,p 0x172d6a2e9a278e628b14830e1882),(161,p 0x2e5ad45513cd18c50e1882),(161,p 0xb96b5113cd18c50e1882)] [])
theorem t1154_ok : checkTreeNode 12 85 5 [3,0,1,0,4,0,0,0,0,2,0] [] [] t1154 = true := by
  decide +kernel
def t1153 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394818a3162882),(1,p 0x172d6a2eba689e314814a3122082),(2,p 0xb96b5175d144f18a4122082),(3,p 0xb96b5174513cd14a40e1882),(1,p 0xb96b5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t1153_ok : checkTreeNode 12 85 5 [3,0,1,4,0,0,0,0,0,2,0] [] [] t1153 = true := by
  decide +kernel
def t1152 : CertTree := (.dual 10 [(1,p 0x172d6a2eba689e68a41842082102),(1,p 0x172d6a2e8a279a2908),(1,p 0x5cb5a889e6962108),(1,p 0x5ad6)] [])
theorem t1152_ok : checkTreeNode 12 85 5 [3,4,1,0,0,0,0,0,0,2,0] [] [] t1152 = true := by
  decide +kernel
def t1151 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f1883162882),(1,p 0x2e5ad45d74d13cd1483122082),(2,p 0x2e5ad45d74513cd1083122082),(3,p 0xb96b5174513cd14840e1882),(1,p 0x2e5ad444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t1151_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,0,0,0,2,0] [4] [] t1151 = true := by
  decide +kernel
def t259 : CertTree := (.dual 48 [(2,p 0x2e5ad42d692eba689e31062cb),(1,p 0x2e5ad42d692e9a279a2906249),(2,p 0x2e5ad42d692e8a279a2106249),(3,p 0xb96b50b5a48a279a29081c7),(1,p 0x5cb5a889e6962108145),(15,p 0x16b583)] [])
theorem t259_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,0,0,3,2,0] [] [] t259 = true := by
  decide +kernel
def t258 : CertTree := (.dual 10002 [(196,p 0x2e5ad45cb4a0ba689e31062cb),(196,p 0x2e5ad45cb4a09a289a2906249),(784,p 0x2e5ad45cb4a09a279a2906249),(197,p 0x2e5ad45cb4a08a27962906247),(392,p 0x5cb5a889a314a1c7),(196,p 0x172d6a0c6303),(3137,p 0x16b583)] [])
theorem t258_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,0,3,0,2,0] [] [] t258 = true := by
  decide +kernel
def t257 : CertTree := (.dual 10000 [(117,p 0x2e5ad45d72d072689e39062cb),(430,p 0x2e5ad45d72d072689e31062cb),(117,p 0x2e5ad45d72d072289e31062cb),(78,p 0x2e5ad45d72d07227962906249),(860,p 0x2e5ad45d121071e69221061c7),(195,p 0x2e5ad44d121071e59221061c7),(3203,p 0x16b583)] [])
theorem t257_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,3,0,0,2,0] [] [] t257 = true := by
  decide +kernel
def t256 : CertTree := (.dual 10000 [(769,p 0x2e5ad45d74c839889a3106249),(385,p 0x2e5ad45d744839879a2106249),(384,p 0x2e5ad45d144839879221061c7),(385,p 0x2e5ad45d13c739869221061c7),(3077,p 0x16b583)] [])
theorem t256_ok : checkTreeNode 12 85 4 [0,0,1,0,0,3,0,0,0,2,0] [] [] t256 = true := by
  decide +kernel
def t255 : CertTree := (.dual 10000 [(588,p 0x2e5ad45d75d320c51e31062cb),(294,p 0x2e5ad45d755120c51a31062cb),(147,p 0x2e5ad45d144f1cc51629061c7),(368,p 0x5cb5a8ba279a318a1c7),(221,p 0x5cb5a89a279a318a1c7),(3382,p 0x16b583)] [])
theorem t255_ok : checkTreeNode 12 85 4 [0,0,1,0,3,0,0,0,0,2,0] [] [] t255 = true := by
  decide +kernel
def t254 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344729031462cb),(1,p 0x2e5ad45d74d13c62902946249),(2,p 0x172d6a2eba289e3148249),(3,p 0x172d6a2e8a279a29481c7),(1,p 0x172d6a2279a294a145),(15,p 0x16b583)] [])
theorem t254_ok : checkTreeNode 12 85 4 [0,0,1,3,0,0,0,0,0,2,0] [] [] t254 = true := by
  decide +kernel
def t253 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f18830a410b),(1,p 0x2e5ad45d74d13cd1483084109),(2,p 0x2e5ad45d74513cd1083084109),(3,p 0x5cb5a8ba289e68a4207),(1,p 0x172d6a2279a5884205),(15,p 0x16b583)] [])
theorem t253_ok : checkTreeNode 12 85 4 [0,3,1,0,0,0,0,0,0,2,0] [] [] t253 = true := by
  decide +kernel
def t252 : CertTree := (.branch false t1151 [(1,t1152),(3,t1153),(4,t1154),(5,t1155),(6,t1156),(7,t1157),(8,t1158),(10,t1159)])
theorem t252_ok : checkTreeNode 12 85 4 [3,0,1,0,0,0,0,0,0,2,0] [] [] t252 = true := by
  dsimp only [t252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1151_ok,t1152_ok,t1153_ok,t1154_ok,t1155_ok,t1156_ok,t1157_ok,t1158_ok,t1159_ok]
  decide +kernel
end Pure12L85
