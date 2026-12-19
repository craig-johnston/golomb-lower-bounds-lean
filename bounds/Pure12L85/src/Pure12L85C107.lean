import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210098 : CertTree := (.conflictDup 6 8 8 10)
theorem t210098_ok : checkTreeNode 12 85 16 [2,9,1,0,7,6,15,4,14,5,3] [] [] t210098 = true := by
  decide +kernel
def t210097 : CertTree := (.conflictDup 3 5 8 11)
theorem t210097_ok : checkTreeNode 12 85 16 [2,9,1,15,7,6,0,4,14,5,3] [] [] t210097 = true := by
  decide +kernel
def t210096 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210096_ok : checkTreeNode 12 85 16 [2,9,1,0,7,6,0,4,14,5,3] [15] [] t210096 = true := by
  decide +kernel
def t210095 : CertTree := (.conflictDup 5 7 8 10)
theorem t210095_ok : checkTreeNode 12 85 16 [2,9,1,0,7,6,14,4,15,5,3] [] [] t210095 = true := by
  decide +kernel
def t210094 : CertTree := (.conflictDup 0 4 4 7)
theorem t210094_ok : checkTreeNode 12 85 16 [2,9,1,15,7,6,14,4,0,5,3] [] [] t210094 = true := by
  decide +kernel
def t210093 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210093_ok : checkTreeNode 12 85 16 [2,9,1,0,7,6,14,4,0,5,3] [15] [] t210093 = true := by
  decide +kernel
def t207667 : CertTree := (.branch false t210096 [(3,t210097),(6,t210098)])
theorem t207667_ok : checkTreeNode 12 85 15 [2,9,1,0,7,6,0,4,14,5,3] [] [] t207667 = true := by
  dsimp only [t207667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210096_ok,t210097_ok,t210098_ok]
  decide +kernel
def t207666 : CertTree := (.branch false t210093 [(3,t210094),(8,t210095)])
theorem t207666_ok : checkTreeNode 12 85 15 [2,9,1,0,7,6,14,4,0,5,3] [] [] t207666 = true := by
  dsimp only [t207666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210093_ok,t210094_ok,t210095_ok]
  decide +kernel
def t207665 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t207665_ok : checkTreeNode 12 85 15 [2,9,1,14,7,6,0,4,0,5,3] [] [] t207665 = true := by
  decide +kernel
def t207664 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t207664_ok : checkTreeNode 12 85 15 [2,9,1,0,7,6,0,4,0,5,3] [14] [] t207664 = true := by
  decide +kernel
def t200855 : CertTree := (.branch false t207664 [(3,t207665),(6,t207666),(8,t207667)])
theorem t200855_ok : checkTreeNode 12 85 14 [2,9,1,0,7,6,0,4,0,5,3] [] [] t200855 = true := by
  dsimp only [t200855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207664_ok,t207665_ok,t207666_ok,t207667_ok]
  decide +kernel
def t184955 : CertTree := (.advance 4 6 t200855)
theorem t184955_ok : checkTreeNode 12 85 13 [2,9,1,0,7,6,0,4,0,5,3] [] [] t184955 = true := by
  dsimp only [t184955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200855_ok]
  decide +kernel
def t155793 : CertTree := (.advance 0 3 t184955)
theorem t155793_ok : checkTreeNode 12 85 12 [2,9,1,0,7,6,0,4,0,5,3] [] [] t155793 = true := by
  dsimp only [t155793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184955_ok]
  decide +kernel
def t115685 : CertTree := (.advance 0 2 t155793)
theorem t115685_ok : checkTreeNode 12 85 11 [2,9,1,0,7,6,0,4,0,5,3] [] [] t115685 = true := by
  dsimp only [t115685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155793_ok]
  decide +kernel
def t76439 : CertTree := (.conflictDup 4 6 7 9)
theorem t76439_ok : checkTreeNode 12 85 10 [2,0,1,0,7,6,0,4,9,5,3] [] [] t76439 = true := by
  decide +kernel
def t76438 : CertTree := (.conflictDup 4 6 6 8)
theorem t76438_ok : checkTreeNode 12 85 10 [2,0,1,0,7,6,9,4,0,5,3] [] [] t76438 = true := by
  decide +kernel
def t76437 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76437_ok : checkTreeNode 12 85 10 [2,0,1,9,7,6,0,4,0,5,3] [] [] t76437 = true := by
  decide +kernel
def t76436 : CertTree := (.advance 1 3 t115685)
theorem t76436_ok : checkTreeNode 12 85 10 [2,9,1,0,7,6,0,4,0,5,3] [] [] t76436 = true := by
  dsimp only [t76436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115685_ok]
  decide +kernel
def t76435 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76435_ok : checkTreeNode 12 85 10 [2,0,1,0,7,6,0,4,0,5,3] [9] [] t76435 = true := by
  decide +kernel
def t76434 : CertTree := (.conflictDup 4 6 7 9)
theorem t76434_ok : checkTreeNode 12 85 10 [2,0,1,0,6,7,0,4,9,5,3] [] [] t76434 = true := by
  decide +kernel
def t76433 : CertTree := (.conflictDup 4 6 6 8)
theorem t76433_ok : checkTreeNode 12 85 10 [2,0,1,0,6,7,9,4,0,5,3] [] [] t76433 = true := by
  decide +kernel
def t76432 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76432_ok : checkTreeNode 12 85 10 [2,0,1,9,6,7,0,4,0,5,3] [] [] t76432 = true := by
  decide +kernel
def t76431 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t76431_ok : checkTreeNode 12 85 10 [2,9,1,0,6,7,0,4,0,5,3] [] [] t76431 = true := by
  decide +kernel
def t76430 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76430_ok : checkTreeNode 12 85 10 [2,0,1,0,6,7,0,4,0,5,3] [9] [] t76430 = true := by
  decide +kernel
def t76429 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76429_ok : checkTreeNode 12 85 10 [2,0,1,0,6,0,4,7,9,5,3] [] [] t76429 = true := by
  decide +kernel
def t76428 : CertTree := (.dual 10000 [(833,p 0x2e5a502d2714930f1c83162882),(834,p 0x25290e1882)] [])
theorem t76428_ok : checkTreeNode 12 85 10 [2,0,1,0,6,9,4,7,0,5,3] [] [] t76428 = true := by
  decide +kernel
def t76427 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76427_ok : checkTreeNode 12 85 10 [2,0,1,9,6,0,4,7,0,5,3] [] [] t76427 = true := by
  decide +kernel
def t76426 : CertTree := (.conflictDup 0 2 6 8)
theorem t76426_ok : checkTreeNode 12 85 10 [2,9,1,0,6,0,4,7,0,5,3] [] [] t76426 = true := by
  decide +kernel
def t76425 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76425_ok : checkTreeNode 12 85 10 [2,0,1,0,6,0,4,7,0,5,3] [9] [] t76425 = true := by
  decide +kernel
def t41220 : CertTree := (.branch false t76435 [(1,t76436),(3,t76437),(6,t76438),(8,t76439)])
theorem t41220_ok : checkTreeNode 12 85 9 [2,0,1,0,7,6,0,4,0,5,3] [] [] t41220 = true := by
  dsimp only [t41220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76435_ok,t76436_ok,t76437_ok,t76438_ok,t76439_ok]
  decide +kernel
def t41219 : CertTree := (.branch false t76430 [(1,t76431),(3,t76432),(6,t76433),(8,t76434)])
theorem t41219_ok : checkTreeNode 12 85 9 [2,0,1,0,6,7,0,4,0,5,3] [] [] t41219 = true := by
  dsimp only [t41219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76430_ok,t76431_ok,t76432_ok,t76433_ok,t76434_ok]
  decide +kernel
def t41218 : CertTree := (.branch false t76425 [(1,t76426),(3,t76427),(5,t76428),(8,t76429)])
theorem t41218_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,4,7,0,5,3] [] [] t41218 = true := by
  dsimp only [t41218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76425_ok,t76426_ok,t76427_ok,t76428_ok,t76429_ok]
  decide +kernel
def t20357 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t20357_ok : checkTreeNode 12 85 8 [2,0,1,0,0,6,0,4,7,5,3] [] [] t20357 = true := by
  decide +kernel
def t20356 : CertTree := (.dual 10 [(1,p 0xb96940a49c4a4c44d1883122082),(1,p 0x4a5234910830e1882)] [])
theorem t20356_ok : checkTreeNode 12 85 8 [2,0,1,0,0,6,7,4,0,5,3] [] [] t20356 = true := by
  decide +kernel
def t20355 : CertTree := (.advance 9 11 t41220)
theorem t20355_ok : checkTreeNode 12 85 8 [2,0,1,0,7,6,0,4,0,5,3] [] [] t20355 = true := by
  dsimp only [t20355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41220_ok]
  decide +kernel
def t20354 : CertTree := (.conflictDup 2 4 9 11)
theorem t20354_ok : checkTreeNode 12 85 8 [2,0,1,7,0,6,0,4,0,5,3] [] [] t20354 = true := by
  decide +kernel
def t20353 : CertTree := (.conflictDup 1 3 9 11)
theorem t20353_ok : checkTreeNode 12 85 8 [2,7,1,0,0,6,0,4,0,5,3] [] [] t20353 = true := by
  decide +kernel
def t20352 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20352_ok : checkTreeNode 12 85 8 [2,0,1,0,0,6,0,4,0,5,3] [7] [] t20352 = true := by
  decide +kernel
def t20351 : CertTree := (.dual 10003 [(357,p 0x2e990628d1483122082),(1072,p 0x2688e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t20351_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,0,4,7,5,3] [] [] t20351 = true := by
  decide +kernel
def t20350 : CertTree := (.dual 10003 [(755,p 0xb96940b49c990628f1883162882),(283,p 0xb96940a49c890628b1483122082),(188,p 0x4a521cc60e1882),(378,p 0x18c60e1882)] [])
theorem t20350_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,7,4,0,5,3] [] [] t20350 = true := by
  decide +kernel
def t20349 : CertTree := (.advance 9 11 t41219)
theorem t20349_ok : checkTreeNode 12 85 8 [2,0,1,0,6,7,0,4,0,5,3] [] [] t20349 = true := by
  dsimp only [t20349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41219_ok]
  decide +kernel
def t20348 : CertTree := (.conflictDup 2 4 9 11)
theorem t20348_ok : checkTreeNode 12 85 8 [2,0,1,7,6,0,0,4,0,5,3] [] [] t20348 = true := by
  decide +kernel
def t20347 : CertTree := (.conflictDup 1 3 9 11)
theorem t20347_ok : checkTreeNode 12 85 8 [2,7,1,0,6,0,0,4,0,5,3] [] [] t20347 = true := by
  decide +kernel
def t20346 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20346_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,0,4,0,5,3] [7] [] t20346 = true := by
  decide +kernel
def t20345 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t20345_ok : checkTreeNode 12 85 8 [2,0,1,0,0,5,0,4,7,6,3] [] [] t20345 = true := by
  decide +kernel
def t20344 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(1,p 0x2e4a503c910830e1882),(1,p 0x2c910830e1882)] [])
theorem t20344_ok : checkTreeNode 12 85 8 [2,0,1,0,0,5,7,4,0,6,3] [] [] t20344 = true := by
  decide +kernel
def t20343 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20343_ok : checkTreeNode 12 85 8 [2,0,1,0,7,5,0,4,0,6,3] [] [] t20343 = true := by
  decide +kernel
def t20342 : CertTree := (.dual 10000 [(60,p 0xb96941320e61e39481ca3162882),(181,p 0xb96941320e61e39481ca3122082),(964,p 0xb96941320e61e314814a3122082),(60,p 0xb94941320e61e314814a3122082),(181,p 0xb92941120e61e314814a3122082),(120,p 0xb4a488e730d14a4122082),(121,p 0x25292239cc14a50e1882)] [])
theorem t20342_ok : checkTreeNode 12 85 8 [2,0,1,7,0,5,0,4,0,6,3] [] [] t20342 = true := by
  decide +kernel
def t20341 : CertTree := (.conflictDup 0 2 9 11)
theorem t20341_ok : checkTreeNode 12 85 8 [2,7,1,0,0,5,0,4,0,6,3] [] [] t20341 = true := by
  decide +kernel
def t20340 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20340_ok : checkTreeNode 12 85 8 [2,0,1,0,0,5,0,4,0,6,3] [7] [] t20340 = true := by
  decide +kernel
def t20339 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t20339_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,0,4,7,6,3] [] [] t20339 = true := by
  decide +kernel
def t20338 : CertTree := (.dual 5001 [(435,p 0xb96940b49c990628f1883162882),(54,p 0xb94940949c890628b14830e1882),(326,p 0x4a5218c60e1882)] [])
theorem t20338_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,7,4,0,6,3] [] [] t20338 = true := by
  decide +kernel
def t20337 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20337_ok : checkTreeNode 12 85 8 [2,0,1,0,5,7,0,4,0,6,3] [] [] t20337 = true := by
  decide +kernel
def t20336 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t20336_ok : checkTreeNode 12 85 8 [2,0,1,7,5,0,0,4,0,6,3] [] [] t20336 = true := by
  decide +kernel
def t20335 : CertTree := (.conflictDup 0 2 9 11)
theorem t20335_ok : checkTreeNode 12 85 8 [2,7,1,0,5,0,0,4,0,6,3] [] [] t20335 = true := by
  decide +kernel
def t20334 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20334_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,0,4,0,6,3] [7] [] t20334 = true := by
  decide +kernel
def t20333 : CertTree := (.conflictDup 6 8 8 10)
theorem t20333_ok : checkTreeNode 12 85 8 [2,0,1,0,0,0,4,7,6,5,3] [] [] t20333 = true := by
  decide +kernel
def t20332 : CertTree := (.conflictDup 5 7 8 10)
theorem t20332_ok : checkTreeNode 12 85 8 [2,0,1,0,0,7,4,0,6,5,3] [] [] t20332 = true := by
  decide +kernel
def t20331 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20331_ok : checkTreeNode 12 85 8 [2,0,1,0,7,0,4,0,6,5,3] [] [] t20331 = true := by
  decide +kernel
def t20330 : CertTree := (.conflictDup 2 4 9 11)
theorem t20330_ok : checkTreeNode 12 85 8 [2,0,1,7,0,0,4,0,6,5,3] [] [] t20330 = true := by
  decide +kernel
def t20329 : CertTree := (.conflictDup 1 3 9 11)
theorem t20329_ok : checkTreeNode 12 85 8 [2,7,1,0,0,0,4,0,6,5,3] [] [] t20329 = true := by
  decide +kernel
def t20328 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t20328_ok : checkTreeNode 12 85 8 [2,0,1,0,0,0,4,0,6,5,3] [7] [] t20328 = true := by
  decide +kernel
def t20327 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20327_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,4,0,7,5,3] [] [] t20327 = true := by
  decide +kernel
def t20326 : CertTree := (.advance 9 11 t41218)
theorem t20326_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,4,7,0,5,3] [] [] t20326 = true := by
  dsimp only [t20326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41218_ok]
  decide +kernel
def t20325 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t20325_ok : checkTreeNode 12 85 8 [2,0,1,0,6,7,4,0,0,5,3] [] [] t20325 = true := by
  decide +kernel
def t20324 : CertTree := (.conflictDup 2 4 9 11)
theorem t20324_ok : checkTreeNode 12 85 8 [2,0,1,7,6,0,4,0,0,5,3] [] [] t20324 = true := by
  decide +kernel
def t20323 : CertTree := (.conflictDup 1 3 9 11)
theorem t20323_ok : checkTreeNode 12 85 8 [2,7,1,0,6,0,4,0,0,5,3] [] [] t20323 = true := by
  decide +kernel
def t20322 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20322_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,4,0,0,5,3] [7] [] t20322 = true := by
  decide +kernel
def t20321 : CertTree := (.conflictDup 6 8 8 10)
theorem t20321_ok : checkTreeNode 12 85 8 [2,0,1,0,0,0,4,7,5,6,3] [] [] t20321 = true := by
  decide +kernel
def t20320 : CertTree := (.conflictDup 5 7 8 10)
theorem t20320_ok : checkTreeNode 12 85 8 [2,0,1,0,0,7,4,0,5,6,3] [] [] t20320 = true := by
  decide +kernel
def t20319 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20319_ok : checkTreeNode 12 85 8 [2,0,1,0,7,0,4,0,5,6,3] [] [] t20319 = true := by
  decide +kernel
def t20318 : CertTree := (.dual 10001 [(60,p 0x5c941c89e39481ca3162882),(181,p 0x5c941c89e39481ca3122082),(964,p 0x5c941c89e314814a3122082),(60,p 0x54941c89e314814a3122082),(181,p 0x4c841c89e314814a3122082),(120,p 0x22420e3cd14a4122082),(121,p 0x890838f14a50e1882)] [])
theorem t20318_ok : checkTreeNode 12 85 8 [2,0,1,7,0,0,4,0,5,6,3] [] [] t20318 = true := by
  decide +kernel
def t20317 : CertTree := (.conflictDup 0 2 9 11)
theorem t20317_ok : checkTreeNode 12 85 8 [2,7,1,0,0,0,4,0,5,6,3] [] [] t20317 = true := by
  decide +kernel
def t20316 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t20316_ok : checkTreeNode 12 85 8 [2,0,1,0,0,0,4,0,5,6,3] [7] [] t20316 = true := by
  decide +kernel
def t20315 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20315_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,4,0,7,6,3] [] [] t20315 = true := by
  decide +kernel
def t20314 : CertTree := (.dual 5001 [(435,p 0xb96940b49c990628f1883162882),(54,p 0xb94940949c890628b14830e1882),(326,p 0x4a5218c60e1882)] [])
theorem t20314_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,4,7,0,6,3] [] [] t20314 = true := by
  decide +kernel
def t20313 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t20313_ok : checkTreeNode 12 85 8 [2,0,1,0,5,7,4,0,0,6,3] [] [] t20313 = true := by
  decide +kernel
def t20312 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t20312_ok : checkTreeNode 12 85 8 [2,0,1,7,5,0,4,0,0,6,3] [] [] t20312 = true := by
  decide +kernel
def t20311 : CertTree := (.conflictDup 0 2 9 11)
theorem t20311_ok : checkTreeNode 12 85 8 [2,7,1,0,5,0,4,0,0,6,3] [] [] t20311 = true := by
  decide +kernel
def t20310 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20310_ok : checkTreeNode 12 85 8 [2,0,1,0,5,0,4,0,0,6,3] [7] [] t20310 = true := by
  decide +kernel
def t9350 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t9350_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,0,4,6,5,3] [] [] t9350 = true := by
  decide +kernel
def t9349 : CertTree := (.dual 10003 [(606,p 0x172d2816939344f1883162882),(455,p 0x172d2814939144b1483122082),(303,p 0x12948f2c910830e1882),(303,p 0xf14a50e1882)] [])
theorem t9349_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,6,4,0,5,3] [] [] t9349 = true := by
  decide +kernel
def t9348 : CertTree := (.branch false t20352 [(1,t20353),(3,t20354),(4,t20355),(6,t20356),(8,t20357)])
theorem t9348_ok : checkTreeNode 12 85 7 [2,0,1,0,0,6,0,4,0,5,3] [] [] t9348 = true := by
  dsimp only [t9348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20352_ok,t20353_ok,t20354_ok,t20355_ok,t20356_ok,t20357_ok]
  decide +kernel
def t9347 : CertTree := (.branch false t20346 [(1,t20347),(3,t20348),(5,t20349),(6,t20350),(8,t20351)])
theorem t9347_ok : checkTreeNode 12 85 7 [2,0,1,0,6,0,0,4,0,5,3] [] [] t9347 = true := by
  dsimp only [t9347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20346_ok,t20347_ok,t20348_ok,t20349_ok,t20350_ok,t20351_ok]
  decide +kernel
def t9346 : CertTree := (.dual 10001 [(60,p 0x172d282689e39481ca3162882),(181,p 0x172d282689e39481ca3122082),(964,p 0x172d282689e314814a3122082),(60,p 0x1729282689e314814a3122082),(181,p 0x1725282289e314814a3122082),(120,p 0x1694913cd14a4122082),(121,p 0x4a5244f14a50e1882)] [])
theorem t9346_ok : checkTreeNode 12 85 7 [2,0,1,6,0,0,0,4,0,5,3] [] [] t9346 = true := by
  decide +kernel
def t9345 : CertTree := (.conflictDup 0 2 9 11)
theorem t9345_ok : checkTreeNode 12 85 7 [2,6,1,0,0,0,0,4,0,5,3] [] [] t9345 = true := by
  decide +kernel
def t9344 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t9344_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,0,4,0,5,3] [6] [] t9344 = true := by
  decide +kernel
def t9343 : CertTree := (.branch false t20340 [(1,t20341),(3,t20342),(4,t20343),(6,t20344),(8,t20345)])
theorem t9343_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,4,0,6,3] [] [] t9343 = true := by
  dsimp only [t9343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20340_ok,t20341_ok,t20342_ok,t20343_ok,t20344_ok,t20345_ok]
  decide +kernel
def t9342 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t9342_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,4,6,0,3] [] [] t9342 = true := by
  decide +kernel
def t9341 : CertTree := (.dual 10000 [(714,p 0x2eb96940b49c4a4c44f1883162882),(953,p 0xbaa4a5034910830e1882),(238,p 0x16a50b10840a1082)] [])
theorem t9341_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,6,4,0,0,3] [] [] t9341 = true := by
  decide +kernel
def t9340 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9340_ok : checkTreeNode 12 85 7 [2,0,1,0,6,5,0,4,0,0,3] [] [] t9340 = true := by
  decide +kernel
def t9339 : CertTree := (.dual 10003 [(1429,p 0x2eb96941320e61e314818a3122082),(714,p 0x16a50f1ce60a1082)] [])
theorem t9339_ok : checkTreeNode 12 85 7 [2,0,1,6,0,5,0,4,0,0,3] [] [] t9339 = true := by
  decide +kernel
def t9338 : CertTree := (.dual 16 [(2,p 0x2eb96941320e61e68a41842082102),(1,p 0xba64a504483986922106),(2,p 0xa528294a)] [])
theorem t9338_ok : checkTreeNode 12 85 7 [2,6,1,0,0,5,0,4,0,0,3] [] [] t9338 = true := by
  decide +kernel
def t9337 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t9337_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,4,0,0,3] [6] [] t9337 = true := by
  decide +kernel
def t9336 : CertTree := (.branch false t20334 [(1,t20335),(3,t20336),(5,t20337),(6,t20338),(8,t20339)])
theorem t9336_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,4,0,6,3] [] [] t9336 = true := by
  dsimp only [t9336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20334_ok,t20335_ok,t20336_ok,t20337_ok,t20338_ok,t20339_ok]
  decide +kernel
def t9335 : CertTree := (.dual 10002 [(556,p 0x2e5a922d482e992628d1883162882),(277,p 0x2e5a922d4826990628d1883162882),(278,p 0x2e5a922d482678c628b14830e1882),(556,p 0x5cb52479a318a10840e1882)] [])
theorem t9335_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,4,6,0,3] [] [] t9335 = true := by
  decide +kernel
def t9334 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9334_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,6,4,0,0,3] [] [] t9334 = true := by
  decide +kernel
def t9333 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9333_ok : checkTreeNode 12 85 7 [2,0,1,0,5,6,0,4,0,0,3] [] [] t9333 = true := by
  decide +kernel
def t9332 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t9332_ok : checkTreeNode 12 85 7 [2,0,1,6,5,0,0,4,0,0,3] [] [] t9332 = true := by
  decide +kernel
def t9331 : CertTree := (.dual 20 [(2,p 0x2eb96941344831468a41852082902),(2,p 0xb92948f3463142108),(1,p 0x5c94a479a318a),(1,p 0x5c94a439ce),(2,p 0x94a439ce)] [])
theorem t9331_ok : checkTreeNode 12 85 7 [2,6,1,0,5,0,0,4,0,0,3] [] [] t9331 = true := by
  decide +kernel
def t9330 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t9330_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,0,4,0,0,3] [6] [] t9330 = true := by
  decide +kernel
def t9329 : CertTree := (.branch false t20328 [(1,t20329),(3,t20330),(4,t20331),(5,t20332),(7,t20333)])
theorem t9329_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,4,0,6,5,3] [] [] t9329 = true := by
  dsimp only [t9329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20328_ok,t20329_ok,t20330_ok,t20331_ok,t20332_ok,t20333_ok]
  decide +kernel
def t9328 : CertTree := (.dual 10003 [(606,p 0x172d2816939344f1883162882),(455,p 0x172d2814939144b1483122082),(303,p 0x12948f2c910830e1882),(303,p 0xf14a50e1882)] [])
theorem t9328_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,4,6,0,5,3] [] [] t9328 = true := by
  decide +kernel
def t9327 : CertTree := (.dual 16 [(1,p 0x175cb41c520c44f1c83162882),(1,p 0xba2420e34910830e1882),(1,p 0xaa2420e34910830e1882)] [])
theorem t9327_ok : checkTreeNode 12 85 7 [2,0,1,0,0,6,4,0,0,5,3] [] [] t9327 = true := by
  decide +kernel
def t9326 : CertTree := (.branch false t20322 [(1,t20323),(3,t20324),(5,t20325),(7,t20326),(8,t20327)])
theorem t9326_ok : checkTreeNode 12 85 7 [2,0,1,0,6,0,4,0,0,5,3] [] [] t9326 = true := by
  dsimp only [t9326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20322_ok,t20323_ok,t20324_ok,t20325_ok,t20326_ok,t20327_ok]
  decide +kernel
def t9325 : CertTree := (.dual 10001 [(60,p 0x175c941c89e39481ca3162882),(181,p 0x175c941c89e39481ca3122082),(964,p 0x175c941c89e314814a3122082),(60,p 0x1754941c89e314814a3122082),(181,p 0x174c841c89e314814a3122082),(120,p 0xba2420e3cd14a4122082),(121,p 0x26890838f14a50e1882)] [])
theorem t9325_ok : checkTreeNode 12 85 7 [2,0,1,6,0,0,4,0,0,5,3] [] [] t9325 = true := by
  decide +kernel
def t9324 : CertTree := (.conflictDup 0 2 9 11)
theorem t9324_ok : checkTreeNode 12 85 7 [2,6,1,0,0,0,4,0,0,5,3] [] [] t9324 = true := by
  decide +kernel
def t9323 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t9323_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,4,0,0,5,3] [6] [] t9323 = true := by
  decide +kernel
def t9322 : CertTree := (.branch false t20316 [(1,t20317),(3,t20318),(4,t20319),(5,t20320),(7,t20321)])
theorem t9322_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,4,0,5,6,3] [] [] t9322 = true := by
  dsimp only [t9322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20316_ok,t20317_ok,t20318_ok,t20319_ok,t20320_ok,t20321_ok]
  decide +kernel
def t9321 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t9321_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,4,6,5,0,3] [] [] t9321 = true := by
  decide +kernel
def t9320 : CertTree := (.dual 10004 [(313,p 0x2e5a925cb41c520c44f1c83162882),(312,p 0x2e5a925ca41c4a0c3cd1883122082),(313,p 0x2e5a924c941c420c3cb1483122082),(625,p 0x172d4926420e3c910830e1882),(312,p 0x2e5a9234910830e1882)] [])
theorem t9320_ok : checkTreeNode 12 85 7 [2,0,1,0,0,6,4,0,5,0,3] [] [] t9320 = true := by
  decide +kernel
def t9319 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9319_ok : checkTreeNode 12 85 7 [2,0,1,0,6,0,4,0,5,0,3] [] [] t9319 = true := by
  decide +kernel
def t9318 : CertTree := (.dual 10002 [(690,p 0x2e5a925cb41c99e39481ca3162882),(172,p 0x2e5a925cb41c99e394818a3122082),(345,p 0x172d4926420e3cb14a4122082),(345,p 0x172d4910840f14a50e1882),(172,p 0xb528318c)] [])
theorem t9318_ok : checkTreeNode 12 85 7 [2,0,1,6,0,0,4,0,5,0,3] [] [] t9318 = true := by
  decide +kernel
def t9317 : CertTree := (.dual 10001 [(833,p 0x2e5a924c941c89e58a41852082102),(834,p 0x2e5a924c941c89e58841842082102),(1666,p 0x5a9421081a294a)] [])
theorem t9317_ok : checkTreeNode 12 85 7 [2,6,1,0,0,0,4,0,5,0,3] [] [] t9317 = true := by
  decide +kernel
def t9316 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t9316_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,4,0,5,0,3] [6] [] t9316 = true := by
  decide +kernel
def t9315 : CertTree := (.branch false t20310 [(1,t20311),(3,t20312),(5,t20313),(7,t20314),(8,t20315)])
theorem t9315_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,4,0,0,6,3] [] [] t9315 = true := by
  dsimp only [t9315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20310_ok,t20311_ok,t20312_ok,t20313_ok,t20314_ok,t20315_ok]
  decide +kernel
def t9314 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9314_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,4,0,6,0,3] [] [] t9314 = true := by
  decide +kernel
def t9313 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9313_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,4,6,0,0,3] [] [] t9313 = true := by
  decide +kernel
def t9312 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9312_ok : checkTreeNode 12 85 7 [2,0,1,0,5,6,4,0,0,0,3] [] [] t9312 = true := by
  decide +kernel
def t9311 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t9311_ok : checkTreeNode 12 85 7 [2,0,1,6,5,0,4,0,0,0,3] [] [] t9311 = true := by
  decide +kernel
def t9310 : CertTree := (.dual 10001 [(833,p 0x2eba64a0e44731458a41852082102),(834,p 0x2eba64a0e44731458841842082102),(1666,p 0x174c8420318c)] [])
theorem t9310_ok : checkTreeNode 12 85 7 [2,6,1,0,5,0,4,0,0,0,3] [] [] t9310 = true := by
  decide +kernel
def t9309 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9309_ok : checkTreeNode 12 85 7 [2,0,1,0,5,0,4,0,0,0,3] [6] [] t9309 = true := by
  decide +kernel
def t3693 : CertTree := (.dual 20 [(1,p 0x175d33cf1c83162882),(1,p 0x174cf3cb14830e1882),(2,p 0x133cf34910830e1882)] [])
theorem t3693_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,0,4,5,3] [] [] t3693 = true := by
  decide +kernel
def t3692 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t3692_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,5,4,0,3] [] [] t3692 = true := by
  decide +kernel
def t3691 : CertTree := (.dual 10003 [(385,p 0x5cb524b96839544f1c83162882),(384,p 0x5cb524a92838f3cb1483122082),(385,p 0x5cb524990838f3cb14830e1882),(769,p 0x5cb524990838f34910830e1882)] [])
theorem t3691_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,5,0,4,0,3] [] [] t3691 = true := by
  decide +kernel
def t3690 : CertTree := (.dual 10 [(1,p 0x5cb524ba649cc3cd1883122082),(1,p 0x5cb52499e39cc3c910830e1882)] [])
theorem t3690_ok : checkTreeNode 12 85 6 [2,0,1,0,0,5,0,0,4,0,3] [] [] t3690 = true := by
  decide +kernel
def t3689 : CertTree := (.dual 16 [(1,p 0x5cb524bae990628d1883162882),(1,p 0x5cb5249a278e628b14830e1882),(1,p 0x5cb52499e78c628910830e1882)] [])
theorem t3689_ok : checkTreeNode 12 85 6 [2,0,1,0,5,0,0,0,4,0,3] [] [] t3689 = true := by
  decide +kernel
def t3688 : CertTree := (.dual 10002 [(294,p 0x5cb524bae99e39481ca3162882),(294,p 0x5cb524ba689e314818a3122082),(588,p 0x5cb524ba689e314814a3122082),(295,p 0x5cb5249a279a294814a3122082),(294,p 0xb96a48f1cc60a1082)] [])
theorem t3688_ok : checkTreeNode 12 85 6 [2,0,1,5,0,0,0,0,4,0,3] [] [] t3688 = true := by
  decide +kernel
def t3687 : CertTree := (.dual 10002 [(980,p 0x5cb524ba689e68a41842082102),(196,p 0x5cb524aa679e58a41842082102),(99,p 0x5cb5249a679e58a41842082102),(196,p 0x172d492699e6922106),(490,p 0x172d492679a6922106),(1274,p 0x79a294a),(98,p 0x1e318c)] [])
theorem t3687_ok : checkTreeNode 12 85 6 [2,5,1,0,0,0,0,0,4,0,3] [] [] t3687 = true := by
  decide +kernel
def t3686 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f1883162882),(1,p 0xb96a4974d13cd1483122082),(2,p 0xb96a4974513cd1083122082),(3,p 0x2e5a924513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t3686_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,0,4,0,3] [5] [] t3686 = true := by
  decide +kernel
def t3685 : CertTree := (.branch false t9344 [(1,t9345),(3,t9346),(4,t9347),(5,t9348),(6,t9349),(8,t9350)])
theorem t3685_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,4,0,5,3] [] [] t3685 = true := by
  dsimp only [t3685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9344_ok,t9345_ok,t9346_ok,t9347_ok,t9348_ok,t9349_ok,t9350_ok]
  decide +kernel
def t3684 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t3684_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,4,5,0,3] [] [] t3684 = true := by
  decide +kernel
def t3683 : CertTree := (.dual 10000 [(638,p 0x5d72d2816939344f1883162882),(107,p 0x5d72d2816939344b1483162882),(106,p 0x5d72d2816939144b1483162882),(106,p 0x5d72d2816939144b1483122082),(320,p 0xb9294912c910830e1882),(319,p 0xb92948f14a50e1882)] [])
theorem t3683_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,5,4,0,0,3] [] [] t3683 = true := by
  decide +kernel
def t3682 : CertTree := (.branch false t9337 [(1,t9338),(3,t9339),(4,t9340),(6,t9341),(8,t9342),(9,t9343)])
theorem t3682_ok : checkTreeNode 12 85 6 [2,0,1,0,0,5,0,4,0,0,3] [] [] t3682 = true := by
  dsimp only [t3682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9337_ok,t9338_ok,t9339_ok,t9340_ok,t9341_ok,t9342_ok,t9343_ok]
  decide +kernel
def t3681 : CertTree := (.branch false t9330 [(1,t9331),(3,t9332),(5,t9333),(6,t9334),(8,t9335),(9,t9336)])
theorem t3681_ok : checkTreeNode 12 85 6 [2,0,1,0,5,0,0,4,0,0,3] [] [] t3681 = true := by
  dsimp only [t3681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9330_ok,t9331_ok,t9332_ok,t9333_ok,t9334_ok,t9335_ok,t9336_ok]
  decide +kernel
def t3680 : CertTree := (.dual 9999 [(274,p 0x5d72d282e9a241481ca3162882),(274,p 0x5d72d282689e314818a3122082),(411,p 0x5d72d282689a314814a3122082),(616,p 0x5d725282289a294814a3122082),(274,p 0x2d4a1e318c)] [])
theorem t3680_ok : checkTreeNode 12 85 6 [2,0,1,5,0,0,0,4,0,0,3] [] [] t3680 = true := by
  decide +kernel
def t3679 : CertTree := (.dual 2 [(1,p 0x174c94a089a6922106)] [])
theorem t3679_ok : checkTreeNode 12 85 6 [2,5,1,0,0,0,0,4,0,0,3] [] [] t3679 = true := by
  decide +kernel
def t3678 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f1883162882),(1,p 0xbae5a504d13cd1483122082),(2,p 0xbae5a504513cd1083122082),(3,p 0xb9694913cd14840e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t3678_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,4,0,0,3] [5] [] t3678 = true := by
  decide +kernel
def t3677 : CertTree := (.branch false t9323 [(1,t9324),(3,t9325),(4,t9326),(5,t9327),(7,t9328),(8,t9329)])
theorem t3677_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,4,0,0,5,3] [] [] t3677 = true := by
  dsimp only [t3677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9323_ok,t9324_ok,t9325_ok,t9326_ok,t9327_ok,t9328_ok,t9329_ok]
  decide +kernel
def t3676 : CertTree := (.branch false t9316 [(1,t9317),(3,t9318),(4,t9319),(5,t9320),(7,t9321),(9,t9322)])
theorem t3676_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,4,0,5,0,3] [] [] t3676 = true := by
  dsimp only [t3676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9316_ok,t9317_ok,t9318_ok,t9319_ok,t9320_ok,t9321_ok,t9322_ok]
  decide +kernel
def t3675 : CertTree := (.dual 10000 [(638,p 0x5d72d2816939344f1883162882),(107,p 0x5d72d2816939344b1483162882),(106,p 0x5d72d2816939144b1483162882),(106,p 0x5d72d2816939144b1483122082),(320,p 0xb9294912c910830e1882),(319,p 0xb92948f14a50e1882)] [])
theorem t3675_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,4,5,0,0,3] [] [] t3675 = true := by
  decide +kernel
def t3674 : CertTree := (.dual 10000 [(588,p 0x5d75cb41c5a0c44f1c831a2882),(588,p 0x2eba2420e34910830e1882),(589,p 0x2eaa2420e34910830e1882)] [])
theorem t3674_ok : checkTreeNode 12 85 6 [2,0,1,0,0,5,4,0,0,0,3] [] [] t3674 = true := by
  decide +kernel
def t3673 : CertTree := (.branch false t9309 [(1,t9310),(3,t9311),(5,t9312),(7,t9313),(8,t9314),(9,t9315)])
theorem t3673_ok : checkTreeNode 12 85 6 [2,0,1,0,5,0,4,0,0,0,3] [] [] t3673 = true := by
  dsimp only [t3673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9309_ok,t9310_ok,t9311_ok,t9312_ok,t9313_ok,t9314_ok,t9315_ok]
  decide +kernel
def t3672 : CertTree := (.dual 10003 [(435,p 0x5d75cb41c99e39481ca3162882),(435,p 0x5d75c941c89e314814a3122082),(652,p 0x5d74c841c89a294814a3122082),(435,p 0xb528318c)] [])
theorem t3672_ok : checkTreeNode 12 85 6 [2,0,1,5,0,0,4,0,0,0,3] [] [] t3672 = true := by
  decide +kernel
def t3671 : CertTree := (.dual 10002 [(1667,p 0x5d74c941c89e58a41842082102),(1666,p 0x5d321081a294a)] [])
theorem t3671_ok : checkTreeNode 12 85 6 [2,5,1,0,0,0,4,0,0,0,3] [] [] t3671 = true := by
  decide +kernel
def t3670 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t3670_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,4,0,0,0,3] [5] [] t3670 = true := by
  decide +kernel
def t1171 : CertTree := (.dual 10001 [(60,p 0xbaeba689e39481ca3162882),(181,p 0xbaeba689e39481ca3122082),(964,p 0xbaeba689e314814a3122082),(60,p 0xbaeaa689e314814a3122082),(181,p 0xbae9a289e314814a3122082),(120,p 0x5d74513cd14a4122082),(121,p 0x174d144f14a50e1882)] [])
theorem t1171_ok : checkTreeNode 12 85 5 [3,0,1,4,0,0,0,0,0,0,2] [] [] t1171 = true := by
  decide +kernel
def t1170 : CertTree := (.dual 10000 [(312,p 0xbaeba689e68c41852082902),(313,p 0xbae9a689e58a41842082102),(625,p 0xbaa9a279a48841842082102),(2500,p 0xba689e6962108),(1875,p 0x9a279a294a)] [])
theorem t1170_ok : checkTreeNode 12 85 5 [3,4,1,0,0,0,0,0,0,0,2] [] [] t1170 = true := by
  decide +kernel
def t1169 : CertTree := (.dual 48 [(2,p 0x175d75d344f1883162882),(1,p 0x175d74d13cd1483122082),(2,p 0x175d74513cd1083122082),(3,p 0x5d74513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t1169_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,0,0,0,0,2] [4] [] t1169 = true := by
  decide +kernel
def t1149 : CertTree := (.branch false t3686 [(1,t3687),(3,t3688),(4,t3689),(5,t3690),(6,t3691),(7,t3692),(9,t3693)])
theorem t1149_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,0,0,4,0,3] [] [] t1149 = true := by
  dsimp only [t1149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3686_ok,t3687_ok,t3688_ok,t3689_ok,t3690_ok,t3691_ok,t3692_ok,t3693_ok]
  decide +kernel
def t1148 : CertTree := (.branch false t3678 [(1,t3679),(3,t3680),(4,t3681),(5,t3682),(6,t3683),(8,t3684),(9,t3685)])
theorem t1148_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,0,4,0,0,3] [] [] t1148 = true := by
  dsimp only [t1148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3678_ok,t3679_ok,t3680_ok,t3681_ok,t3682_ok,t3683_ok,t3684_ok,t3685_ok]
  decide +kernel
def t1147 : CertTree := (.branch false t3670 [(1,t3671),(3,t3672),(4,t3673),(5,t3674),(7,t3675),(8,t3676),(9,t3677)])
theorem t1147_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,4,0,0,0,3] [] [] t1147 = true := by
  dsimp only [t1147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3670_ok,t3671_ok,t3672_ok,t3673_ok,t3674_ok,t3675_ok,t3676_ok,t3677_ok]
  decide +kernel
end Pure12L85
