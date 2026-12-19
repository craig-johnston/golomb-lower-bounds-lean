import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t115748 : CertTree := (.conflictDup 5 7 8 11)
theorem t115748_ok : checkTreeNode 12 85 11 [4,0,1,0,7,6,9,8,10,2,3] [] [] t115748 = true := by
  decide +kernel
def t115747 : CertTree := (.conflictDup 3 5 6 8)
theorem t115747_ok : checkTreeNode 12 85 11 [4,0,1,10,7,6,9,8,0,2,3] [] [] t115747 = true := by
  decide +kernel
def t115746 : CertTree := (.conflictDup 0 3 5 7)
theorem t115746_ok : checkTreeNode 12 85 11 [4,10,1,0,7,6,9,8,0,2,3] [] [] t115746 = true := by
  decide +kernel
def t115745 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115745_ok : checkTreeNode 12 85 11 [4,0,1,0,7,6,9,8,0,2,3] [10] [] t115745 = true := by
  decide +kernel
def t115744 : CertTree := (.conflictDup 5 7 8 11)
theorem t115744_ok : checkTreeNode 12 85 11 [4,0,1,0,6,8,7,9,10,2,3] [] [] t115744 = true := by
  decide +kernel
def t115743 : CertTree := (.conflictDup 3 5 6 8)
theorem t115743_ok : checkTreeNode 12 85 11 [4,0,1,10,6,8,7,9,0,2,3] [] [] t115743 = true := by
  decide +kernel
def t115742 : CertTree := (.conflictDup 0 3 5 7)
theorem t115742_ok : checkTreeNode 12 85 11 [4,10,1,0,6,8,7,9,0,2,3] [] [] t115742 = true := by
  decide +kernel
def t115741 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115741_ok : checkTreeNode 12 85 11 [4,0,1,0,6,8,7,9,0,2,3] [10] [] t115741 = true := by
  decide +kernel
def t115740 : CertTree := (.conflictDup 5 7 8 11)
theorem t115740_ok : checkTreeNode 12 85 11 [4,0,1,0,6,7,8,9,10,2,3] [] [] t115740 = true := by
  decide +kernel
def t115739 : CertTree := (.conflictDup 2 5 6 8)
theorem t115739_ok : checkTreeNode 12 85 11 [4,0,1,10,6,7,8,9,0,2,3] [] [] t115739 = true := by
  decide +kernel
def t115738 : CertTree := (.conflictDup 0 3 5 7)
theorem t115738_ok : checkTreeNode 12 85 11 [4,10,1,0,6,7,8,9,0,2,3] [] [] t115738 = true := by
  decide +kernel
def t115737 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115737_ok : checkTreeNode 12 85 11 [4,0,1,0,6,7,8,9,0,2,3] [10] [] t115737 = true := by
  decide +kernel
def t76566 : CertTree := (.conflictDup 4 6 8 11)
theorem t76566_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,0,7,9,2,3] [] [] t76566 = true := by
  decide +kernel
def t76565 : CertTree := (.dual 8 [(1,p 0x172d2814938d1883122082)] [])
theorem t76565_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,9,7,0,2,3] [] [] t76565 = true := by
  decide +kernel
def t76564 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76564_ok : checkTreeNode 12 85 10 [4,0,1,9,8,6,0,7,0,2,3] [] [] t76564 = true := by
  decide +kernel
def t76563 : CertTree := (.conflictDup 0 3 4 6)
theorem t76563_ok : checkTreeNode 12 85 10 [4,9,1,0,8,6,0,7,0,2,3] [] [] t76563 = true := by
  decide +kernel
def t76562 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76562_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,0,7,0,2,3] [9] [] t76562 = true := by
  decide +kernel
def t76561 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76561_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,0,8,9,2,3] [] [] t76561 = true := by
  decide +kernel
def t76560 : CertTree := (.branch false t115745 [(1,t115746),(3,t115747),(8,t115748)])
theorem t76560_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,9,8,0,2,3] [] [] t76560 = true := by
  dsimp only [t76560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115745_ok,t115746_ok,t115747_ok,t115748_ok]
  decide +kernel
def t76559 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76559_ok : checkTreeNode 12 85 10 [4,0,1,9,7,6,0,8,0,2,3] [] [] t76559 = true := by
  decide +kernel
def t76558 : CertTree := (.conflictDup 0 2 4 6)
theorem t76558_ok : checkTreeNode 12 85 10 [4,9,1,0,7,6,0,8,0,2,3] [] [] t76558 = true := by
  decide +kernel
def t76557 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76557_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,0,8,0,2,3] [9] [] t76557 = true := by
  decide +kernel
def t76556 : CertTree := (.conflictDup 4 6 8 11)
theorem t76556_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,7,0,9,2,3] [] [] t76556 = true := by
  decide +kernel
def t76555 : CertTree := (.branch false t115741 [(1,t115742),(3,t115743),(8,t115744)])
theorem t76555_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,7,9,0,2,3] [] [] t76555 = true := by
  dsimp only [t76555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115741_ok,t115742_ok,t115743_ok,t115744_ok]
  decide +kernel
def t76554 : CertTree := (.conflictDup 3 5 5 7)
theorem t76554_ok : checkTreeNode 12 85 10 [4,0,1,9,6,8,7,0,0,2,3] [] [] t76554 = true := by
  decide +kernel
def t76553 : CertTree := (.conflictDup 0 3 4 6)
theorem t76553_ok : checkTreeNode 12 85 10 [4,9,1,0,6,8,7,0,0,2,3] [] [] t76553 = true := by
  decide +kernel
def t76552 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76552_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,7,0,0,2,3] [9] [] t76552 = true := by
  decide +kernel
def t76551 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76551_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,0,8,9,2,3] [] [] t76551 = true := by
  decide +kernel
def t76550 : CertTree := (.dual 10002 [(909,p 0x172d2814938d1883162082),(455,p 0xb96940b14830e1882)] [])
theorem t76550_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,9,8,0,2,3] [] [] t76550 = true := by
  decide +kernel
def t76549 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76549_ok : checkTreeNode 12 85 10 [4,0,1,9,6,7,0,8,0,2,3] [] [] t76549 = true := by
  decide +kernel
def t76548 : CertTree := (.conflictDup 0 2 4 6)
theorem t76548_ok : checkTreeNode 12 85 10 [4,9,1,0,6,7,0,8,0,2,3] [] [] t76548 = true := by
  decide +kernel
def t76547 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76547_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,0,8,0,2,3] [9] [] t76547 = true := by
  decide +kernel
def t76546 : CertTree := (.dual 16 [(1,p 0x17250710830b14830e1882),(3,p 0x990838b14830e1882)] [])
theorem t76546_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,8,0,9,2,3] [] [] t76546 = true := by
  decide +kernel
def t76545 : CertTree := (.branch false t115737 [(1,t115738),(3,t115739),(8,t115740)])
theorem t76545_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,8,9,0,2,3] [] [] t76545 = true := by
  dsimp only [t76545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115737_ok,t115738_ok,t115739_ok,t115740_ok]
  decide +kernel
def t76544 : CertTree := (.conflictDup 3 5 5 7)
theorem t76544_ok : checkTreeNode 12 85 10 [4,0,1,9,6,7,8,0,0,2,3] [] [] t76544 = true := by
  decide +kernel
def t76543 : CertTree := (.conflictDup 0 2 4 6)
theorem t76543_ok : checkTreeNode 12 85 10 [4,9,1,0,6,7,8,0,0,2,3] [] [] t76543 = true := by
  decide +kernel
def t76542 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76542_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,8,0,0,2,3] [9] [] t76542 = true := by
  decide +kernel
def t41358 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41358_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,0,6,8,2,3] [] [] t41358 = true := by
  decide +kernel
def t41357 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44d1883122082),(1,p 0x525234910830e1882)] [])
theorem t41357_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,8,6,0,2,3] [] [] t41357 = true := by
  decide +kernel
def t41356 : CertTree := (.dual 10002 [(714,p 0xb96941520e610728d1883162082),(715,p 0xb96941120e60e728b1483121882),(714,p 0x739c1884)] [])
theorem t41356_ok : checkTreeNode 12 85 9 [4,0,1,0,8,7,0,6,0,2,3] [] [] t41356 = true := by
  decide +kernel
def t41355 : CertTree := (.dual 10000 [(60,p 0xb96941320e61e39481ca3162882),(181,p 0xb96941320e61e39481ca3122082),(964,p 0xb96941320e61e314814a3122082),(60,p 0xb94941320e61e314814a3122082),(181,p 0xb92941120e61e314814a3122082),(120,p 0xb4a488e730d14a4122082),(121,p 0x25292239cc14a50e1882)] [])
theorem t41355_ok : checkTreeNode 12 85 9 [4,0,1,8,0,7,0,6,0,2,3] [] [] t41355 = true := by
  decide +kernel
def t41354 : CertTree := (.dual 8 [(1,p 0xb96941120e61e58a41842082102),(1,p 0x52524473986922106),(1,p 0x294a)] [])
theorem t41354_ok : checkTreeNode 12 85 9 [4,8,1,0,0,7,0,6,0,2,3] [] [] t41354 = true := by
  decide +kernel
def t41353 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41353_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,0,6,0,2,3] [8] [] t41353 = true := by
  decide +kernel
def t41352 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41352_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,6,0,8,2,3] [] [] t41352 = true := by
  decide +kernel
def t41351 : CertTree := (.dual 9 [(1,p 0xb96940b49c890628d1883162082),(1,p 0x63181884)] [])
theorem t41351_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,6,8,0,2,3] [] [] t41351 = true := by
  decide +kernel
def t41350 : CertTree := (.dual 10004 [(103,p 0xbae5a0e2d0610828f1c831a3082),(412,p 0xbae5a0e2d0610828f1c831a2882),(104,p 0xbae5a0e250610828f1c831a2882),(927,p 0x2e890838910830e1882),(310,p 0x84201884)] [])
theorem t41350_ok : checkTreeNode 12 85 9 [4,0,1,0,7,8,6,0,0,2,3] [] [] t41350 = true := by
  decide +kernel
def t41349 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41349_ok : checkTreeNode 12 85 9 [4,0,1,8,7,0,6,0,0,2,3] [] [] t41349 = true := by
  decide +kernel
def t41348 : CertTree := (.dual 9999 [(385,p 0xbae5a0e44831468c41852082902),(384,p 0xbae520e44831468c41852082902),(1154,p 0x2e890838f18c5122106),(385,p 0x8420318c)] [])
theorem t41348_ok : checkTreeNode 12 85 9 [4,8,1,0,7,0,6,0,0,2,3] [] [] t41348 = true := by
  decide +kernel
def t41347 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41347_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,6,0,0,2,3] [8] [] t41347 = true := by
  decide +kernel
def t41346 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41346_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,0,7,8,2,3] [] [] t41346 = true := by
  decide +kernel
def t41345 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44d1883122082),(1,p 0x525234910830e1882)] [])
theorem t41345_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,8,7,0,2,3] [] [] t41345 = true := by
  decide +kernel
def t41344 : CertTree := (.branch false t76562 [(1,t76563),(3,t76564),(6,t76565),(8,t76566)])
theorem t41344_ok : checkTreeNode 12 85 9 [4,0,1,0,8,6,0,7,0,2,3] [] [] t41344 = true := by
  dsimp only [t41344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76562_ok,t76563_ok,t76564_ok,t76565_ok,t76566_ok]
  decide +kernel
def t41343 : CertTree := (.dual 10000 [(60,p 0xb96941320e61e39481ca3162882),(181,p 0xb96941320e61e39481ca3122082),(964,p 0xb96941320e61e314814a3122082),(60,p 0xb94941320e61e314814a3122082),(181,p 0xb92941120e61e314814a3122082),(120,p 0xb4a488e730d14a4122082),(121,p 0x25292239cc14a50e1882)] [])
theorem t41343_ok : checkTreeNode 12 85 9 [4,0,1,8,0,6,0,7,0,2,3] [] [] t41343 = true := by
  decide +kernel
def t41342 : CertTree := (.dual 8 [(1,p 0xb96941120e61e58a41842082102),(1,p 0x52524473986922106),(1,p 0x294a)] [])
theorem t41342_ok : checkTreeNode 12 85 9 [4,8,1,0,0,6,0,7,0,2,3] [] [] t41342 = true := by
  decide +kernel
def t41341 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41341_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,0,7,0,2,3] [8] [] t41341 = true := by
  decide +kernel
def t41340 : CertTree := (.conflictDup 4 6 8 11)
theorem t41340_ok : checkTreeNode 12 85 9 [4,0,1,0,7,6,0,0,8,2,3] [] [] t41340 = true := by
  decide +kernel
def t41339 : CertTree := (.branch false t76557 [(1,t76558),(3,t76559),(6,t76560),(8,t76561)])
theorem t41339_ok : checkTreeNode 12 85 9 [4,0,1,0,7,6,0,8,0,2,3] [] [] t41339 = true := by
  dsimp only [t41339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76557_ok,t76558_ok,t76559_ok,t76560_ok,t76561_ok]
  decide +kernel
def t41338 : CertTree := (.dual 10004 [(103,p 0xbae5a0e2d0610828f1c831a3082),(412,p 0xbae5a0e2d0610828f1c831a2882),(104,p 0xbae5a0e250610828f1c831a2882),(927,p 0x2e890838910830e1882),(310,p 0x84201884)] [])
theorem t41338_ok : checkTreeNode 12 85 9 [4,0,1,0,7,6,8,0,0,2,3] [] [] t41338 = true := by
  decide +kernel
def t41337 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41337_ok : checkTreeNode 12 85 9 [4,0,1,8,7,6,0,0,0,2,3] [] [] t41337 = true := by
  decide +kernel
def t41336 : CertTree := (.conflictDup 0 3 4 6)
theorem t41336_ok : checkTreeNode 12 85 9 [4,8,1,0,7,6,0,0,0,2,3] [] [] t41336 = true := by
  decide +kernel
def t41335 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41335_ok : checkTreeNode 12 85 9 [4,0,1,0,7,6,0,0,0,2,3] [8] [] t41335 = true := by
  decide +kernel
def t41334 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41334_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,7,0,8,2,3] [] [] t41334 = true := by
  decide +kernel
def t41333 : CertTree := (.dual 9 [(1,p 0xb96940b49c890628d1883162082),(1,p 0x63181884)] [])
theorem t41333_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,7,8,0,2,3] [] [] t41333 = true := by
  decide +kernel
def t41332 : CertTree := (.branch false t76552 [(1,t76553),(3,t76554),(7,t76555),(8,t76556)])
theorem t41332_ok : checkTreeNode 12 85 9 [4,0,1,0,6,8,7,0,0,2,3] [] [] t41332 = true := by
  dsimp only [t41332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76552_ok,t76553_ok,t76554_ok,t76555_ok,t76556_ok]
  decide +kernel
def t41331 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41331_ok : checkTreeNode 12 85 9 [4,0,1,8,6,0,7,0,0,2,3] [] [] t41331 = true := by
  decide +kernel
def t41330 : CertTree := (.dual 9999 [(385,p 0xbae5a0e44831468c41852082902),(384,p 0xbae520e44831468c41852082902),(1154,p 0x2e890838f18c5122106),(385,p 0x8420318c)] [])
theorem t41330_ok : checkTreeNode 12 85 9 [4,8,1,0,6,0,7,0,0,2,3] [] [] t41330 = true := by
  decide +kernel
def t41329 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41329_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,7,0,0,2,3] [8] [] t41329 = true := by
  decide +kernel
def t41328 : CertTree := (.conflictDup 4 6 8 11)
theorem t41328_ok : checkTreeNode 12 85 9 [4,0,1,0,6,7,0,0,8,2,3] [] [] t41328 = true := by
  decide +kernel
def t41327 : CertTree := (.branch false t76547 [(1,t76548),(3,t76549),(6,t76550),(8,t76551)])
theorem t41327_ok : checkTreeNode 12 85 9 [4,0,1,0,6,7,0,8,0,2,3] [] [] t41327 = true := by
  dsimp only [t41327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76547_ok,t76548_ok,t76549_ok,t76550_ok,t76551_ok]
  decide +kernel
def t41326 : CertTree := (.branch false t76542 [(1,t76543),(3,t76544),(7,t76545),(8,t76546)])
theorem t41326_ok : checkTreeNode 12 85 9 [4,0,1,0,6,7,8,0,0,2,3] [] [] t41326 = true := by
  dsimp only [t41326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76542_ok,t76543_ok,t76544_ok,t76545_ok,t76546_ok]
  decide +kernel
def t41325 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41325_ok : checkTreeNode 12 85 9 [4,0,1,8,6,7,0,0,0,2,3] [] [] t41325 = true := by
  decide +kernel
def t41324 : CertTree := (.conflictDup 0 3 4 6)
theorem t41324_ok : checkTreeNode 12 85 9 [4,8,1,0,6,7,0,0,0,2,3] [] [] t41324 = true := by
  decide +kernel
def t41323 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41323_ok : checkTreeNode 12 85 9 [4,0,1,0,6,7,0,0,0,2,3] [8] [] t41323 = true := by
  decide +kernel
def t20412 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t20412_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,0,6,7,2,3] [] [] t20412 = true := by
  decide +kernel
def t20411 : CertTree := (.dual 10003 [(435,p 0x172d2816939344d1883162882),(435,p 0x172d2816939144d1883162082),(869,p 0x14948f34910830e1882)] [])
theorem t20411_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,7,6,0,2,3] [] [] t20411 = true := by
  decide +kernel
def t20410 : CertTree := (.branch false t41353 [(1,t41354),(3,t41355),(4,t41356),(6,t41357),(8,t41358)])
theorem t20410_ok : checkTreeNode 12 85 8 [4,0,1,0,0,7,0,6,0,2,3] [] [] t20410 = true := by
  dsimp only [t20410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41353_ok,t41354_ok,t41355_ok,t41356_ok,t41357_ok,t41358_ok]
  decide +kernel
def t20409 : CertTree := (.dual 10002 [(714,p 0x172d282a890628d1883162082),(715,p 0x172d282288e628b1483121882),(714,p 0x3c63181884)] [])
theorem t20409_ok : checkTreeNode 12 85 8 [4,0,1,0,7,0,0,6,0,2,3] [] [] t20409 = true := by
  decide +kernel
def t20408 : CertTree := (.dual 10001 [(60,p 0x172d282689e39481ca3162882),(181,p 0x172d282689e39481ca3122082),(964,p 0x172d282689e314814a3122082),(60,p 0x1729282689e314814a3122082),(181,p 0x1725282289e314814a3122082),(120,p 0x1694913cd14a4122082),(121,p 0x4a5244f14a50e1882)] [])
theorem t20408_ok : checkTreeNode 12 85 8 [4,0,1,7,0,0,0,6,0,2,3] [] [] t20408 = true := by
  decide +kernel
def t20407 : CertTree := (.dual 10003 [(1429,p 0x172d282689e68a41842082102),(1428,p 0x79a294a)] [])
theorem t20407_ok : checkTreeNode 12 85 8 [4,7,1,0,0,0,0,6,0,2,3] [] [] t20407 = true := by
  decide +kernel
def t20406 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t20406_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,0,6,0,2,3] [7] [] t20406 = true := by
  decide +kernel
def t20405 : CertTree := (.dual 10000 [(117,p 0xb96839344f1c83162882),(430,p 0xb96839344f1883162882),(117,p 0xb96839144f1883162882),(78,p 0xb9683913cb1483122082),(860,p 0x890838f34910830e1882),(195,p 0x890838f2c910830e1882)] [])
theorem t20405_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,6,0,7,2,3] [] [] t20405 = true := by
  decide +kernel
def t20404 : CertTree := (.dual 10003 [(435,p 0x172d2816939344d1883162882),(435,p 0x172d2816939144d1883162082),(869,p 0x14948f34910830e1882)] [])
theorem t20404_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,6,7,0,2,3] [] [] t20404 = true := by
  decide +kernel
def t20403 : CertTree := (.dual 10000 [(588,p 0x175cb41c5a0c44f1c831a2882),(294,p 0x1744841c420c34910830e1882),(294,p 0xba2420e34910830e1882),(295,p 0xaa2420e34910830e1882),(294,p 0x2a421034910830e1882)] [])
theorem t20403_ok : checkTreeNode 12 85 8 [4,0,1,0,0,7,6,0,0,2,3] [] [] t20403 = true := by
  decide +kernel
def t20402 : CertTree := (.branch false t41347 [(1,t41348),(3,t41349),(5,t41350),(7,t41351),(8,t41352)])
theorem t20402_ok : checkTreeNode 12 85 8 [4,0,1,0,7,0,6,0,0,2,3] [] [] t20402 = true := by
  dsimp only [t20402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41347_ok,t41348_ok,t41349_ok,t41350_ok,t41351_ok,t41352_ok]
  decide +kernel
def t20401 : CertTree := (.dual 10001 [(60,p 0x175c941c89e39481ca3162882),(181,p 0x175c941c89e39481ca3122082),(964,p 0x175c941c89e314814a3122082),(60,p 0x1754941c89e314814a3122082),(181,p 0x174c841c89e314814a3122082),(120,p 0xba2420e3cd14a4122082),(121,p 0x26890838f14a50e1882)] [])
theorem t20401_ok : checkTreeNode 12 85 8 [4,0,1,7,0,0,6,0,0,2,3] [] [] t20401 = true := by
  decide +kernel
def t20400 : CertTree := (.dual 20 [(1,p 0x175cb41c8a268c41852082902),(1,p 0x1754841c89e58a41842082102),(2,p 0x5d121071e6922106),(1,p 0x21081a294a)] [])
theorem t20400_ok : checkTreeNode 12 85 8 [4,7,1,0,0,0,6,0,0,2,3] [] [] t20400 = true := by
  decide +kernel
def t20399 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t20399_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,6,0,0,2,3] [7] [] t20399 = true := by
  decide +kernel
def t20398 : CertTree := (.dual 10004 [(132,p 0xbae59cc54f1c831a3082),(131,p 0xbae59cc44d1883122082),(790,p 0xba641cc3cd1483122082),(789,p 0x89e39cc34910830e1882)] [])
theorem t20398_ok : checkTreeNode 12 85 8 [4,0,1,0,0,6,0,0,7,2,3] [] [] t20398 = true := by
  decide +kernel
def t20397 : CertTree := (.branch false t41341 [(1,t41342),(3,t41343),(4,t41344),(6,t41345),(8,t41346)])
theorem t20397_ok : checkTreeNode 12 85 8 [4,0,1,0,0,6,0,7,0,2,3] [] [] t20397 = true := by
  dsimp only [t20397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41341_ok,t41342_ok,t41343_ok,t41344_ok,t41345_ok,t41346_ok]
  decide +kernel
def t20396 : CertTree := (.dual 10000 [(588,p 0x175cb41c5a0c44f1c831a2882),(294,p 0x1744841c420c34910830e1882),(294,p 0xba2420e34910830e1882),(295,p 0xaa2420e34910830e1882),(294,p 0x2a421034910830e1882)] [])
theorem t20396_ok : checkTreeNode 12 85 8 [4,0,1,0,0,6,7,0,0,2,3] [] [] t20396 = true := by
  decide +kernel
def t20395 : CertTree := (.branch false t41335 [(1,t41336),(3,t41337),(6,t41338),(7,t41339),(8,t41340)])
theorem t20395_ok : checkTreeNode 12 85 8 [4,0,1,0,7,6,0,0,0,2,3] [] [] t20395 = true := by
  dsimp only [t20395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41335_ok,t41336_ok,t41337_ok,t41338_ok,t41339_ok,t41340_ok]
  decide +kernel
def t20394 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t20394_ok : checkTreeNode 12 85 8 [4,0,1,7,0,6,0,0,0,2,3] [] [] t20394 = true := by
  decide +kernel
def t20393 : CertTree := (.dual 10000 [(3333,p 0x5d13c73986922106),(3334,p 0x111ce7162108)] [])
theorem t20393_ok : checkTreeNode 12 85 8 [4,7,1,0,0,6,0,0,0,2,3] [] [] t20393 = true := by
  decide +kernel
def t20392 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t20392_ok : checkTreeNode 12 85 8 [4,0,1,0,0,6,0,0,0,2,3] [7] [] t20392 = true := by
  decide +kernel
def t20391 : CertTree := (.dual 16 [(3,p 0xba278e628b14830e1882),(1,p 0x89e78e628b14830e1882)] [])
theorem t20391_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,0,0,7,2,3] [] [] t20391 = true := by
  decide +kernel
def t20390 : CertTree := (.dual 10002 [(714,p 0x172d282a890628d1883162082),(715,p 0x172d282288e628b1483121882),(714,p 0x3c63181884)] [])
theorem t20390_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,0,7,0,2,3] [] [] t20390 = true := by
  decide +kernel
def t20389 : CertTree := (.branch false t41329 [(1,t41330),(3,t41331),(5,t41332),(7,t41333),(8,t41334)])
theorem t20389_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,7,0,0,2,3] [] [] t20389 = true := by
  dsimp only [t20389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41329_ok,t41330_ok,t41331_ok,t41332_ok,t41333_ok,t41334_ok]
  decide +kernel
def t20388 : CertTree := (.branch false t41323 [(1,t41324),(3,t41325),(6,t41326),(7,t41327),(8,t41328)])
theorem t20388_ok : checkTreeNode 12 85 8 [4,0,1,0,6,7,0,0,0,2,3] [] [] t20388 = true := by
  dsimp only [t20388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41323_ok,t41324_ok,t41325_ok,t41326_ok,t41327_ok,t41328_ok]
  decide +kernel
def t20387 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t20387_ok : checkTreeNode 12 85 8 [4,0,1,7,6,0,0,0,0,2,3] [] [] t20387 = true := by
  decide +kernel
def t20386 : CertTree := (.dual 8 [(1,p 0x175513c731458a41852082102),(1,p 0x4d13c63182108),(2,p 0x2689e318c),(1,p 0x89e318c)] [])
theorem t20386_ok : checkTreeNode 12 85 8 [4,7,1,0,6,0,0,0,0,2,3] [] [] t20386 = true := by
  decide +kernel
def t20385 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t20385_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,0,0,0,2,3] [7] [] t20385 = true := by
  decide +kernel
def t9497 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t9497_ok : checkTreeNode 12 85 7 [4,0,1,0,3,0,0,0,6,5,2] [] [] t9497 = true := by
  decide +kernel
def t9496 : CertTree := (.dual 10003 [(526,p 0x172d282e990628d1883162882),(527,p 0x172d282a890628d1883162082),(526,p 0x4a523cd18c50e1882)] [])
theorem t9496_ok : checkTreeNode 12 85 7 [4,0,1,0,3,0,0,6,0,5,2] [] [] t9496 = true := by
  decide +kernel
def t9495 : CertTree := (.dual 10004 [(556,p 0x175cb41c890628d1883162882),(92,p 0x175c941c890628b14830e1882),(93,p 0x174c841c88e628b14830e1882),(926,p 0x174c841c78e628b14830e1882),(277,p 0x26890838f18c50e1882)] [])
theorem t9495_ok : checkTreeNode 12 85 7 [4,0,1,0,3,0,6,0,0,5,2] [] [] t9495 = true := by
  decide +kernel
def t9494 : CertTree := (.dual 10002 [(217,p 0x175d320e610728d1883162082),(653,p 0x175d320e610728d1883121882),(869,p 0x174d11ce60e728b14830e1882),(435,p 0x4d11ce70e1882)] [])
theorem t9494_ok : checkTreeNode 12 85 7 [4,0,1,0,3,6,0,0,0,5,2] [] [] t9494 = true := by
  decide +kernel
def t9493 : CertTree := (.conflictDup 2 4 9 11)
theorem t9493_ok : checkTreeNode 12 85 7 [4,0,1,6,3,0,0,0,0,5,2] [] [] t9493 = true := by
  decide +kernel
def t9492 : CertTree := (.conflictDup 1 3 9 11)
theorem t9492_ok : checkTreeNode 12 85 7 [4,6,1,0,3,0,0,0,0,5,2] [] [] t9492 = true := by
  decide +kernel
def t9491 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9491_ok : checkTreeNode 12 85 7 [4,0,1,0,3,0,0,0,0,5,2] [6] [] t9491 = true := by
  decide +kernel
def t9388 : CertTree := (.dual 10002 [(952,p 0x174d13cd1483122082),(477,p 0x174cf3cb1483121882),(476,p 0x113cf34910830e1882),(952,p 0x79a294a)] [])
theorem t9388_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,0,0,6,2,3] [] [] t9388 = true := by
  decide +kernel
def t9387 : CertTree := (.branch false t20406 [(1,t20407),(3,t20408),(4,t20409),(5,t20410),(6,t20411),(8,t20412)])
theorem t9387_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,0,6,0,2,3] [] [] t9387 = true := by
  dsimp only [t9387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20406_ok,t20407_ok,t20408_ok,t20409_ok,t20410_ok,t20411_ok,t20412_ok]
  decide +kernel
def t9386 : CertTree := (.branch false t20399 [(1,t20400),(3,t20401),(4,t20402),(5,t20403),(7,t20404),(8,t20405)])
theorem t9386_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,6,0,0,2,3] [] [] t9386 = true := by
  dsimp only [t9386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20399_ok,t20400_ok,t20401_ok,t20402_ok,t20403_ok,t20404_ok,t20405_ok]
  decide +kernel
def t9385 : CertTree := (.branch false t20392 [(1,t20393),(3,t20394),(4,t20395),(6,t20396),(7,t20397),(8,t20398)])
theorem t9385_ok : checkTreeNode 12 85 7 [4,0,1,0,0,6,0,0,0,2,3] [] [] t9385 = true := by
  dsimp only [t9385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20392_ok,t20393_ok,t20394_ok,t20395_ok,t20396_ok,t20397_ok,t20398_ok]
  decide +kernel
def t9384 : CertTree := (.branch false t20385 [(1,t20386),(3,t20387),(5,t20388),(6,t20389),(7,t20390),(8,t20391)])
theorem t9384_ok : checkTreeNode 12 85 7 [4,0,1,0,6,0,0,0,0,2,3] [] [] t9384 = true := by
  dsimp only [t9384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20385_ok,t20386_ok,t20387_ok,t20388_ok,t20389_ok,t20390_ok,t20391_ok]
  decide +kernel
def t9383 : CertTree := (.dual 10001 [(60,p 0x2eba689e39481ca3162882),(181,p 0x2eba689e39481ca3122082),(964,p 0x2eba689e314814a3122082),(60,p 0x2eaa689e314814a3122082),(181,p 0x2e9a289e314814a3122082),(120,p 0x174513cd14a4122082),(121,p 0x4d144f14a50e1882)] [])
theorem t9383_ok : checkTreeNode 12 85 7 [4,0,1,6,0,0,0,0,0,2,3] [] [] t9383 = true := by
  decide +kernel
def t9382 : CertTree := (.dual 5 [(1,p 0xba279a5922106),(1,p 0x2a89e6962108),(2,p 0x89e6962108),(1,p 0x2279a294a)] [])
theorem t9382_ok : checkTreeNode 12 85 7 [4,6,1,0,0,0,0,0,0,2,3] [] [] t9382 = true := by
  decide +kernel
def t9381 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t9381_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,0,0,0,2,3] [6] [] t9381 = true := by
  decide +kernel
def t3766 : CertTree := (.branch false t9491 [(1,t9492),(3,t9493),(5,t9494),(6,t9495),(7,t9496),(8,t9497)])
theorem t3766_ok : checkTreeNode 12 85 6 [4,0,1,0,3,0,0,0,0,5,2] [] [] t3766 = true := by
  dsimp only [t3766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9491_ok,t9492_ok,t9493_ok,t9494_ok,t9495_ok,t9496_ok,t9497_ok]
  decide +kernel
def t3765 : CertTree := (.dual 16 [(1,p 0x5cb524bae990628d1883162882),(1,p 0x5cb5249a278e628b14830e1882),(1,p 0x5cb52499e78c628910830e1882)] [])
theorem t3765_ok : checkTreeNode 12 85 6 [4,0,1,0,3,0,0,0,5,0,2] [] [] t3765 = true := by
  decide +kernel
def t3764 : CertTree := (.dual 10002 [(278,p 0x5d72d282e890628d1883162882),(278,p 0x5d72d2826890628d1883162882),(277,p 0x5d72d2826890628b1483162882),(556,p 0x5d72d2822890628b14830e1882),(278,p 0x2e4a523cd18c50e1882)] [])
theorem t3764_ok : checkTreeNode 12 85 6 [4,0,1,0,3,0,0,5,0,0,2] [] [] t3764 = true := by
  decide +kernel
def t3763 : CertTree := (.dual 10001 [(189,p 0x5d75cb41c990628f1883162882),(377,p 0x5d75cb41c990628d1883162882),(1038,p 0x5d74c841c78e628b14830e1882),(188,p 0xba6890838f18c50e1882),(283,p 0x16a5084201884)] [])
theorem t3763_ok : checkTreeNode 12 85 6 [4,0,1,0,3,0,5,0,0,0,2] [] [] t3763 = true := by
  decide +kernel
def t3762 : CertTree := (.dual 10000 [(238,p 0x5d75d72ce616728f1c831a3082),(238,p 0x5d75d728e612728f1c831a3082),(476,p 0x5d75d11ce60e728d1883121882),(715,p 0x174d11ce70e1882)] [])
theorem t3762_ok : checkTreeNode 12 85 6 [4,0,1,0,3,5,0,0,0,0,2] [] [] t3762 = true := by
  decide +kernel
def t3761 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t3761_ok : checkTreeNode 12 85 6 [4,0,1,5,3,0,0,0,0,0,2] [] [] t3761 = true := by
  decide +kernel
def t3760 : CertTree := (.dual 10001 [(556,p 0x5d75d344831468c41852082902),(555,p 0x5d74d33c731458a41852082902),(1111,p 0xba689e318c),(2222,p 0xaa689e318c)] [])
theorem t3760_ok : checkTreeNode 12 85 6 [4,5,1,0,3,0,0,0,0,0,2] [] [] t3760 = true := by
  decide +kernel
def t3759 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t3759_ok : checkTreeNode 12 85 6 [4,0,1,0,3,0,0,0,0,0,2] [5] [] t3759 = true := by
  decide +kernel
def t3710 : CertTree := (.branch false t9381 [(1,t9382),(3,t9383),(4,t9384),(5,t9385),(6,t9386),(7,t9387),(8,t9388)])
theorem t3710_ok : checkTreeNode 12 85 6 [4,0,1,0,0,0,0,0,0,2,3] [] [] t3710 = true := by
  dsimp only [t3710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9381_ok,t9382_ok,t9383_ok,t9384_ok,t9385_ok,t9386_ok,t9387_ok,t9388_ok]
  decide +kernel
def t1186 : CertTree := (.dual 10001 [(366,p 0x5d75d120c51a31062cb),(122,p 0x5d74d120c51a31062c9),(366,p 0x5d745120c5162906247),(853,p 0x5d344f1cc51629061c7),(244,p 0x9a279a318a1c7)] [])
theorem t1186_ok : checkTreeNode 12 85 5 [0,0,1,0,3,0,0,0,0,4,2] [] [] t1186 = true := by
  decide +kernel
def t1185 : CertTree := (.dual 10002 [(244,p 0xb96a4975d320c51e31062cb),(61,p 0xb96a4974d11cc51a29062cb),(549,p 0xb96a4974d11cc51a2906249),(61,p 0xb96a4974cf1cc5162906249),(183,p 0xb96a4974cf1cc5162906247),(61,p 0xb96a4934cf1cc5162906247),(670,p 0xb96a4933cf1cc51221061c7)] [])
theorem t1185_ok : checkTreeNode 12 85 5 [0,0,1,0,3,0,0,0,4,0,2] [] [] t1185 = true := by
  decide +kernel
def t1184 : CertTree := (.dual 10003 [(1429,p 0xbae5a504d120c51a29062c7),(1428,p 0x5294143)] [])
theorem t1184_ok : checkTreeNode 12 85 5 [0,0,1,0,3,0,0,4,0,0,2] [] [] t1184 = true := by
  decide +kernel
def t1183 : CertTree := (.dual 10000 [(833,p 0xbaeb96839120c51a31062cb),(834,p 0xbae890838f1cc51221061c7)] [])
theorem t1183_ok : checkTreeNode 12 85 5 [0,0,1,0,3,0,4,0,0,0,2] [] [] t1183 = true := by
  decide +kernel
def t1182 : CertTree := (.dual 10001 [(444,p 0xbaebae51cc24e51e390634d),(223,p 0xbaeba241cc20e51a31062c9),(222,p 0xbaeba241cc1ce51a31062c7),(667,p 0xbae89e39cc1c7)] [])
theorem t1182_ok : checkTreeNode 12 85 5 [0,0,1,0,3,4,0,0,0,0,2] [] [] t1182 = true := by
  decide +kernel
def t1181 : CertTree := (.dual 48 [(2,p 0xbaebae990628731031862cb),(1,p 0x5d75d34473143188249),(2,p 0x5d75d14473143188249),(3,p 0x2eba289e318a1c7),(1,p 0xb52889e318c145),(15,p 0x3)] [])
theorem t1181_ok : checkTreeNode 12 85 5 [0,0,1,4,3,0,0,0,0,0,2] [] [] t1181 = true := by
  decide +kernel
def t1180 : CertTree := (.dual 9999 [(686,p 0xbaebae990628f18830a410b),(98,p 0xbae9a278e628b14830a410b),(98,p 0xbae9a268c628b1083084107),(1275,p 0x174d13cd18c5084207),(588,p 0xba688e7387),(196,p 0x3)] [])
theorem t1180_ok : checkTreeNode 12 85 5 [0,4,1,0,3,0,0,0,0,0,2] [] [] t1180 = true := by
  decide +kernel
def t1179 : CertTree := (.branch false t3759 [(1,t3760),(3,t3761),(5,t3762),(6,t3763),(7,t3764),(8,t3765),(9,t3766)])
theorem t1179_ok : checkTreeNode 12 85 5 [4,0,1,0,3,0,0,0,0,0,2] [] [] t1179 = true := by
  dsimp only [t1179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3759_ok,t3760_ok,t3761_ok,t3762_ok,t3763_ok,t3764_ok,t3765_ok,t3766_ok]
  decide +kernel
def t1178 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e31062cb),(1,p 0x175d74d11cc51a2906249),(2,p 0x175d74511cc51a2106249),(3,p 0x5d74513c631429081c7),(1,p 0x16a5113c63182108145),(15,p 0x3)] [])
theorem t1178_ok : checkTreeNode 12 85 5 [0,0,1,0,3,0,0,0,0,0,2] [4] [] t1178 = true := by
  decide +kernel
def t1168 : CertTree := (.dual 48 [(2,p 0x2eba689e31062cb),(1,p 0x2e9a279a2906249),(2,p 0x2e8a279a2106249),(3,p 0x8a279a29081c7),(1,p 0x89e6962108145),(15,p 0x3)] [])
theorem t1168_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,0,0,4,2,3] [] [] t1168 = true := by
  decide +kernel
def t1167 : CertTree := (.dual 10000 [(444,p 0x5cb4a09a289a31062c9),(889,p 0x5cb4a09a28962906249),(111,p 0x5cb4a08a26962906249),(223,p 0x79a294a1c7),(444,p 0xc6303)] [])
theorem t1167_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,0,4,0,2,3] [] [] t1167 = true := by
  decide +kernel
def t1166 : CertTree := (.dual 10000 [(117,p 0x5d72d072689e39062cb),(430,p 0x5d72d072689e31062cb),(117,p 0x5d72d072289e31062cb),(78,p 0x5d72d07227962906249),(860,p 0x5d121071e69221061c7),(195,p 0x4d121071e59221061c7),(3203,p 0x3)] [])
theorem t1166_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,4,0,0,2,3] [] [] t1166 = true := by
  decide +kernel
def t1165 : CertTree := (.dual 10000 [(769,p 0x5d74c839889a3106249),(385,p 0x5d744839879a2106249),(384,p 0x5d144839879221061c7),(385,p 0x5d13c739869221061c7),(3077,p 0x3)] [])
theorem t1165_ok : checkTreeNode 12 85 5 [0,0,1,0,0,4,0,0,0,2,3] [] [] t1165 = true := by
  decide +kernel
def t1164 : CertTree := (.dual 10000 [(588,p 0x5d75d320c51e31062cb),(294,p 0x5d755120c51a31062cb),(147,p 0x5d144f1cc51629061c7),(368,p 0xba279a318a1c7),(221,p 0x9a279a318a1c7),(3382,p 0x3)] [])
theorem t1164_ok : checkTreeNode 12 85 5 [0,0,1,0,4,0,0,0,0,2,3] [] [] t1164 = true := by
  decide +kernel
def t1163 : CertTree := (.conflictDup 2 4 9 11)
theorem t1163_ok : checkTreeNode 12 85 5 [0,0,1,4,0,0,0,0,0,2,3] [] [] t1163 = true := by
  decide +kernel
def t1162 : CertTree := (.conflictDup 1 3 9 11)
theorem t1162_ok : checkTreeNode 12 85 5 [0,4,1,0,0,0,0,0,0,2,3] [] [] t1162 = true := by
  decide +kernel
def t1161 : CertTree := (.advance 9 11 t3710)
theorem t1161_ok : checkTreeNode 12 85 5 [4,0,1,0,0,0,0,0,0,2,3] [] [] t1161 = true := by
  dsimp only [t1161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3710_ok]
  decide +kernel
def t1160 : CertTree := (.dual 48 [(2,p 0xbaeba689e31062cb),(1,p 0xbae9a279a2906249),(2,p 0xbae8a279a2106249),(3,p 0x2e8a279a29081c7),(1,p 0x89e6962108145),(15,p 0x3)] [])
theorem t1160_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,0,0,0,2,3] [4] [] t1160 = true := by
  decide +kernel
def t265 : CertTree := (.branch false t1178 [(0,t1179),(1,t1180),(3,t1181),(5,t1182),(6,t1183),(7,t1184),(8,t1185),(9,t1186)])
theorem t265_ok : checkTreeNode 12 85 4 [0,0,1,0,3,0,0,0,0,0,2] [] [] t265 = true := by
  dsimp only [t265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1178_ok,t1179_ok,t1180_ok,t1181_ok,t1182_ok,t1183_ok,t1184_ok,t1185_ok,t1186_ok]
  decide +kernel
def t264 : CertTree := (.dual 48 [(2,p 0x175d75d344729031462cb),(1,p 0x175d74d13c62902946249),(2,p 0xbaeba289e3148249),(3,p 0xbae8a279a29481c7),(1,p 0x2d4a2279a294a145),(15,p 0x3)] [])
theorem t264_ok : checkTreeNode 12 85 4 [0,0,1,3,0,0,0,0,0,0,2] [] [] t264 = true := by
  decide +kernel
def t263 : CertTree := (.dual 10002 [(357,p 0x175d74d13cd14830a4109),(357,p 0x175d74d13cd1483084109),(357,p 0x175d34d13cb1483084109),(358,p 0x175d34d13c91083084109),(1071,p 0x2e9a279a6884207),(357,p 0x174d11ce70a5287)] [])
theorem t263_ok : checkTreeNode 12 85 4 [0,3,1,0,0,0,0,0,0,0,2] [] [] t263 = true := by
  decide +kernel
def t261 : CertTree := (.dual 48 [(2,p 0x2ebaeba689e31062cb),(1,p 0x2ebae9a279a2906249),(2,p 0x2ebae8a279a2106249),(3,p 0xbae8a279a29081c7),(1,p 0xb52889e6962108145),(15,p 0x3)] [])
theorem t261_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,0,0,0,0,2] [3] [] t261 = true := by
  decide +kernel
def t260 : CertTree := (.branch false t1160 [(0,t1161),(1,t1162),(3,t1163),(4,t1164),(5,t1165),(6,t1166),(7,t1167),(8,t1168)])
theorem t260_ok : checkTreeNode 12 85 4 [0,0,1,0,0,0,0,0,0,2,3] [] [] t260 = true := by
  dsimp only [t260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1160_ok,t1161_ok,t1162_ok,t1163_ok,t1164_ok,t1165_ok,t1166_ok,t1167_ok,t1168_ok]
  decide +kernel
end Pure12L85
