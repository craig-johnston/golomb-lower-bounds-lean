import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t165767 : CertTree := (.conflictDup 1 3 8 10)
theorem t165767_ok : checkTreeNode 12 85 13 [1,9,5,0,7,0,3,8,12,2,4] [] [] t165767 = true := by
  decide +kernel
def t165766 : CertTree := (.conflictDup 0 3 5 7)
theorem t165766_ok : checkTreeNode 12 85 13 [1,9,5,0,7,12,3,8,0,2,4] [] [] t165766 = true := by
  decide +kernel
def t165765 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t165765_ok : checkTreeNode 12 85 13 [1,9,5,12,7,0,3,8,0,2,4] [] [] t165765 = true := by
  decide +kernel
def t165764 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165764_ok : checkTreeNode 12 85 13 [1,9,5,0,7,0,3,8,0,2,4] [12] [] t165764 = true := by
  decide +kernel
def t129340 : CertTree := (.conflictDup 3 5 7 9)
theorem t129340_ok : checkTreeNode 12 85 12 [1,0,5,10,8,0,3,11,7,2,4] [] [] t129340 = true := by
  decide +kernel
def t129339 : CertTree := (.dual 16 [(1,p 0x2e5a0e2506162882),(2,p 0x1321070e1882)] [])
theorem t129339_ok : checkTreeNode 12 85 12 [1,0,5,10,8,11,3,0,7,2,4] [] [] t129339 = true := by
  decide +kernel
def t129338 : CertTree := (.dual 10003 [(667,p 0x2e5a0e4473143188),(2000,p 0x1121071e318a)] [])
theorem t129338_ok : checkTreeNode 12 85 12 [1,11,5,10,8,0,3,0,7,2,4] [] [] t129338 = true := by
  decide +kernel
def t129337 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t129337_ok : checkTreeNode 12 85 12 [1,0,5,10,8,0,3,0,7,2,4] [11] [] t129337 = true := by
  decide +kernel
def t129336 : CertTree := (.branch false t165764 [(3,t165765),(5,t165766),(8,t165767)])
theorem t129336_ok : checkTreeNode 12 85 12 [1,9,5,0,7,0,3,8,0,2,4] [] [] t129336 = true := by
  dsimp only [t129336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165764_ok,t165765_ok,t165766_ok,t165767_ok]
  decide +kernel
def t91821 : CertTree := (.conflictDup 6 8 8 11)
theorem t91821_ok : checkTreeNode 12 85 11 [1,0,5,0,0,8,3,10,7,2,4] [] [] t91821 = true := by
  decide +kernel
def t91820 : CertTree := (.dual 10002 [(625,p 0x2e5a0e2d0610828f1c83162882),(938,p 0x890838910830e1882),(625,p 0x10840a1082)] [])
theorem t91820_ok : checkTreeNode 12 85 11 [1,0,5,0,10,8,3,0,7,2,4] [] [] t91820 = true := by
  decide +kernel
def t91819 : CertTree := (.dual 9998 [(833,p 0x2e5a0e25061e39481ca3122082),(1667,p 0x421014a50a1082),(833,p 0x14a50a1082)] [])
theorem t91819_ok : checkTreeNode 12 85 11 [1,0,5,10,0,8,3,0,7,2,4] [] [] t91819 = true := by
  decide +kernel
def t91818 : CertTree := (.conflictDup 0 2 5 7)
theorem t91818_ok : checkTreeNode 12 85 11 [1,10,5,0,0,8,3,0,7,2,4] [] [] t91818 = true := by
  decide +kernel
def t91817 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t91817_ok : checkTreeNode 12 85 11 [1,0,5,0,0,8,3,0,7,2,4] [10] [] t91817 = true := by
  decide +kernel
def t91816 : CertTree := (.conflictDup 6 8 8 11)
theorem t91816_ok : checkTreeNode 12 85 11 [1,0,5,0,8,0,3,10,7,2,4] [] [] t91816 = true := by
  decide +kernel
def t91815 : CertTree := (.conflictDup 5 7 8 11)
theorem t91815_ok : checkTreeNode 12 85 11 [1,0,5,0,8,10,3,0,7,2,4] [] [] t91815 = true := by
  decide +kernel
def t91814 : CertTree := (.branch false t129337 [(1,t129338),(5,t129339),(7,t129340)])
theorem t91814_ok : checkTreeNode 12 85 11 [1,0,5,10,8,0,3,0,7,2,4] [] [] t91814 = true := by
  dsimp only [t91814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129337_ok,t129338_ok,t129339_ok,t129340_ok]
  decide +kernel
def t91813 : CertTree := (.dual 5000 [(263,p 0x2e5a0e44731458a41842082102),(1053,p 0x890838f18c5162106),(263,p 0x89083873182108)] [])
theorem t91813_ok : checkTreeNode 12 85 11 [1,10,5,0,8,0,3,0,7,2,4] [] [] t91813 = true := by
  decide +kernel
def t91812 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t91812_ok : checkTreeNode 12 85 11 [1,0,5,0,8,0,3,0,7,2,4] [10] [] t91812 = true := by
  decide +kernel
def t91811 : CertTree := (.conflictDup 4 6 8 11)
theorem t91811_ok : checkTreeNode 12 85 11 [1,0,5,0,7,9,3,8,10,2,4] [] [] t91811 = true := by
  decide +kernel
def t91810 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t91810_ok : checkTreeNode 12 85 11 [1,0,5,10,7,9,3,8,0,2,4] [] [] t91810 = true := by
  decide +kernel
def t91809 : CertTree := (.conflictDup 0 2 6 8)
theorem t91809_ok : checkTreeNode 12 85 11 [1,10,5,0,7,9,3,8,0,2,4] [] [] t91809 = true := by
  decide +kernel
def t91808 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91808_ok : checkTreeNode 12 85 11 [1,0,5,0,7,9,3,8,0,2,4] [10] [] t91808 = true := by
  decide +kernel
def t91807 : CertTree := (.advance 6 8 t129336)
theorem t91807_ok : checkTreeNode 12 85 11 [1,9,5,0,7,0,3,8,0,2,4] [] [] t91807 = true := by
  dsimp only [t91807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129336_ok]
  decide +kernel
def t91806 : CertTree := (.dual 4 [(1,p 0x22420e1cc6162106),(1,p 0x89083873182108)] [])
theorem t91806_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,3,0,10,2,4] [] [] t91806 = true := by
  decide +kernel
def t91805 : CertTree := (.conflictDup 1 3 6 8)
theorem t91805_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,3,10,0,2,4] [] [] t91805 = true := by
  decide +kernel
def t91804 : CertTree := (.conflictDup 1 3 5 7)
theorem t91804_ok : checkTreeNode 12 85 11 [1,8,5,0,7,10,3,0,0,2,4] [] [] t91804 = true := by
  decide +kernel
def t91803 : CertTree := (.dual 9999 [(833,p 0x175cb41c89062873103186),(834,p 0x5d121071e318a)] [])
theorem t91803_ok : checkTreeNode 12 85 11 [1,8,5,10,7,0,3,0,0,2,4] [] [] t91803 = true := by
  decide +kernel
def t91802 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91802_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,3,0,0,2,4] [10] [] t91802 = true := by
  decide +kernel
def t55404 : CertTree := (.branch false t91817 [(1,t91818),(3,t91819),(4,t91820),(7,t91821)])
theorem t55404_ok : checkTreeNode 12 85 10 [1,0,5,0,0,8,3,0,7,2,4] [] [] t55404 = true := by
  dsimp only [t55404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91817_ok,t91818_ok,t91819_ok,t91820_ok,t91821_ok]
  decide +kernel
def t55403 : CertTree := (.branch false t91812 [(1,t91813),(3,t91814),(5,t91815),(7,t91816)])
theorem t55403_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,3,0,7,2,4] [] [] t55403 = true := by
  dsimp only [t55403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91812_ok,t91813_ok,t91814_ok,t91815_ok,t91816_ok]
  decide +kernel
def t55402 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55402_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,3,7,9,2,4] [] [] t55402 = true := by
  decide +kernel
def t55401 : CertTree := (.dual 9998 [(714,p 0x5cb4a05a4e2d261492911c83162882),(715,p 0x10840a1082),(1428,p 0xa1082)] [])
theorem t55401_ok : checkTreeNode 12 85 10 [1,0,5,0,8,9,3,7,0,2,4] [] [] t55401 = true := by
  decide +kernel
def t55400 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55400_ok : checkTreeNode 12 85 10 [1,0,5,9,8,0,3,7,0,2,4] [] [] t55400 = true := by
  decide +kernel
def t55399 : CertTree := (.conflictDup 0 2 6 8)
theorem t55399_ok : checkTreeNode 12 85 10 [1,9,5,0,8,0,3,7,0,2,4] [] [] t55399 = true := by
  decide +kernel
def t55398 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55398_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,3,7,0,2,4] [9] [] t55398 = true := by
  decide +kernel
def t55397 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55397_ok : checkTreeNode 12 85 10 [1,0,5,8,0,0,3,7,9,2,4] [] [] t55397 = true := by
  decide +kernel
def t55396 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t55396_ok : checkTreeNode 12 85 10 [1,0,5,8,0,9,3,7,0,2,4] [] [] t55396 = true := by
  decide +kernel
def t55395 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55395_ok : checkTreeNode 12 85 10 [1,0,5,8,9,0,3,7,0,2,4] [] [] t55395 = true := by
  decide +kernel
def t55394 : CertTree := (.conflictDup 0 2 6 8)
theorem t55394_ok : checkTreeNode 12 85 10 [1,9,5,8,0,0,3,7,0,2,4] [] [] t55394 = true := by
  decide +kernel
def t55393 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55393_ok : checkTreeNode 12 85 10 [1,0,5,8,0,0,3,7,0,2,4] [9] [] t55393 = true := by
  decide +kernel
def t55392 : CertTree := (.dual 9998 [(833,p 0x2e5a0e29061e39481ca3122082),(834,p 0x421014a50a1082),(1666,p 0x14a50a1082)] [])
theorem t55392_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,3,0,9,2,4] [] [] t55392 = true := by
  decide +kernel
def t55391 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t55391_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,3,9,0,2,4] [] [] t55391 = true := by
  decide +kernel
def t55390 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55390_ok : checkTreeNode 12 85 10 [1,0,5,8,9,7,3,0,0,2,4] [] [] t55390 = true := by
  decide +kernel
def t55389 : CertTree := (.conflictDup 0 2 5 7)
theorem t55389_ok : checkTreeNode 12 85 10 [1,9,5,8,0,7,3,0,0,2,4] [] [] t55389 = true := by
  decide +kernel
def t55388 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55388_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,3,0,0,2,4] [9] [] t55388 = true := by
  decide +kernel
def t55387 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55387_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,9,8,2,4] [] [] t55387 = true := by
  decide +kernel
def t55386 : CertTree := (.dual 10004 [(556,p 0x2e5a0e2d0610828f1c83162882),(555,p 0x890838b10830e1882),(833,p 0x890838910830e1882)] [])
theorem t55386_ok : checkTreeNode 12 85 10 [1,0,5,0,7,9,3,0,8,2,4] [] [] t55386 = true := by
  decide +kernel
def t55385 : CertTree := (.conflictDup 2 4 8 11)
theorem t55385_ok : checkTreeNode 12 85 10 [1,0,5,9,7,0,3,0,8,2,4] [] [] t55385 = true := by
  decide +kernel
def t55384 : CertTree := (.conflictDup 1 3 8 11)
theorem t55384_ok : checkTreeNode 12 85 10 [1,9,5,0,7,0,3,0,8,2,4] [] [] t55384 = true := by
  decide +kernel
def t55383 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t55383_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,0,8,2,4] [9] [] t55383 = true := by
  decide +kernel
def t55382 : CertTree := (.conflictDup 6 8 8 10)
theorem t55382_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,8,9,2,4] [] [] t55382 = true := by
  decide +kernel
def t55381 : CertTree := (.branch false t91808 [(1,t91809),(3,t91810),(8,t91811)])
theorem t55381_ok : checkTreeNode 12 85 10 [1,0,5,0,7,9,3,8,0,2,4] [] [] t55381 = true := by
  dsimp only [t55381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91808_ok,t91809_ok,t91810_ok,t91811_ok]
  decide +kernel
def t55380 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55380_ok : checkTreeNode 12 85 10 [1,0,5,9,7,0,3,8,0,2,4] [] [] t55380 = true := by
  decide +kernel
def t55379 : CertTree := (.advance 0 2 t91807)
theorem t55379_ok : checkTreeNode 12 85 10 [1,9,5,0,7,0,3,8,0,2,4] [] [] t55379 = true := by
  dsimp only [t55379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91807_ok]
  decide +kernel
def t55378 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55378_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,8,0,2,4] [9] [] t55378 = true := by
  decide +kernel
def t55377 : CertTree := (.conflictDup 4 6 8 11)
theorem t55377_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,3,0,9,2,4] [] [] t55377 = true := by
  decide +kernel
def t55376 : CertTree := (.dual 10002 [(417,p 0x2e5a502d2716930f1c83162882),(1666,p 0x16948b10830e1882)] [])
theorem t55376_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,3,9,0,2,4] [] [] t55376 = true := by
  decide +kernel
def t55375 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55375_ok : checkTreeNode 12 85 10 [1,0,5,9,7,8,3,0,0,2,4] [] [] t55375 = true := by
  decide +kernel
def t55374 : CertTree := (.conflictDup 0 3 4 6)
theorem t55374_ok : checkTreeNode 12 85 10 [1,9,5,0,7,8,3,0,0,2,4] [] [] t55374 = true := by
  decide +kernel
def t55373 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55373_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,3,0,0,2,4] [9] [] t55373 = true := by
  decide +kernel
def t55372 : CertTree := (.branch false t91802 [(3,t91803),(5,t91804),(7,t91805),(8,t91806)])
theorem t55372_ok : checkTreeNode 12 85 10 [1,8,5,0,7,0,3,0,0,2,4] [] [] t55372 = true := by
  dsimp only [t55372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91802_ok,t91803_ok,t91804_ok,t91805_ok,t91806_ok]
  decide +kernel
def t55371 : CertTree := (.conflictDup 6 8 8 10)
theorem t55371_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,3,8,9,2,4] [] [] t55371 = true := by
  decide +kernel
def t55370 : CertTree := (.conflictDup 2 4 5 7)
theorem t55370_ok : checkTreeNode 12 85 10 [1,0,5,7,0,9,3,8,0,2,4] [] [] t55370 = true := by
  decide +kernel
def t55369 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55369_ok : checkTreeNode 12 85 10 [1,0,5,7,9,0,3,8,0,2,4] [] [] t55369 = true := by
  decide +kernel
def t55368 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t55368_ok : checkTreeNode 12 85 10 [1,9,5,7,0,0,3,8,0,2,4] [] [] t55368 = true := by
  decide +kernel
def t55367 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55367_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,3,8,0,2,4] [9] [] t55367 = true := by
  decide +kernel
def t55366 : CertTree := (.conflictDup 5 7 8 10)
theorem t55366_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,3,0,9,2,4] [] [] t55366 = true := by
  decide +kernel
def t55365 : CertTree := (.conflictDup 2 4 6 8)
theorem t55365_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,3,9,0,2,4] [] [] t55365 = true := by
  decide +kernel
def t55364 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55364_ok : checkTreeNode 12 85 10 [1,0,5,7,9,8,3,0,0,2,4] [] [] t55364 = true := by
  decide +kernel
def t55363 : CertTree := (.dual 3 [(1,p 0xba2420e21061a2948)] [])
theorem t55363_ok : checkTreeNode 12 85 10 [1,9,5,7,0,8,3,0,0,2,4] [] [] t55363 = true := by
  decide +kernel
def t55362 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55362_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,3,0,0,2,4] [9] [] t55362 = true := by
  decide +kernel
def t29629 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29629_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,8,7,2,4] [] [] t29629 = true := by
  decide +kernel
def t29628 : CertTree := (.advance 8 10 t55404)
theorem t29628_ok : checkTreeNode 12 85 9 [1,0,5,0,0,8,3,0,7,2,4] [] [] t29628 = true := by
  dsimp only [t29628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55404_ok]
  decide +kernel
def t29627 : CertTree := (.advance 8 10 t55403)
theorem t29627_ok : checkTreeNode 12 85 9 [1,0,5,0,8,0,3,0,7,2,4] [] [] t29627 = true := by
  dsimp only [t29627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55403_ok]
  decide +kernel
def t29626 : CertTree := (.conflictDup 2 4 8 11)
theorem t29626_ok : checkTreeNode 12 85 9 [1,0,5,8,0,0,3,0,7,2,4] [] [] t29626 = true := by
  decide +kernel
def t29625 : CertTree := (.conflictDup 1 3 8 11)
theorem t29625_ok : checkTreeNode 12 85 9 [1,8,5,0,0,0,3,0,7,2,4] [] [] t29625 = true := by
  decide +kernel
def t29624 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t29624_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,0,7,2,4] [8] [] t29624 = true := by
  decide +kernel
def t29623 : CertTree := (.conflictDup 6 8 8 10)
theorem t29623_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,7,8,2,4] [] [] t29623 = true := by
  decide +kernel
def t29622 : CertTree := (.dual 10000 [(455,p 0xb96940b49c524c44f1883122082),(454,p 0xb96940b49c524c44f1483122082),(2273,p 0xb10840a1082)] [])
theorem t29622_ok : checkTreeNode 12 85 9 [1,0,5,0,0,8,3,7,0,2,4] [] [] t29622 = true := by
  decide +kernel
def t29621 : CertTree := (.branch false t55398 [(1,t55399),(3,t55400),(5,t55401),(8,t55402)])
theorem t29621_ok : checkTreeNode 12 85 9 [1,0,5,0,8,0,3,7,0,2,4] [] [] t29621 = true := by
  dsimp only [t29621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55398_ok,t55399_ok,t55400_ok,t55401_ok,t55402_ok]
  decide +kernel
def t29620 : CertTree := (.branch false t55393 [(1,t55394),(4,t55395),(5,t55396),(8,t55397)])
theorem t29620_ok : checkTreeNode 12 85 9 [1,0,5,8,0,0,3,7,0,2,4] [] [] t29620 = true := by
  dsimp only [t29620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55393_ok,t55394_ok,t55395_ok,t55396_ok,t55397_ok]
  decide +kernel
def t29619 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a258a41842082102),(3,p 0x6962108)] [])
theorem t29619_ok : checkTreeNode 12 85 9 [1,8,5,0,0,0,3,7,0,2,4] [] [] t29619 = true := by
  decide +kernel
def t29618 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29618_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,3,7,0,2,4] [8] [] t29618 = true := by
  decide +kernel
def t29617 : CertTree := (.conflictDup 5 7 8 10)
theorem t29617_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,3,0,8,2,4] [] [] t29617 = true := by
  decide +kernel
def t29616 : CertTree := (.dual 10001 [(417,p 0xb96940b49c5a4c4511c83162882),(208,p 0xb96940b49c524c44f1883122082),(1354,p 0x525234910830e1882)] [])
theorem t29616_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,3,8,0,2,4] [] [] t29616 = true := by
  decide +kernel
def t29615 : CertTree := (.dual 10003 [(139,p 0xbae5a0e2d0614828f1c83162882),(278,p 0xbae5a0e290610828f1c83162882),(1250,p 0x5d1210710830b10830e1882),(416,p 0x2e890838b10830e1882)] [])
theorem t29615_ok : checkTreeNode 12 85 9 [1,0,5,0,8,7,3,0,0,2,4] [] [] t29615 = true := by
  decide +kernel
def t29614 : CertTree := (.branch false t55388 [(1,t55389),(4,t55390),(7,t55391),(8,t55392)])
theorem t29614_ok : checkTreeNode 12 85 9 [1,0,5,8,0,7,3,0,0,2,4] [] [] t29614 = true := by
  dsimp only [t29614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55388_ok,t55389_ok,t55390_ok,t55391_ok,t55392_ok]
  decide +kernel
def t29613 : CertTree := (.dual 10000 [(3333,p 0x1744841c6922106),(3334,p 0x2108162108)] [])
theorem t29613_ok : checkTreeNode 12 85 9 [1,8,5,0,0,7,3,0,0,2,4] [] [] t29613 = true := by
  decide +kernel
def t29612 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t29612_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,3,0,0,2,4] [8] [] t29612 = true := by
  decide +kernel
def t29611 : CertTree := (.branch false t55383 [(1,t55384),(3,t55385),(5,t55386),(7,t55387)])
theorem t29611_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,3,0,8,2,4] [] [] t29611 = true := by
  dsimp only [t29611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55383_ok,t55384_ok,t55385_ok,t55386_ok,t55387_ok]
  decide +kernel
def t29610 : CertTree := (.branch false t55378 [(1,t55379),(3,t55380),(5,t55381),(8,t55382)])
theorem t29610_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,3,8,0,2,4] [] [] t29610 = true := by
  dsimp only [t29610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55378_ok,t55379_ok,t55380_ok,t55381_ok,t55382_ok]
  decide +kernel
def t29609 : CertTree := (.branch false t55373 [(1,t55374),(3,t55375),(7,t55376),(8,t55377)])
theorem t29609_ok : checkTreeNode 12 85 9 [1,0,5,0,7,8,3,0,0,2,4] [] [] t29609 = true := by
  dsimp only [t29609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55373_ok,t55374_ok,t55375_ok,t55376_ok,t55377_ok]
  decide +kernel
def t29608 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29608_ok : checkTreeNode 12 85 9 [1,0,5,8,7,0,3,0,0,2,4] [] [] t29608 = true := by
  decide +kernel
def t29607 : CertTree := (.advance 0 2 t55372)
theorem t29607_ok : checkTreeNode 12 85 9 [1,8,5,0,7,0,3,0,0,2,4] [] [] t29607 = true := by
  dsimp only [t29607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55372_ok]
  decide +kernel
def t29606 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29606_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,3,0,0,2,4] [8] [] t29606 = true := by
  decide +kernel
def t29605 : CertTree := (.dual 10000 [(294,p 0x5cb41c99e39481ca3162882),(588,p 0x5cb41c89e394818a3122082),(883,p 0x22420e3cb14a40e1882),(294,p 0xf14a50a1082)] [])
theorem t29605_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,3,0,8,2,4] [] [] t29605 = true := by
  decide +kernel
def t29604 : CertTree := (.branch false t55367 [(1,t55368),(4,t55369),(5,t55370),(8,t55371)])
theorem t29604_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,3,8,0,2,4] [] [] t29604 = true := by
  dsimp only [t29604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55367_ok,t55368_ok,t55369_ok,t55370_ok,t55371_ok]
  decide +kernel
def t29603 : CertTree := (.branch false t55362 [(1,t55363),(4,t55364),(7,t55365),(8,t55366)])
theorem t29603_ok : checkTreeNode 12 85 9 [1,0,5,7,0,8,3,0,0,2,4] [] [] t29603 = true := by
  dsimp only [t29603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55362_ok,t55363_ok,t55364_ok,t55365_ok,t55366_ok]
  decide +kernel
def t29602 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29602_ok : checkTreeNode 12 85 9 [1,0,5,7,8,0,3,0,0,2,4] [] [] t29602 = true := by
  decide +kernel
def t29601 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t29601_ok : checkTreeNode 12 85 9 [1,8,5,7,0,0,3,0,0,2,4] [] [] t29601 = true := by
  decide +kernel
def t29600 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t29600_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,3,0,0,2,4] [8] [] t29600 = true := by
  decide +kernel
def t15093 : CertTree := (.branch false t29624 [(1,t29625),(3,t29626),(4,t29627),(5,t29628),(7,t29629)])
theorem t15093_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,0,7,2,4] [] [] t15093 = true := by
  dsimp only [t15093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29624_ok,t29625_ok,t29626_ok,t29627_ok,t29628_ok,t29629_ok]
  decide +kernel
def t15092 : CertTree := (.branch false t29618 [(1,t29619),(3,t29620),(4,t29621),(5,t29622),(8,t29623)])
theorem t15092_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,7,0,2,4] [] [] t15092 = true := by
  dsimp only [t15092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29618_ok,t29619_ok,t29620_ok,t29621_ok,t29622_ok,t29623_ok]
  decide +kernel
def t15091 : CertTree := (.branch false t29612 [(1,t29613),(3,t29614),(4,t29615),(7,t29616),(8,t29617)])
theorem t15091_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,3,0,0,2,4] [] [] t15091 = true := by
  dsimp only [t15091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29612_ok,t29613_ok,t29614_ok,t29615_ok,t29616_ok,t29617_ok]
  decide +kernel
def t15090 : CertTree := (.branch false t29606 [(1,t29607),(3,t29608),(5,t29609),(7,t29610),(8,t29611)])
theorem t15090_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,3,0,0,2,4] [] [] t15090 = true := by
  dsimp only [t15090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29606_ok,t29607_ok,t29608_ok,t29609_ok,t29610_ok,t29611_ok]
  decide +kernel
def t15089 : CertTree := (.branch false t29600 [(1,t29601),(4,t29602),(5,t29603),(7,t29604),(8,t29605)])
theorem t15089_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,3,0,0,2,4] [] [] t15089 = true := by
  dsimp only [t15089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29600_ok,t29601_ok,t29602_ok,t29603_ok,t29604_ok,t29605_ok]
  decide +kernel
def t15088 : CertTree := (.dual 2 [(1,p 0x55121071e5922106),(1,p 0x294a)] [])
theorem t15088_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,3,0,0,2,4] [] [] t15088 = true := by
  decide +kernel
def t15087 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t15087_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,0,0,2,4] [7] [] t15087 = true := by
  decide +kernel
def t7101 : CertTree := (.branch false t15087 [(1,t15088),(3,t15089),(4,t15090),(5,t15091),(7,t15092),(8,t15093)])
theorem t7101_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,0,0,2,4] [] [] t7101 = true := by
  dsimp only [t7101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15087_ok,t15088_ok,t15089_ok,t15090_ok,t15091_ok,t15092_ok,t15093_ok]
  decide +kernel
def t2778 : CertTree := (.advance 9 11 t7101)
theorem t2778_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,3,0,0,2,4] [] [] t2778 = true := by
  dsimp only [t2778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7101_ok]
  decide +kernel
end Pure12L85
