import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210265 : CertTree := (.conflictDup 3 6 7 11)
theorem t210265_ok : checkTreeNode 12 85 17 [1,7,11,12,2,15,5,16,4,6,3] [] [] t210265 = true := by
  decide +kernel
def t210264 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210264_ok : checkTreeNode 12 85 17 [1,7,11,12,2,15,5,0,4,6,3] [16] [] t210264 = true := by
  decide +kernel
def t208452 : CertTree := (.conflictDup 5 7 7 9)
theorem t208452_ok : checkTreeNode 12 85 16 [1,8,5,0,2,10,11,6,15,4,3] [] [] t208452 = true := by
  decide +kernel
def t208451 : CertTree := (.conflictDup 3 5 6 8)
theorem t208451_ok : checkTreeNode 12 85 16 [1,8,5,15,2,10,11,6,0,4,3] [] [] t208451 = true := by
  decide +kernel
def t208450 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208450_ok : checkTreeNode 12 85 16 [1,8,5,0,2,10,11,6,0,4,3] [15] [] t208450 = true := by
  decide +kernel
def t208437 : CertTree := (.conflictDup 2 5 7 10)
theorem t208437_ok : checkTreeNode 12 85 16 [1,7,11,12,2,0,5,15,4,6,3] [] [] t208437 = true := by
  decide +kernel
def t208436 : CertTree := (.branch false t210264 [(7,t210265)])
theorem t208436_ok : checkTreeNode 12 85 16 [1,7,11,12,2,15,5,0,4,6,3] [] [] t208436 = true := by
  dsimp only [t208436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210264_ok,t210265_ok]
  decide +kernel
def t208435 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t208435_ok : checkTreeNode 12 85 16 [1,7,11,12,2,0,5,0,4,6,3] [15] [] t208435 = true := by
  decide +kernel
def t202314 : CertTree := (.branch false t208450 [(3,t208451),(8,t208452)])
theorem t202314_ok : checkTreeNode 12 85 15 [1,8,5,0,2,10,11,6,0,4,3] [] [] t202314 = true := by
  dsimp only [t202314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208450_ok,t208451_ok,t208452_ok]
  decide +kernel
def t202266 : CertTree := (.branch false t208435 [(5,t208436),(7,t208437)])
theorem t202266_ok : checkTreeNode 12 85 15 [1,7,11,12,2,0,5,0,4,6,3] [] [] t202266 = true := by
  dsimp only [t202266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208435_ok,t208436_ok,t208437_ok]
  decide +kernel
def t188394 : CertTree := (.advance 0 3 t202314)
theorem t188394_ok : checkTreeNode 12 85 14 [1,8,5,0,2,10,11,6,0,4,3] [] [] t188394 = true := by
  dsimp only [t188394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202314_ok]
  decide +kernel
def t188393 : CertTree := (.conflictDup 4 7 8 11)
theorem t188393_ok : checkTreeNode 12 85 14 [1,10,5,0,2,6,12,9,13,4,3] [] [] t188393 = true := by
  decide +kernel
def t188392 : CertTree := (.conflictDup 3 6 6 8)
theorem t188392_ok : checkTreeNode 12 85 14 [1,10,5,13,2,6,12,9,0,4,3] [] [] t188392 = true := by
  decide +kernel
def t188391 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188391_ok : checkTreeNode 12 85 14 [1,10,5,0,2,6,12,9,0,4,3] [13] [] t188391 = true := by
  decide +kernel
def t188390 : CertTree := (.conflictDup 5 7 8 11)
theorem t188390_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,13,11,12,4,3] [] [] t188390 = true := by
  decide +kernel
def t188389 : CertTree := (.conflictDup 0 5 7 11)
theorem t188389_ok : checkTreeNode 12 85 14 [1,9,5,13,2,6,0,11,12,4,3] [] [] t188389 = true := by
  decide +kernel
def t188388 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188388_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,0,11,12,4,3] [13] [] t188388 = true := by
  decide +kernel
def t188387 : CertTree := (.conflictDup 4 7 8 11)
theorem t188387_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,12,11,13,4,3] [] [] t188387 = true := by
  decide +kernel
def t188386 : CertTree := (.conflictDup 1 5 5 8)
theorem t188386_ok : checkTreeNode 12 85 14 [1,9,5,13,2,6,12,11,0,4,3] [] [] t188386 = true := by
  decide +kernel
def t188385 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188385_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,12,11,0,4,3] [13] [] t188385 = true := by
  decide +kernel
def t188384 : CertTree := (.conflictDup 5 7 8 10)
theorem t188384_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,11,12,13,4,3] [] [] t188384 = true := by
  decide +kernel
def t188383 : CertTree := (.conflictDup 1 5 5 8)
theorem t188383_ok : checkTreeNode 12 85 14 [1,9,5,13,2,6,11,12,0,4,3] [] [] t188383 = true := by
  decide +kernel
def t188382 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188382_ok : checkTreeNode 12 85 14 [1,9,5,0,2,6,11,12,0,4,3] [13] [] t188382 = true := by
  decide +kernel
def t188253 : CertTree := (.advance 3 5 t202266)
theorem t188253_ok : checkTreeNode 12 85 14 [1,7,11,12,2,0,5,0,4,6,3] [] [] t188253 = true := by
  dsimp only [t188253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202266_ok]
  decide +kernel
def t161299 : CertTree := (.advance 1 3 t188394)
theorem t161299_ok : checkTreeNode 12 85 13 [1,8,5,0,2,10,11,6,0,4,3] [] [] t161299 = true := by
  dsimp only [t161299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188394_ok]
  decide +kernel
def t161298 : CertTree := (.conflictDup 5 7 8 11)
theorem t161298_ok : checkTreeNode 12 85 13 [1,8,5,0,2,12,6,10,11,4,3] [] [] t161298 = true := by
  decide +kernel
def t161297 : CertTree := (.conflictDup 0 5 7 11)
theorem t161297_ok : checkTreeNode 12 85 13 [1,8,5,12,2,0,6,10,11,4,3] [] [] t161297 = true := by
  decide +kernel
def t161296 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t161296_ok : checkTreeNode 12 85 13 [1,8,5,0,2,0,6,10,11,4,3] [12] [] t161296 = true := by
  decide +kernel
def t161295 : CertTree := (.conflictDup 0 3 8 10)
theorem t161295_ok : checkTreeNode 12 85 13 [1,10,5,0,2,6,0,9,12,4,3] [] [] t161295 = true := by
  decide +kernel
def t161294 : CertTree := (.branch false t188391 [(3,t188392),(8,t188393)])
theorem t161294_ok : checkTreeNode 12 85 13 [1,10,5,0,2,6,12,9,0,4,3] [] [] t161294 = true := by
  dsimp only [t161294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188391_ok,t188392_ok,t188393_ok]
  decide +kernel
def t161293 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161293_ok : checkTreeNode 12 85 13 [1,10,5,12,2,6,0,9,0,4,3] [] [] t161293 = true := by
  decide +kernel
def t161292 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161292_ok : checkTreeNode 12 85 13 [1,10,5,0,2,6,0,9,0,4,3] [12] [] t161292 = true := by
  decide +kernel
def t161291 : CertTree := (.branch false t188388 [(3,t188389),(6,t188390)])
theorem t161291_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,0,11,12,4,3] [] [] t161291 = true := by
  dsimp only [t161291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188388_ok,t188389_ok,t188390_ok]
  decide +kernel
def t161290 : CertTree := (.branch false t188385 [(3,t188386),(8,t188387)])
theorem t161290_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,12,11,0,4,3] [] [] t161290 = true := by
  dsimp only [t161290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188385_ok,t188386_ok,t188387_ok]
  decide +kernel
def t161289 : CertTree := (.conflictDup 1 3 3 5)
theorem t161289_ok : checkTreeNode 12 85 13 [1,9,5,12,2,6,0,11,0,4,3] [] [] t161289 = true := by
  decide +kernel
def t161288 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161288_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,0,11,0,4,3] [12] [] t161288 = true := by
  decide +kernel
def t161287 : CertTree := (.conflictDup 4 7 8 11)
theorem t161287_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,11,0,12,4,3] [] [] t161287 = true := by
  decide +kernel
def t161286 : CertTree := (.branch false t188382 [(3,t188383),(8,t188384)])
theorem t161286_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,11,12,0,4,3] [] [] t161286 = true := by
  dsimp only [t161286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188382_ok,t188383_ok,t188384_ok]
  decide +kernel
def t161285 : CertTree := (.conflictDup 2 4 5 7)
theorem t161285_ok : checkTreeNode 12 85 13 [1,9,5,12,2,6,11,0,0,4,3] [] [] t161285 = true := by
  decide +kernel
def t161284 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t161284_ok : checkTreeNode 12 85 13 [1,9,5,0,2,6,11,0,0,4,3] [12] [] t161284 = true := by
  decide +kernel
def t161131 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t161131_ok : checkTreeNode 12 85 13 [1,7,11,0,2,0,5,12,4,6,3] [] [] t161131 = true := by
  decide +kernel
def t161130 : CertTree := (.conflictDup 0 3 4 7)
theorem t161130_ok : checkTreeNode 12 85 13 [1,7,11,0,2,12,5,0,4,6,3] [] [] t161130 = true := by
  decide +kernel
def t161129 : CertTree := (.advance 8 11 t188253)
theorem t161129_ok : checkTreeNode 12 85 13 [1,7,11,12,2,0,5,0,4,6,3] [] [] t161129 = true := by
  dsimp only [t161129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188253_ok]
  decide +kernel
def t161128 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t161128_ok : checkTreeNode 12 85 13 [1,7,11,0,2,0,5,0,4,6,3] [12] [] t161128 = true := by
  decide +kernel
def t123064 : CertTree := (.conflictDup 6 8 8 10)
theorem t123064_ok : checkTreeNode 12 85 12 [1,0,5,0,2,8,9,6,11,4,3] [] [] t123064 = true := by
  decide +kernel
def t123063 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t123063_ok : checkTreeNode 12 85 12 [1,0,5,11,2,8,9,6,0,4,3] [] [] t123063 = true := by
  decide +kernel
def t123062 : CertTree := (.conflictDup 0 3 5 7)
theorem t123062_ok : checkTreeNode 12 85 12 [1,11,5,0,2,8,9,6,0,4,3] [] [] t123062 = true := by
  decide +kernel
def t123061 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t123061_ok : checkTreeNode 12 85 12 [1,0,5,0,2,8,9,6,0,4,3] [11] [] t123061 = true := by
  decide +kernel
def t123060 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t123060_ok : checkTreeNode 12 85 12 [1,8,5,0,2,0,10,6,11,4,3] [] [] t123060 = true := by
  decide +kernel
def t123059 : CertTree := (.conflictDup 1 3 4 6)
theorem t123059_ok : checkTreeNode 12 85 12 [1,8,5,0,2,11,10,6,0,4,3] [] [] t123059 = true := by
  decide +kernel
def t123058 : CertTree := (.conflictDup 2 4 6 8)
theorem t123058_ok : checkTreeNode 12 85 12 [1,8,5,11,2,0,10,6,0,4,3] [] [] t123058 = true := by
  decide +kernel
def t123057 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t123057_ok : checkTreeNode 12 85 12 [1,8,5,0,2,0,10,6,0,4,3] [11] [] t123057 = true := by
  decide +kernel
def t123056 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t123056_ok : checkTreeNode 12 85 12 [1,8,5,0,2,10,0,6,11,4,3] [] [] t123056 = true := by
  decide +kernel
def t123055 : CertTree := (.advance 4 6 t161299)
theorem t123055_ok : checkTreeNode 12 85 12 [1,8,5,0,2,10,11,6,0,4,3] [] [] t123055 = true := by
  dsimp only [t123055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161299_ok]
  decide +kernel
def t123054 : CertTree := (.conflictDup 1 3 3 5)
theorem t123054_ok : checkTreeNode 12 85 12 [1,8,5,11,2,10,0,6,0,4,3] [] [] t123054 = true := by
  decide +kernel
def t123053 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123053_ok : checkTreeNode 12 85 12 [1,8,5,0,2,10,0,6,0,4,3] [11] [] t123053 = true := by
  decide +kernel
def t123052 : CertTree := (.branch false t161296 [(3,t161297),(5,t161298)])
theorem t123052_ok : checkTreeNode 12 85 12 [1,8,5,0,2,0,6,10,11,4,3] [] [] t123052 = true := by
  dsimp only [t123052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161296_ok,t161297_ok,t161298_ok]
  decide +kernel
def t123051 : CertTree := (.conflictDup 1 3 4 6)
theorem t123051_ok : checkTreeNode 12 85 12 [1,8,5,0,2,11,6,10,0,4,3] [] [] t123051 = true := by
  decide +kernel
def t123050 : CertTree := (.conflictDup 2 4 6 8)
theorem t123050_ok : checkTreeNode 12 85 12 [1,8,5,11,2,0,6,10,0,4,3] [] [] t123050 = true := by
  decide +kernel
def t123049 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t123049_ok : checkTreeNode 12 85 12 [1,8,5,0,2,0,6,10,0,4,3] [11] [] t123049 = true := by
  decide +kernel
def t123048 : CertTree := (.conflictDup 5 7 8 11)
theorem t123048_ok : checkTreeNode 12 85 12 [1,0,5,0,2,6,11,9,10,4,3] [] [] t123048 = true := by
  decide +kernel
def t123047 : CertTree := (.conflictDup 3 6 7 9)
theorem t123047_ok : checkTreeNode 12 85 12 [1,0,5,11,2,6,0,9,10,4,3] [] [] t123047 = true := by
  decide +kernel
def t123046 : CertTree := (.conflictDup 0 3 8 11)
theorem t123046_ok : checkTreeNode 12 85 12 [1,11,5,0,2,6,0,9,10,4,3] [] [] t123046 = true := by
  decide +kernel
def t123045 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t123045_ok : checkTreeNode 12 85 12 [1,0,5,0,2,6,0,9,10,4,3] [11] [] t123045 = true := by
  decide +kernel
def t123044 : CertTree := (.conflictDup 4 7 8 11)
theorem t123044_ok : checkTreeNode 12 85 12 [1,0,5,0,2,6,10,9,11,4,3] [] [] t123044 = true := by
  decide +kernel
def t123043 : CertTree := (.conflictDup 3 6 6 8)
theorem t123043_ok : checkTreeNode 12 85 12 [1,0,5,11,2,6,10,9,0,4,3] [] [] t123043 = true := by
  decide +kernel
def t123042 : CertTree := (.conflictDup 1 3 5 7)
theorem t123042_ok : checkTreeNode 12 85 12 [1,11,5,0,2,6,10,9,0,4,3] [] [] t123042 = true := by
  decide +kernel
def t123041 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t123041_ok : checkTreeNode 12 85 12 [1,0,5,0,2,6,10,9,0,4,3] [11] [] t123041 = true := by
  decide +kernel
def t123040 : CertTree := (.branch false t161292 [(3,t161293),(6,t161294),(8,t161295)])
theorem t123040_ok : checkTreeNode 12 85 12 [1,10,5,0,2,6,0,9,0,4,3] [] [] t123040 = true := by
  dsimp only [t123040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161292_ok,t161293_ok,t161294_ok,t161295_ok]
  decide +kernel
def t123039 : CertTree := (.conflictDup 5 7 8 10)
theorem t123039_ok : checkTreeNode 12 85 12 [1,0,5,0,2,6,9,10,11,4,3] [] [] t123039 = true := by
  decide +kernel
def t123038 : CertTree := (.conflictDup 3 6 6 8)
theorem t123038_ok : checkTreeNode 12 85 12 [1,0,5,11,2,6,9,10,0,4,3] [] [] t123038 = true := by
  decide +kernel
def t123037 : CertTree := (.conflictDup 0 3 4 7)
theorem t123037_ok : checkTreeNode 12 85 12 [1,11,5,0,2,6,9,10,0,4,3] [] [] t123037 = true := by
  decide +kernel
def t123036 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t123036_ok : checkTreeNode 12 85 12 [1,0,5,0,2,6,9,10,0,4,3] [11] [] t123036 = true := by
  decide +kernel
def t123035 : CertTree := (.conflictDup 0 3 8 10)
theorem t123035_ok : checkTreeNode 12 85 12 [1,9,5,0,2,6,0,0,11,4,3] [] [] t123035 = true := by
  decide +kernel
def t123034 : CertTree := (.branch false t161288 [(3,t161289),(6,t161290),(8,t161291)])
theorem t123034_ok : checkTreeNode 12 85 12 [1,9,5,0,2,6,0,11,0,4,3] [] [] t123034 = true := by
  dsimp only [t123034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161288_ok,t161289_ok,t161290_ok,t161291_ok]
  decide +kernel
def t123033 : CertTree := (.branch false t161284 [(3,t161285),(7,t161286),(8,t161287)])
theorem t123033_ok : checkTreeNode 12 85 12 [1,9,5,0,2,6,11,0,0,4,3] [] [] t123033 = true := by
  dsimp only [t123033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161284_ok,t161285_ok,t161286_ok,t161287_ok]
  decide +kernel
def t123032 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t123032_ok : checkTreeNode 12 85 12 [1,9,5,11,2,6,0,0,0,4,3] [] [] t123032 = true := by
  decide +kernel
def t123031 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t123031_ok : checkTreeNode 12 85 12 [1,9,5,0,2,6,0,0,0,4,3] [11] [] t123031 = true := by
  decide +kernel
def t122899 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t122899_ok : checkTreeNode 12 85 12 [1,7,0,0,2,0,5,11,4,6,3] [] [] t122899 = true := by
  decide +kernel
def t122898 : CertTree := (.conflictDup 4 6 8 11)
theorem t122898_ok : checkTreeNode 12 85 12 [1,7,0,0,2,11,5,0,4,6,3] [] [] t122898 = true := by
  decide +kernel
def t122897 : CertTree := (.conflictDup 3 5 8 11)
theorem t122897_ok : checkTreeNode 12 85 12 [1,7,0,11,2,0,5,0,4,6,3] [] [] t122897 = true := by
  decide +kernel
def t122896 : CertTree := (.branch false t161128 [(3,t161129),(5,t161130),(7,t161131)])
theorem t122896_ok : checkTreeNode 12 85 12 [1,7,11,0,2,0,5,0,4,6,3] [] [] t122896 = true := by
  dsimp only [t122896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161128_ok,t161129_ok,t161130_ok,t161131_ok]
  decide +kernel
def t122895 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t122895_ok : checkTreeNode 12 85 12 [1,7,0,0,2,0,5,0,4,6,3] [11] [] t122895 = true := by
  decide +kernel
def t122894 : CertTree := (.conflictDup 6 8 8 11)
theorem t122894_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,5,11,4,9,3] [] [] t122894 = true := by
  decide +kernel
def t122893 : CertTree := (.conflictDup 5 7 8 11)
theorem t122893_ok : checkTreeNode 12 85 12 [1,6,0,8,2,11,5,0,4,9,3] [] [] t122893 = true := by
  decide +kernel
def t122892 : CertTree := (.dual 10000 [(1333,p 0x2e4a0e3c73143188),(667,p 0x26420e3c73143188)] [])
theorem t122892_ok : checkTreeNode 12 85 12 [1,6,11,8,2,0,5,0,4,9,3] [] [] t122892 = true := by
  decide +kernel
def t122891 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122891_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,5,0,4,9,3] [11] [] t122891 = true := by
  decide +kernel
def t85989 : CertTree := (.conflictDup 5 7 8 11)
theorem t85989_ok : checkTreeNode 12 85 11 [1,0,5,0,2,9,8,6,10,4,3] [] [] t85989 = true := by
  decide +kernel
def t85988 : CertTree := (.conflictDup 2 5 5 7)
theorem t85988_ok : checkTreeNode 12 85 11 [1,0,5,10,2,9,8,6,0,4,3] [] [] t85988 = true := by
  decide +kernel
def t85987 : CertTree := (.conflictDup 0 2 4 6)
theorem t85987_ok : checkTreeNode 12 85 11 [1,10,5,0,2,9,8,6,0,4,3] [] [] t85987 = true := by
  decide +kernel
def t85986 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t85986_ok : checkTreeNode 12 85 11 [1,0,5,0,2,9,8,6,0,4,3] [10] [] t85986 = true := by
  decide +kernel
def t85985 : CertTree := (.branch false t123061 [(1,t123062),(3,t123063),(8,t123064)])
theorem t85985_ok : checkTreeNode 12 85 11 [1,0,5,0,2,8,9,6,0,4,3] [] [] t85985 = true := by
  dsimp only [t85985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123061_ok,t123062_ok,t123063_ok,t123064_ok]
  decide +kernel
def t85984 : CertTree := (.conflictDup 0 3 8 10)
theorem t85984_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,0,6,10,4,3] [] [] t85984 = true := by
  decide +kernel
def t85983 : CertTree := (.branch false t123057 [(3,t123058),(5,t123059),(8,t123060)])
theorem t85983_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,10,6,0,4,3] [] [] t85983 = true := by
  dsimp only [t85983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123057_ok,t123058_ok,t123059_ok,t123060_ok]
  decide +kernel
def t85982 : CertTree := (.branch false t123053 [(3,t123054),(6,t123055),(8,t123056)])
theorem t85982_ok : checkTreeNode 12 85 11 [1,8,5,0,2,10,0,6,0,4,3] [] [] t85982 = true := by
  dsimp only [t85982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123053_ok,t123054_ok,t123055_ok,t123056_ok]
  decide +kernel
def t85981 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85981_ok : checkTreeNode 12 85 11 [1,8,5,10,2,0,0,6,0,4,3] [] [] t85981 = true := by
  decide +kernel
def t85980 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85980_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,0,6,0,4,3] [10] [] t85980 = true := by
  decide +kernel
def t85979 : CertTree := (.conflictDup 4 7 8 11)
theorem t85979_ok : checkTreeNode 12 85 11 [1,0,5,0,2,9,6,8,10,4,3] [] [] t85979 = true := by
  decide +kernel
def t85978 : CertTree := (.conflictDup 2 4 5 7)
theorem t85978_ok : checkTreeNode 12 85 11 [1,0,5,10,2,9,6,8,0,4,3] [] [] t85978 = true := by
  decide +kernel
def t85977 : CertTree := (.conflictDup 1 3 5 7)
theorem t85977_ok : checkTreeNode 12 85 11 [1,10,5,0,2,9,6,8,0,4,3] [] [] t85977 = true := by
  decide +kernel
def t85976 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t85976_ok : checkTreeNode 12 85 11 [1,0,5,0,2,9,6,8,0,4,3] [10] [] t85976 = true := by
  decide +kernel
def t85975 : CertTree := (.conflictDup 0 3 8 10)
theorem t85975_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,6,0,10,4,3] [] [] t85975 = true := by
  decide +kernel
def t85974 : CertTree := (.branch false t123049 [(3,t123050),(5,t123051),(8,t123052)])
theorem t85974_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,6,10,0,4,3] [] [] t85974 = true := by
  dsimp only [t85974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123049_ok,t123050_ok,t123051_ok,t123052_ok]
  decide +kernel
def t85973 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t85973_ok : checkTreeNode 12 85 11 [1,8,5,0,2,10,6,0,0,4,3] [] [] t85973 = true := by
  decide +kernel
def t85972 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85972_ok : checkTreeNode 12 85 11 [1,8,5,10,2,0,6,0,0,4,3] [] [] t85972 = true := by
  decide +kernel
def t85971 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85971_ok : checkTreeNode 12 85 11 [1,8,5,0,2,0,6,0,0,4,3] [10] [] t85971 = true := by
  decide +kernel
def t85970 : CertTree := (.dual 10000 [(333,p 0x1320e610728d14830e1882),(1667,p 0x111ce60e728d14830e1882),(1000,p 0x1ce70a1082)] [])
theorem t85970_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,0,10,9,4,3] [] [] t85970 = true := by
  decide +kernel
def t85969 : CertTree := (.conflictDup 5 7 8 11)
theorem t85969_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,10,0,9,4,3] [] [] t85969 = true := by
  decide +kernel
def t85968 : CertTree := (.dual 48 [(2,p 0x175c939841ca1ce4162882),(1,p 0xba641cc1ce5122082),(2,p 0xba241cc1ce5122082),(3,p 0x4511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t85968_ok : checkTreeNode 12 85 11 [1,0,5,10,2,6,0,0,9,4,3] [] [] t85968 = true := by
  decide +kernel
def t85967 : CertTree := (.conflictDup 0 3 8 11)
theorem t85967_ok : checkTreeNode 12 85 11 [1,10,5,0,2,6,0,0,9,4,3] [] [] t85967 = true := by
  decide +kernel
def t85966 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t85966_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,0,0,9,4,3] [10] [] t85966 = true := by
  decide +kernel
def t85965 : CertTree := (.branch false t123045 [(1,t123046),(3,t123047),(6,t123048)])
theorem t85965_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,0,9,10,4,3] [] [] t85965 = true := by
  dsimp only [t85965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123045_ok,t123046_ok,t123047_ok,t123048_ok]
  decide +kernel
def t85964 : CertTree := (.branch false t123041 [(1,t123042),(3,t123043),(8,t123044)])
theorem t85964_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,10,9,0,4,3] [] [] t85964 = true := by
  dsimp only [t85964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123041_ok,t123042_ok,t123043_ok,t123044_ok]
  decide +kernel
def t85963 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85963_ok : checkTreeNode 12 85 11 [1,0,5,10,2,6,0,9,0,4,3] [] [] t85963 = true := by
  decide +kernel
def t85962 : CertTree := (.advance 0 2 t123040)
theorem t85962_ok : checkTreeNode 12 85 11 [1,10,5,0,2,6,0,9,0,4,3] [] [] t85962 = true := by
  dsimp only [t85962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123040_ok]
  decide +kernel
def t85961 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85961_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,0,9,0,4,3] [10] [] t85961 = true := by
  decide +kernel
def t85960 : CertTree := (.conflictDup 4 7 8 11)
theorem t85960_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,9,0,10,4,3] [] [] t85960 = true := by
  decide +kernel
def t85959 : CertTree := (.branch false t123036 [(1,t123037),(3,t123038),(8,t123039)])
theorem t85959_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,9,10,0,4,3] [] [] t85959 = true := by
  dsimp only [t85959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123036_ok,t123037_ok,t123038_ok,t123039_ok]
  decide +kernel
def t85958 : CertTree := (.conflictDup 2 4 5 7)
theorem t85958_ok : checkTreeNode 12 85 11 [1,0,5,10,2,6,9,0,0,4,3] [] [] t85958 = true := by
  decide +kernel
def t85957 : CertTree := (.conflictDup 1 3 5 7)
theorem t85957_ok : checkTreeNode 12 85 11 [1,10,5,0,2,6,9,0,0,4,3] [] [] t85957 = true := by
  decide +kernel
def t85956 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t85956_ok : checkTreeNode 12 85 11 [1,0,5,0,2,6,9,0,0,4,3] [10] [] t85956 = true := by
  decide +kernel
def t85955 : CertTree := (.branch false t123031 [(3,t123032),(6,t123033),(7,t123034),(8,t123035)])
theorem t85955_ok : checkTreeNode 12 85 11 [1,9,5,0,2,6,0,0,0,4,3] [] [] t85955 = true := by
  dsimp only [t85955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123031_ok,t123032_ok,t123033_ok,t123034_ok,t123035_ok]
  decide +kernel
def t85878 : CertTree := (.branch false t122895 [(2,t122896),(3,t122897),(5,t122898),(7,t122899)])
theorem t85878_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,5,0,4,6,3] [] [] t85878 = true := by
  dsimp only [t85878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122895_ok,t122896_ok,t122897_ok,t122898_ok,t122899_ok]
  decide +kernel
def t85877 : CertTree := (.branch false t122891 [(2,t122892),(5,t122893),(7,t122894)])
theorem t85877_ok : checkTreeNode 12 85 11 [1,6,0,8,2,0,5,0,4,9,3] [] [] t85877 = true := by
  dsimp only [t85877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122891_ok,t122892_ok,t122893_ok,t122894_ok]
  decide +kernel
def t85876 : CertTree := (.conflictDup 1 3 7 9)
theorem t85876_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,5,10,4,9,3] [] [] t85876 = true := by
  decide +kernel
def t85875 : CertTree := (.conflictDup 4 6 9 11)
theorem t85875_ok : checkTreeNode 12 85 11 [1,6,8,0,2,10,5,0,4,9,3] [] [] t85875 = true := by
  decide +kernel
def t85874 : CertTree := (.conflictDup 3 5 9 11)
theorem t85874_ok : checkTreeNode 12 85 11 [1,6,8,10,2,0,5,0,4,9,3] [] [] t85874 = true := by
  decide +kernel
def t85873 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85873_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,5,0,4,9,3] [10] [] t85873 = true := by
  decide +kernel
def t50131 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t50131_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,8,6,9,4,3] [] [] t50131 = true := by
  decide +kernel
def t50130 : CertTree := (.branch false t85986 [(1,t85987),(3,t85988),(8,t85989)])
theorem t50130_ok : checkTreeNode 12 85 10 [1,0,5,0,2,9,8,6,0,4,3] [] [] t50130 = true := by
  dsimp only [t50130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85986_ok,t85987_ok,t85988_ok,t85989_ok]
  decide +kernel
def t50129 : CertTree := (.conflictDup 2 4 6 8)
theorem t50129_ok : checkTreeNode 12 85 10 [1,0,5,9,2,0,8,6,0,4,3] [] [] t50129 = true := by
  decide +kernel
def t50128 : CertTree := (.conflictDup 1 3 6 8)
theorem t50128_ok : checkTreeNode 12 85 10 [1,9,5,0,2,0,8,6,0,4,3] [] [] t50128 = true := by
  decide +kernel
def t50127 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50127_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,8,6,0,4,3] [9] [] t50127 = true := by
  decide +kernel
def t50126 : CertTree := (.dual 16 [(1,p 0x1320e610728d18830e1882),(2,p 0x111ce60e728d14830e1882),(1,p 0x1ce70e1882)] [])
theorem t50126_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,0,6,9,4,3] [] [] t50126 = true := by
  decide +kernel
def t50125 : CertTree := (.advance 4 6 t85985)
theorem t50125_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,9,6,0,4,3] [] [] t50125 = true := by
  dsimp only [t50125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85985_ok]
  decide +kernel
def t50124 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t50124_ok : checkTreeNode 12 85 10 [1,0,5,9,2,8,0,6,0,4,3] [] [] t50124 = true := by
  decide +kernel
def t50123 : CertTree := (.conflictDup 0 2 4 6)
theorem t50123_ok : checkTreeNode 12 85 10 [1,9,5,0,2,8,0,6,0,4,3] [] [] t50123 = true := by
  decide +kernel
def t50122 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50122_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,0,6,0,4,3] [9] [] t50122 = true := by
  decide +kernel
def t50121 : CertTree := (.branch false t85980 [(3,t85981),(5,t85982),(6,t85983),(8,t85984)])
theorem t50121_ok : checkTreeNode 12 85 10 [1,8,5,0,2,0,0,6,0,4,3] [] [] t50121 = true := by
  dsimp only [t50121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85980_ok,t85981_ok,t85982_ok,t85983_ok,t85984_ok]
  decide +kernel
def t50120 : CertTree := (.conflictDup 6 8 8 11)
theorem t50120_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,6,9,8,4,3] [] [] t50120 = true := by
  decide +kernel
def t50119 : CertTree := (.conflictDup 5 7 8 11)
theorem t50119_ok : checkTreeNode 12 85 10 [1,0,5,0,2,9,6,0,8,4,3] [] [] t50119 = true := by
  decide +kernel
def t50118 : CertTree := (.dual 10000 [(1000,p 0x2e5a0e447314398818c3162882),(333,p 0x890838f18c50e1882),(334,p 0x421018c60a1082)] [])
theorem t50118_ok : checkTreeNode 12 85 10 [1,0,5,9,2,0,6,0,8,4,3] [] [] t50118 = true := by
  decide +kernel
def t50117 : CertTree := (.conflictDup 0 3 8 11)
theorem t50117_ok : checkTreeNode 12 85 10 [1,9,5,0,2,0,6,0,8,4,3] [] [] t50117 = true := by
  decide +kernel
def t50116 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t50116_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,6,0,8,4,3] [9] [] t50116 = true := by
  decide +kernel
def t50115 : CertTree := (.dual 10000 [(345,p 0x890628d1883162882),(345,p 0x890628d1483162882),(689,p 0x890628d14830e1882),(1724,p 0x1084)] [])
theorem t50115_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,6,8,9,4,3] [] [] t50115 = true := by
  decide +kernel
def t50114 : CertTree := (.branch false t85976 [(1,t85977),(3,t85978),(8,t85979)])
theorem t50114_ok : checkTreeNode 12 85 10 [1,0,5,0,2,9,6,8,0,4,3] [] [] t50114 = true := by
  dsimp only [t50114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85976_ok,t85977_ok,t85978_ok,t85979_ok]
  decide +kernel
def t50113 : CertTree := (.conflictDup 2 4 6 8)
theorem t50113_ok : checkTreeNode 12 85 10 [1,0,5,9,2,0,6,8,0,4,3] [] [] t50113 = true := by
  decide +kernel
def t50112 : CertTree := (.conflictDup 1 3 6 8)
theorem t50112_ok : checkTreeNode 12 85 10 [1,9,5,0,2,0,6,8,0,4,3] [] [] t50112 = true := by
  decide +kernel
def t50111 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50111_ok : checkTreeNode 12 85 10 [1,0,5,0,2,0,6,8,0,4,3] [9] [] t50111 = true := by
  decide +kernel
def t50110 : CertTree := (.conflictDup 4 7 8 11)
theorem t50110_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,6,0,9,4,3] [] [] t50110 = true := by
  decide +kernel
def t50109 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t50109_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,6,9,0,4,3] [] [] t50109 = true := by
  decide +kernel
def t50108 : CertTree := (.conflictDup 2 4 5 7)
theorem t50108_ok : checkTreeNode 12 85 10 [1,0,5,9,2,8,6,0,0,4,3] [] [] t50108 = true := by
  decide +kernel
def t50107 : CertTree := (.conflictDup 1 3 5 7)
theorem t50107_ok : checkTreeNode 12 85 10 [1,9,5,0,2,8,6,0,0,4,3] [] [] t50107 = true := by
  decide +kernel
def t50106 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t50106_ok : checkTreeNode 12 85 10 [1,0,5,0,2,8,6,0,0,4,3] [9] [] t50106 = true := by
  decide +kernel
def t50105 : CertTree := (.branch false t85971 [(3,t85972),(5,t85973),(7,t85974),(8,t85975)])
theorem t50105_ok : checkTreeNode 12 85 10 [1,8,5,0,2,0,6,0,0,4,3] [] [] t50105 = true := by
  dsimp only [t50105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85971_ok,t85972_ok,t85973_ok,t85974_ok,t85975_ok]
  decide +kernel
def t50104 : CertTree := (.branch false t85966 [(1,t85967),(3,t85968),(6,t85969),(7,t85970)])
theorem t50104_ok : checkTreeNode 12 85 10 [1,0,5,0,2,6,0,0,9,4,3] [] [] t50104 = true := by
  dsimp only [t50104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85966_ok,t85967_ok,t85968_ok,t85969_ok,t85970_ok]
  decide +kernel
def t50103 : CertTree := (.branch false t85961 [(1,t85962),(3,t85963),(6,t85964),(8,t85965)])
theorem t50103_ok : checkTreeNode 12 85 10 [1,0,5,0,2,6,0,9,0,4,3] [] [] t50103 = true := by
  dsimp only [t50103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85961_ok,t85962_ok,t85963_ok,t85964_ok,t85965_ok]
  decide +kernel
def t50102 : CertTree := (.branch false t85956 [(1,t85957),(3,t85958),(7,t85959),(8,t85960)])
theorem t50102_ok : checkTreeNode 12 85 10 [1,0,5,0,2,6,9,0,0,4,3] [] [] t50102 = true := by
  dsimp only [t50102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85956_ok,t85957_ok,t85958_ok,t85959_ok,t85960_ok]
  decide +kernel
def t50101 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t50101_ok : checkTreeNode 12 85 10 [1,0,5,9,2,6,0,0,0,4,3] [] [] t50101 = true := by
  decide +kernel
def t50100 : CertTree := (.advance 0 2 t85955)
theorem t50100_ok : checkTreeNode 12 85 10 [1,9,5,0,2,6,0,0,0,4,3] [] [] t50100 = true := by
  dsimp only [t50100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85955_ok]
  decide +kernel
def t50099 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t50099_ok : checkTreeNode 12 85 10 [1,0,5,0,2,6,0,0,0,4,3] [9] [] t50099 = true := by
  decide +kernel
def t50062 : CertTree := (.advance 8 10 t85878)
theorem t50062_ok : checkTreeNode 12 85 10 [1,7,0,0,2,0,5,0,4,6,3] [] [] t50062 = true := by
  dsimp only [t50062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85878_ok]
  decide +kernel
def t50061 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t50061_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,5,9,4,8,3] [] [] t50061 = true := by
  decide +kernel
def t50060 : CertTree := (.conflictDup 4 6 9 11)
theorem t50060_ok : checkTreeNode 12 85 10 [1,6,0,0,2,9,5,0,4,8,3] [] [] t50060 = true := by
  decide +kernel
def t50059 : CertTree := (.conflictDup 3 5 9 11)
theorem t50059_ok : checkTreeNode 12 85 10 [1,6,0,9,2,0,5,0,4,8,3] [] [] t50059 = true := by
  decide +kernel
def t50058 : CertTree := (.conflictDup 1 3 8 11)
theorem t50058_ok : checkTreeNode 12 85 10 [1,6,9,0,2,0,5,0,4,8,3] [] [] t50058 = true := by
  decide +kernel
def t50057 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t50057_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,5,0,4,8,3] [9] [] t50057 = true := by
  decide +kernel
def t50056 : CertTree := (.advance 3 5 t85877)
theorem t50056_ok : checkTreeNode 12 85 10 [1,6,0,8,2,0,5,0,4,9,3] [] [] t50056 = true := by
  dsimp only [t50056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85877_ok]
  decide +kernel
def t50055 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t50055_ok : checkTreeNode 12 85 10 [1,6,0,8,2,0,5,9,4,0,3] [] [] t50055 = true := by
  decide +kernel
def t50054 : CertTree := (.dual 10004 [(455,p 0xb96a4972d071683094144a083c718838c2),(454,p 0x2e5a9254941c420c2c418820c2)] [])
theorem t50054_ok : checkTreeNode 12 85 10 [1,6,0,8,2,9,5,0,4,0,3] [] [] t50054 = true := by
  decide +kernel
def t50053 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t50053_ok : checkTreeNode 12 85 10 [1,6,9,8,2,0,5,0,4,0,3] [] [] t50053 = true := by
  decide +kernel
def t50052 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t50052_ok : checkTreeNode 12 85 10 [1,6,0,8,2,0,5,0,4,0,3] [9] [] t50052 = true := by
  decide +kernel
def t50051 : CertTree := (.branch false t85873 [(3,t85874),(5,t85875),(7,t85876)])
theorem t50051_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,5,0,4,9,3] [] [] t50051 = true := by
  dsimp only [t50051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85873_ok,t85874_ok,t85875_ok,t85876_ok]
  decide +kernel
def t50050 : CertTree := (.conflictDup 1 3 6 8)
theorem t50050_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,5,9,4,0,3] [] [] t50050 = true := by
  decide +kernel
def t50049 : CertTree := (.conflictDup 1 3 5 7)
theorem t50049_ok : checkTreeNode 12 85 10 [1,6,8,0,2,9,5,0,4,0,3] [] [] t50049 = true := by
  decide +kernel
def t50048 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t50048_ok : checkTreeNode 12 85 10 [1,6,8,9,2,0,5,0,4,0,3] [] [] t50048 = true := by
  decide +kernel
def t50047 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t50047_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,5,0,4,0,3] [9] [] t50047 = true := by
  decide +kernel
def t26015 : CertTree := (.dual 10000 [(833,p 0x2688e628b14830e1882),(1667,p 0x2278c628b14830e1882)] [])
theorem t26015_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,0,6,8,4,3] [] [] t26015 = true := by
  decide +kernel
def t26014 : CertTree := (.branch false t50127 [(1,t50128),(3,t50129),(5,t50130),(8,t50131)])
theorem t26014_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,8,6,0,4,3] [] [] t26014 = true := by
  dsimp only [t26014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50127_ok,t50128_ok,t50129_ok,t50130_ok,t50131_ok]
  decide +kernel
def t26013 : CertTree := (.branch false t50122 [(1,t50123),(3,t50124),(6,t50125),(8,t50126)])
theorem t26013_ok : checkTreeNode 12 85 9 [1,0,5,0,2,8,0,6,0,4,3] [] [] t26013 = true := by
  dsimp only [t26013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50122_ok,t50123_ok,t50124_ok,t50125_ok,t50126_ok]
  decide +kernel
def t26012 : CertTree := (.dual 10001 [(417,p 0xb9694174c8314398818c3162882),(833,p 0xb969413447314318818c3162882)] [])
theorem t26012_ok : checkTreeNode 12 85 9 [1,0,5,8,2,0,0,6,0,4,3] [] [] t26012 = true := by
  decide +kernel
def t26011 : CertTree := (.advance 0 2 t50121)
theorem t26011_ok : checkTreeNode 12 85 9 [1,8,5,0,2,0,0,6,0,4,3] [] [] t26011 = true := by
  dsimp only [t26011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50121_ok]
  decide +kernel
def t26010 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t26010_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,0,6,0,4,3] [8] [] t26010 = true := by
  decide +kernel
def t26009 : CertTree := (.branch false t50116 [(1,t50117),(3,t50118),(5,t50119),(7,t50120)])
theorem t26009_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,6,0,8,4,3] [] [] t26009 = true := by
  dsimp only [t26009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50116_ok,t50117_ok,t50118_ok,t50119_ok,t50120_ok]
  decide +kernel
def t26008 : CertTree := (.branch false t50111 [(1,t50112),(3,t50113),(5,t50114),(8,t50115)])
theorem t26008_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,6,8,0,4,3] [] [] t26008 = true := by
  dsimp only [t26008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50111_ok,t50112_ok,t50113_ok,t50114_ok,t50115_ok]
  decide +kernel
def t26007 : CertTree := (.branch false t50106 [(1,t50107),(3,t50108),(7,t50109),(8,t50110)])
theorem t26007_ok : checkTreeNode 12 85 9 [1,0,5,0,2,8,6,0,0,4,3] [] [] t26007 = true := by
  dsimp only [t26007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50106_ok,t50107_ok,t50108_ok,t50109_ok,t50110_ok]
  decide +kernel
def t26006 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t26006_ok : checkTreeNode 12 85 9 [1,0,5,8,2,0,6,0,0,4,3] [] [] t26006 = true := by
  decide +kernel
def t26005 : CertTree := (.advance 0 2 t50105)
theorem t26005_ok : checkTreeNode 12 85 9 [1,8,5,0,2,0,6,0,0,4,3] [] [] t26005 = true := by
  dsimp only [t26005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50105_ok]
  decide +kernel
def t26004 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t26004_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,6,0,0,4,3] [8] [] t26004 = true := by
  decide +kernel
def t26003 : CertTree := (.branch false t50099 [(1,t50100),(3,t50101),(6,t50102),(7,t50103),(8,t50104)])
theorem t26003_ok : checkTreeNode 12 85 9 [1,0,5,0,2,6,0,0,0,4,3] [] [] t26003 = true := by
  dsimp only [t26003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50099_ok,t50100_ok,t50101_ok,t50102_ok,t50103_ok,t50104_ok]
  decide +kernel
def t25995 : CertTree := (.advance 9 11 t50062)
theorem t25995_ok : checkTreeNode 12 85 9 [1,7,0,0,2,0,5,0,4,6,3] [] [] t25995 = true := by
  dsimp only [t25995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50062_ok]
  decide +kernel
def t25994 : CertTree := (.branch false t50057 [(2,t50058),(3,t50059),(5,t50060),(7,t50061)])
theorem t25994_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,5,0,4,8,3] [] [] t25994 = true := by
  dsimp only [t25994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50057_ok,t50058_ok,t50059_ok,t50060_ok,t50061_ok]
  decide +kernel
def t25993 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25993_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,5,8,4,0,3] [] [] t25993 = true := by
  decide +kernel
def t25992 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t25992_ok : checkTreeNode 12 85 9 [1,6,0,0,2,8,5,0,4,0,3] [] [] t25992 = true := by
  decide +kernel
def t25991 : CertTree := (.branch false t50052 [(2,t50053),(5,t50054),(7,t50055),(9,t50056)])
theorem t25991_ok : checkTreeNode 12 85 9 [1,6,0,8,2,0,5,0,4,0,3] [] [] t25991 = true := by
  dsimp only [t25991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50052_ok,t50053_ok,t50054_ok,t50055_ok,t50056_ok]
  decide +kernel
def t25990 : CertTree := (.branch false t50047 [(3,t50048),(5,t50049),(7,t50050),(9,t50051)])
theorem t25990_ok : checkTreeNode 12 85 9 [1,6,8,0,2,0,5,0,4,0,3] [] [] t25990 = true := by
  dsimp only [t25990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50047_ok,t50048_ok,t50049_ok,t50050_ok,t50051_ok]
  decide +kernel
def t25989 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25989_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,5,0,4,0,3] [8] [] t25989 = true := by
  decide +kernel
def t12816 : CertTree := (.branch false t26010 [(1,t26011),(3,t26012),(5,t26013),(6,t26014),(8,t26015)])
theorem t12816_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,0,6,0,4,3] [] [] t12816 = true := by
  dsimp only [t12816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26010_ok,t26011_ok,t26012_ok,t26013_ok,t26014_ok,t26015_ok]
  decide +kernel
def t12815 : CertTree := (.branch false t26004 [(1,t26005),(3,t26006),(5,t26007),(7,t26008),(8,t26009)])
theorem t12815_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,6,0,0,4,3] [] [] t12815 = true := by
  dsimp only [t12815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26004_ok,t26005_ok,t26006_ok,t26007_ok,t26008_ok,t26009_ok]
  decide +kernel
def t12814 : CertTree := (.advance 4 6 t26003)
theorem t12814_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,0,0,0,4,3] [] [] t12814 = true := by
  dsimp only [t12814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26003_ok]
  decide +kernel
def t12812 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12812_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,7,4,5,3] [] [] t12812 = true := by
  decide +kernel
def t12811 : CertTree := (.conflictDup 4 6 8 10)
theorem t12811_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,6,0,4,5,3] [] [] t12811 = true := by
  decide +kernel
def t12810 : CertTree := (.conflictDup 3 5 8 10)
theorem t12810_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,6,0,4,5,3] [] [] t12810 = true := by
  decide +kernel
def t12809 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t12809_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,6,0,4,5,3] [] [] t12809 = true := by
  decide +kernel
def t12808 : CertTree := (.conflictDup 0 2 9 11)
theorem t12808_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,6,0,4,5,3] [] [] t12808 = true := by
  decide +kernel
def t12807 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12807_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,0,4,5,3] [7] [] t12807 = true := by
  decide +kernel
def t12806 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12806_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,5,7,4,6,3] [] [] t12806 = true := by
  decide +kernel
def t12805 : CertTree := (.conflictDup 4 6 9 11)
theorem t12805_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,5,0,4,6,3] [] [] t12805 = true := by
  decide +kernel
def t12804 : CertTree := (.conflictDup 3 5 9 11)
theorem t12804_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,5,0,4,6,3] [] [] t12804 = true := by
  decide +kernel
def t12803 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12803_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,5,0,4,6,3] [] [] t12803 = true := by
  decide +kernel
def t12802 : CertTree := (.advance 0 2 t25995)
theorem t12802_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,5,0,4,6,3] [] [] t12802 = true := by
  dsimp only [t12802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25995_ok]
  decide +kernel
def t12801 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12801_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,5,0,4,6,3] [7] [] t12801 = true := by
  decide +kernel
def t12800 : CertTree := (.branch false t25989 [(2,t25990),(3,t25991),(5,t25992),(7,t25993),(9,t25994)])
theorem t12800_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,5,0,4,0,3] [] [] t12800 = true := by
  dsimp only [t12800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25989_ok,t25990_ok,t25991_ok,t25992_ok,t25993_ok,t25994_ok]
  decide +kernel
def t5551 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5551_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,0,6,4,3] [] [] t5551 = true := by
  decide +kernel
def t5550 : CertTree := (.advance 9 11 t12816)
theorem t5550_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,6,0,4,3] [] [] t5550 = true := by
  dsimp only [t5550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12816_ok]
  decide +kernel
def t5549 : CertTree := (.advance 9 11 t12815)
theorem t5549_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,6,0,0,4,3] [] [] t5549 = true := by
  dsimp only [t5549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12815_ok]
  decide +kernel
def t5548 : CertTree := (.advance 9 11 t12814)
theorem t5548_ok : checkTreeNode 12 85 7 [1,0,5,0,2,6,0,0,0,4,3] [] [] t5548 = true := by
  dsimp only [t5548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12814_ok]
  decide +kernel
def t5547 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t5547_ok : checkTreeNode 12 85 7 [1,0,5,6,2,0,0,0,0,4,3] [] [] t5547 = true := by
  decide +kernel
def t5546 : CertTree := (.conflictDup 0 2 9 11)
theorem t5546_ok : checkTreeNode 12 85 7 [1,6,5,0,2,0,0,0,0,4,3] [] [] t5546 = true := by
  decide +kernel
def t5545 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5545_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,0,0,4,3] [6] [] t5545 = true := by
  decide +kernel
def t5543 : CertTree := (.dual 10001 [(1667,p 0x4cf1cc51658e1882),(1666,p 0x3cd18c51638a1082)] [])
theorem t5543_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,6,4,5,3] [] [] t5543 = true := by
  decide +kernel
def t5542 : CertTree := (.branch false t12807 [(1,t12808),(2,t12809),(3,t12810),(5,t12811),(7,t12812)])
theorem t5542_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,0,4,5,3] [] [] t5542 = true := by
  dsimp only [t5542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12807_ok,t12808_ok,t12809_ok,t12810_ok,t12811_ok,t12812_ok]
  decide +kernel
def t5541 : CertTree := (.conflictDup 4 6 9 11)
theorem t5541_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,0,4,5,3] [] [] t5541 = true := by
  decide +kernel
def t5540 : CertTree := (.conflictDup 3 5 9 11)
theorem t5540_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,0,4,5,3] [] [] t5540 = true := by
  decide +kernel
def t5539 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5539_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,0,4,5,3] [] [] t5539 = true := by
  decide +kernel
def t5538 : CertTree := (.dual 2 [(1,p 0x133cd18c51618c6),(1,p 0x739c18c6)] [])
theorem t5538_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,0,4,5,3] [] [] t5538 = true := by
  decide +kernel
def t5537 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5537_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,0,4,5,3] [6] [] t5537 = true := by
  decide +kernel
def t5536 : CertTree := (.branch false t12801 [(1,t12802),(2,t12803),(3,t12804),(5,t12805),(7,t12806)])
theorem t5536_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,0,4,6,3] [] [] t5536 = true := by
  dsimp only [t5536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12801_ok,t12802_ok,t12803_ok,t12804_ok,t12805_ok,t12806_ok]
  decide +kernel
def t5535 : CertTree := (.dual 10000 [(128,p 0x2e5a922d4816a39324c51e6962882),(577,p 0x2e5a922d4816a39120c51e5962882),(641,p 0xb96a48f1cc51648e1882),(257,p 0xb96a48f1cc51638e1882),(192,p 0xb96a48d18c51638a1082)] [])
theorem t5535_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,6,4,0,3] [] [] t5535 = true := by
  decide +kernel
def t5534 : CertTree := (.dual 10003 [(93,p 0x2e5a925cb41c4a0c25051e6962882),(561,p 0x2e5a925cb41c4a0c21051e6962882),(94,p 0x2e5a925cb41c4a0c21051e5962882),(841,p 0x2e5a9225081638e1882),(93,p 0x172d491638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t5534_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,5,0,4,0,3] [] [] t5534 = true := by
  decide +kernel
def t5533 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t5533_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,5,0,4,0,3] [] [] t5533 = true := by
  decide +kernel
def t5532 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5532_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,5,0,4,0,3] [] [] t5532 = true := by
  decide +kernel
def t5531 : CertTree := (.advance 0 2 t12800)
theorem t5531_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,5,0,4,0,3] [] [] t5531 = true := by
  dsimp only [t5531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12800_ok]
  decide +kernel
def t5530 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5530_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,0,4,0,3] [6] [] t5530 = true := by
  decide +kernel
def t2008 : CertTree := (.conflictDup 4 6 9 11)
theorem t2008_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,0,0,0,4,3] [] [] t2008 = true := by
  decide +kernel
def t2007 : CertTree := (.conflictDup 3 5 9 11)
theorem t2007_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,0,0,0,4,3] [] [] t2007 = true := by
  decide +kernel
def t2006 : CertTree := (.branch false t5545 [(1,t5546),(3,t5547),(5,t5548),(6,t5549),(7,t5550),(8,t5551)])
theorem t2006_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,0,0,0,4,3] [] [] t2006 = true := by
  dsimp only [t2006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5545_ok,t5546_ok,t5547_ok,t5548_ok,t5549_ok,t5550_ok,t5551_ok]
  decide +kernel
def t2004 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t2004_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,0,0,4,3] [5] [] t2004 = true := by
  decide +kernel
def t2003 : CertTree := (.branch false t5537 [(1,t5538),(2,t5539),(3,t5540),(5,t5541),(6,t5542),(7,t5543)])
theorem t2003_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,0,4,5,3] [] [] t2003 = true := by
  dsimp only [t2003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5537_ok,t5538_ok,t5539_ok,t5540_ok,t5541_ok,t5542_ok,t5543_ok]
  decide +kernel
def t2002 : CertTree := (.dual 10002 [(612,p 0x5cb5245a905d324c51a6962882),(204,p 0x5cb5245a9055324c51a6962882),(613,p 0x5cb5245a9044d18c51a38e1882)] [])
theorem t2002_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,5,4,0,3] [] [] t2002 = true := by
  decide +kernel
def t2001 : CertTree := (.branch false t5530 [(1,t5531),(2,t5532),(3,t5533),(5,t5534),(7,t5535),(9,t5536)])
theorem t2001_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,5,0,4,0,3] [] [] t2001 = true := by
  dsimp only [t2001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5530_ok,t5531_ok,t5532_ok,t5533_ok,t5534_ok,t5535_ok,t5536_ok]
  decide +kernel
end Pure12L85
