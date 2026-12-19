import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208241 : CertTree := (.conflictDup 4 6 8 10)
theorem t208241_ok : checkTreeNode 12 85 16 [1,9,2,0,5,13,8,6,15,3,4] [] [] t208241 = true := by
  decide +kernel
def t208240 : CertTree := (.conflictDup 0 4 5 8)
theorem t208240_ok : checkTreeNode 12 85 16 [1,9,2,15,5,13,8,6,0,3,4] [] [] t208240 = true := by
  decide +kernel
def t208239 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208239_ok : checkTreeNode 12 85 16 [1,9,2,0,5,13,8,6,0,3,4] [15] [] t208239 = true := by
  decide +kernel
def t208238 : CertTree := (.conflictDup 6 8 8 11)
theorem t208238_ok : checkTreeNode 12 85 16 [1,9,2,0,5,8,15,6,14,3,4] [] [] t208238 = true := by
  decide +kernel
def t208237 : CertTree := (.conflictDup 2 4 8 10)
theorem t208237_ok : checkTreeNode 12 85 16 [1,9,2,15,5,8,0,6,14,3,4] [] [] t208237 = true := by
  decide +kernel
def t208236 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208236_ok : checkTreeNode 12 85 16 [1,9,2,0,5,8,0,6,14,3,4] [15] [] t208236 = true := by
  decide +kernel
def t208235 : CertTree := (.conflictDup 5 7 8 11)
theorem t208235_ok : checkTreeNode 12 85 16 [1,9,2,0,5,8,14,6,15,3,4] [] [] t208235 = true := by
  decide +kernel
def t208234 : CertTree := (.conflictDup 3 5 6 8)
theorem t208234_ok : checkTreeNode 12 85 16 [1,9,2,15,5,8,14,6,0,3,4] [] [] t208234 = true := by
  decide +kernel
def t208233 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208233_ok : checkTreeNode 12 85 16 [1,9,2,0,5,8,14,6,0,3,4] [15] [] t208233 = true := by
  decide +kernel
def t208232 : CertTree := (.conflictDup 4 6 8 10)
theorem t208232_ok : checkTreeNode 12 85 16 [1,9,2,0,5,13,6,8,15,3,4] [] [] t208232 = true := by
  decide +kernel
def t208231 : CertTree := (.conflictDup 0 4 5 8)
theorem t208231_ok : checkTreeNode 12 85 16 [1,9,2,15,5,13,6,8,0,3,4] [] [] t208231 = true := by
  decide +kernel
def t208230 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208230_ok : checkTreeNode 12 85 16 [1,9,2,0,5,13,6,8,0,3,4] [15] [] t208230 = true := by
  decide +kernel
def t201878 : CertTree := (.branch false t208239 [(3,t208240),(8,t208241)])
theorem t201878_ok : checkTreeNode 12 85 15 [1,9,2,0,5,13,8,6,0,3,4] [] [] t201878 = true := by
  dsimp only [t201878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208239_ok,t208240_ok,t208241_ok]
  decide +kernel
def t201877 : CertTree := (.branch false t208236 [(3,t208237),(6,t208238)])
theorem t201877_ok : checkTreeNode 12 85 15 [1,9,2,0,5,8,0,6,14,3,4] [] [] t201877 = true := by
  dsimp only [t201877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208236_ok,t208237_ok,t208238_ok]
  decide +kernel
def t201876 : CertTree := (.branch false t208233 [(3,t208234),(8,t208235)])
theorem t201876_ok : checkTreeNode 12 85 15 [1,9,2,0,5,8,14,6,0,3,4] [] [] t201876 = true := by
  dsimp only [t201876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208233_ok,t208234_ok,t208235_ok]
  decide +kernel
def t201875 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201875_ok : checkTreeNode 12 85 15 [1,9,2,14,5,8,0,6,0,3,4] [] [] t201875 = true := by
  decide +kernel
def t201874 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201874_ok : checkTreeNode 12 85 15 [1,9,2,0,5,8,0,6,0,3,4] [14] [] t201874 = true := by
  decide +kernel
def t201873 : CertTree := (.branch false t208230 [(3,t208231),(8,t208232)])
theorem t201873_ok : checkTreeNode 12 85 15 [1,9,2,0,5,13,6,8,0,3,4] [] [] t201873 = true := by
  dsimp only [t201873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208230_ok,t208231_ok,t208232_ok]
  decide +kernel
def t201872 : CertTree := (.conflictDup 5 7 8 11)
theorem t201872_ok : checkTreeNode 12 85 15 [1,8,2,0,5,14,6,12,13,3,4] [] [] t201872 = true := by
  decide +kernel
def t201871 : CertTree := (.conflictDup 2 4 8 10)
theorem t201871_ok : checkTreeNode 12 85 15 [1,8,2,14,5,0,6,12,13,3,4] [] [] t201871 = true := by
  decide +kernel
def t201870 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201870_ok : checkTreeNode 12 85 15 [1,8,2,0,5,0,6,12,13,3,4] [14] [] t201870 = true := by
  decide +kernel
def t187392 : CertTree := (.dual 10000 [(1333,p 0x44731458a41842082102),(667,p 0x111cc5162106)] [])
theorem t187392_ok : checkTreeNode 12 85 14 [1,9,2,0,5,0,8,6,13,3,4] [] [] t187392 = true := by
  decide +kernel
def t187391 : CertTree := (.advance 6 8 t201878)
theorem t187391_ok : checkTreeNode 12 85 14 [1,9,2,0,5,13,8,6,0,3,4] [] [] t187391 = true := by
  dsimp only [t187391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201878_ok]
  decide +kernel
def t187390 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t187390_ok : checkTreeNode 12 85 14 [1,9,2,13,5,0,8,6,0,3,4] [] [] t187390 = true := by
  decide +kernel
def t187389 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187389_ok : checkTreeNode 12 85 14 [1,9,2,0,5,0,8,6,0,3,4] [13] [] t187389 = true := by
  decide +kernel
def t187388 : CertTree := (.branch false t201874 [(3,t201875),(6,t201876),(8,t201877)])
theorem t187388_ok : checkTreeNode 12 85 14 [1,9,2,0,5,8,0,6,0,3,4] [] [] t187388 = true := by
  dsimp only [t187388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201874_ok,t201875_ok,t201876_ok,t201877_ok]
  decide +kernel
def t187387 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t187387_ok : checkTreeNode 12 85 14 [1,9,2,0,5,0,6,8,13,3,4] [] [] t187387 = true := by
  decide +kernel
def t187386 : CertTree := (.advance 6 8 t201873)
theorem t187386_ok : checkTreeNode 12 85 14 [1,9,2,0,5,13,6,8,0,3,4] [] [] t187386 = true := by
  dsimp only [t187386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201873_ok]
  decide +kernel
def t187385 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t187385_ok : checkTreeNode 12 85 14 [1,9,2,13,5,0,6,8,0,3,4] [] [] t187385 = true := by
  decide +kernel
def t187384 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187384_ok : checkTreeNode 12 85 14 [1,9,2,0,5,0,6,8,0,3,4] [13] [] t187384 = true := by
  decide +kernel
def t187383 : CertTree := (.branch false t201870 [(3,t201871),(5,t201872)])
theorem t187383_ok : checkTreeNode 12 85 14 [1,8,2,0,5,0,6,12,13,3,4] [] [] t187383 = true := by
  dsimp only [t187383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201870_ok,t201871_ok,t201872_ok]
  decide +kernel
def t187382 : CertTree := (.conflictDup 4 6 6 8)
theorem t187382_ok : checkTreeNode 12 85 14 [1,8,2,0,5,13,6,12,0,3,4] [] [] t187382 = true := by
  decide +kernel
def t187381 : CertTree := (.conflictDup 3 5 6 8)
theorem t187381_ok : checkTreeNode 12 85 14 [1,8,2,13,5,0,6,12,0,3,4] [] [] t187381 = true := by
  decide +kernel
def t187380 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187380_ok : checkTreeNode 12 85 14 [1,8,2,0,5,0,6,12,0,3,4] [13] [] t187380 = true := by
  decide +kernel
def t186831 : CertTree := (.conflictDup 5 7 7 9)
theorem t186831_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,11,13,5,4,6] [] [] t186831 = true := by
  decide +kernel
def t186830 : CertTree := (.conflictDup 1 3 8 11)
theorem t186830_ok : checkTreeNode 12 85 14 [1,2,13,8,12,7,11,0,5,4,6] [] [] t186830 = true := by
  decide +kernel
def t186829 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186829_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,11,0,5,4,6] [13] [] t186829 = true := by
  decide +kernel
def t159793 : CertTree := (.branch false t187389 [(3,t187390),(5,t187391),(8,t187392)])
theorem t159793_ok : checkTreeNode 12 85 13 [1,9,2,0,5,0,8,6,0,3,4] [] [] t159793 = true := by
  dsimp only [t159793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187389_ok,t187390_ok,t187391_ok,t187392_ok]
  decide +kernel
def t159792 : CertTree := (.advance 4 6 t187388)
theorem t159792_ok : checkTreeNode 12 85 13 [1,9,2,0,5,8,0,6,0,3,4] [] [] t159792 = true := by
  dsimp only [t159792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187388_ok]
  decide +kernel
def t159791 : CertTree := (.branch false t187384 [(3,t187385),(5,t187386),(8,t187387)])
theorem t159791_ok : checkTreeNode 12 85 13 [1,9,2,0,5,0,6,8,0,3,4] [] [] t159791 = true := by
  dsimp only [t159791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187384_ok,t187385_ok,t187386_ok,t187387_ok]
  decide +kernel
def t159790 : CertTree := (.dual 3 [(1,p 0x890838f18c5162106)] [])
theorem t159790_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,6,0,12,3,4] [] [] t159790 = true := by
  decide +kernel
def t159789 : CertTree := (.branch false t187380 [(3,t187381),(5,t187382),(8,t187383)])
theorem t159789_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,6,12,0,3,4] [] [] t159789 = true := by
  dsimp only [t159789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187380_ok,t187381_ok,t187382_ok,t187383_ok]
  decide +kernel
def t159788 : CertTree := (.dual 4 [(1,p 0x5d12107162906),(1,p 0x264210)] [])
theorem t159788_ok : checkTreeNode 12 85 13 [1,8,2,0,5,12,6,0,0,3,4] [] [] t159788 = true := by
  decide +kernel
def t159787 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t159787_ok : checkTreeNode 12 85 13 [1,8,2,12,5,0,6,0,0,3,4] [] [] t159787 = true := by
  decide +kernel
def t159786 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t159786_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,6,0,0,3,4] [12] [] t159786 = true := by
  decide +kernel
def t158152 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2)] [])
theorem t158152_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,11,12,5,4,6] [] [] t158152 = true := by
  decide +kernel
def t158151 : CertTree := (.branch false t186829 [(2,t186830),(7,t186831)])
theorem t158151_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,11,0,5,4,6] [] [] t158151 = true := by
  dsimp only [t158151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186829_ok,t186830_ok,t186831_ok]
  decide +kernel
def t158150 : CertTree := (.conflictDup 0 3 8 11)
theorem t158150_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,11,0,5,4,6] [] [] t158150 = true := by
  decide +kernel
def t158149 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158149_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,11,0,5,4,6] [12] [] t158149 = true := by
  decide +kernel
def t158148 : CertTree := (.conflictDup 3 5 6 8)
theorem t158148_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,6,12,5,4,7] [] [] t158148 = true := by
  decide +kernel
def t158147 : CertTree := (.conflictDup 3 5 5 7)
theorem t158147_ok : checkTreeNode 12 85 13 [1,2,0,10,8,12,6,0,5,4,7] [] [] t158147 = true := by
  decide +kernel
def t158146 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t158146_ok : checkTreeNode 12 85 13 [1,2,12,10,8,0,6,0,5,4,7] [] [] t158146 = true := by
  decide +kernel
def t158145 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158145_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,6,0,5,4,7] [12] [] t158145 = true := by
  decide +kernel
def t121124 : CertTree := (.advance 0 3 t159793)
theorem t121124_ok : checkTreeNode 12 85 12 [1,9,2,0,5,0,8,6,0,3,4] [] [] t121124 = true := by
  dsimp only [t121124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159793_ok]
  decide +kernel
def t121123 : CertTree := (.advance 0 3 t159792)
theorem t121123_ok : checkTreeNode 12 85 12 [1,9,2,0,5,8,0,6,0,3,4] [] [] t121123 = true := by
  dsimp only [t121123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159792_ok]
  decide +kernel
def t121122 : CertTree := (.advance 0 3 t159791)
theorem t121122_ok : checkTreeNode 12 85 12 [1,9,2,0,5,0,6,8,0,3,4] [] [] t121122 = true := by
  dsimp only [t121122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159791_ok]
  decide +kernel
def t121121 : CertTree := (.branch false t159786 [(3,t159787),(5,t159788),(7,t159789),(8,t159790)])
theorem t121121_ok : checkTreeNode 12 85 12 [1,8,2,0,5,0,6,0,0,3,4] [] [] t121121 = true := by
  dsimp only [t121121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159786_ok,t159787_ok,t159788_ok,t159789_ok,t159790_ok]
  decide +kernel
def t118594 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t118594_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,0,11,5,4,6] [] [] t118594 = true := by
  decide +kernel
def t118593 : CertTree := (.branch false t158149 [(2,t158150),(4,t158151),(7,t158152)])
theorem t118593_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,11,0,5,4,6] [] [] t118593 = true := by
  dsimp only [t118593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158149_ok,t158150_ok,t158151_ok,t158152_ok]
  decide +kernel
def t118592 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t118592_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,0,0,5,4,6] [] [] t118592 = true := by
  decide +kernel
def t118591 : CertTree := (.dual 2 [(1,p 0x113c7398314a)] [])
theorem t118591_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,0,0,5,4,6] [] [] t118591 = true := by
  decide +kernel
def t118590 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t118590_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,0,0,5,4,6] [11] [] t118590 = true := by
  decide +kernel
def t118589 : CertTree := (.branch false t158145 [(2,t158146),(5,t158147),(7,t158148)])
theorem t118589_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,0,5,4,7] [] [] t118589 = true := by
  dsimp only [t118589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158145_ok,t158146_ok,t158147_ok,t158148_ok]
  decide +kernel
def t83826 : CertTree := (.advance 1 3 t121124)
theorem t83826_ok : checkTreeNode 12 85 11 [1,9,2,0,5,0,8,6,0,3,4] [] [] t83826 = true := by
  dsimp only [t83826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121124_ok]
  decide +kernel
def t83825 : CertTree := (.conflictDup 5 7 8 11)
theorem t83825_ok : checkTreeNode 12 85 11 [1,0,2,0,5,8,9,6,10,3,4] [] [] t83825 = true := by
  decide +kernel
def t83824 : CertTree := (.conflictDup 3 5 6 8)
theorem t83824_ok : checkTreeNode 12 85 11 [1,0,2,10,5,8,9,6,0,3,4] [] [] t83824 = true := by
  decide +kernel
def t83823 : CertTree := (.conflictDup 0 3 4 6)
theorem t83823_ok : checkTreeNode 12 85 11 [1,10,2,0,5,8,9,6,0,3,4] [] [] t83823 = true := by
  decide +kernel
def t83822 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83822_ok : checkTreeNode 12 85 11 [1,0,2,0,5,8,9,6,0,3,4] [10] [] t83822 = true := by
  decide +kernel
def t83821 : CertTree := (.advance 1 3 t121123)
theorem t83821_ok : checkTreeNode 12 85 11 [1,9,2,0,5,8,0,6,0,3,4] [] [] t83821 = true := by
  dsimp only [t83821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121123_ok]
  decide +kernel
def t83820 : CertTree := (.advance 1 3 t121122)
theorem t83820_ok : checkTreeNode 12 85 11 [1,9,2,0,5,0,6,8,0,3,4] [] [] t83820 = true := by
  dsimp only [t83820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121122_ok]
  decide +kernel
def t83819 : CertTree := (.conflictDup 4 6 8 10)
theorem t83819_ok : checkTreeNode 12 85 11 [1,0,2,0,5,8,6,9,10,3,4] [] [] t83819 = true := by
  decide +kernel
def t83818 : CertTree := (.conflictDup 3 5 6 8)
theorem t83818_ok : checkTreeNode 12 85 11 [1,0,2,10,5,8,6,9,0,3,4] [] [] t83818 = true := by
  decide +kernel
def t83817 : CertTree := (.conflictDup 0 3 4 6)
theorem t83817_ok : checkTreeNode 12 85 11 [1,10,2,0,5,8,6,9,0,3,4] [] [] t83817 = true := by
  decide +kernel
def t83816 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83816_ok : checkTreeNode 12 85 11 [1,0,2,0,5,8,6,9,0,3,4] [10] [] t83816 = true := by
  decide +kernel
def t83815 : CertTree := (.advance 0 3 t121121)
theorem t83815_ok : checkTreeNode 12 85 11 [1,8,2,0,5,0,6,0,0,3,4] [] [] t83815 = true := by
  dsimp only [t83815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121121_ok]
  decide +kernel
def t83814 : CertTree := (.conflictDup 6 8 8 11)
theorem t83814_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,9,8,10,3,4] [] [] t83814 = true := by
  decide +kernel
def t83813 : CertTree := (.conflictDup 2 5 6 8)
theorem t83813_ok : checkTreeNode 12 85 11 [1,0,2,10,5,6,9,8,0,3,4] [] [] t83813 = true := by
  decide +kernel
def t83812 : CertTree := (.conflictDup 0 2 4 6)
theorem t83812_ok : checkTreeNode 12 85 11 [1,10,2,0,5,6,9,8,0,3,4] [] [] t83812 = true := by
  decide +kernel
def t83811 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83811_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,9,8,0,3,4] [10] [] t83811 = true := by
  decide +kernel
def t83810 : CertTree := (.conflictDup 6 8 8 11)
theorem t83810_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,8,9,10,3,4] [] [] t83810 = true := by
  decide +kernel
def t83809 : CertTree := (.conflictDup 2 5 6 8)
theorem t83809_ok : checkTreeNode 12 85 11 [1,0,2,10,5,6,8,9,0,3,4] [] [] t83809 = true := by
  decide +kernel
def t83808 : CertTree := (.conflictDup 0 2 4 6)
theorem t83808_ok : checkTreeNode 12 85 11 [1,10,2,0,5,6,8,9,0,3,4] [] [] t83808 = true := by
  decide +kernel
def t83807 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83807_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,8,9,0,3,4] [10] [] t83807 = true := by
  decide +kernel
def t80872 : CertTree := (.branch false t118590 [(2,t118591),(4,t118592),(6,t118593),(7,t118594)])
theorem t80872_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,0,5,4,6] [] [] t80872 = true := by
  dsimp only [t80872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118590_ok,t118591_ok,t118592_ok,t118593_ok,t118594_ok]
  decide +kernel
def t80871 : CertTree := (.conflictDup 6 8 8 11)
theorem t80871_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,10,5,4,7] [] [] t80871 = true := by
  decide +kernel
def t80870 : CertTree := (.conflictDup 5 7 8 11)
theorem t80870_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,6,0,5,4,7] [] [] t80870 = true := by
  decide +kernel
def t80869 : CertTree := (.advance 9 11 t118589)
theorem t80869_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,6,0,5,4,7] [] [] t80869 = true := by
  dsimp only [t80869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118589_ok]
  decide +kernel
def t80868 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t80868_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,6,0,5,4,7] [] [] t80868 = true := by
  decide +kernel
def t80867 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t80867_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,0,5,4,7] [10] [] t80867 = true := by
  decide +kernel
def t80866 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t80866_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,10,5,4,7] [] [] t80866 = true := by
  decide +kernel
def t80865 : CertTree := (.conflictDup 4 6 8 11)
theorem t80865_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,8,0,5,4,7] [] [] t80865 = true := by
  decide +kernel
def t80864 : CertTree := (.conflictDup 3 5 8 11)
theorem t80864_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,8,0,5,4,7] [] [] t80864 = true := by
  decide +kernel
def t80863 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t80863_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,8,0,5,4,7] [] [] t80863 = true := by
  decide +kernel
def t80862 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t80862_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,0,5,4,7] [10] [] t80862 = true := by
  decide +kernel
def t47798 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47798_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,8,6,9,3,4] [] [] t47798 = true := by
  decide +kernel
def t47797 : CertTree := (.conflictDup 4 6 6 8)
theorem t47797_ok : checkTreeNode 12 85 10 [1,0,2,0,5,9,8,6,0,3,4] [] [] t47797 = true := by
  decide +kernel
def t47796 : CertTree := (.conflictDup 3 5 6 8)
theorem t47796_ok : checkTreeNode 12 85 10 [1,0,2,9,5,0,8,6,0,3,4] [] [] t47796 = true := by
  decide +kernel
def t47795 : CertTree := (.advance 0 2 t83826)
theorem t47795_ok : checkTreeNode 12 85 10 [1,9,2,0,5,0,8,6,0,3,4] [] [] t47795 = true := by
  dsimp only [t47795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83826_ok]
  decide +kernel
def t47794 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47794_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,8,6,0,3,4] [9] [] t47794 = true := by
  decide +kernel
def t47793 : CertTree := (.dual 10001 [(217,p 0x1120e60e728d1883122082),(1522,p 0x1120e60e728b14830e1882),(218,p 0x111ce60e728b14830e1882),(434,p 0xe738b10830e1882)] [])
theorem t47793_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,0,6,9,3,4] [] [] t47793 = true := by
  decide +kernel
def t47792 : CertTree := (.branch false t83822 [(1,t83823),(3,t83824),(8,t83825)])
theorem t47792_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,9,6,0,3,4] [] [] t47792 = true := by
  dsimp only [t47792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83822_ok,t83823_ok,t83824_ok,t83825_ok]
  decide +kernel
def t47791 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47791_ok : checkTreeNode 12 85 10 [1,0,2,9,5,8,0,6,0,3,4] [] [] t47791 = true := by
  decide +kernel
def t47790 : CertTree := (.advance 0 2 t83821)
theorem t47790_ok : checkTreeNode 12 85 10 [1,9,2,0,5,8,0,6,0,3,4] [] [] t47790 = true := by
  dsimp only [t47790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83821_ok]
  decide +kernel
def t47789 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47789_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,0,6,0,3,4] [9] [] t47789 = true := by
  decide +kernel
def t47788 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t47788_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,6,8,9,3,4] [] [] t47788 = true := by
  decide +kernel
def t47787 : CertTree := (.conflictDup 4 6 6 8)
theorem t47787_ok : checkTreeNode 12 85 10 [1,0,2,0,5,9,6,8,0,3,4] [] [] t47787 = true := by
  decide +kernel
def t47786 : CertTree := (.conflictDup 3 5 6 8)
theorem t47786_ok : checkTreeNode 12 85 10 [1,0,2,9,5,0,6,8,0,3,4] [] [] t47786 = true := by
  decide +kernel
def t47785 : CertTree := (.advance 0 2 t83820)
theorem t47785_ok : checkTreeNode 12 85 10 [1,9,2,0,5,0,6,8,0,3,4] [] [] t47785 = true := by
  dsimp only [t47785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83820_ok]
  decide +kernel
def t47784 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47784_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,6,8,0,3,4] [9] [] t47784 = true := by
  decide +kernel
def t47783 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t47783_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,6,0,9,3,4] [] [] t47783 = true := by
  decide +kernel
def t47782 : CertTree := (.branch false t83816 [(1,t83817),(3,t83818),(8,t83819)])
theorem t47782_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,6,9,0,3,4] [] [] t47782 = true := by
  dsimp only [t47782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83816_ok,t83817_ok,t83818_ok,t83819_ok]
  decide +kernel
def t47781 : CertTree := (.conflictDup 3 5 5 7)
theorem t47781_ok : checkTreeNode 12 85 10 [1,0,2,9,5,8,6,0,0,3,4] [] [] t47781 = true := by
  decide +kernel
def t47780 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t47780_ok : checkTreeNode 12 85 10 [1,9,2,0,5,8,6,0,0,3,4] [] [] t47780 = true := by
  decide +kernel
def t47779 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t47779_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,6,0,0,3,4] [9] [] t47779 = true := by
  decide +kernel
def t47778 : CertTree := (.advance 1 3 t83815)
theorem t47778_ok : checkTreeNode 12 85 10 [1,8,2,0,5,0,6,0,0,3,4] [] [] t47778 = true := by
  dsimp only [t47778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83815_ok]
  decide +kernel
def t47777 : CertTree := (.dual 10001 [(217,p 0x1120e60e728d1883122082),(1522,p 0x1120e60e728b14830e1882),(218,p 0x111ce60e728b14830e1882),(434,p 0xe738b10830e1882)] [])
theorem t47777_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,0,8,9,3,4] [] [] t47777 = true := by
  decide +kernel
def t47776 : CertTree := (.branch false t83811 [(1,t83812),(3,t83813),(8,t83814)])
theorem t47776_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,9,8,0,3,4] [] [] t47776 = true := by
  dsimp only [t47776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83811_ok,t83812_ok,t83813_ok,t83814_ok]
  decide +kernel
def t47775 : CertTree := (.conflictDup 2 4 4 6)
theorem t47775_ok : checkTreeNode 12 85 10 [1,0,2,9,5,6,0,8,0,3,4] [] [] t47775 = true := by
  decide +kernel
def t47774 : CertTree := (.conflictDup 1 3 4 6)
theorem t47774_ok : checkTreeNode 12 85 10 [1,9,2,0,5,6,0,8,0,3,4] [] [] t47774 = true := by
  decide +kernel
def t47773 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47773_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,0,8,0,3,4] [9] [] t47773 = true := by
  decide +kernel
def t47772 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t47772_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,8,0,9,3,4] [] [] t47772 = true := by
  decide +kernel
def t47771 : CertTree := (.branch false t83807 [(1,t83808),(3,t83809),(8,t83810)])
theorem t47771_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,8,9,0,3,4] [] [] t47771 = true := by
  dsimp only [t47771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83807_ok,t83808_ok,t83809_ok,t83810_ok]
  decide +kernel
def t47770 : CertTree := (.conflictDup 3 5 5 7)
theorem t47770_ok : checkTreeNode 12 85 10 [1,0,2,9,5,6,8,0,0,3,4] [] [] t47770 = true := by
  decide +kernel
def t47769 : CertTree := (.conflictDup 1 3 4 6)
theorem t47769_ok : checkTreeNode 12 85 10 [1,9,2,0,5,6,8,0,0,3,4] [] [] t47769 = true := by
  decide +kernel
def t47768 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t47768_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,8,0,0,3,4] [9] [] t47768 = true := by
  decide +kernel
def t45370 : CertTree := (.advance 9 11 t80872)
theorem t45370_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,0,5,4,6] [] [] t45370 = true := by
  dsimp only [t45370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80872_ok]
  decide +kernel
def t45369 : CertTree := (.branch false t80867 [(2,t80868),(3,t80869),(5,t80870),(7,t80871)])
theorem t45369_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,0,5,4,7] [] [] t45369 = true := by
  dsimp only [t45369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80867_ok,t80868_ok,t80869_ok,t80870_ok,t80871_ok]
  decide +kernel
def t45368 : CertTree := (.branch false t80862 [(2,t80863),(3,t80864),(5,t80865),(7,t80866)])
theorem t45368_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,0,5,4,7] [] [] t45368 = true := by
  dsimp only [t45368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80862_ok,t80863_ok,t80864_ok,t80865_ok,t80866_ok]
  decide +kernel
def t24397 : CertTree := (.dual 10001 [(263,p 0x2e990628f1883162882),(790,p 0x2688e628d1483122082),(789,p 0x89e318a14840e1882)] [])
theorem t24397_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,0,6,8,3,4] [] [] t24397 = true := by
  decide +kernel
def t24396 : CertTree := (.branch false t47794 [(1,t47795),(3,t47796),(5,t47797),(8,t47798)])
theorem t24396_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,8,6,0,3,4] [] [] t24396 = true := by
  dsimp only [t24396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47794_ok,t47795_ok,t47796_ok,t47797_ok,t47798_ok]
  decide +kernel
def t24395 : CertTree := (.branch false t47789 [(1,t47790),(3,t47791),(6,t47792),(8,t47793)])
theorem t24395_ok : checkTreeNode 12 85 9 [1,0,2,0,5,8,0,6,0,3,4] [] [] t24395 = true := by
  dsimp only [t24395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47789_ok,t47790_ok,t47791_ok,t47792_ok,t47793_ok]
  decide +kernel
def t24394 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t24394_ok : checkTreeNode 12 85 9 [1,0,2,8,5,0,0,6,0,3,4] [] [] t24394 = true := by
  decide +kernel
def t24393 : CertTree := (.dual 10004 [(556,p 0xb96941544831468c41852082902),(1111,p 0x2e525044f18c5162906),(2222,p 0x1e318c)] [])
theorem t24393_ok : checkTreeNode 12 85 9 [1,8,2,0,5,0,0,6,0,3,4] [] [] t24393 = true := by
  decide +kernel
def t24392 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t24392_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,0,6,0,3,4] [8] [] t24392 = true := by
  decide +kernel
def t24391 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t24391_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,6,0,8,3,4] [] [] t24391 = true := by
  decide +kernel
def t24390 : CertTree := (.branch false t47784 [(1,t47785),(3,t47786),(5,t47787),(8,t47788)])
theorem t24390_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,6,8,0,3,4] [] [] t24390 = true := by
  dsimp only [t24390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47784_ok,t47785_ok,t47786_ok,t47787_ok,t47788_ok]
  decide +kernel
def t24389 : CertTree := (.branch false t47779 [(1,t47780),(3,t47781),(7,t47782),(8,t47783)])
theorem t24389_ok : checkTreeNode 12 85 9 [1,0,2,0,5,8,6,0,0,3,4] [] [] t24389 = true := by
  dsimp only [t24389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47779_ok,t47780_ok,t47781_ok,t47782_ok,t47783_ok]
  decide +kernel
def t24388 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t24388_ok : checkTreeNode 12 85 9 [1,0,2,8,5,0,6,0,0,3,4] [] [] t24388 = true := by
  decide +kernel
def t24387 : CertTree := (.advance 0 2 t47778)
theorem t24387_ok : checkTreeNode 12 85 9 [1,8,2,0,5,0,6,0,0,3,4] [] [] t24387 = true := by
  dsimp only [t24387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47778_ok]
  decide +kernel
def t24386 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t24386_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,6,0,0,3,4] [8] [] t24386 = true := by
  decide +kernel
def t24385 : CertTree := (.conflictDup 4 6 8 10)
theorem t24385_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,0,0,8,3,4] [] [] t24385 = true := by
  decide +kernel
def t24384 : CertTree := (.branch false t47773 [(1,t47774),(3,t47775),(6,t47776),(8,t47777)])
theorem t24384_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,0,8,0,3,4] [] [] t24384 = true := by
  dsimp only [t24384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47773_ok,t47774_ok,t47775_ok,t47776_ok,t47777_ok]
  decide +kernel
def t24383 : CertTree := (.branch false t47768 [(1,t47769),(3,t47770),(7,t47771),(8,t47772)])
theorem t24383_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,8,0,0,3,4] [] [] t24383 = true := by
  dsimp only [t24383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47768_ok,t47769_ok,t47770_ok,t47771_ok,t47772_ok]
  decide +kernel
def t24382 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t24382_ok : checkTreeNode 12 85 9 [1,0,2,8,5,6,0,0,0,3,4] [] [] t24382 = true := by
  decide +kernel
def t24381 : CertTree := (.conflictDup 0 3 4 6)
theorem t24381_ok : checkTreeNode 12 85 9 [1,8,2,0,5,6,0,0,0,3,4] [] [] t24381 = true := by
  decide +kernel
def t24380 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t24380_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,0,0,0,3,4] [8] [] t24380 = true := by
  decide +kernel
def t23000 : CertTree := (.conflictDup 6 8 8 11)
theorem t23000_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,8,5,4,6] [] [] t23000 = true := by
  decide +kernel
def t22999 : CertTree := (.conflictDup 5 7 8 11)
theorem t22999_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,0,5,4,6] [] [] t22999 = true := by
  decide +kernel
def t22998 : CertTree := (.dual 10000 [(1667,p 0x54841c78c628b1c318818c2),(1666,p 0x942078c628b1c318818c2),(3334,p 0x2108)] [])
theorem t22998_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,0,5,4,6] [] [] t22998 = true := by
  decide +kernel
def t22997 : CertTree := (.dual 10002 [(833,p 0x5ca41c79e314824418820c2),(834,p 0x54941c79a294824418820c2),(3333,p 0x1a294a)] [])
theorem t22997_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,0,5,4,6] [] [] t22997 = true := by
  decide +kernel
def t22996 : CertTree := (.conflictDup 1 3 9 11)
theorem t22996_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,0,5,4,6] [] [] t22996 = true := by
  decide +kernel
def t22995 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22995_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,0,5,4,6] [8] [] t22995 = true := by
  decide +kernel
def t22994 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22994_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,8,5,4,6] [] [] t22994 = true := by
  decide +kernel
def t22993 : CertTree := (.conflictDup 5 7 8 11)
theorem t22993_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,0,5,4,6] [] [] t22993 = true := by
  decide +kernel
def t22992 : CertTree := (.conflictDup 4 6 8 11)
theorem t22992_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,0,5,4,6] [] [] t22992 = true := by
  decide +kernel
def t22991 : CertTree := (.advance 8 10 t45370)
theorem t22991_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,0,5,4,6] [] [] t22991 = true := by
  dsimp only [t22991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45370_ok]
  decide +kernel
def t22990 : CertTree := (.conflictDup 1 3 9 11)
theorem t22990_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,0,5,4,6] [] [] t22990 = true := by
  decide +kernel
def t22989 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22989_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,0,5,4,6] [8] [] t22989 = true := by
  decide +kernel
def t22988 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t22988_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,8,5,4,7] [] [] t22988 = true := by
  decide +kernel
def t22987 : CertTree := (.dual 10000 [(833,p 0x5ca41c420c3cd24418820c2),(834,p 0x26420e34b1c318818c2),(833,p 0x42102c91c318818c2),(2500,p 0x162108)] [])
theorem t22987_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,0,5,4,7] [] [] t22987 = true := by
  decide +kernel
def t22986 : CertTree := (.advance 8 10 t45369)
theorem t22986_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,0,5,4,7] [] [] t22986 = true := by
  dsimp only [t22986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45369_ok]
  decide +kernel
def t22985 : CertTree := (.dual 9998 [(256,p 0x5ca41c89e39482c518828c2),(513,p 0x5ca41c89e314824418820c2),(769,p 0x54941c79a314824418820c2),(2052,p 0x1a294a)] [])
theorem t22985_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,0,5,4,7] [] [] t22985 = true := by
  decide +kernel
def t22984 : CertTree := (.conflictDup 0 3 9 11)
theorem t22984_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,0,5,4,7] [] [] t22984 = true := by
  decide +kernel
def t22983 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22983_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,0,5,4,7] [8] [] t22983 = true := by
  decide +kernel
def t22982 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22982_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,8,5,4,7] [] [] t22982 = true := by
  decide +kernel
def t22981 : CertTree := (.advance 8 10 t45368)
theorem t22981_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,0,5,4,7] [] [] t22981 = true := by
  dsimp only [t22981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45368_ok]
  decide +kernel
def t22980 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t22980_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,0,5,4,7] [] [] t22980 = true := by
  decide +kernel
def t22979 : CertTree := (.dual 9 [(1,p 0x5d544731439882c518828c2),(1,p 0x89e318c),(1,p 0x318c)] [])
theorem t22979_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,0,5,4,7] [] [] t22979 = true := by
  decide +kernel
def t22978 : CertTree := (.conflictDup 0 3 9 11)
theorem t22978_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,0,5,4,7] [] [] t22978 = true := by
  decide +kernel
def t22977 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22977_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,0,5,4,7] [8] [] t22977 = true := by
  decide +kernel
def t11669 : CertTree := (.branch false t24392 [(1,t24393),(3,t24394),(5,t24395),(6,t24396),(8,t24397)])
theorem t11669_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,0,6,0,3,4] [] [] t11669 = true := by
  dsimp only [t11669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24392_ok,t24393_ok,t24394_ok,t24395_ok,t24396_ok,t24397_ok]
  decide +kernel
def t11668 : CertTree := (.branch false t24386 [(1,t24387),(3,t24388),(5,t24389),(7,t24390),(8,t24391)])
theorem t11668_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,6,0,0,3,4] [] [] t11668 = true := by
  dsimp only [t11668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24386_ok,t24387_ok,t24388_ok,t24389_ok,t24390_ok,t24391_ok]
  decide +kernel
def t11667 : CertTree := (.branch false t24380 [(1,t24381),(3,t24382),(6,t24383),(7,t24384),(8,t24385)])
theorem t11667_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,0,0,0,3,4] [] [] t11667 = true := by
  dsimp only [t11667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24380_ok,t24381_ok,t24382_ok,t24383_ok,t24384_ok,t24385_ok]
  decide +kernel
def t11168 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t11168_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,7,5,4,6] [] [] t11168 = true := by
  decide +kernel
def t11167 : CertTree := (.branch false t22995 [(2,t22996),(3,t22997),(4,t22998),(5,t22999),(7,t23000)])
theorem t11167_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,0,5,4,6] [] [] t11167 = true := by
  dsimp only [t11167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22995_ok,t22996_ok,t22997_ok,t22998_ok,t22999_ok,t23000_ok]
  decide +kernel
def t11166 : CertTree := (.branch false t22989 [(2,t22990),(3,t22991),(4,t22992),(6,t22993),(7,t22994)])
theorem t11166_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,0,5,4,6] [] [] t11166 = true := by
  dsimp only [t11166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22989_ok,t22990_ok,t22991_ok,t22992_ok,t22993_ok,t22994_ok]
  decide +kernel
def t11165 : CertTree := (.dual 10001 [(1667,p 0xaa278c628b1c318818c2),(1666,p 0x99e68c628b1c318818c2),(1667,p 0x3c63182108),(1667,p 0x739c2108)] [])
theorem t11165_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,0,5,4,6] [] [] t11165 = true := by
  decide +kernel
def t11164 : CertTree := (.dual 10002 [(1667,p 0xba679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t11164_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,0,5,4,6] [] [] t11164 = true := by
  decide +kernel
def t11163 : CertTree := (.conflictDup 0 3 9 11)
theorem t11163_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,0,5,4,6] [] [] t11163 = true := by
  decide +kernel
def t11162 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t11162_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,0,5,4,6] [7] [] t11162 = true := by
  decide +kernel
def t11161 : CertTree := (.branch false t22983 [(2,t22984),(3,t22985),(4,t22986),(5,t22987),(7,t22988)])
theorem t11161_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,5,4,7] [] [] t11161 = true := by
  dsimp only [t11161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22983_ok,t22984_ok,t22985_ok,t22986_ok,t22987_ok,t22988_ok]
  decide +kernel
def t11160 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d6816b39344f34518828c2),(1,p 0x2e5ad42d6916b4113cd2c418820c2),(2,p 0x2e5ad42d6916b4113cd24418820c2),(3,p 0x172d6a16b48f34b1c318818c2),(1,p 0x5cb5a86962108),(15,p 0x5ad6)] [])
theorem t11160_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,7,5,4,0] [] [] t11160 = true := by
  decide +kernel
def t11159 : CertTree := (.dual 10000 [(1333,p 0x5cb5a85ad254941c420c3cd24418820c2),(667,p 0x2e5ad42d6926420e3cb1c318818c2),(667,p 0x172d6a162108)] [])
theorem t11159_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,6,0,5,4,0] [] [] t11159 = true := by
  decide +kernel
def t11158 : CertTree := (.dual 10001 [(417,p 0x5cb5a85ad25ca41c990628f2c518828c2),(416,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(834,p 0x5cb5a85ad24c841c78e628b1c318818c2)] [])
theorem t11158_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,6,0,5,4,0] [] [] t11158 = true := by
  decide +kernel
def t11157 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11157_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,6,0,5,4,0] [] [] t11157 = true := by
  decide +kernel
def t11156 : CertTree := (.conflictDup 1 3 8 10)
theorem t11156_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,6,0,5,4,0] [] [] t11156 = true := by
  decide +kernel
def t11155 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t11155_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,5,4,0] [7] [] t11155 = true := by
  decide +kernel
def t11154 : CertTree := (.branch false t22977 [(2,t22978),(3,t22979),(5,t22980),(6,t22981),(7,t22982)])
theorem t11154_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,5,4,7] [] [] t11154 = true := by
  dsimp only [t11154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22977_ok,t22978_ok,t22979_ok,t22980_ok,t22981_ok,t22982_ok]
  decide +kernel
def t11153 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t11153_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,7,5,4,0] [] [] t11153 = true := by
  decide +kernel
def t11152 : CertTree := (.dual 10001 [(417,p 0x5cb5a85ad25ca41c990628f2c518828c2),(416,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(834,p 0x5cb5a85ad24c841c78e628b1c318818c2)] [])
theorem t11152_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,0,5,4,0] [] [] t11152 = true := by
  decide +kernel
def t11151 : CertTree := (.dual 10003 [(435,p 0x5cb5a85ad25d728e614729134618830c2),(145,p 0x5cb5a85ad25d524e610728f34618830c2),(1014,p 0x2e5ad42d692678e730b1c318818c2)] [])
theorem t11151_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,0,5,4,0] [] [] t11151 = true := by
  decide +kernel
def t11150 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25d544731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11150_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,0,5,4,0] [] [] t11150 = true := by
  decide +kernel
def t11149 : CertTree := (.conflictDup 1 3 8 10)
theorem t11149_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,0,5,4,0] [] [] t11149 = true := by
  decide +kernel
def t11148 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a4ba688e628d2c418820c2),(2,p 0xb96b50b5a4ba288e628d24418820c2),(3,p 0xb96b50b5a48a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t11148_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,5,4,0] [7] [] t11148 = true := by
  decide +kernel
def t4750 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4750_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,0,6,3,4] [] [] t4750 = true := by
  decide +kernel
def t4749 : CertTree := (.advance 9 11 t11669)
theorem t4749_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,6,0,3,4] [] [] t4749 = true := by
  dsimp only [t4749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11669_ok]
  decide +kernel
def t4748 : CertTree := (.advance 9 11 t11668)
theorem t4748_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,6,0,0,3,4] [] [] t4748 = true := by
  dsimp only [t4748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11668_ok]
  decide +kernel
def t4747 : CertTree := (.advance 9 11 t11667)
theorem t4747_ok : checkTreeNode 12 85 7 [1,0,2,0,5,6,0,0,0,3,4] [] [] t4747 = true := by
  dsimp only [t4747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11667_ok]
  decide +kernel
def t4746 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t4746_ok : checkTreeNode 12 85 7 [1,0,2,6,5,0,0,0,0,3,4] [] [] t4746 = true := by
  decide +kernel
def t4745 : CertTree := (.conflictDup 0 2 9 11)
theorem t4745_ok : checkTreeNode 12 85 7 [1,6,2,0,5,0,0,0,0,3,4] [] [] t4745 = true := by
  decide +kernel
def t4744 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4744_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,0,0,3,4] [6] [] t4744 = true := by
  decide +kernel
def t4539 : CertTree := (.branch false t11162 [(2,t11163),(3,t11164),(4,t11165),(5,t11166),(6,t11167),(7,t11168)])
theorem t4539_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,5,4,6] [] [] t4539 = true := by
  dsimp only [t4539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11162_ok,t11163_ok,t11164_ok,t11165_ok,t11166_ok,t11167_ok,t11168_ok]
  decide +kernel
def t4538 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t4538_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,6,5,4,0] [] [] t4538 = true := by
  decide +kernel
def t4537 : CertTree := (.branch false t11155 [(2,t11156),(3,t11157),(4,t11158),(5,t11159),(7,t11160),(10,t11161)])
theorem t4537_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,6,0,5,4,0] [] [] t4537 = true := by
  dsimp only [t4537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11155_ok,t11156_ok,t11157_ok,t11158_ok,t11159_ok,t11160_ok,t11161_ok]
  decide +kernel
def t4536 : CertTree := (.dual 9 [(1,p 0xb96b50b5a4ba641cc3cd24418820c2),(1,p 0xb96b50b5a499e39cc34b1c318818c2),(1,p 0x2e5ad41ce7162108)] [])
theorem t4536_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,0,0,5,4,0] [] [] t4536 = true := by
  decide +kernel
def t4535 : CertTree := (.branch false t11148 [(2,t11149),(3,t11150),(5,t11151),(6,t11152),(7,t11153),(10,t11154)])
theorem t4535_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,0,0,5,4,0] [] [] t4535 = true := by
  dsimp only [t4535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11148_ok,t11149_ok,t11150_ok,t11151_ok,t11152_ok,t11153_ok,t11154_ok]
  decide +kernel
def t4534 : CertTree := (.dual 10002 [(1667,p 0xb96b50b5a4aa679a314824418820c2),(1666,p 0x172d6a2279a294a),(1667,p 0xb5ac79a294a)] [])
theorem t4534_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,0,0,5,4,0] [] [] t4534 = true := by
  decide +kernel
def t4533 : CertTree := (.conflictDup 0 3 8 10)
theorem t4533_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,0,5,4,0] [] [] t4533 = true := by
  decide +kernel
def t4532 : CertTree := (.dual 48 [(2,p 0x172d6a16b4975d344f34518828c2),(1,p 0x172d6a16b4974d13cd2c418820c2),(2,p 0x172d6a16b4974513cd24418820c2),(3,p 0x172d6a16b49144f34b1c318818c2),(1,p 0x5cb5a889e6962108),(15,p 0x5ad6)] [])
theorem t4532_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,5,4,0] [6] [] t4532 = true := by
  decide +kernel
def t1681 : CertTree := (.branch false t4744 [(1,t4745),(3,t4746),(5,t4747),(6,t4748),(7,t4749),(8,t4750)])
theorem t1681_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,0,0,0,3,4] [] [] t1681 = true := by
  dsimp only [t1681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4744_ok,t4745_ok,t4746_ok,t4747_ok,t4748_ok,t4749_ok,t4750_ok]
  decide +kernel
def t1680 : CertTree := (.conflictDup 2 4 9 11)
theorem t1680_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,0,0,0,3,4] [] [] t1680 = true := by
  decide +kernel
def t1679 : CertTree := (.conflictDup 1 3 9 11)
theorem t1679_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,0,0,0,3,4] [] [] t1679 = true := by
  decide +kernel
def t1678 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t1678_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,0,0,3,4] [5] [] t1678 = true := by
  decide +kernel
def t1566 : CertTree := (.dual 10000 [(312,p 0xbaeba689e68c41852082902),(313,p 0xbae9a689e58a41842082102),(625,p 0xbaa9a279a48841842082102),(2500,p 0xba689e6962108),(1875,p 0x9a279a294a)] [])
theorem t1566_ok : checkTreeNode 12 85 6 [1,2,5,0,0,0,0,0,0,0,4] [] [] t1566 = true := by
  decide +kernel
def t1565 : CertTree := (.dual 48 [(2,p 0x175d75d344f34518828c2),(1,p 0x175d74d13cd2c418820c2),(2,p 0x175d74513cd24418820c2),(3,p 0x175d144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t1565_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,0,0,0,4] [5] [] t1565 = true := by
  decide +kernel
def t1563 : CertTree := (.branch false t4532 [(2,t4533),(3,t4534),(4,t4535),(5,t4536),(6,t4537),(7,t4538),(10,t4539)])
theorem t1563_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,0,5,4,0] [] [] t1563 = true := by
  dsimp only [t1563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4532_ok,t4533_ok,t4534_ok,t4535_ok,t4536_ok,t4537_ok,t4538_ok,t4539_ok]
  decide +kernel
end Pure12L85
