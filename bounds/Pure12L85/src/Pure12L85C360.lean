import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206056 : CertTree := (.conflictDup 4 7 7 11)
theorem t206056_ok : checkTreeNode 12 85 15 [1,6,0,13,4,5,14,3,8,10,2] [] [] t206056 = true := by
  decide +kernel
def t206055 : CertTree := (.conflictDup 1 3 8 11)
theorem t206055_ok : checkTreeNode 12 85 15 [1,6,14,13,4,5,0,3,8,10,2] [] [] t206055 = true := by
  decide +kernel
def t206054 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t206054_ok : checkTreeNode 12 85 15 [1,6,0,13,4,5,0,3,8,10,2] [14] [] t206054 = true := by
  decide +kernel
def t196389 : CertTree := (.conflictDup 2 4 8 11)
theorem t196389_ok : checkTreeNode 12 85 14 [1,6,12,11,4,5,0,3,13,8,2] [] [] t196389 = true := by
  decide +kernel
def t196388 : CertTree := (.conflictDup 1 3 5 7)
theorem t196388_ok : checkTreeNode 12 85 14 [1,6,12,11,4,5,13,3,0,8,2] [] [] t196388 = true := by
  decide +kernel
def t196387 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196387_ok : checkTreeNode 12 85 14 [1,6,12,11,4,5,0,3,0,8,2] [13] [] t196387 = true := by
  decide +kernel
def t196386 : CertTree := (.conflictDup 4 7 8 11)
theorem t196386_ok : checkTreeNode 12 85 14 [1,6,11,0,4,5,13,3,12,8,2] [] [] t196386 = true := by
  decide +kernel
def t196385 : CertTree := (.conflictDup 3 6 8 11)
theorem t196385_ok : checkTreeNode 12 85 14 [1,6,11,13,4,5,0,3,12,8,2] [] [] t196385 = true := by
  decide +kernel
def t196384 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t196384_ok : checkTreeNode 12 85 14 [1,6,11,0,4,5,0,3,12,8,2] [13] [] t196384 = true := by
  decide +kernel
def t196383 : CertTree := (.conflictDup 2 4 8 11)
theorem t196383_ok : checkTreeNode 12 85 14 [1,6,11,12,4,5,0,3,13,8,2] [] [] t196383 = true := by
  decide +kernel
def t196382 : CertTree := (.conflictDup 3 5 6 8)
theorem t196382_ok : checkTreeNode 12 85 14 [1,6,11,12,4,5,13,3,0,8,2] [] [] t196382 = true := by
  decide +kernel
def t196381 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196381_ok : checkTreeNode 12 85 14 [1,6,11,12,4,5,0,3,0,8,2] [13] [] t196381 = true := by
  decide +kernel
def t196380 : CertTree := (.conflictDup 5 7 8 10)
theorem t196380_ok : checkTreeNode 12 85 14 [1,6,0,0,4,5,13,3,8,10,2] [] [] t196380 = true := by
  decide +kernel
def t196379 : CertTree := (.branch false t206054 [(2,t206055),(6,t206056)])
theorem t196379_ok : checkTreeNode 12 85 14 [1,6,0,13,4,5,0,3,8,10,2] [] [] t196379 = true := by
  dsimp only [t196379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206054_ok,t206055_ok,t206056_ok]
  decide +kernel
def t196378 : CertTree := (.conflictDup 0 3 8 11)
theorem t196378_ok : checkTreeNode 12 85 14 [1,6,13,0,4,5,0,3,8,10,2] [] [] t196378 = true := by
  decide +kernel
def t196377 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t196377_ok : checkTreeNode 12 85 14 [1,6,0,0,4,5,0,3,8,10,2] [13] [] t196377 = true := by
  decide +kernel
def t196376 : CertTree := (.conflictDup 4 7 8 11)
theorem t196376_ok : checkTreeNode 12 85 14 [1,6,10,0,4,5,13,3,8,12,2] [] [] t196376 = true := by
  decide +kernel
def t196375 : CertTree := (.conflictDup 3 6 8 11)
theorem t196375_ok : checkTreeNode 12 85 14 [1,6,10,13,4,5,0,3,8,12,2] [] [] t196375 = true := by
  decide +kernel
def t196374 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t196374_ok : checkTreeNode 12 85 14 [1,6,10,0,4,5,0,3,8,12,2] [13] [] t196374 = true := by
  decide +kernel
def t176210 : CertTree := (.dual 10 [(1,p 0x4c931478a41852082902)] [])
theorem t176210_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,5,3,12,9,2] [] [] t176210 = true := by
  decide +kernel
def t176209 : CertTree := (.conflictDup 0 3 5 7)
theorem t176209_ok : checkTreeNode 12 85 13 [1,6,10,0,4,12,5,3,0,9,2] [] [] t176209 = true := by
  decide +kernel
def t176208 : CertTree := (.conflictDup 1 3 3 5)
theorem t176208_ok : checkTreeNode 12 85 13 [1,6,10,12,4,0,5,3,0,9,2] [] [] t176208 = true := by
  decide +kernel
def t176207 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176207_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,5,3,0,9,2] [12] [] t176207 = true := by
  decide +kernel
def t176206 : CertTree := (.conflictDup 0 3 8 10)
theorem t176206_ok : checkTreeNode 12 85 13 [1,10,7,0,4,5,0,3,12,6,2] [] [] t176206 = true := by
  decide +kernel
def t176205 : CertTree := (.conflictDup 1 3 5 7)
theorem t176205_ok : checkTreeNode 12 85 13 [1,10,7,0,4,5,12,3,0,6,2] [] [] t176205 = true := by
  decide +kernel
def t176204 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t176204_ok : checkTreeNode 12 85 13 [1,10,7,12,4,5,0,3,0,6,2] [] [] t176204 = true := by
  decide +kernel
def t176203 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176203_ok : checkTreeNode 12 85 13 [1,10,7,0,4,5,0,3,0,6,2] [12] [] t176203 = true := by
  decide +kernel
def t176202 : CertTree := (.conflictDup 4 7 8 11)
theorem t176202_ok : checkTreeNode 12 85 13 [1,6,0,0,4,5,12,3,11,8,2] [] [] t176202 = true := by
  decide +kernel
def t176201 : CertTree := (.conflictDup 3 6 8 11)
theorem t176201_ok : checkTreeNode 12 85 13 [1,6,0,12,4,5,0,3,11,8,2] [] [] t176201 = true := by
  decide +kernel
def t176200 : CertTree := (.conflictDup 0 3 8 10)
theorem t176200_ok : checkTreeNode 12 85 13 [1,6,12,0,4,5,0,3,11,8,2] [] [] t176200 = true := by
  decide +kernel
def t176199 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t176199_ok : checkTreeNode 12 85 13 [1,6,0,0,4,5,0,3,11,8,2] [12] [] t176199 = true := by
  decide +kernel
def t176198 : CertTree := (.conflictDup 4 7 8 10)
theorem t176198_ok : checkTreeNode 12 85 13 [1,6,0,0,4,5,11,3,12,8,2] [] [] t176198 = true := by
  decide +kernel
def t176197 : CertTree := (.conflictDup 3 5 5 7)
theorem t176197_ok : checkTreeNode 12 85 13 [1,6,0,12,4,5,11,3,0,8,2] [] [] t176197 = true := by
  decide +kernel
def t176196 : CertTree := (.conflictDup 0 3 5 8)
theorem t176196_ok : checkTreeNode 12 85 13 [1,6,12,0,4,5,11,3,0,8,2] [] [] t176196 = true := by
  decide +kernel
def t176195 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176195_ok : checkTreeNode 12 85 13 [1,6,0,0,4,5,11,3,0,8,2] [12] [] t176195 = true := by
  decide +kernel
def t176194 : CertTree := (.conflictDup 3 6 8 10)
theorem t176194_ok : checkTreeNode 12 85 13 [1,6,0,11,4,5,0,3,12,8,2] [] [] t176194 = true := by
  decide +kernel
def t176193 : CertTree := (.conflictDup 3 5 6 8)
theorem t176193_ok : checkTreeNode 12 85 13 [1,6,0,11,4,5,12,3,0,8,2] [] [] t176193 = true := by
  decide +kernel
def t176192 : CertTree := (.branch false t196387 [(6,t196388),(8,t196389)])
theorem t176192_ok : checkTreeNode 12 85 13 [1,6,12,11,4,5,0,3,0,8,2] [] [] t176192 = true := by
  dsimp only [t176192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196387_ok,t196388_ok,t196389_ok]
  decide +kernel
def t176191 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176191_ok : checkTreeNode 12 85 13 [1,6,0,11,4,5,0,3,0,8,2] [12] [] t176191 = true := by
  decide +kernel
def t176190 : CertTree := (.branch false t196384 [(3,t196385),(6,t196386)])
theorem t176190_ok : checkTreeNode 12 85 13 [1,6,11,0,4,5,0,3,12,8,2] [] [] t176190 = true := by
  dsimp only [t176190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196384_ok,t196385_ok,t196386_ok]
  decide +kernel
def t176189 : CertTree := (.conflictDup 1 3 5 7)
theorem t176189_ok : checkTreeNode 12 85 13 [1,6,11,0,4,5,12,3,0,8,2] [] [] t176189 = true := by
  decide +kernel
def t176188 : CertTree := (.branch false t196381 [(6,t196382),(8,t196383)])
theorem t176188_ok : checkTreeNode 12 85 13 [1,6,11,12,4,5,0,3,0,8,2] [] [] t176188 = true := by
  dsimp only [t176188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196381_ok,t196382_ok,t196383_ok]
  decide +kernel
def t176187 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176187_ok : checkTreeNode 12 85 13 [1,6,11,0,4,5,0,3,0,8,2] [12] [] t176187 = true := by
  decide +kernel
def t176186 : CertTree := (.branch false t196377 [(2,t196378),(3,t196379),(6,t196380)])
theorem t176186_ok : checkTreeNode 12 85 13 [1,6,0,0,4,5,0,3,8,10,2] [] [] t176186 = true := by
  dsimp only [t176186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196377_ok,t196378_ok,t196379_ok,t196380_ok]
  decide +kernel
def t176185 : CertTree := (.branch false t196374 [(3,t196375),(6,t196376)])
theorem t176185_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,0,3,8,12,2] [] [] t176185 = true := by
  dsimp only [t176185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196374_ok,t196375_ok,t196376_ok]
  decide +kernel
def t176184 : CertTree := (.conflictDup 0 3 5 7)
theorem t176184_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,12,3,8,0,2] [] [] t176184 = true := by
  decide +kernel
def t176183 : CertTree := (.conflictDup 1 3 3 5)
theorem t176183_ok : checkTreeNode 12 85 13 [1,6,10,12,4,5,0,3,8,0,2] [] [] t176183 = true := by
  decide +kernel
def t176182 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t176182_ok : checkTreeNode 12 85 13 [1,6,10,0,4,5,0,3,8,0,2] [12] [] t176182 = true := by
  decide +kernel
def t142743 : CertTree := (.conflictDup 4 6 9 11)
theorem t142743_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,3,5,11,2] [] [] t142743 = true := by
  decide +kernel
def t142742 : CertTree := (.conflictDup 3 5 6 8)
theorem t142742_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,11,3,5,0,2] [] [] t142742 = true := by
  decide +kernel
def t142741 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t142741_ok : checkTreeNode 12 85 12 [1,6,11,10,4,9,0,3,5,0,2] [] [] t142741 = true := by
  decide +kernel
def t142740 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142740_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,3,5,0,2] [11] [] t142740 = true := by
  decide +kernel
def t142739 : CertTree := (.conflictDup 4 6 9 11)
theorem t142739_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,3,5,11,2] [] [] t142739 = true := by
  decide +kernel
def t142738 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t142738_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,11,3,5,0,2] [] [] t142738 = true := by
  decide +kernel
def t142737 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t142737_ok : checkTreeNode 12 85 12 [1,6,10,11,4,9,0,3,5,0,2] [] [] t142737 = true := by
  decide +kernel
def t142736 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142736_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,3,5,0,2] [11] [] t142736 = true := by
  decide +kernel
def t142735 : CertTree := (.conflictDup 3 5 9 11)
theorem t142735_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,3,5,11,2] [] [] t142735 = true := by
  decide +kernel
def t142734 : CertTree := (.conflictDup 4 6 6 8)
theorem t142734_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,11,3,5,0,2] [] [] t142734 = true := by
  decide +kernel
def t142733 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t142733_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,0,3,5,0,2] [] [] t142733 = true := by
  decide +kernel
def t142732 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142732_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,3,5,0,2] [11] [] t142732 = true := by
  decide +kernel
def t142731 : CertTree := (.conflictDup 0 3 8 10)
theorem t142731_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,3,5,11,2] [] [] t142731 = true := by
  decide +kernel
def t142730 : CertTree := (.conflictDup 4 6 6 8)
theorem t142730_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,11,3,5,0,2] [] [] t142730 = true := by
  decide +kernel
def t142729 : CertTree := (.conflictDup 1 3 3 5)
theorem t142729_ok : checkTreeNode 12 85 12 [1,6,9,11,4,10,0,3,5,0,2] [] [] t142729 = true := by
  decide +kernel
def t142728 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142728_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,3,5,0,2] [11] [] t142728 = true := by
  decide +kernel
def t142727 : CertTree := (.branch false t176207 [(3,t176208),(5,t176209),(8,t176210)])
theorem t142727_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,5,3,0,9,2] [] [] t142727 = true := by
  dsimp only [t142727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176207_ok,t176208_ok,t176209_ok,t176210_ok]
  decide +kernel
def t142726 : CertTree := (.branch false t176203 [(3,t176204),(6,t176205),(8,t176206)])
theorem t142726_ok : checkTreeNode 12 85 12 [1,10,7,0,4,5,0,3,0,6,2] [] [] t142726 = true := by
  dsimp only [t142726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176203_ok,t176204_ok,t176205_ok,t176206_ok]
  decide +kernel
def t142725 : CertTree := (.conflictDup 0 3 7 9)
theorem t142725_ok : checkTreeNode 12 85 12 [1,7,6,0,4,5,0,3,11,10,2] [] [] t142725 = true := by
  decide +kernel
def t142724 : CertTree := (.conflictDup 0 3 6 8)
theorem t142724_ok : checkTreeNode 12 85 12 [1,7,6,0,4,5,11,3,0,10,2] [] [] t142724 = true := by
  decide +kernel
def t142723 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t142723_ok : checkTreeNode 12 85 12 [1,7,6,11,4,5,0,3,0,10,2] [] [] t142723 = true := by
  decide +kernel
def t142722 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142722_ok : checkTreeNode 12 85 12 [1,7,6,0,4,5,0,3,0,10,2] [11] [] t142722 = true := by
  decide +kernel
def t142721 : CertTree := (.branch false t176199 [(2,t176200),(3,t176201),(6,t176202)])
theorem t142721_ok : checkTreeNode 12 85 12 [1,6,0,0,4,5,0,3,11,8,2] [] [] t142721 = true := by
  dsimp only [t142721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176199_ok,t176200_ok,t176201_ok,t176202_ok]
  decide +kernel
def t142720 : CertTree := (.branch false t176195 [(2,t176196),(3,t176197),(8,t176198)])
theorem t142720_ok : checkTreeNode 12 85 12 [1,6,0,0,4,5,11,3,0,8,2] [] [] t142720 = true := by
  dsimp only [t142720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176195_ok,t176196_ok,t176197_ok,t176198_ok]
  decide +kernel
def t142719 : CertTree := (.branch false t176191 [(2,t176192),(6,t176193),(8,t176194)])
theorem t142719_ok : checkTreeNode 12 85 12 [1,6,0,11,4,5,0,3,0,8,2] [] [] t142719 = true := by
  dsimp only [t142719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176191_ok,t176192_ok,t176193_ok,t176194_ok]
  decide +kernel
def t142718 : CertTree := (.branch false t176187 [(3,t176188),(6,t176189),(8,t176190)])
theorem t142718_ok : checkTreeNode 12 85 12 [1,6,11,0,4,5,0,3,0,8,2] [] [] t142718 = true := by
  dsimp only [t142718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176187_ok,t176188_ok,t176189_ok,t176190_ok]
  decide +kernel
def t142717 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142717_ok : checkTreeNode 12 85 12 [1,6,0,0,4,5,0,3,0,8,2] [11] [] t142717 = true := by
  decide +kernel
def t142716 : CertTree := (.advance 9 11 t176186)
theorem t142716_ok : checkTreeNode 12 85 12 [1,6,0,0,4,5,0,3,8,10,2] [] [] t142716 = true := by
  dsimp only [t142716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176186_ok]
  decide +kernel
def t142715 : CertTree := (.branch false t176182 [(3,t176183),(6,t176184),(9,t176185)])
theorem t142715_ok : checkTreeNode 12 85 12 [1,6,10,0,4,5,0,3,8,0,2] [] [] t142715 = true := by
  dsimp only [t142715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176182_ok,t176183_ok,t176184_ok,t176185_ok]
  decide +kernel
def t142714 : CertTree := (.conflictDup 1 3 7 9)
theorem t142714_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,0,3,11,10,2] [] [] t142714 = true := by
  decide +kernel
def t142713 : CertTree := (.conflictDup 1 3 6 8)
theorem t142713_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,11,3,0,10,2] [] [] t142713 = true := by
  decide +kernel
def t142712 : CertTree := (.conflictDup 0 3 3 5)
theorem t142712_ok : checkTreeNode 12 85 12 [1,6,8,11,4,5,0,3,0,10,2] [] [] t142712 = true := by
  decide +kernel
def t142711 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142711_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,0,3,0,10,2] [11] [] t142711 = true := by
  decide +kernel
def t142710 : CertTree := (.conflictDup 7 9 9 11)
theorem t142710_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,0,3,10,11,2] [] [] t142710 = true := by
  decide +kernel
def t142709 : CertTree := (.conflictDup 1 3 6 8)
theorem t142709_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,11,3,10,0,2] [] [] t142709 = true := by
  decide +kernel
def t142708 : CertTree := (.conflictDup 0 3 3 5)
theorem t142708_ok : checkTreeNode 12 85 12 [1,6,8,11,4,5,0,3,10,0,2] [] [] t142708 = true := by
  decide +kernel
def t142707 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142707_ok : checkTreeNode 12 85 12 [1,6,8,0,4,5,0,3,10,0,2] [11] [] t142707 = true := by
  decide +kernel
def t103629 : CertTree := (.dual 10000 [(1667,p 0x98e730d1c318818c2),(1666,p 0x10738b1c318818c2),(1667,p 0x2108)] [])
theorem t103629_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,3,5,10,2] [] [] t103629 = true := by
  decide +kernel
def t103628 : CertTree := (.conflictDup 4 6 6 8)
theorem t103628_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,10,3,5,0,2] [] [] t103628 = true := by
  decide +kernel
def t103627 : CertTree := (.branch false t142740 [(2,t142741),(6,t142742),(9,t142743)])
theorem t103627_ok : checkTreeNode 12 85 11 [1,6,0,10,4,9,0,3,5,0,2] [] [] t103627 = true := by
  dsimp only [t103627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142740_ok,t142741_ok,t142742_ok,t142743_ok]
  decide +kernel
def t103626 : CertTree := (.branch false t142736 [(3,t142737),(6,t142738),(9,t142739)])
theorem t103626_ok : checkTreeNode 12 85 11 [1,6,10,0,4,9,0,3,5,0,2] [] [] t103626 = true := by
  dsimp only [t103626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142736_ok,t142737_ok,t142738_ok,t142739_ok]
  decide +kernel
def t103625 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t103625_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,3,5,0,2] [10] [] t103625 = true := by
  decide +kernel
def t103624 : CertTree := (.dual 5 [(1,p 0x13346314318824318818c2),(1,p 0x1134631418c6)] [])
theorem t103624_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,3,5,10,2] [] [] t103624 = true := by
  decide +kernel
def t103623 : CertTree := (.conflictDup 3 5 6 8)
theorem t103623_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,10,3,5,0,2] [] [] t103623 = true := by
  decide +kernel
def t103622 : CertTree := (.branch false t142732 [(2,t142733),(6,t142734),(9,t142735)])
theorem t103622_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,0,3,5,0,2] [] [] t103622 = true := by
  dsimp only [t103622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142732_ok,t142733_ok,t142734_ok,t142735_ok]
  decide +kernel
def t103621 : CertTree := (.dual 10000 [(1250,p 0x172d4916a4154483143188),(1250,p 0xa528318c)] [])
theorem t103621_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,0,3,5,0,2] [] [] t103621 = true := by
  decide +kernel
def t103620 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t103620_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,3,5,0,2] [10] [] t103620 = true := by
  decide +kernel
def t103619 : CertTree := (.conflictDup 1 3 8 10)
theorem t103619_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,3,5,10,2] [] [] t103619 = true := by
  decide +kernel
def t103618 : CertTree := (.dual 10000 [(1111,p 0xb96a48b5205a8e4c831468a41852082902),(556,p 0xb528398c)] [])
theorem t103618_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,10,3,5,0,2] [] [] t103618 = true := by
  decide +kernel
def t103617 : CertTree := (.branch false t142728 [(3,t142729),(6,t142730),(9,t142731)])
theorem t103617_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,0,3,5,0,2] [] [] t103617 = true := by
  dsimp only [t103617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142728_ok,t142729_ok,t142730_ok,t142731_ok]
  decide +kernel
def t103616 : CertTree := (.dual 10000 [(1250,p 0x172d4916a4154483143188),(1250,p 0xa528318c)] [])
theorem t103616_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,0,3,5,0,2] [] [] t103616 = true := by
  decide +kernel
def t103615 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t103615_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,3,5,0,2] [10] [] t103615 = true := by
  decide +kernel
def t103614 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t103614_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,5,3,10,9,2] [] [] t103614 = true := by
  decide +kernel
def t103613 : CertTree := (.dual 10006 [(270,p 0x5cb4a05a4e2d261692913c618830c2),(271,p 0x5cb4a05a4e2d2614929134618830c2),(1081,p 0x992940b1c318818c2)] [])
theorem t103613_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,5,3,0,9,2] [] [] t103613 = true := by
  decide +kernel
def t103612 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t103612_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,5,3,0,9,2] [] [] t103612 = true := by
  decide +kernel
def t103611 : CertTree := (.advance 9 11 t142727)
theorem t103611_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,5,3,0,9,2] [] [] t103611 = true := by
  dsimp only [t103611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142727_ok]
  decide +kernel
def t103610 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t103610_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,5,3,0,9,2] [10] [] t103610 = true := by
  decide +kernel
def t103609 : CertTree := (.dual 10001 [(588,p 0x1320e610728d18830e1882),(588,p 0x1120e60e728d18830e1882),(589,p 0x1120e60e728d14830e1882)] [])
theorem t103609_ok : checkTreeNode 12 85 11 [1,0,7,0,4,5,0,3,10,6,2] [] [] t103609 = true := by
  decide +kernel
def t103608 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t103608_ok : checkTreeNode 12 85 11 [1,0,7,0,4,5,10,3,0,6,2] [] [] t103608 = true := by
  decide +kernel
def t103607 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t103607_ok : checkTreeNode 12 85 11 [1,0,7,10,4,5,0,3,0,6,2] [] [] t103607 = true := by
  decide +kernel
def t103606 : CertTree := (.advance 0 2 t142726)
theorem t103606_ok : checkTreeNode 12 85 11 [1,10,7,0,4,5,0,3,0,6,2] [] [] t103606 = true := by
  dsimp only [t103606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142726_ok]
  decide +kernel
def t103605 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103605_ok : checkTreeNode 12 85 11 [1,0,7,0,4,5,0,3,0,6,2] [10] [] t103605 = true := by
  decide +kernel
def t103604 : CertTree := (.branch false t142722 [(3,t142723),(6,t142724),(8,t142725)])
theorem t103604_ok : checkTreeNode 12 85 11 [1,7,6,0,4,5,0,3,0,10,2] [] [] t103604 = true := by
  dsimp only [t103604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142722_ok,t142723_ok,t142724_ok,t142725_ok]
  decide +kernel
def t103603 : CertTree := (.conflictDup 1 3 7 9)
theorem t103603_ok : checkTreeNode 12 85 11 [1,7,6,0,4,5,0,3,10,0,2] [] [] t103603 = true := by
  decide +kernel
def t103602 : CertTree := (.conflictDup 1 3 6 8)
theorem t103602_ok : checkTreeNode 12 85 11 [1,7,6,0,4,5,10,3,0,0,2] [] [] t103602 = true := by
  decide +kernel
def t103601 : CertTree := (.conflictDup 0 3 3 5)
theorem t103601_ok : checkTreeNode 12 85 11 [1,7,6,10,4,5,0,3,0,0,2] [] [] t103601 = true := by
  decide +kernel
def t103600 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t103600_ok : checkTreeNode 12 85 11 [1,7,6,0,4,5,0,3,0,0,2] [10] [] t103600 = true := by
  decide +kernel
def t103599 : CertTree := (.branch false t142717 [(2,t142718),(3,t142719),(6,t142720),(8,t142721)])
theorem t103599_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,0,3,0,8,2] [] [] t103599 = true := by
  dsimp only [t103599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142717_ok,t142718_ok,t142719_ok,t142720_ok,t142721_ok]
  decide +kernel
def t103598 : CertTree := (.advance 7 9 t142716)
theorem t103598_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,0,3,8,10,2] [] [] t103598 = true := by
  dsimp only [t103598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142716_ok]
  decide +kernel
def t103597 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t103597_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,10,3,8,0,2] [] [] t103597 = true := by
  decide +kernel
def t103596 : CertTree := (.dual 9998 [(769,p 0xb96a48b520b92730939441c834618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t103596_ok : checkTreeNode 12 85 11 [1,6,0,10,4,5,0,3,8,0,2] [] [] t103596 = true := by
  decide +kernel
def t103595 : CertTree := (.advance 7 9 t142715)
theorem t103595_ok : checkTreeNode 12 85 11 [1,6,10,0,4,5,0,3,8,0,2] [] [] t103595 = true := by
  dsimp only [t103595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142715_ok]
  decide +kernel
def t103594 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t103594_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,0,3,8,0,2] [10] [] t103594 = true := by
  decide +kernel
def t103593 : CertTree := (.branch false t142711 [(3,t142712),(6,t142713),(8,t142714)])
theorem t103593_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,3,0,10,2] [] [] t103593 = true := by
  dsimp only [t103593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142711_ok,t142712_ok,t142713_ok,t142714_ok]
  decide +kernel
def t103592 : CertTree := (.branch false t142707 [(3,t142708),(6,t142709),(9,t142710)])
theorem t103592_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,3,10,0,2] [] [] t103592 = true := by
  dsimp only [t103592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142707_ok,t142708_ok,t142709_ok,t142710_ok]
  decide +kernel
def t103591 : CertTree := (.conflictDup 0 3 5 7)
theorem t103591_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,10,3,0,0,2] [] [] t103591 = true := by
  decide +kernel
def t103590 : CertTree := (.conflictDup 1 3 3 5)
theorem t103590_ok : checkTreeNode 12 85 11 [1,6,8,10,4,5,0,3,0,0,2] [] [] t103590 = true := by
  decide +kernel
def t103589 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t103589_ok : checkTreeNode 12 85 11 [1,6,8,0,4,5,0,3,0,0,2] [10] [] t103589 = true := by
  decide +kernel
def t65680 : CertTree := (.dual 10 [(1,p 0x2678c628b2c318818c2),(1,p 0x2268c628b1c318818c2),(2,p 0x44d18c51618c6)] [])
theorem t65680_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,3,5,9,2] [] [] t65680 = true := by
  decide +kernel
def t65679 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c992628d2c518828c2)] [])
theorem t65679_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,9,3,5,0,2] [] [] t65679 = true := by
  decide +kernel
def t65678 : CertTree := (.branch false t103625 [(2,t103626),(3,t103627),(6,t103628),(9,t103629)])
theorem t65678_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,0,3,5,0,2] [] [] t65678 = true := by
  dsimp only [t65678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103625_ok,t103626_ok,t103627_ok,t103628_ok,t103629_ok]
  decide +kernel
def t65677 : CertTree := (.branch false t103620 [(2,t103621),(5,t103622),(6,t103623),(9,t103624)])
theorem t65677_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,0,3,5,0,2] [] [] t65677 = true := by
  dsimp only [t65677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103620_ok,t103621_ok,t103622_ok,t103623_ok,t103624_ok]
  decide +kernel
def t65676 : CertTree := (.branch false t103615 [(3,t103616),(5,t103617),(6,t103618),(9,t103619)])
theorem t65676_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,0,3,5,0,2] [] [] t65676 = true := by
  dsimp only [t65676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103615_ok,t103616_ok,t103617_ok,t103618_ok,t103619_ok]
  decide +kernel
def t65675 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t65675_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,3,5,0,2] [9] [] t65675 = true := by
  decide +kernel
def t65674 : CertTree := (.branch false t103610 [(2,t103611),(3,t103612),(5,t103613),(8,t103614)])
theorem t65674_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,5,3,0,9,2] [] [] t65674 = true := by
  dsimp only [t65674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103610_ok,t103611_ok,t103612_ok,t103613_ok,t103614_ok]
  decide +kernel
def t65673 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c992628d2c518828c2)] [])
theorem t65673_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,5,3,9,0,2] [] [] t65673 = true := by
  decide +kernel
def t65672 : CertTree := (.dual 9999 [(147,p 0x175cb4a05a4e292612929134518828c2),(441,p 0x175cb4a05a4e29261292912c518828c2),(147,p 0xbae5a502d271293112c518828c2),(736,p 0x2e99294091c318818c2),(1029,p 0x2d4a1218c6)] [])
theorem t65672_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,5,3,0,0,2] [] [] t65672 = true := by
  decide +kernel
def t65671 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t65671_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,5,3,0,0,2] [] [] t65671 = true := by
  decide +kernel
def t65670 : CertTree := (.dual 10000 [(455,p 0x175cb4a05a4e4c931488c41852082902),(454,p 0x175cb4a05a4e4c931478a41852082902)] [])
theorem t65670_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,5,3,0,0,2] [] [] t65670 = true := by
  decide +kernel
def t65669 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t65669_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,5,3,0,0,2] [9] [] t65669 = true := by
  decide +kernel
def t65668 : CertTree := (.branch false t103605 [(1,t103606),(3,t103607),(6,t103608),(8,t103609)])
theorem t65668_ok : checkTreeNode 12 85 10 [1,0,7,0,4,5,0,3,0,6,2] [] [] t65668 = true := by
  dsimp only [t65668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103605_ok,t103606_ok,t103607_ok,t103608_ok,t103609_ok]
  decide +kernel
def t65667 : CertTree := (.branch false t103600 [(3,t103601),(6,t103602),(8,t103603),(9,t103604)])
theorem t65667_ok : checkTreeNode 12 85 10 [1,7,6,0,4,5,0,3,0,0,2] [] [] t65667 = true := by
  dsimp only [t65667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103600_ok,t103601_ok,t103602_ok,t103603_ok,t103604_ok]
  decide +kernel
def t65666 : CertTree := (.advance 9 11 t103599)
theorem t65666_ok : checkTreeNode 12 85 10 [1,6,0,0,4,5,0,3,0,8,2] [] [] t65666 = true := by
  dsimp only [t65666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103599_ok]
  decide +kernel
def t65665 : CertTree := (.branch false t103594 [(2,t103595),(3,t103596),(6,t103597),(9,t103598)])
theorem t65665_ok : checkTreeNode 12 85 10 [1,6,0,0,4,5,0,3,8,0,2] [] [] t65665 = true := by
  dsimp only [t65665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103594_ok,t103595_ok,t103596_ok,t103597_ok,t103598_ok]
  decide +kernel
def t65664 : CertTree := (.branch false t103589 [(3,t103590),(6,t103591),(8,t103592),(9,t103593)])
theorem t65664_ok : checkTreeNode 12 85 10 [1,6,8,0,4,5,0,3,0,0,2] [] [] t65664 = true := by
  dsimp only [t65664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103589_ok,t103590_ok,t103591_ok,t103592_ok,t103593_ok]
  decide +kernel
def t35259 : CertTree := (.branch false t65675 [(2,t65676),(3,t65677),(5,t65678),(6,t65679),(9,t65680)])
theorem t35259_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,3,5,0,2] [] [] t35259 = true := by
  dsimp only [t35259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65675_ok,t65676_ok,t65677_ok,t65678_ok,t65679_ok,t65680_ok]
  decide +kernel
def t35258 : CertTree := (.branch false t65669 [(2,t65670),(3,t65671),(5,t65672),(8,t65673),(9,t65674)])
theorem t35258_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,5,3,0,0,2] [] [] t35258 = true := by
  dsimp only [t35258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65669_ok,t65670_ok,t65671_ok,t65672_ok,t65673_ok,t65674_ok]
  decide +kernel
def t35257 : CertTree := (.advance 4 6 t65668)
theorem t35257_ok : checkTreeNode 12 85 9 [1,0,7,0,4,5,0,3,0,6,2] [] [] t35257 = true := by
  dsimp only [t35257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65668_ok]
  decide +kernel
def t35256 : CertTree := (.advance 4 6 t65667)
theorem t35256_ok : checkTreeNode 12 85 9 [1,7,6,0,4,5,0,3,0,0,2] [] [] t35256 = true := by
  dsimp only [t35256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65667_ok]
  decide +kernel
def t35255 : CertTree := (.advance 4 6 t65666)
theorem t35255_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,3,0,8,2] [] [] t35255 = true := by
  dsimp only [t35255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65666_ok]
  decide +kernel
def t35254 : CertTree := (.advance 4 6 t65665)
theorem t35254_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,3,8,0,2] [] [] t35254 = true := by
  dsimp only [t35254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65665_ok]
  decide +kernel
def t35253 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t35253_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,8,3,0,0,2] [] [] t35253 = true := by
  decide +kernel
def t35252 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t35252_ok : checkTreeNode 12 85 9 [1,6,0,8,4,5,0,3,0,0,2] [] [] t35252 = true := by
  decide +kernel
def t35251 : CertTree := (.advance 4 6 t65664)
theorem t35251_ok : checkTreeNode 12 85 9 [1,6,8,0,4,5,0,3,0,0,2] [] [] t35251 = true := by
  dsimp only [t35251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65664_ok]
  decide +kernel
def t35250 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t35250_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,3,0,0,2] [8] [] t35250 = true := by
  decide +kernel
def t17863 : CertTree := (.dual 10001 [(1667,p 0x1320e61a48e1882),(833,p 0xf1ce61a48e1882)] [])
theorem t17863_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,3,5,7,2] [] [] t17863 = true := by
  decide +kernel
def t17862 : CertTree := (.conflictDup 4 6 6 8)
theorem t17862_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,7,3,5,0,2] [] [] t17862 = true := by
  decide +kernel
def t17861 : CertTree := (.dual 10004 [(108,p 0x172d4916a4172ce614728939069a3082),(1021,p 0xb96a48b52099273083946922082),(538,p 0xb96a48a52038a1082)] [])
theorem t17861_ok : checkTreeNode 12 85 8 [1,0,0,7,4,6,0,3,5,0,2] [] [] t17861 = true := by
  decide +kernel
def t17860 : CertTree := (.dual 10002 [(1087,p 0x172d4916a41324e610728d1883122082),(435,p 0xb96a48b52088e730b10830e1882),(435,p 0x2d4a0e1882)] [])
theorem t17860_ok : checkTreeNode 12 85 8 [1,0,7,0,4,6,0,3,5,0,2] [] [] t17860 = true := by
  decide +kernel
def t17859 : CertTree := (.conflictDup 0 2 7 9)
theorem t17859_ok : checkTreeNode 12 85 8 [1,7,0,0,4,6,0,3,5,0,2] [] [] t17859 = true := by
  decide +kernel
def t17858 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17858_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,3,5,0,2] [7] [] t17858 = true := by
  decide +kernel
def t17857 : CertTree := (.advance 7 9 t35259)
theorem t17857_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,0,3,5,0,2] [] [] t17857 = true := by
  dsimp only [t17857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35259_ok]
  decide +kernel
def t17856 : CertTree := (.dual 10002 [(645,p 0xb96940b49c99262911883162882),(323,p 0xb96940b49c890628d1483122082),(1451,p 0xa1082)] [])
theorem t17856_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,5,3,0,7,2] [] [] t17856 = true := by
  decide +kernel
def t17855 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17855_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,5,3,7,0,2] [] [] t17855 = true := by
  decide +kernel
def t17854 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17854_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,5,3,0,0,2] [] [] t17854 = true := by
  decide +kernel
def t17853 : CertTree := (.dual 9998 [(526,p 0x175cb4a05a4e4c8314398818c3162882),(181,p 0x5d72d2816939320c5162882),(115,p 0x5d72d2816939320c5122082),(181,p 0x5d72d2816939120c5122082),(148,p 0x2e4a5220c60e1882),(148,p 0x5a9420c60e1882),(691,p 0x5a9418c60a1082)] [])
theorem t17853_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,5,3,0,0,2] [] [] t17853 = true := by
  decide +kernel
def t17852 : CertTree := (.conflictDup 0 2 6 8)
theorem t17852_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,5,3,0,0,2] [] [] t17852 = true := by
  decide +kernel
def t17851 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t17851_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,5,3,0,0,2] [7] [] t17851 = true := by
  decide +kernel
def t17850 : CertTree := (.advance 6 8 t35258)
theorem t17850_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,5,3,0,0,2] [] [] t17850 = true := by
  dsimp only [t17850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35258_ok]
  decide +kernel
def t17849 : CertTree := (.dual 10001 [(1667,p 0x1320e61a48e1882),(833,p 0xf1ce61a48e1882)] [])
theorem t17849_ok : checkTreeNode 12 85 8 [1,0,0,0,4,5,0,3,7,6,2] [] [] t17849 = true := by
  decide +kernel
def t17848 : CertTree := (.dual 10004 [(417,p 0xb96940b49c5a4c2d252279a3082),(277,p 0x2d291a48e1882),(278,p 0x2d291638a1082),(2084,p 0x25291238a1082),(1111,p 0x18c6)] [])
theorem t17848_ok : checkTreeNode 12 85 8 [1,0,0,0,4,5,7,3,0,6,2] [] [] t17848 = true := by
  decide +kernel
def t17847 : CertTree := (.dual 9998 [(649,p 0xb96941724e612728839069a3082),(195,p 0x5cb4a089073083946922082),(130,p 0x2e5a5044739858e1882),(909,p 0x25290a1082)] [])
theorem t17847_ok : checkTreeNode 12 85 8 [1,0,0,7,4,5,0,3,0,6,2] [] [] t17847 = true := by
  decide +kernel
def t17846 : CertTree := (.advance 9 11 t35257)
theorem t17846_ok : checkTreeNode 12 85 8 [1,0,7,0,4,5,0,3,0,6,2] [] [] t17846 = true := by
  dsimp only [t17846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35257_ok]
  decide +kernel
def t17845 : CertTree := (.conflictDup 0 2 9 11)
theorem t17845_ok : checkTreeNode 12 85 8 [1,7,0,0,4,5,0,3,0,6,2] [] [] t17845 = true := by
  decide +kernel
def t17844 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t17844_ok : checkTreeNode 12 85 8 [1,0,0,0,4,5,0,3,0,6,2] [7] [] t17844 = true := by
  decide +kernel
def t17843 : CertTree := (.conflictDup 4 6 9 11)
theorem t17843_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,3,0,7,2] [] [] t17843 = true := by
  decide +kernel
def t17842 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t17842_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,3,7,0,2] [] [] t17842 = true := by
  decide +kernel
def t17841 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17841_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,7,3,0,0,2] [] [] t17841 = true := by
  decide +kernel
def t17840 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17840_ok : checkTreeNode 12 85 8 [1,0,6,7,4,5,0,3,0,0,2] [] [] t17840 = true := by
  decide +kernel
def t17839 : CertTree := (.advance 0 2 t35256)
theorem t17839_ok : checkTreeNode 12 85 8 [1,7,6,0,4,5,0,3,0,0,2] [] [] t17839 = true := by
  dsimp only [t17839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35256_ok]
  decide +kernel
def t17838 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17838_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,3,0,0,2] [7] [] t17838 = true := by
  decide +kernel
def t17837 : CertTree := (.branch false t35250 [(2,t35251),(3,t35252),(6,t35253),(8,t35254),(9,t35255)])
theorem t17837_ok : checkTreeNode 12 85 8 [1,6,0,0,4,5,0,3,0,0,2] [] [] t17837 = true := by
  dsimp only [t17837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35250_ok,t35251_ok,t35252_ok,t35253_ok,t35254_ok,t35255_ok]
  decide +kernel
def t8352 : CertTree := (.conflictDup 7 9 9 11)
theorem t8352_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,3,5,6,2] [] [] t8352 = true := by
  decide +kernel
def t8351 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39320c51e6962882),(181,p 0x2e5a922d4816a39320c5165962882),(115,p 0x2e5a922d4816a39320c5165922082),(181,p 0x2e5a922d4816a39120c5165922082),(148,p 0x5a9420c61248e1882),(148,p 0x5a9420c61238e1882),(543,p 0xb528318c10840a1082),(148,p 0x5a9418c60a1082)] [])
theorem t8351_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,6,3,5,0,2] [] [] t8351 = true := by
  decide +kernel
def t8350 : CertTree := (.branch false t17858 [(1,t17859),(2,t17860),(3,t17861),(6,t17862),(9,t17863)])
theorem t8350_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,3,5,0,2] [] [] t8350 = true := by
  dsimp only [t8350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17858_ok,t17859_ok,t17860_ok,t17861_ok,t17862_ok,t17863_ok]
  decide +kernel
def t8349 : CertTree := (.dual 50 [(4,p 0x2e5a922d482e99062873106962882),(1,p 0x2e5a922d482678c62863105962882),(1,p 0xb96a48f34631438a1082),(1,p 0x16a50f18c60a1082),(3,p 0x5a9418c60a1082)] [])
theorem t8349_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,3,5,0,2] [] [] t8349 = true := by
  decide +kernel
def t8348 : CertTree := (.dual 10002 [(728,p 0x2e5a922d482e992628d1883162882),(133,p 0x2e5a922d4826990628d1883162882),(464,p 0x2e5a922d482268c628b10830e1882),(298,p 0x16a50d18c50e1882)] [])
theorem t8348_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,3,5,0,2] [] [] t8348 = true := by
  decide +kernel
def t8347 : CertTree := (.advance 0 2 t17857)
theorem t8347_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,3,5,0,2] [] [] t8347 = true := by
  dsimp only [t8347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17857_ok]
  decide +kernel
def t8346 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d320c51e6962882),(1,p 0x5cb5245a904d11cc51a5922082),(2,p 0x5cb5245a904511cc51a4922082),(3,p 0x2e5a9244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t8346_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,3,5,0,2] [6] [] t8346 = true := by
  decide +kernel
def t8345 : CertTree := (.conflictDup 6 8 9 11)
theorem t8345_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,3,0,6,2] [] [] t8345 = true := by
  decide +kernel
def t8344 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39320c51e6962882),(181,p 0x2e5a922d4816a39320c5165962882),(115,p 0x2e5a922d4816a39320c5165922082),(181,p 0x2e5a922d4816a39120c5165922082),(148,p 0x5a9420c61248e1882),(148,p 0x5a9420c61238e1882),(543,p 0xb528318c10840a1082),(148,p 0x5a9418c60a1082)] [])
theorem t8344_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,3,6,0,2] [] [] t8344 = true := by
  decide +kernel
def t8343 : CertTree := (.dual 9998 [(294,p 0x2eb96940b49c524c29252279a3082),(294,p 0x2eb96940a49c4a4c25251e69a3082),(588,p 0x5d725281a38e1882),(883,p 0x5c94a438a1082),(882,p 0x5294)] [])
theorem t8343_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,5,3,0,0,2] [] [] t8343 = true := by
  decide +kernel
def t8342 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c99062873106962882)] [])
theorem t8342_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,5,3,0,0,2] [] [] t8342 = true := by
  decide +kernel
def t8341 : CertTree := (.branch false t17851 [(1,t17852),(3,t17853),(5,t17854),(8,t17855),(9,t17856)])
theorem t8341_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,5,3,0,0,2] [] [] t8341 = true := by
  dsimp only [t8341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17851_ok,t17852_ok,t17853_ok,t17854_ok,t17855_ok,t17856_ok]
  decide +kernel
def t8340 : CertTree := (.advance 0 2 t17850)
theorem t8340_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,5,3,0,0,2] [] [] t8340 = true := by
  dsimp only [t8340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17850_ok]
  decide +kernel
def t8339 : CertTree := (.dual 48 [(2,p 0x5d72d2816939320c51e6962882),(1,p 0x5d72d281293911cc51a5922082),(2,p 0x2eb9694111cc51a4922082),(3,p 0xb96948f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t8339_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,3,0,0,2] [6] [] t8339 = true := by
  decide +kernel
def t8338 : CertTree := (.branch false t17844 [(1,t17845),(2,t17846),(3,t17847),(6,t17848),(8,t17849)])
theorem t8338_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,3,0,6,2] [] [] t8338 = true := by
  dsimp only [t8338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17844_ok,t17845_ok,t17846_ok,t17847_ok,t17848_ok,t17849_ok]
  decide +kernel
def t8337 : CertTree := (.conflictDup 4 6 7 9)
theorem t8337_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,3,6,0,2] [] [] t8337 = true := by
  decide +kernel
def t8336 : CertTree := (.conflictDup 4 6 6 8)
theorem t8336_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,6,3,0,0,2] [] [] t8336 = true := by
  decide +kernel
def t8335 : CertTree := (.dual 10000 [(833,p 0x2eb96941724e610728839069a3082),(209,p 0x5d729280a1082),(625,p 0x1725290a1082)] [])
theorem t8335_ok : checkTreeNode 12 85 7 [1,0,0,6,4,5,0,3,0,0,2] [] [] t8335 = true := by
  decide +kernel
def t8334 : CertTree := (.branch false t17838 [(1,t17839),(3,t17840),(6,t17841),(8,t17842),(9,t17843)])
theorem t8334_ok : checkTreeNode 12 85 7 [1,0,6,0,4,5,0,3,0,0,2] [] [] t8334 = true := by
  dsimp only [t8334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17838_ok,t17839_ok,t17840_ok,t17841_ok,t17842_ok,t17843_ok]
  decide +kernel
def t8333 : CertTree := (.advance 0 2 t17837)
theorem t8333_ok : checkTreeNode 12 85 7 [1,6,0,0,4,5,0,3,0,0,2] [] [] t8333 = true := by
  dsimp only [t8333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17837_ok]
  decide +kernel
def t8332 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t8332_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,3,0,0,2] [6] [] t8332 = true := by
  decide +kernel
def t3147 : CertTree := (.branch false t8346 [(1,t8347),(2,t8348),(3,t8349),(5,t8350),(6,t8351),(9,t8352)])
theorem t3147_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,3,5,0,2] [] [] t3147 = true := by
  dsimp only [t3147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8346_ok,t8347_ok,t8348_ok,t8349_ok,t8350_ok,t8351_ok,t8352_ok]
  decide +kernel
def t3146 : CertTree := (.branch false t8339 [(1,t8340),(2,t8341),(3,t8342),(5,t8343),(8,t8344),(9,t8345)])
theorem t3146_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,5,3,0,0,2] [] [] t3146 = true := by
  dsimp only [t3146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8339_ok,t8340_ok,t8341_ok,t8342_ok,t8343_ok,t8344_ok,t8345_ok]
  decide +kernel
def t3145 : CertTree := (.branch false t8332 [(1,t8333),(2,t8334),(3,t8335),(6,t8336),(8,t8337),(9,t8338)])
theorem t3145_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,0,3,0,0,2] [] [] t3145 = true := by
  dsimp only [t3145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8332_ok,t8333_ok,t8334_ok,t8335_ok,t8336_ok,t8337_ok,t8338_ok]
  decide +kernel
end Pure12L85
