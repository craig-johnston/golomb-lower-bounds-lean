import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188016 : CertTree := (.conflictDup 6 8 8 10)
theorem t188016_ok : checkTreeNode 12 85 14 [1,8,6,0,2,10,11,5,13,3,4] [] [] t188016 = true := by
  decide +kernel
def t188015 : CertTree := (.conflictDup 2 5 5 7)
theorem t188015_ok : checkTreeNode 12 85 14 [1,8,6,13,2,10,11,5,0,3,4] [] [] t188015 = true := by
  decide +kernel
def t188014 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188014_ok : checkTreeNode 12 85 14 [1,8,6,0,2,10,11,5,0,3,4] [13] [] t188014 = true := by
  decide +kernel
def t160789 : CertTree := (.conflictDup 1 3 7 9)
theorem t160789_ok : checkTreeNode 12 85 13 [1,9,8,0,2,0,6,5,12,3,4] [] [] t160789 = true := by
  decide +kernel
def t160788 : CertTree := (.conflictDup 0 3 5 7)
theorem t160788_ok : checkTreeNode 12 85 13 [1,9,8,0,2,12,6,5,0,3,4] [] [] t160788 = true := by
  decide +kernel
def t160787 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873103186)] [])
theorem t160787_ok : checkTreeNode 12 85 13 [1,9,8,12,2,0,6,5,0,3,4] [] [] t160787 = true := by
  decide +kernel
def t160786 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t160786_ok : checkTreeNode 12 85 13 [1,9,8,0,2,0,6,5,0,3,4] [12] [] t160786 = true := by
  decide +kernel
def t160785 : CertTree := (.conflictDup 0 3 8 11)
theorem t160785_ok : checkTreeNode 12 85 13 [1,8,10,0,2,0,6,5,12,3,4] [] [] t160785 = true := by
  decide +kernel
def t160784 : CertTree := (.conflictDup 1 3 5 7)
theorem t160784_ok : checkTreeNode 12 85 13 [1,8,10,0,2,12,6,5,0,3,4] [] [] t160784 = true := by
  decide +kernel
def t160783 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873103186)] [])
theorem t160783_ok : checkTreeNode 12 85 13 [1,8,10,12,2,0,6,5,0,3,4] [] [] t160783 = true := by
  decide +kernel
def t160782 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t160782_ok : checkTreeNode 12 85 13 [1,8,10,0,2,0,6,5,0,3,4] [12] [] t160782 = true := by
  decide +kernel
def t160781 : CertTree := (.conflictDup 1 3 7 10)
theorem t160781_ok : checkTreeNode 12 85 13 [1,9,11,0,2,6,0,5,12,3,4] [] [] t160781 = true := by
  decide +kernel
def t160780 : CertTree := (.conflictDup 1 3 4 7)
theorem t160780_ok : checkTreeNode 12 85 13 [1,9,11,0,2,6,12,5,0,3,4] [] [] t160780 = true := by
  decide +kernel
def t160779 : CertTree := (.conflictDup 1 3 3 6)
theorem t160779_ok : checkTreeNode 12 85 13 [1,9,11,12,2,6,0,5,0,3,4] [] [] t160779 = true := by
  decide +kernel
def t160778 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160778_ok : checkTreeNode 12 85 13 [1,9,11,0,2,6,0,5,0,3,4] [12] [] t160778 = true := by
  decide +kernel
def t160777 : CertTree := (.branch false t188014 [(3,t188015),(8,t188016)])
theorem t160777_ok : checkTreeNode 12 85 13 [1,8,6,0,2,10,11,5,0,3,4] [] [] t160777 = true := by
  dsimp only [t160777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188014_ok,t188015_ok,t188016_ok]
  decide +kernel
def t160776 : CertTree := (.conflictDup 0 3 7 9)
theorem t160776_ok : checkTreeNode 12 85 13 [1,9,8,0,2,0,5,6,12,3,4] [] [] t160776 = true := by
  decide +kernel
def t160775 : CertTree := (.conflictDup 1 3 5 7)
theorem t160775_ok : checkTreeNode 12 85 13 [1,9,8,0,2,12,5,6,0,3,4] [] [] t160775 = true := by
  decide +kernel
def t160774 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873103186)] [])
theorem t160774_ok : checkTreeNode 12 85 13 [1,9,8,12,2,0,5,6,0,3,4] [] [] t160774 = true := by
  decide +kernel
def t160773 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t160773_ok : checkTreeNode 12 85 13 [1,9,8,0,2,0,5,6,0,3,4] [12] [] t160773 = true := by
  decide +kernel
def t160772 : CertTree := (.conflictDup 0 3 8 11)
theorem t160772_ok : checkTreeNode 12 85 13 [1,8,10,0,2,0,5,6,12,3,4] [] [] t160772 = true := by
  decide +kernel
def t160771 : CertTree := (.conflictDup 0 3 4 7)
theorem t160771_ok : checkTreeNode 12 85 13 [1,8,10,0,2,12,5,6,0,3,4] [] [] t160771 = true := by
  decide +kernel
def t160770 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873103186)] [])
theorem t160770_ok : checkTreeNode 12 85 13 [1,8,10,12,2,0,5,6,0,3,4] [] [] t160770 = true := by
  decide +kernel
def t160769 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t160769_ok : checkTreeNode 12 85 13 [1,8,10,0,2,0,5,6,0,3,4] [12] [] t160769 = true := by
  decide +kernel
def t160768 : CertTree := (.conflictDup 5 7 8 11)
theorem t160768_ok : checkTreeNode 12 85 13 [1,8,6,0,2,12,5,11,10,3,4] [] [] t160768 = true := by
  decide +kernel
def t160767 : CertTree := (.conflictDup 1 5 7 11)
theorem t160767_ok : checkTreeNode 12 85 13 [1,8,6,12,2,0,5,11,10,3,4] [] [] t160767 = true := by
  decide +kernel
def t160766 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t160766_ok : checkTreeNode 12 85 13 [1,8,6,0,2,0,5,11,10,3,4] [12] [] t160766 = true := by
  decide +kernel
def t122468 : CertTree := (.branch false t160786 [(3,t160787),(5,t160788),(8,t160789)])
theorem t122468_ok : checkTreeNode 12 85 12 [1,9,8,0,2,0,6,5,0,3,4] [] [] t122468 = true := by
  dsimp only [t122468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160786_ok,t160787_ok,t160788_ok,t160789_ok]
  decide +kernel
def t122467 : CertTree := (.branch false t160782 [(3,t160783),(5,t160784),(8,t160785)])
theorem t122467_ok : checkTreeNode 12 85 12 [1,8,10,0,2,0,6,5,0,3,4] [] [] t122467 = true := by
  dsimp only [t122467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160782_ok,t160783_ok,t160784_ok,t160785_ok]
  decide +kernel
def t122466 : CertTree := (.dual 10001 [(714,p 0x1120e610728d2c318818c2),(715,p 0x111ce60e728d2c318818c2),(714,p 0x111ce60e728d24318818c2)] [])
theorem t122466_ok : checkTreeNode 12 85 12 [1,9,0,0,2,6,0,5,11,3,4] [] [] t122466 = true := by
  decide +kernel
def t122465 : CertTree := (.dual 5000 [(345,p 0x5cb4a05a4e252612929134518828c2),(172,p 0x172d2812938d2c318818c2),(690,p 0x18c6)] [])
theorem t122465_ok : checkTreeNode 12 85 12 [1,9,0,0,2,6,11,5,0,3,4] [] [] t122465 = true := by
  decide +kernel
def t122464 : CertTree := (.dual 10000 [(385,p 0x5cb4a0990730839439c834518828c2),(1153,p 0x2e5a5044839841ca2c318818c2),(385,p 0x94a418c6)] [])
theorem t122464_ok : checkTreeNode 12 85 12 [1,9,0,11,2,6,0,5,0,3,4] [] [] t122464 = true := by
  decide +kernel
def t122463 : CertTree := (.branch false t160778 [(3,t160779),(6,t160780),(8,t160781)])
theorem t122463_ok : checkTreeNode 12 85 12 [1,9,11,0,2,6,0,5,0,3,4] [] [] t122463 = true := by
  dsimp only [t122463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160778_ok,t160779_ok,t160780_ok,t160781_ok]
  decide +kernel
def t122462 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122462_ok : checkTreeNode 12 85 12 [1,9,0,0,2,6,0,5,0,3,4] [11] [] t122462 = true := by
  decide +kernel
def t122461 : CertTree := (.conflictDup 0 3 7 9)
theorem t122461_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,8,5,11,3,4] [] [] t122461 = true := by
  decide +kernel
def t122460 : CertTree := (.conflictDup 4 6 6 8)
theorem t122460_ok : checkTreeNode 12 85 12 [1,9,6,0,2,11,8,5,0,3,4] [] [] t122460 = true := by
  decide +kernel
def t122459 : CertTree := (.conflictDup 3 5 6 8)
theorem t122459_ok : checkTreeNode 12 85 12 [1,9,6,11,2,0,8,5,0,3,4] [] [] t122459 = true := by
  decide +kernel
def t122458 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122458_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,8,5,0,3,4] [11] [] t122458 = true := by
  decide +kernel
def t122457 : CertTree := (.conflictDup 1 3 8 10)
theorem t122457_ok : checkTreeNode 12 85 12 [1,8,6,0,2,10,0,5,11,3,4] [] [] t122457 = true := by
  decide +kernel
def t122456 : CertTree := (.advance 4 6 t160777)
theorem t122456_ok : checkTreeNode 12 85 12 [1,8,6,0,2,10,11,5,0,3,4] [] [] t122456 = true := by
  dsimp only [t122456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160777_ok]
  decide +kernel
def t122455 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t122455_ok : checkTreeNode 12 85 12 [1,8,6,11,2,10,0,5,0,3,4] [] [] t122455 = true := by
  decide +kernel
def t122454 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122454_ok : checkTreeNode 12 85 12 [1,8,6,0,2,10,0,5,0,3,4] [11] [] t122454 = true := by
  decide +kernel
def t122453 : CertTree := (.branch false t160773 [(3,t160774),(5,t160775),(8,t160776)])
theorem t122453_ok : checkTreeNode 12 85 12 [1,9,8,0,2,0,5,6,0,3,4] [] [] t122453 = true := by
  dsimp only [t122453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160773_ok,t160774_ok,t160775_ok,t160776_ok]
  decide +kernel
def t122452 : CertTree := (.branch false t160769 [(3,t160770),(5,t160771),(8,t160772)])
theorem t122452_ok : checkTreeNode 12 85 12 [1,8,10,0,2,0,5,6,0,3,4] [] [] t122452 = true := by
  dsimp only [t122452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160769_ok,t160770_ok,t160771_ok,t160772_ok]
  decide +kernel
def t122451 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t122451_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,5,8,11,3,4] [] [] t122451 = true := by
  decide +kernel
def t122450 : CertTree := (.conflictDup 4 6 6 8)
theorem t122450_ok : checkTreeNode 12 85 12 [1,9,6,0,2,11,5,8,0,3,4] [] [] t122450 = true := by
  decide +kernel
def t122449 : CertTree := (.conflictDup 3 5 6 8)
theorem t122449_ok : checkTreeNode 12 85 12 [1,9,6,11,2,0,5,8,0,3,4] [] [] t122449 = true := by
  decide +kernel
def t122448 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122448_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,5,8,0,3,4] [11] [] t122448 = true := by
  decide +kernel
def t122447 : CertTree := (.branch false t160766 [(3,t160767),(5,t160768)])
theorem t122447_ok : checkTreeNode 12 85 12 [1,8,6,0,2,0,5,11,10,3,4] [] [] t122447 = true := by
  dsimp only [t122447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160766_ok,t160767_ok,t160768_ok]
  decide +kernel
def t122446 : CertTree := (.conflictDup 4 6 8 10)
theorem t122446_ok : checkTreeNode 12 85 12 [1,8,6,0,2,11,5,0,10,3,4] [] [] t122446 = true := by
  decide +kernel
def t122445 : CertTree := (.conflictDup 2 4 8 11)
theorem t122445_ok : checkTreeNode 12 85 12 [1,8,6,11,2,0,5,0,10,3,4] [] [] t122445 = true := by
  decide +kernel
def t122444 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122444_ok : checkTreeNode 12 85 12 [1,8,6,0,2,0,5,0,10,3,4] [11] [] t122444 = true := by
  decide +kernel
def t85480 : CertTree := (.advance 6 8 t122468)
theorem t85480_ok : checkTreeNode 12 85 11 [1,9,8,0,2,0,6,5,0,3,4] [] [] t85480 = true := by
  dsimp only [t85480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122468_ok]
  decide +kernel
def t85479 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85479_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,6,5,10,3,4] [] [] t85479 = true := by
  decide +kernel
def t85478 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t85478_ok : checkTreeNode 12 85 11 [1,8,0,0,2,10,6,5,0,3,4] [] [] t85478 = true := by
  decide +kernel
def t85477 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85477_ok : checkTreeNode 12 85 11 [1,8,0,10,2,0,6,5,0,3,4] [] [] t85477 = true := by
  decide +kernel
def t85476 : CertTree := (.advance 6 8 t122467)
theorem t85476_ok : checkTreeNode 12 85 11 [1,8,10,0,2,0,6,5,0,3,4] [] [] t85476 = true := by
  dsimp only [t85476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122467_ok]
  decide +kernel
def t85475 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85475_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,6,5,0,3,4] [10] [] t85475 = true := by
  decide +kernel
def t85474 : CertTree := (.branch false t122462 [(2,t122463),(3,t122464),(6,t122465),(8,t122466)])
theorem t85474_ok : checkTreeNode 12 85 11 [1,9,0,0,2,6,0,5,0,3,4] [] [] t85474 = true := by
  dsimp only [t85474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122462_ok,t122463_ok,t122464_ok,t122465_ok,t122466_ok]
  decide +kernel
def t85473 : CertTree := (.branch false t122458 [(3,t122459),(5,t122460),(8,t122461)])
theorem t85473_ok : checkTreeNode 12 85 11 [1,9,6,0,2,0,8,5,0,3,4] [] [] t85473 = true := by
  dsimp only [t85473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122458_ok,t122459_ok,t122460_ok,t122461_ok]
  decide +kernel
def t85472 : CertTree := (.conflictDup 0 3 7 9)
theorem t85472_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,0,5,10,3,4] [] [] t85472 = true := by
  decide +kernel
def t85471 : CertTree := (.conflictDup 0 3 6 8)
theorem t85471_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,10,5,0,3,4] [] [] t85471 = true := by
  decide +kernel
def t85470 : CertTree := (.branch false t122454 [(3,t122455),(6,t122456),(8,t122457)])
theorem t85470_ok : checkTreeNode 12 85 11 [1,8,6,0,2,10,0,5,0,3,4] [] [] t85470 = true := by
  dsimp only [t85470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122454_ok,t122455_ok,t122456_ok,t122457_ok]
  decide +kernel
def t85469 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85469_ok : checkTreeNode 12 85 11 [1,8,6,10,2,0,0,5,0,3,4] [] [] t85469 = true := by
  decide +kernel
def t85468 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85468_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,0,5,0,3,4] [10] [] t85468 = true := by
  decide +kernel
def t85467 : CertTree := (.advance 6 8 t122453)
theorem t85467_ok : checkTreeNode 12 85 11 [1,9,8,0,2,0,5,6,0,3,4] [] [] t85467 = true := by
  dsimp only [t85467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122453_ok]
  decide +kernel
def t85466 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85466_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,5,6,10,3,4] [] [] t85466 = true := by
  decide +kernel
def t85465 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t85465_ok : checkTreeNode 12 85 11 [1,8,0,0,2,10,5,6,0,3,4] [] [] t85465 = true := by
  decide +kernel
def t85464 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85464_ok : checkTreeNode 12 85 11 [1,8,0,10,2,0,5,6,0,3,4] [] [] t85464 = true := by
  decide +kernel
def t85463 : CertTree := (.advance 6 8 t122452)
theorem t85463_ok : checkTreeNode 12 85 11 [1,8,10,0,2,0,5,6,0,3,4] [] [] t85463 = true := by
  dsimp only [t85463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122452_ok]
  decide +kernel
def t85462 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85462_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,5,6,0,3,4] [10] [] t85462 = true := by
  decide +kernel
def t85461 : CertTree := (.branch false t122448 [(3,t122449),(5,t122450),(8,t122451)])
theorem t85461_ok : checkTreeNode 12 85 11 [1,9,6,0,2,0,5,8,0,3,4] [] [] t85461 = true := by
  dsimp only [t85461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122448_ok,t122449_ok,t122450_ok,t122451_ok]
  decide +kernel
def t85460 : CertTree := (.branch false t122444 [(3,t122445),(5,t122446),(7,t122447)])
theorem t85460_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,5,0,10,3,4] [] [] t85460 = true := by
  dsimp only [t85460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122444_ok,t122445_ok,t122446_ok,t122447_ok]
  decide +kernel
def t85459 : CertTree := (.conflictDup 0 3 6 8)
theorem t85459_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,5,10,0,3,4] [] [] t85459 = true := by
  decide +kernel
def t85458 : CertTree := (.conflictDup 0 3 5 7)
theorem t85458_ok : checkTreeNode 12 85 11 [1,8,6,0,2,10,5,0,0,3,4] [] [] t85458 = true := by
  decide +kernel
def t85457 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85457_ok : checkTreeNode 12 85 11 [1,8,6,10,2,0,5,0,0,3,4] [] [] t85457 = true := by
  decide +kernel
def t85456 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85456_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,5,0,0,3,4] [10] [] t85456 = true := by
  decide +kernel
def t49522 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t49522_ok : checkTreeNode 12 85 10 [1,0,0,0,2,0,6,9,5,3,4] [] [] t49522 = true := by
  decide +kernel
def t49521 : CertTree := (.dual 10007 [(455,p 0x5cb41c5a0c2d052279a3082),(1136,p 0x1121071638e1882),(454,p 0x1638a1082)] [])
theorem t49521_ok : checkTreeNode 12 85 10 [1,0,0,0,2,9,6,0,5,3,4] [] [] t49521 = true := by
  decide +kernel
def t49520 : CertTree := (.dual 10000 [(795,p 0x5cb41c99062873106962882),(114,p 0x5cb41c78e62873105962882),(341,p 0x10840631838a1082),(682,p 0x631838a1082),(341,p 0x18c60a1082)] [])
theorem t49520_ok : checkTreeNode 12 85 10 [1,0,0,9,2,0,6,0,5,3,4] [] [] t49520 = true := by
  decide +kernel
def t49519 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t49519_ok : checkTreeNode 12 85 10 [1,0,9,0,2,0,6,0,5,3,4] [] [] t49519 = true := by
  decide +kernel
def t49518 : CertTree := (.dual 8 [(1,p 0x5c941c78e628b2c318818c2),(2,p 0x10840d18c51618c6),(1,p 0x18c6)] [])
theorem t49518_ok : checkTreeNode 12 85 10 [1,9,0,0,2,0,6,0,5,3,4] [] [] t49518 = true := by
  decide +kernel
def t49517 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t49517_ok : checkTreeNode 12 85 10 [1,0,0,0,2,0,6,0,5,3,4] [9] [] t49517 = true := by
  decide +kernel
def t49516 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49516_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,6,5,9,3,4] [] [] t49516 = true := by
  decide +kernel
def t49515 : CertTree := (.conflictDup 4 6 6 8)
theorem t49515_ok : checkTreeNode 12 85 10 [1,0,8,0,2,9,6,5,0,3,4] [] [] t49515 = true := by
  decide +kernel
def t49514 : CertTree := (.conflictDup 3 5 6 8)
theorem t49514_ok : checkTreeNode 12 85 10 [1,0,8,9,2,0,6,5,0,3,4] [] [] t49514 = true := by
  decide +kernel
def t49513 : CertTree := (.advance 0 2 t85480)
theorem t49513_ok : checkTreeNode 12 85 10 [1,9,8,0,2,0,6,5,0,3,4] [] [] t49513 = true := by
  dsimp only [t49513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85480_ok]
  decide +kernel
def t49512 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49512_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,6,5,0,3,4] [9] [] t49512 = true := by
  decide +kernel
def t49511 : CertTree := (.branch false t85475 [(2,t85476),(3,t85477),(5,t85478),(8,t85479)])
theorem t49511_ok : checkTreeNode 12 85 10 [1,8,0,0,2,0,6,5,0,3,4] [] [] t49511 = true := by
  dsimp only [t49511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85475_ok,t85476_ok,t85477_ok,t85478_ok,t85479_ok]
  decide +kernel
def t49510 : CertTree := (.dual 9998 [(211,p 0x2e59cc28e52269a3082),(845,p 0x2239cc1ce51a58e1882),(282,p 0x111ce61a38e1882),(704,p 0x111ce61638e1882),(282,p 0x1ce71638a1082)] [])
theorem t49510_ok : checkTreeNode 12 85 10 [1,0,0,0,2,6,0,5,9,3,4] [] [] t49510 = true := by
  decide +kernel
def t49509 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082)] [])
theorem t49509_ok : checkTreeNode 12 85 10 [1,0,0,0,2,6,9,5,0,3,4] [] [] t49509 = true := by
  decide +kernel
def t49508 : CertTree := (.dual 5001 [(285,p 0xb96941728e612728839069a3082),(63,p 0x5cb4a099073083946962882),(190,p 0x2e5a5044739858e1882)] [])
theorem t49508_ok : checkTreeNode 12 85 10 [1,0,0,9,2,6,0,5,0,3,4] [] [] t49508 = true := by
  decide +kernel
def t49507 : CertTree := (.dual 6 [(1,p 0xb96941120e610728d18830e1882)] [])
theorem t49507_ok : checkTreeNode 12 85 10 [1,0,9,0,2,6,0,5,0,3,4] [] [] t49507 = true := by
  decide +kernel
def t49506 : CertTree := (.advance 0 2 t85474)
theorem t49506_ok : checkTreeNode 12 85 10 [1,9,0,0,2,6,0,5,0,3,4] [] [] t49506 = true := by
  dsimp only [t49506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85474_ok]
  decide +kernel
def t49505 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t49505_ok : checkTreeNode 12 85 10 [1,0,0,0,2,6,0,5,0,3,4] [9] [] t49505 = true := by
  decide +kernel
def t49504 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49504_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,8,5,9,3,4] [] [] t49504 = true := by
  decide +kernel
def t49503 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t49503_ok : checkTreeNode 12 85 10 [1,0,6,0,2,9,8,5,0,3,4] [] [] t49503 = true := by
  decide +kernel
def t49502 : CertTree := (.dual 10000 [(1000,p 0x5cb4a05a4e447314398818c3162882),(333,p 0x16948f18c50e1882),(334,p 0x18c60a1082)] [])
theorem t49502_ok : checkTreeNode 12 85 10 [1,0,6,9,2,0,8,5,0,3,4] [] [] t49502 = true := by
  decide +kernel
def t49501 : CertTree := (.advance 0 2 t85473)
theorem t49501_ok : checkTreeNode 12 85 10 [1,9,6,0,2,0,8,5,0,3,4] [] [] t49501 = true := by
  dsimp only [t49501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85473_ok]
  decide +kernel
def t49500 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49500_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,8,5,0,3,4] [9] [] t49500 = true := by
  decide +kernel
def t49499 : CertTree := (.dual 10001 [(1667,p 0x111ce60e728d14830e1882),(833,p 0x44739839ca14840e1882)] [])
theorem t49499_ok : checkTreeNode 12 85 10 [1,0,6,0,2,8,0,5,9,3,4] [] [] t49499 = true := by
  decide +kernel
def t49498 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t49498_ok : checkTreeNode 12 85 10 [1,0,6,0,2,8,9,5,0,3,4] [] [] t49498 = true := by
  decide +kernel
def t49497 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t49497_ok : checkTreeNode 12 85 10 [1,0,6,9,2,8,0,5,0,3,4] [] [] t49497 = true := by
  decide +kernel
def t49496 : CertTree := (.conflictDup 0 2 4 6)
theorem t49496_ok : checkTreeNode 12 85 10 [1,9,6,0,2,8,0,5,0,3,4] [] [] t49496 = true := by
  decide +kernel
def t49495 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t49495_ok : checkTreeNode 12 85 10 [1,0,6,0,2,8,0,5,0,3,4] [9] [] t49495 = true := by
  decide +kernel
def t49494 : CertTree := (.branch false t85468 [(3,t85469),(5,t85470),(6,t85471),(8,t85472)])
theorem t49494_ok : checkTreeNode 12 85 10 [1,8,6,0,2,0,0,5,0,3,4] [] [] t49494 = true := by
  dsimp only [t49494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85468_ok,t85469_ok,t85470_ok,t85471_ok,t85472_ok]
  decide +kernel
def t49493 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49493_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,5,6,9,3,4] [] [] t49493 = true := by
  decide +kernel
def t49492 : CertTree := (.conflictDup 4 6 6 8)
theorem t49492_ok : checkTreeNode 12 85 10 [1,0,8,0,2,9,5,6,0,3,4] [] [] t49492 = true := by
  decide +kernel
def t49491 : CertTree := (.conflictDup 3 5 6 8)
theorem t49491_ok : checkTreeNode 12 85 10 [1,0,8,9,2,0,5,6,0,3,4] [] [] t49491 = true := by
  decide +kernel
def t49490 : CertTree := (.advance 0 2 t85467)
theorem t49490_ok : checkTreeNode 12 85 10 [1,9,8,0,2,0,5,6,0,3,4] [] [] t49490 = true := by
  dsimp only [t49490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85467_ok]
  decide +kernel
def t49489 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49489_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,5,6,0,3,4] [9] [] t49489 = true := by
  decide +kernel
def t49488 : CertTree := (.branch false t85462 [(2,t85463),(3,t85464),(5,t85465),(8,t85466)])
theorem t49488_ok : checkTreeNode 12 85 10 [1,8,0,0,2,0,5,6,0,3,4] [] [] t49488 = true := by
  dsimp only [t49488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85462_ok,t85463_ok,t85464_ok,t85465_ok,t85466_ok]
  decide +kernel
def t49487 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49487_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,5,8,9,3,4] [] [] t49487 = true := by
  decide +kernel
def t49486 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t49486_ok : checkTreeNode 12 85 10 [1,0,6,0,2,9,5,8,0,3,4] [] [] t49486 = true := by
  decide +kernel
def t49485 : CertTree := (.dual 10000 [(1000,p 0x5cb4a05a4e447314398818c3162882),(333,p 0x16948f18c50e1882),(334,p 0x18c60a1082)] [])
theorem t49485_ok : checkTreeNode 12 85 10 [1,0,6,9,2,0,5,8,0,3,4] [] [] t49485 = true := by
  decide +kernel
def t49484 : CertTree := (.advance 0 2 t85461)
theorem t49484_ok : checkTreeNode 12 85 10 [1,9,6,0,2,0,5,8,0,3,4] [] [] t49484 = true := by
  dsimp only [t49484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85461_ok]
  decide +kernel
def t49483 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49483_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,5,8,0,3,4] [9] [] t49483 = true := by
  decide +kernel
def t49482 : CertTree := (.branch false t85456 [(3,t85457),(5,t85458),(7,t85459),(8,t85460)])
theorem t49482_ok : checkTreeNode 12 85 10 [1,8,6,0,2,0,5,0,0,3,4] [] [] t49482 = true := by
  dsimp only [t49482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85456_ok,t85457_ok,t85458_ok,t85459_ok,t85460_ok]
  decide +kernel
def t25597 : CertTree := (.branch false t49517 [(1,t49518),(2,t49519),(3,t49520),(5,t49521),(7,t49522)])
theorem t25597_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,6,0,5,3,4] [] [] t25597 = true := by
  dsimp only [t25597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49517_ok,t49518_ok,t49519_ok,t49520_ok,t49521_ok,t49522_ok]
  decide +kernel
def t25596 : CertTree := (.conflictDup 6 8 8 10)
theorem t25596_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,6,5,8,3,4] [] [] t25596 = true := by
  decide +kernel
def t25595 : CertTree := (.dual 9998 [(294,p 0xb96940b49c524c29252279a3082),(294,p 0xb96940a49c4a4c25251e69a3082),(588,p 0x1725281a38e1882),(883,p 0x94a438a1082)] [])
theorem t25595_ok : checkTreeNode 12 85 9 [1,0,0,0,2,8,6,5,0,3,4] [] [] t25595 = true := by
  decide +kernel
def t25594 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t25594_ok : checkTreeNode 12 85 9 [1,0,0,8,2,0,6,5,0,3,4] [] [] t25594 = true := by
  decide +kernel
def t25593 : CertTree := (.branch false t49512 [(1,t49513),(3,t49514),(5,t49515),(8,t49516)])
theorem t25593_ok : checkTreeNode 12 85 9 [1,0,8,0,2,0,6,5,0,3,4] [] [] t25593 = true := by
  dsimp only [t25593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49512_ok,t49513_ok,t49514_ok,t49515_ok,t49516_ok]
  decide +kernel
def t25592 : CertTree := (.advance 0 2 t49511)
theorem t25592_ok : checkTreeNode 12 85 9 [1,8,0,0,2,0,6,5,0,3,4] [] [] t25592 = true := by
  dsimp only [t25592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49511_ok]
  decide +kernel
def t25591 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t25591_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,6,5,0,3,4] [8] [] t25591 = true := by
  decide +kernel
def t25590 : CertTree := (.branch false t49505 [(1,t49506),(2,t49507),(3,t49508),(6,t49509),(8,t49510)])
theorem t25590_ok : checkTreeNode 12 85 9 [1,0,0,0,2,6,0,5,0,3,4] [] [] t25590 = true := by
  dsimp only [t25590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49505_ok,t49506_ok,t49507_ok,t49508_ok,t49509_ok,t49510_ok]
  decide +kernel
def t25589 : CertTree := (.dual 10000 [(833,p 0x2688e628b14830e1882),(1667,p 0x2278c628b14830e1882)] [])
theorem t25589_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,0,5,8,3,4] [] [] t25589 = true := by
  decide +kernel
def t25588 : CertTree := (.branch false t49500 [(1,t49501),(3,t49502),(5,t49503),(8,t49504)])
theorem t25588_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,8,5,0,3,4] [] [] t25588 = true := by
  dsimp only [t25588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49500_ok,t49501_ok,t49502_ok,t49503_ok,t49504_ok]
  decide +kernel
def t25587 : CertTree := (.branch false t49495 [(1,t49496),(3,t49497),(6,t49498),(8,t49499)])
theorem t25587_ok : checkTreeNode 12 85 9 [1,0,6,0,2,8,0,5,0,3,4] [] [] t25587 = true := by
  dsimp only [t25587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49495_ok,t49496_ok,t49497_ok,t49498_ok,t49499_ok]
  decide +kernel
def t25586 : CertTree := (.dual 10001 [(417,p 0xb9694174c8314398818c3162882),(833,p 0xb969413447314318818c3162882)] [])
theorem t25586_ok : checkTreeNode 12 85 9 [1,0,6,8,2,0,0,5,0,3,4] [] [] t25586 = true := by
  decide +kernel
def t25585 : CertTree := (.advance 0 2 t49494)
theorem t25585_ok : checkTreeNode 12 85 9 [1,8,6,0,2,0,0,5,0,3,4] [] [] t25585 = true := by
  dsimp only [t25585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49494_ok]
  decide +kernel
def t25584 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25584_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,0,5,0,3,4] [8] [] t25584 = true := by
  decide +kernel
def t25583 : CertTree := (.conflictDup 6 8 8 11)
theorem t25583_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,5,8,6,3,4] [] [] t25583 = true := by
  decide +kernel
def t25582 : CertTree := (.conflictDup 5 7 8 11)
theorem t25582_ok : checkTreeNode 12 85 9 [1,0,0,0,2,8,5,0,6,3,4] [] [] t25582 = true := by
  decide +kernel
def t25581 : CertTree := (.dual 9998 [(882,p 0x5cb41c99062873106962882),(294,p 0x421034631438a1082),(148,p 0x34631438a1082),(294,p 0x631838a1082),(441,p 0x38a1082),(294,p 0xa1082)] [])
theorem t25581_ok : checkTreeNode 12 85 9 [1,0,0,8,2,0,5,0,6,3,4] [] [] t25581 = true := by
  decide +kernel
def t25580 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t25580_ok : checkTreeNode 12 85 9 [1,0,8,0,2,0,5,0,6,3,4] [] [] t25580 = true := by
  decide +kernel
def t25579 : CertTree := (.conflictDup 0 2 8 10)
theorem t25579_ok : checkTreeNode 12 85 9 [1,8,0,0,2,0,5,0,6,3,4] [] [] t25579 = true := by
  decide +kernel
def t25578 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t25578_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,5,0,6,3,4] [8] [] t25578 = true := by
  decide +kernel
def t25577 : CertTree := (.conflictDup 6 8 8 10)
theorem t25577_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,5,6,8,3,4] [] [] t25577 = true := by
  decide +kernel
def t25576 : CertTree := (.dual 9998 [(294,p 0xb96940b49c524c29252279a3082),(294,p 0xb96940a49c4a4c25251e69a3082),(588,p 0x1725281a38e1882),(883,p 0x94a438a1082)] [])
theorem t25576_ok : checkTreeNode 12 85 9 [1,0,0,0,2,8,5,6,0,3,4] [] [] t25576 = true := by
  decide +kernel
def t25575 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t25575_ok : checkTreeNode 12 85 9 [1,0,0,8,2,0,5,6,0,3,4] [] [] t25575 = true := by
  decide +kernel
def t25574 : CertTree := (.branch false t49489 [(1,t49490),(3,t49491),(5,t49492),(8,t49493)])
theorem t25574_ok : checkTreeNode 12 85 9 [1,0,8,0,2,0,5,6,0,3,4] [] [] t25574 = true := by
  dsimp only [t25574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49489_ok,t49490_ok,t49491_ok,t49492_ok,t49493_ok]
  decide +kernel
def t25573 : CertTree := (.advance 0 2 t49488)
theorem t25573_ok : checkTreeNode 12 85 9 [1,8,0,0,2,0,5,6,0,3,4] [] [] t25573 = true := by
  dsimp only [t25573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49488_ok]
  decide +kernel
def t25572 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t25572_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,5,6,0,3,4] [8] [] t25572 = true := by
  decide +kernel
def t25571 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t25571_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,5,0,8,3,4] [] [] t25571 = true := by
  decide +kernel
def t25570 : CertTree := (.branch false t49483 [(1,t49484),(3,t49485),(5,t49486),(8,t49487)])
theorem t25570_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,5,8,0,3,4] [] [] t25570 = true := by
  dsimp only [t25570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49483_ok,t49484_ok,t49485_ok,t49486_ok,t49487_ok]
  decide +kernel
def t25569 : CertTree := (.dual 10000 [(192,p 0xbae5a0e2d0614829120831e3882),(385,p 0xbae5a0e250610828f1883162882),(1154,p 0xba2420e14840e1882)] [])
theorem t25569_ok : checkTreeNode 12 85 9 [1,0,6,0,2,8,5,0,0,3,4] [] [] t25569 = true := by
  decide +kernel
def t25568 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t25568_ok : checkTreeNode 12 85 9 [1,0,6,8,2,0,5,0,0,3,4] [] [] t25568 = true := by
  decide +kernel
def t25567 : CertTree := (.advance 0 2 t49482)
theorem t25567_ok : checkTreeNode 12 85 9 [1,8,6,0,2,0,5,0,0,3,4] [] [] t25567 = true := by
  dsimp only [t25567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49482_ok]
  decide +kernel
def t25566 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t25566_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,5,0,0,3,4] [8] [] t25566 = true := by
  decide +kernel
def t12580 : CertTree := (.advance 8 10 t25597)
theorem t12580_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,0,5,3,4] [] [] t12580 = true := by
  dsimp only [t12580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25597_ok]
  decide +kernel
def t12579 : CertTree := (.branch false t25591 [(1,t25592),(2,t25593),(3,t25594),(5,t25595),(8,t25596)])
theorem t12579_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,5,0,3,4] [] [] t12579 = true := by
  dsimp only [t12579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25591_ok,t25592_ok,t25593_ok,t25594_ok,t25595_ok,t25596_ok]
  decide +kernel
def t12578 : CertTree := (.advance 4 6 t25590)
theorem t12578_ok : checkTreeNode 12 85 8 [1,0,0,0,2,6,0,5,0,3,4] [] [] t12578 = true := by
  dsimp only [t12578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25590_ok]
  decide +kernel
def t12577 : CertTree := (.branch false t25584 [(1,t25585),(3,t25586),(5,t25587),(6,t25588),(8,t25589)])
theorem t12577_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,0,5,0,3,4] [] [] t12577 = true := by
  dsimp only [t12577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25584_ok,t25585_ok,t25586_ok,t25587_ok,t25588_ok,t25589_ok]
  decide +kernel
def t12576 : CertTree := (.branch false t25578 [(1,t25579),(2,t25580),(3,t25581),(5,t25582),(7,t25583)])
theorem t12576_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,5,0,6,3,4] [] [] t12576 = true := by
  dsimp only [t12576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25578_ok,t25579_ok,t25580_ok,t25581_ok,t25582_ok,t25583_ok]
  decide +kernel
def t12575 : CertTree := (.branch false t25572 [(1,t25573),(2,t25574),(3,t25575),(5,t25576),(8,t25577)])
theorem t12575_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,5,6,0,3,4] [] [] t12575 = true := by
  dsimp only [t12575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25572_ok,t25573_ok,t25574_ok,t25575_ok,t25576_ok,t25577_ok]
  decide +kernel
def t12574 : CertTree := (.branch false t25566 [(1,t25567),(3,t25568),(5,t25569),(7,t25570),(8,t25571)])
theorem t12574_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,5,0,0,3,4] [] [] t12574 = true := by
  dsimp only [t12574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25566_ok,t25567_ok,t25568_ok,t25569_ok,t25570_ok,t25571_ok]
  decide +kernel
def t5423 : CertTree := (.dual 10001 [(1667,p 0x4cf1cc51658e1882),(1666,p 0x3cd18c51638a1082)] [])
theorem t5423_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,6,5,3,4] [] [] t5423 = true := by
  decide +kernel
def t5422 : CertTree := (.advance 9 11 t12580)
theorem t5422_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,0,5,3,4] [] [] t5422 = true := by
  dsimp only [t5422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12580_ok]
  decide +kernel
def t5421 : CertTree := (.conflictDup 4 6 8 10)
theorem t5421_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,0,5,3,4] [] [] t5421 = true := by
  decide +kernel
def t5420 : CertTree := (.conflictDup 3 5 8 10)
theorem t5420_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,0,5,3,4] [] [] t5420 = true := by
  decide +kernel
def t5419 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5419_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,0,5,3,4] [] [] t5419 = true := by
  decide +kernel
def t5418 : CertTree := (.conflictDup 0 2 9 11)
theorem t5418_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,0,5,3,4] [] [] t5418 = true := by
  decide +kernel
def t5417 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5417_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,0,5,3,4] [6] [] t5417 = true := by
  decide +kernel
def t5416 : CertTree := (.dual 10001 [(1667,p 0x4cf1cc51658e1882),(1666,p 0x3cd18c51638a1082)] [])
theorem t5416_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,5,6,3,4] [] [] t5416 = true := by
  decide +kernel
def t5415 : CertTree := (.advance 9 11 t12579)
theorem t5415_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,5,0,3,4] [] [] t5415 = true := by
  dsimp only [t5415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12579_ok]
  decide +kernel
def t5414 : CertTree := (.advance 9 11 t12578)
theorem t5414_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,5,0,3,4] [] [] t5414 = true := by
  dsimp only [t5414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12578_ok]
  decide +kernel
def t5413 : CertTree := (.dual 10 [(1,p 0x172d282e89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t5413_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,5,0,3,4] [] [] t5413 = true := by
  decide +kernel
def t5412 : CertTree := (.advance 9 11 t12577)
theorem t5412_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,5,0,3,4] [] [] t5412 = true := by
  dsimp only [t5412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12577_ok]
  decide +kernel
def t5411 : CertTree := (.conflictDup 0 2 9 11)
theorem t5411_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,5,0,3,4] [] [] t5411 = true := by
  decide +kernel
def t5410 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t5410_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,5,0,3,4] [6] [] t5410 = true := by
  decide +kernel
def t5409 : CertTree := (.advance 9 11 t12576)
theorem t5409_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,0,6,3,4] [] [] t5409 = true := by
  dsimp only [t5409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12576_ok]
  decide +kernel
def t5408 : CertTree := (.advance 9 11 t12575)
theorem t5408_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,6,0,3,4] [] [] t5408 = true := by
  dsimp only [t5408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12575_ok]
  decide +kernel
def t5407 : CertTree := (.dual 10005 [(387,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175ca41c420c21051e58e1882),(77,p 0x5d121071a38e1882),(1109,p 0x5d121071638e1882),(77,p 0x2e421014840a1082),(129,p 0x421010840a1082)] [])
theorem t5407_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,5,0,0,3,4] [] [] t5407 = true := by
  decide +kernel
def t5406 : CertTree := (.dual 20 [(1,p 0x175cb41c89062883106962882),(1,p 0x175cb41c88e62873106962882),(2,p 0x4a5218c60a1082)] [])
theorem t5406_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,5,0,0,3,4] [] [] t5406 = true := by
  decide +kernel
def t5405 : CertTree := (.advance 9 11 t12574)
theorem t5405_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,5,0,0,3,4] [] [] t5405 = true := by
  dsimp only [t5405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12574_ok]
  decide +kernel
def t5404 : CertTree := (.conflictDup 0 2 9 11)
theorem t5404_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,5,0,0,3,4] [] [] t5404 = true := by
  decide +kernel
def t5403 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t5403_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,0,0,3,4] [6] [] t5403 = true := by
  decide +kernel
def t1964 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t1964_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,0,0,0,0,3] [5] [] t1964 = true := by
  decide +kernel
def t1962 : CertTree := (.branch false t5417 [(1,t5418),(2,t5419),(3,t5420),(5,t5421),(6,t5422),(7,t5423)])
theorem t1962_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,0,5,3,4] [] [] t1962 = true := by
  dsimp only [t1962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5417_ok,t5418_ok,t5419_ok,t5420_ok,t5421_ok,t5422_ok,t5423_ok]
  decide +kernel
def t1961 : CertTree := (.branch false t5410 [(1,t5411),(2,t5412),(3,t5413),(5,t5414),(6,t5415),(8,t5416)])
theorem t1961_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,5,0,3,4] [] [] t1961 = true := by
  dsimp only [t1961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5410_ok,t5411_ok,t5412_ok,t5413_ok,t5414_ok,t5415_ok,t5416_ok]
  decide +kernel
def t1960 : CertTree := (.branch false t5403 [(1,t5404),(2,t5405),(3,t5406),(5,t5407),(7,t5408),(8,t5409)])
theorem t1960_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,5,0,0,3,4] [] [] t1960 = true := by
  dsimp only [t1960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5403_ok,t5404_ok,t5405_ok,t5406_ok,t5407_ok,t5408_ok,t5409_ok]
  decide +kernel
end Pure12L85
