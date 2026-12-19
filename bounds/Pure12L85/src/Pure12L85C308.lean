import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211033 : CertTree := (.conflictDup 2 5 7 11)
theorem t211033_ok : checkTreeNode 12 85 18 [1,9,5,17,3,8,13,7,12,4,2] [] [] t211033 = true := by
  decide +kernel
def t211032 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211032_ok : checkTreeNode 12 85 18 [1,9,5,0,3,8,13,7,12,4,2] [17] [] t211032 = true := by
  decide +kernel
def t210595 : CertTree := (.branch false t211032 [(3,t211033)])
theorem t210595_ok : checkTreeNode 12 85 17 [1,9,5,0,3,8,13,7,12,4,2] [] [] t210595 = true := by
  dsimp only [t210595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211032_ok,t211033_ok]
  decide +kernel
def t209366 : CertTree := (.advance 8 10 t210595)
theorem t209366_ok : checkTreeNode 12 85 16 [1,9,5,0,3,8,13,7,12,4,2] [] [] t209366 = true := by
  dsimp only [t209366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210595_ok]
  decide +kernel
def t209365 : CertTree := (.conflictDup 5 7 8 10)
theorem t209365_ok : checkTreeNode 12 85 16 [1,8,5,0,3,7,12,11,15,4,2] [] [] t209365 = true := by
  decide +kernel
def t209364 : CertTree := (.conflictDup 2 5 6 8)
theorem t209364_ok : checkTreeNode 12 85 16 [1,8,5,15,3,7,12,11,0,4,2] [] [] t209364 = true := by
  decide +kernel
def t209363 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209363_ok : checkTreeNode 12 85 16 [1,8,5,0,3,7,12,11,0,4,2] [15] [] t209363 = true := by
  decide +kernel
def t209362 : CertTree := (.conflictDup 4 7 8 11)
theorem t209362_ok : checkTreeNode 12 85 16 [1,8,5,0,3,7,11,12,15,4,2] [] [] t209362 = true := by
  decide +kernel
def t209361 : CertTree := (.conflictDup 2 5 6 8)
theorem t209361_ok : checkTreeNode 12 85 16 [1,8,5,15,3,7,11,12,0,4,2] [] [] t209361 = true := by
  decide +kernel
def t209360 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209360_ok : checkTreeNode 12 85 16 [1,8,5,0,3,7,11,12,0,4,2] [15] [] t209360 = true := by
  decide +kernel
def t209359 : CertTree := (.conflictDup 5 7 8 11)
theorem t209359_ok : checkTreeNode 12 85 16 [1,7,5,0,3,11,10,9,15,4,2] [] [] t209359 = true := by
  decide +kernel
def t209358 : CertTree := (.conflictDup 1 5 5 8)
theorem t209358_ok : checkTreeNode 12 85 16 [1,7,5,15,3,11,10,9,0,4,2] [] [] t209358 = true := by
  decide +kernel
def t209357 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209357_ok : checkTreeNode 12 85 16 [1,7,5,0,3,11,10,9,0,4,2] [15] [] t209357 = true := by
  decide +kernel
def t209356 : CertTree := (.conflictDup 4 7 7 11)
theorem t209356_ok : checkTreeNode 12 85 16 [1,7,5,0,3,15,9,11,10,4,2] [] [] t209356 = true := by
  decide +kernel
def t209355 : CertTree := (.conflictDup 1 4 7 11)
theorem t209355_ok : checkTreeNode 12 85 16 [1,7,5,15,3,0,9,11,10,4,2] [] [] t209355 = true := by
  decide +kernel
def t209354 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209354_ok : checkTreeNode 12 85 16 [1,7,5,0,3,0,9,11,10,4,2] [15] [] t209354 = true := by
  decide +kernel
def t209353 : CertTree := (.conflictDup 6 8 8 10)
theorem t209353_ok : checkTreeNode 12 85 16 [1,7,5,0,3,11,9,10,15,4,2] [] [] t209353 = true := by
  decide +kernel
def t209352 : CertTree := (.conflictDup 1 5 5 8)
theorem t209352_ok : checkTreeNode 12 85 16 [1,7,5,15,3,11,9,10,0,4,2] [] [] t209352 = true := by
  decide +kernel
def t209351 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209351_ok : checkTreeNode 12 85 16 [1,7,5,0,3,11,9,10,0,4,2] [15] [] t209351 = true := by
  decide +kernel
def t205345 : CertTree := (.advance 0 3 t209366)
theorem t205345_ok : checkTreeNode 12 85 15 [1,9,5,0,3,8,13,7,12,4,2] [] [] t205345 = true := by
  dsimp only [t205345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209366_ok]
  decide +kernel
def t205344 : CertTree := (.branch false t209363 [(3,t209364),(8,t209365)])
theorem t205344_ok : checkTreeNode 12 85 15 [1,8,5,0,3,7,12,11,0,4,2] [] [] t205344 = true := by
  dsimp only [t205344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209363_ok,t209364_ok,t209365_ok]
  decide +kernel
def t205343 : CertTree := (.branch false t209360 [(3,t209361),(8,t209362)])
theorem t205343_ok : checkTreeNode 12 85 15 [1,8,5,0,3,7,11,12,0,4,2] [] [] t205343 = true := by
  dsimp only [t205343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209360_ok,t209361_ok,t209362_ok]
  decide +kernel
def t205342 : CertTree := (.conflictDup 4 6 8 11)
theorem t205342_ok : checkTreeNode 12 85 15 [1,7,5,0,3,14,10,9,11,4,2] [] [] t205342 = true := by
  decide +kernel
def t205341 : CertTree := (.conflictDup 3 5 8 11)
theorem t205341_ok : checkTreeNode 12 85 15 [1,7,5,14,3,0,10,9,11,4,2] [] [] t205341 = true := by
  decide +kernel
def t205340 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205340_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,10,9,11,4,2] [14] [] t205340 = true := by
  decide +kernel
def t205339 : CertTree := (.branch false t209357 [(3,t209358),(8,t209359)])
theorem t205339_ok : checkTreeNode 12 85 15 [1,7,5,0,3,11,10,9,0,4,2] [] [] t205339 = true := by
  dsimp only [t205339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209357_ok,t209358_ok,t209359_ok]
  decide +kernel
def t205338 : CertTree := (.branch false t209354 [(3,t209355),(5,t209356)])
theorem t205338_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,9,11,10,4,2] [] [] t205338 = true := by
  dsimp only [t205338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209354_ok,t209355_ok,t209356_ok]
  decide +kernel
def t205337 : CertTree := (.conflictDup 4 6 8 11)
theorem t205337_ok : checkTreeNode 12 85 15 [1,7,5,0,3,14,9,10,11,4,2] [] [] t205337 = true := by
  decide +kernel
def t205336 : CertTree := (.conflictDup 3 5 8 11)
theorem t205336_ok : checkTreeNode 12 85 15 [1,7,5,14,3,0,9,10,11,4,2] [] [] t205336 = true := by
  decide +kernel
def t205335 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205335_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,9,10,11,4,2] [14] [] t205335 = true := by
  decide +kernel
def t205334 : CertTree := (.branch false t209351 [(3,t209352),(8,t209353)])
theorem t205334_ok : checkTreeNode 12 85 15 [1,7,5,0,3,11,9,10,0,4,2] [] [] t205334 = true := by
  dsimp only [t205334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209351_ok,t209352_ok,t209353_ok]
  decide +kernel
def t194771 : CertTree := (.advance 1 3 t205345)
theorem t194771_ok : checkTreeNode 12 85 14 [1,9,5,0,3,8,13,7,12,4,2] [] [] t194771 = true := by
  dsimp only [t194771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205345_ok]
  decide +kernel
def t194770 : CertTree := (.conflictDup 2 4 8 11)
theorem t194770_ok : checkTreeNode 12 85 14 [1,9,5,13,3,8,0,7,12,4,2] [] [] t194770 = true := by
  decide +kernel
def t194769 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194769_ok : checkTreeNode 12 85 14 [1,9,5,0,3,8,0,7,12,4,2] [13] [] t194769 = true := by
  decide +kernel
def t194768 : CertTree := (.conflictDup 6 8 8 11)
theorem t194768_ok : checkTreeNode 12 85 14 [1,9,5,0,3,8,12,7,13,4,2] [] [] t194768 = true := by
  decide +kernel
def t194767 : CertTree := (.conflictDup 1 4 5 8)
theorem t194767_ok : checkTreeNode 12 85 14 [1,9,5,13,3,8,12,7,0,4,2] [] [] t194767 = true := by
  decide +kernel
def t194766 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194766_ok : checkTreeNode 12 85 14 [1,9,5,0,3,8,12,7,0,4,2] [13] [] t194766 = true := by
  decide +kernel
def t194765 : CertTree := (.advance 0 3 t205344)
theorem t194765_ok : checkTreeNode 12 85 14 [1,8,5,0,3,7,12,11,0,4,2] [] [] t194765 = true := by
  dsimp only [t194765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205344_ok]
  decide +kernel
def t194764 : CertTree := (.advance 0 3 t205343)
theorem t194764_ok : checkTreeNode 12 85 14 [1,8,5,0,3,7,11,12,0,4,2] [] [] t194764 = true := by
  dsimp only [t194764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205343_ok]
  decide +kernel
def t194763 : CertTree := (.branch false t205340 [(3,t205341),(5,t205342)])
theorem t194763_ok : checkTreeNode 12 85 14 [1,7,5,0,3,0,10,9,11,4,2] [] [] t194763 = true := by
  dsimp only [t194763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205340_ok,t205341_ok,t205342_ok]
  decide +kernel
def t194762 : CertTree := (.advance 4 6 t205339)
theorem t194762_ok : checkTreeNode 12 85 14 [1,7,5,0,3,11,10,9,0,4,2] [] [] t194762 = true := by
  dsimp only [t194762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205339_ok]
  decide +kernel
def t194761 : CertTree := (.advance 8 10 t205338)
theorem t194761_ok : checkTreeNode 12 85 14 [1,7,5,0,3,0,9,11,10,4,2] [] [] t194761 = true := by
  dsimp only [t194761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205338_ok]
  decide +kernel
def t194760 : CertTree := (.branch false t205335 [(3,t205336),(5,t205337)])
theorem t194760_ok : checkTreeNode 12 85 14 [1,7,5,0,3,0,9,10,11,4,2] [] [] t194760 = true := by
  dsimp only [t194760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205335_ok,t205336_ok,t205337_ok]
  decide +kernel
def t194759 : CertTree := (.advance 4 6 t205334)
theorem t194759_ok : checkTreeNode 12 85 14 [1,7,5,0,3,11,9,10,0,4,2] [] [] t194759 = true := by
  dsimp only [t194759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205334_ok]
  decide +kernel
def t173423 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t173423_ok : checkTreeNode 12 85 13 [1,9,5,0,3,0,8,12,7,4,2] [] [] t173423 = true := by
  decide +kernel
def t173422 : CertTree := (.conflictDup 0 3 4 6)
theorem t173422_ok : checkTreeNode 12 85 13 [1,9,5,0,3,12,8,0,7,4,2] [] [] t173422 = true := by
  decide +kernel
def t173421 : CertTree := (.conflictDup 0 3 3 5)
theorem t173421_ok : checkTreeNode 12 85 13 [1,9,5,12,3,0,8,0,7,4,2] [] [] t173421 = true := by
  decide +kernel
def t173420 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t173420_ok : checkTreeNode 12 85 13 [1,9,5,0,3,0,8,0,7,4,2] [12] [] t173420 = true := by
  decide +kernel
def t173419 : CertTree := (.branch false t194769 [(3,t194770),(6,t194771)])
theorem t173419_ok : checkTreeNode 12 85 13 [1,9,5,0,3,8,0,7,12,4,2] [] [] t173419 = true := by
  dsimp only [t173419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194769_ok,t194770_ok,t194771_ok]
  decide +kernel
def t173418 : CertTree := (.branch false t194766 [(3,t194767),(8,t194768)])
theorem t173418_ok : checkTreeNode 12 85 13 [1,9,5,0,3,8,12,7,0,4,2] [] [] t173418 = true := by
  dsimp only [t173418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194766_ok,t194767_ok,t194768_ok]
  decide +kernel
def t173417 : CertTree := (.conflictDup 0 3 3 5)
theorem t173417_ok : checkTreeNode 12 85 13 [1,9,5,12,3,8,0,7,0,4,2] [] [] t173417 = true := by
  decide +kernel
def t173416 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173416_ok : checkTreeNode 12 85 13 [1,9,5,0,3,8,0,7,0,4,2] [12] [] t173416 = true := by
  decide +kernel
def t173415 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t173415_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,0,11,12,4,2] [] [] t173415 = true := by
  decide +kernel
def t173414 : CertTree := (.advance 1 3 t194765)
theorem t173414_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,12,11,0,4,2] [] [] t173414 = true := by
  dsimp only [t173414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194765_ok]
  decide +kernel
def t173413 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t173413_ok : checkTreeNode 12 85 13 [1,8,5,12,3,7,0,11,0,4,2] [] [] t173413 = true := by
  decide +kernel
def t173412 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173412_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,0,11,0,4,2] [12] [] t173412 = true := by
  decide +kernel
def t173411 : CertTree := (.conflictDup 5 7 8 11)
theorem t173411_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,11,0,12,4,2] [] [] t173411 = true := by
  decide +kernel
def t173410 : CertTree := (.advance 1 3 t194764)
theorem t173410_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,11,12,0,4,2] [] [] t173410 = true := by
  dsimp only [t173410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194764_ok]
  decide +kernel
def t173409 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t173409_ok : checkTreeNode 12 85 13 [1,8,5,12,3,7,11,0,0,4,2] [] [] t173409 = true := by
  decide +kernel
def t173408 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t173408_ok : checkTreeNode 12 85 13 [1,8,5,0,3,7,11,0,0,4,2] [12] [] t173408 = true := by
  decide +kernel
def t173407 : CertTree := (.advance 0 3 t194763)
theorem t173407_ok : checkTreeNode 12 85 13 [1,7,5,0,3,0,10,9,11,4,2] [] [] t173407 = true := by
  dsimp only [t173407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194763_ok]
  decide +kernel
def t173406 : CertTree := (.advance 0 3 t194762)
theorem t173406_ok : checkTreeNode 12 85 13 [1,7,5,0,3,11,10,9,0,4,2] [] [] t173406 = true := by
  dsimp only [t173406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194762_ok]
  decide +kernel
def t173405 : CertTree := (.advance 0 3 t194761)
theorem t173405_ok : checkTreeNode 12 85 13 [1,7,5,0,3,0,9,11,10,4,2] [] [] t173405 = true := by
  dsimp only [t173405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194761_ok]
  decide +kernel
def t173404 : CertTree := (.advance 0 3 t194760)
theorem t173404_ok : checkTreeNode 12 85 13 [1,7,5,0,3,0,9,10,11,4,2] [] [] t173404 = true := by
  dsimp only [t173404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194760_ok]
  decide +kernel
def t173403 : CertTree := (.advance 0 3 t194759)
theorem t173403_ok : checkTreeNode 12 85 13 [1,7,5,0,3,11,9,10,0,4,2] [] [] t173403 = true := by
  dsimp only [t173403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194759_ok]
  decide +kernel
def t139250 : CertTree := (.branch false t173420 [(3,t173421),(5,t173422),(7,t173423)])
theorem t139250_ok : checkTreeNode 12 85 12 [1,9,5,0,3,0,8,0,7,4,2] [] [] t139250 = true := by
  dsimp only [t139250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173420_ok,t173421_ok,t173422_ok,t173423_ok]
  decide +kernel
def t139249 : CertTree := (.branch false t173416 [(3,t173417),(6,t173418),(8,t173419)])
theorem t139249_ok : checkTreeNode 12 85 12 [1,9,5,0,3,8,0,7,0,4,2] [] [] t139249 = true := by
  dsimp only [t139249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173416_ok,t173417_ok,t173418_ok,t173419_ok]
  decide +kernel
def t139248 : CertTree := (.conflictDup 6 8 8 11)
theorem t139248_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,10,7,11,4,2] [] [] t139248 = true := by
  decide +kernel
def t139247 : CertTree := (.conflictDup 0 3 4 6)
theorem t139247_ok : checkTreeNode 12 85 12 [1,8,5,0,3,11,10,7,0,4,2] [] [] t139247 = true := by
  decide +kernel
def t139246 : CertTree := (.conflictDup 0 3 3 5)
theorem t139246_ok : checkTreeNode 12 85 12 [1,8,5,11,3,0,10,7,0,4,2] [] [] t139246 = true := by
  decide +kernel
def t139245 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139245_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,10,7,0,4,2] [11] [] t139245 = true := by
  decide +kernel
def t139244 : CertTree := (.conflictDup 6 8 8 11)
theorem t139244_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,7,10,11,4,2] [] [] t139244 = true := by
  decide +kernel
def t139243 : CertTree := (.conflictDup 0 3 4 6)
theorem t139243_ok : checkTreeNode 12 85 12 [1,8,5,0,3,11,7,10,0,4,2] [] [] t139243 = true := by
  decide +kernel
def t139242 : CertTree := (.conflictDup 0 3 3 5)
theorem t139242_ok : checkTreeNode 12 85 12 [1,8,5,11,3,0,7,10,0,4,2] [] [] t139242 = true := by
  decide +kernel
def t139241 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139241_ok : checkTreeNode 12 85 12 [1,8,5,0,3,0,7,10,0,4,2] [11] [] t139241 = true := by
  decide +kernel
def t139240 : CertTree := (.conflictDup 4 7 7 9)
theorem t139240_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,9,11,8,4,2] [] [] t139240 = true := by
  decide +kernel
def t139239 : CertTree := (.conflictDup 3 5 8 11)
theorem t139239_ok : checkTreeNode 12 85 12 [1,0,5,11,3,7,9,0,8,4,2] [] [] t139239 = true := by
  decide +kernel
def t139238 : CertTree := (.conflictDup 0 2 8 10)
theorem t139238_ok : checkTreeNode 12 85 12 [1,11,5,0,3,7,9,0,8,4,2] [] [] t139238 = true := by
  decide +kernel
def t139237 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t139237_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,9,0,8,4,2] [11] [] t139237 = true := by
  decide +kernel
def t139236 : CertTree := (.conflictDup 6 8 8 11)
theorem t139236_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,9,8,11,4,2] [] [] t139236 = true := by
  decide +kernel
def t139235 : CertTree := (.conflictDup 2 4 5 7)
theorem t139235_ok : checkTreeNode 12 85 12 [1,0,5,11,3,7,9,8,0,4,2] [] [] t139235 = true := by
  decide +kernel
def t139234 : CertTree := (.conflictDup 0 3 6 8)
theorem t139234_ok : checkTreeNode 12 85 12 [1,11,5,0,3,7,9,8,0,4,2] [] [] t139234 = true := by
  decide +kernel
def t139233 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t139233_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,9,8,0,4,2] [11] [] t139233 = true := by
  decide +kernel
def t139232 : CertTree := (.conflictDup 6 8 8 11)
theorem t139232_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,8,9,11,4,2] [] [] t139232 = true := by
  decide +kernel
def t139231 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t139231_ok : checkTreeNode 12 85 12 [1,0,5,11,3,7,8,9,0,4,2] [] [] t139231 = true := by
  decide +kernel
def t139230 : CertTree := (.conflictDup 0 3 6 8)
theorem t139230_ok : checkTreeNode 12 85 12 [1,11,5,0,3,7,8,9,0,4,2] [] [] t139230 = true := by
  decide +kernel
def t139229 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t139229_ok : checkTreeNode 12 85 12 [1,0,5,0,3,7,8,9,0,4,2] [11] [] t139229 = true := by
  decide +kernel
def t139228 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t139228_ok : checkTreeNode 12 85 12 [1,8,5,0,3,7,0,0,11,4,2] [] [] t139228 = true := by
  decide +kernel
def t139227 : CertTree := (.branch false t173412 [(3,t173413),(6,t173414),(8,t173415)])
theorem t139227_ok : checkTreeNode 12 85 12 [1,8,5,0,3,7,0,11,0,4,2] [] [] t139227 = true := by
  dsimp only [t139227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173412_ok,t173413_ok,t173414_ok,t173415_ok]
  decide +kernel
def t139226 : CertTree := (.branch false t173408 [(3,t173409),(7,t173410),(8,t173411)])
theorem t139226_ok : checkTreeNode 12 85 12 [1,8,5,0,3,7,11,0,0,4,2] [] [] t139226 = true := by
  dsimp only [t139226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173408_ok,t173409_ok,t173410_ok,t173411_ok]
  decide +kernel
def t139225 : CertTree := (.conflictDup 0 3 3 5)
theorem t139225_ok : checkTreeNode 12 85 12 [1,8,5,11,3,7,0,0,0,4,2] [] [] t139225 = true := by
  decide +kernel
def t139224 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t139224_ok : checkTreeNode 12 85 12 [1,8,5,0,3,7,0,0,0,4,2] [11] [] t139224 = true := by
  decide +kernel
def t139223 : CertTree := (.advance 1 3 t173407)
theorem t139223_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,10,9,11,4,2] [] [] t139223 = true := by
  dsimp only [t139223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173407_ok]
  decide +kernel
def t139222 : CertTree := (.advance 1 3 t173406)
theorem t139222_ok : checkTreeNode 12 85 12 [1,7,5,0,3,11,10,9,0,4,2] [] [] t139222 = true := by
  dsimp only [t139222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173406_ok]
  decide +kernel
def t139221 : CertTree := (.conflictDup 2 5 6 8)
theorem t139221_ok : checkTreeNode 12 85 12 [1,7,5,11,3,0,10,9,0,4,2] [] [] t139221 = true := by
  decide +kernel
def t139220 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139220_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,10,9,0,4,2] [11] [] t139220 = true := by
  decide +kernel
def t139219 : CertTree := (.advance 1 3 t173405)
theorem t139219_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,9,11,10,4,2] [] [] t139219 = true := by
  dsimp only [t139219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173405_ok]
  decide +kernel
def t139218 : CertTree := (.conflictDup 4 6 8 10)
theorem t139218_ok : checkTreeNode 12 85 12 [1,7,5,0,3,11,9,0,10,4,2] [] [] t139218 = true := by
  decide +kernel
def t139217 : CertTree := (.conflictDup 2 4 8 11)
theorem t139217_ok : checkTreeNode 12 85 12 [1,7,5,11,3,0,9,0,10,4,2] [] [] t139217 = true := by
  decide +kernel
def t139216 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t139216_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,9,0,10,4,2] [11] [] t139216 = true := by
  decide +kernel
def t139215 : CertTree := (.advance 1 3 t173404)
theorem t139215_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,9,10,11,4,2] [] [] t139215 = true := by
  dsimp only [t139215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173404_ok]
  decide +kernel
def t139214 : CertTree := (.advance 1 3 t173403)
theorem t139214_ok : checkTreeNode 12 85 12 [1,7,5,0,3,11,9,10,0,4,2] [] [] t139214 = true := by
  dsimp only [t139214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173403_ok]
  decide +kernel
def t139213 : CertTree := (.conflictDup 2 5 6 8)
theorem t139213_ok : checkTreeNode 12 85 12 [1,7,5,11,3,0,9,10,0,4,2] [] [] t139213 = true := by
  decide +kernel
def t139212 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139212_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,9,10,0,4,2] [11] [] t139212 = true := by
  decide +kernel
def t100579 : CertTree := (.conflictDup 5 7 7 9)
theorem t100579_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,8,10,7,4,2] [] [] t100579 = true := by
  decide +kernel
def t100578 : CertTree := (.conflictDup 3 5 8 11)
theorem t100578_ok : checkTreeNode 12 85 11 [1,0,5,10,3,9,8,0,7,4,2] [] [] t100578 = true := by
  decide +kernel
def t100577 : CertTree := (.conflictDup 0 2 8 10)
theorem t100577_ok : checkTreeNode 12 85 11 [1,10,5,0,3,9,8,0,7,4,2] [] [] t100577 = true := by
  decide +kernel
def t100576 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100576_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,8,0,7,4,2] [10] [] t100576 = true := by
  decide +kernel
def t100575 : CertTree := (.advance 8 10 t139250)
theorem t100575_ok : checkTreeNode 12 85 11 [1,9,5,0,3,0,8,0,7,4,2] [] [] t100575 = true := by
  dsimp only [t100575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139250_ok]
  decide +kernel
def t100574 : CertTree := (.conflictDup 5 7 7 9)
theorem t100574_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,8,7,10,4,2] [] [] t100574 = true := by
  decide +kernel
def t100573 : CertTree := (.conflictDup 2 4 6 8)
theorem t100573_ok : checkTreeNode 12 85 11 [1,0,5,10,3,9,8,7,0,4,2] [] [] t100573 = true := by
  decide +kernel
def t100572 : CertTree := (.conflictDup 1 3 6 8)
theorem t100572_ok : checkTreeNode 12 85 11 [1,10,5,0,3,9,8,7,0,4,2] [] [] t100572 = true := by
  decide +kernel
def t100571 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100571_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,8,7,0,4,2] [10] [] t100571 = true := by
  decide +kernel
def t100570 : CertTree := (.conflictDup 6 8 8 11)
theorem t100570_ok : checkTreeNode 12 85 11 [1,0,5,0,3,8,9,7,10,4,2] [] [] t100570 = true := by
  decide +kernel
def t100569 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t100569_ok : checkTreeNode 12 85 11 [1,0,5,10,3,8,9,7,0,4,2] [] [] t100569 = true := by
  decide +kernel
def t100568 : CertTree := (.conflictDup 0 3 6 8)
theorem t100568_ok : checkTreeNode 12 85 11 [1,10,5,0,3,8,9,7,0,4,2] [] [] t100568 = true := by
  decide +kernel
def t100567 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100567_ok : checkTreeNode 12 85 11 [1,0,5,0,3,8,9,7,0,4,2] [10] [] t100567 = true := by
  decide +kernel
def t100566 : CertTree := (.advance 4 6 t139249)
theorem t100566_ok : checkTreeNode 12 85 11 [1,9,5,0,3,8,0,7,0,4,2] [] [] t100566 = true := by
  dsimp only [t100566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139249_ok]
  decide +kernel
def t100565 : CertTree := (.conflictDup 0 3 8 10)
theorem t100565_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,0,7,10,4,2] [] [] t100565 = true := by
  decide +kernel
def t100564 : CertTree := (.branch false t139245 [(3,t139246),(5,t139247),(8,t139248)])
theorem t100564_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,10,7,0,4,2] [] [] t100564 = true := by
  dsimp only [t100564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139245_ok,t139246_ok,t139247_ok,t139248_ok]
  decide +kernel
def t100563 : CertTree := (.conflictDup 1 3 4 6)
theorem t100563_ok : checkTreeNode 12 85 11 [1,8,5,0,3,10,0,7,0,4,2] [] [] t100563 = true := by
  decide +kernel
def t100562 : CertTree := (.conflictDup 1 3 3 5)
theorem t100562_ok : checkTreeNode 12 85 11 [1,8,5,10,3,0,0,7,0,4,2] [] [] t100562 = true := by
  decide +kernel
def t100561 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t100561_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,0,7,0,4,2] [10] [] t100561 = true := by
  decide +kernel
def t100560 : CertTree := (.conflictDup 5 7 8 11)
theorem t100560_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,7,8,10,4,2] [] [] t100560 = true := by
  decide +kernel
def t100559 : CertTree := (.conflictDup 2 4 6 8)
theorem t100559_ok : checkTreeNode 12 85 11 [1,0,5,10,3,9,7,8,0,4,2] [] [] t100559 = true := by
  decide +kernel
def t100558 : CertTree := (.conflictDup 1 3 6 8)
theorem t100558_ok : checkTreeNode 12 85 11 [1,10,5,0,3,9,7,8,0,4,2] [] [] t100558 = true := by
  decide +kernel
def t100557 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100557_ok : checkTreeNode 12 85 11 [1,0,5,0,3,9,7,8,0,4,2] [10] [] t100557 = true := by
  decide +kernel
def t100556 : CertTree := (.conflictDup 6 8 8 11)
theorem t100556_ok : checkTreeNode 12 85 11 [1,0,5,0,3,8,7,9,10,4,2] [] [] t100556 = true := by
  decide +kernel
def t100555 : CertTree := (.conflictDup 2 4 5 7)
theorem t100555_ok : checkTreeNode 12 85 11 [1,0,5,10,3,8,7,9,0,4,2] [] [] t100555 = true := by
  decide +kernel
def t100554 : CertTree := (.conflictDup 0 3 6 8)
theorem t100554_ok : checkTreeNode 12 85 11 [1,10,5,0,3,8,7,9,0,4,2] [] [] t100554 = true := by
  decide +kernel
def t100553 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t100553_ok : checkTreeNode 12 85 11 [1,0,5,0,3,8,7,9,0,4,2] [10] [] t100553 = true := by
  decide +kernel
def t100552 : CertTree := (.conflictDup 0 3 8 10)
theorem t100552_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,7,0,10,4,2] [] [] t100552 = true := by
  decide +kernel
def t100551 : CertTree := (.branch false t139241 [(3,t139242),(5,t139243),(8,t139244)])
theorem t100551_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,7,10,0,4,2] [] [] t100551 = true := by
  dsimp only [t100551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139241_ok,t139242_ok,t139243_ok,t139244_ok]
  decide +kernel
def t100550 : CertTree := (.conflictDup 1 3 4 6)
theorem t100550_ok : checkTreeNode 12 85 11 [1,8,5,0,3,10,7,0,0,4,2] [] [] t100550 = true := by
  decide +kernel
def t100549 : CertTree := (.conflictDup 1 3 3 5)
theorem t100549_ok : checkTreeNode 12 85 11 [1,8,5,10,3,0,7,0,0,4,2] [] [] t100549 = true := by
  decide +kernel
def t100548 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100548_ok : checkTreeNode 12 85 11 [1,8,5,0,3,0,7,0,0,4,2] [10] [] t100548 = true := by
  decide +kernel
def t100547 : CertTree := (.branch false t139237 [(1,t139238),(3,t139239),(7,t139240)])
theorem t100547_ok : checkTreeNode 12 85 11 [1,0,5,0,3,7,9,0,8,4,2] [] [] t100547 = true := by
  dsimp only [t100547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139237_ok,t139238_ok,t139239_ok,t139240_ok]
  decide +kernel
def t100546 : CertTree := (.branch false t139233 [(1,t139234),(3,t139235),(8,t139236)])
theorem t100546_ok : checkTreeNode 12 85 11 [1,0,5,0,3,7,9,8,0,4,2] [] [] t100546 = true := by
  dsimp only [t100546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139233_ok,t139234_ok,t139235_ok,t139236_ok]
  decide +kernel
def t100545 : CertTree := (.branch false t139229 [(1,t139230),(3,t139231),(8,t139232)])
theorem t100545_ok : checkTreeNode 12 85 11 [1,0,5,0,3,7,8,9,0,4,2] [] [] t100545 = true := by
  dsimp only [t100545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139229_ok,t139230_ok,t139231_ok,t139232_ok]
  decide +kernel
def t100544 : CertTree := (.branch false t139224 [(3,t139225),(6,t139226),(7,t139227),(8,t139228)])
theorem t100544_ok : checkTreeNode 12 85 11 [1,8,5,0,3,7,0,0,0,4,2] [] [] t100544 = true := by
  dsimp only [t100544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139224_ok,t139225_ok,t139226_ok,t139227_ok,t139228_ok]
  decide +kernel
def t100543 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t100543_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,0,9,10,4,2] [] [] t100543 = true := by
  decide +kernel
def t100542 : CertTree := (.branch false t139220 [(3,t139221),(5,t139222),(8,t139223)])
theorem t100542_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,10,9,0,4,2] [] [] t100542 = true := by
  dsimp only [t100542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139220_ok,t139221_ok,t139222_ok,t139223_ok]
  decide +kernel
def t100541 : CertTree := (.conflictDup 0 3 4 6)
theorem t100541_ok : checkTreeNode 12 85 11 [1,7,5,0,3,10,0,9,0,4,2] [] [] t100541 = true := by
  decide +kernel
def t100540 : CertTree := (.conflictDup 0 3 3 5)
theorem t100540_ok : checkTreeNode 12 85 11 [1,7,5,10,3,0,0,9,0,4,2] [] [] t100540 = true := by
  decide +kernel
def t100539 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t100539_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,0,9,0,4,2] [10] [] t100539 = true := by
  decide +kernel
def t100538 : CertTree := (.branch false t139216 [(3,t139217),(5,t139218),(7,t139219)])
theorem t100538_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,9,0,10,4,2] [] [] t100538 = true := by
  dsimp only [t100538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139216_ok,t139217_ok,t139218_ok,t139219_ok]
  decide +kernel
def t100537 : CertTree := (.branch false t139212 [(3,t139213),(5,t139214),(8,t139215)])
theorem t100537_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,9,10,0,4,2] [] [] t100537 = true := by
  dsimp only [t100537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139212_ok,t139213_ok,t139214_ok,t139215_ok]
  decide +kernel
def t100536 : CertTree := (.conflictDup 0 3 4 6)
theorem t100536_ok : checkTreeNode 12 85 11 [1,7,5,0,3,10,9,0,0,4,2] [] [] t100536 = true := by
  decide +kernel
def t100535 : CertTree := (.conflictDup 0 3 3 5)
theorem t100535_ok : checkTreeNode 12 85 11 [1,7,5,10,3,0,9,0,0,4,2] [] [] t100535 = true := by
  decide +kernel
def t100534 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100534_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,9,0,0,4,2] [10] [] t100534 = true := by
  decide +kernel
def t62711 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62711_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,8,9,7,4,2] [] [] t62711 = true := by
  decide +kernel
def t62710 : CertTree := (.branch false t100576 [(1,t100577),(3,t100578),(7,t100579)])
theorem t62710_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,8,0,7,4,2] [] [] t62710 = true := by
  dsimp only [t62710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100576_ok,t100577_ok,t100578_ok,t100579_ok]
  decide +kernel
def t62709 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t62709_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,8,0,7,4,2] [] [] t62709 = true := by
  decide +kernel
def t62708 : CertTree := (.advance 0 2 t100575)
theorem t62708_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,8,0,7,4,2] [] [] t62708 = true := by
  dsimp only [t62708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100575_ok]
  decide +kernel
def t62707 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62707_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,8,0,7,4,2] [9] [] t62707 = true := by
  decide +kernel
def t62706 : CertTree := (.conflictDup 6 8 8 11)
theorem t62706_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,8,7,9,4,2] [] [] t62706 = true := by
  decide +kernel
def t62705 : CertTree := (.branch false t100571 [(1,t100572),(3,t100573),(8,t100574)])
theorem t62705_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,8,7,0,4,2] [] [] t62705 = true := by
  dsimp only [t62705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100571_ok,t100572_ok,t100573_ok,t100574_ok]
  decide +kernel
def t62704 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t62704_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,8,7,0,4,2] [] [] t62704 = true := by
  decide +kernel
def t62703 : CertTree := (.conflictDup 0 3 6 8)
theorem t62703_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,8,7,0,4,2] [] [] t62703 = true := by
  decide +kernel
def t62702 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62702_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,8,7,0,4,2] [9] [] t62702 = true := by
  decide +kernel
def t62701 : CertTree := (.dual 8 [(1,p 0x111ce60e728d14830e1882),(1,p 0x111ce60e728b10830e1882)] [])
theorem t62701_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,0,7,9,4,2] [] [] t62701 = true := by
  decide +kernel
def t62700 : CertTree := (.branch false t100567 [(1,t100568),(3,t100569),(8,t100570)])
theorem t62700_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,9,7,0,4,2] [] [] t62700 = true := by
  dsimp only [t62700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100567_ok,t100568_ok,t100569_ok,t100570_ok]
  decide +kernel
def t62699 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t62699_ok : checkTreeNode 12 85 10 [1,0,5,9,3,8,0,7,0,4,2] [] [] t62699 = true := by
  decide +kernel
def t62698 : CertTree := (.advance 0 2 t100566)
theorem t62698_ok : checkTreeNode 12 85 10 [1,9,5,0,3,8,0,7,0,4,2] [] [] t62698 = true := by
  dsimp only [t62698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100566_ok]
  decide +kernel
def t62697 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62697_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,0,7,0,4,2] [9] [] t62697 = true := by
  decide +kernel
def t62696 : CertTree := (.branch false t100561 [(3,t100562),(5,t100563),(6,t100564),(8,t100565)])
theorem t62696_ok : checkTreeNode 12 85 10 [1,8,5,0,3,0,0,7,0,4,2] [] [] t62696 = true := by
  dsimp only [t62696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100561_ok,t100562_ok,t100563_ok,t100564_ok,t100565_ok]
  decide +kernel
def t62695 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62695_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,9,8,4,2] [] [] t62695 = true := by
  decide +kernel
def t62694 : CertTree := (.conflictDup 4 6 8 10)
theorem t62694_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,7,0,8,4,2] [] [] t62694 = true := by
  decide +kernel
def t62693 : CertTree := (.conflictDup 2 4 8 11)
theorem t62693_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,7,0,8,4,2] [] [] t62693 = true := by
  decide +kernel
def t62692 : CertTree := (.conflictDup 1 3 8 11)
theorem t62692_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,7,0,8,4,2] [] [] t62692 = true := by
  decide +kernel
def t62691 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62691_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,0,8,4,2] [9] [] t62691 = true := by
  decide +kernel
def t62690 : CertTree := (.conflictDup 6 8 8 11)
theorem t62690_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,8,9,4,2] [] [] t62690 = true := by
  decide +kernel
def t62689 : CertTree := (.branch false t100557 [(1,t100558),(3,t100559),(8,t100560)])
theorem t62689_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,7,8,0,4,2] [] [] t62689 = true := by
  dsimp only [t62689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100557_ok,t100558_ok,t100559_ok,t100560_ok]
  decide +kernel
def t62688 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t62688_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,7,8,0,4,2] [] [] t62688 = true := by
  decide +kernel
def t62687 : CertTree := (.conflictDup 0 3 6 8)
theorem t62687_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,7,8,0,4,2] [] [] t62687 = true := by
  decide +kernel
def t62686 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62686_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,8,0,4,2] [9] [] t62686 = true := by
  decide +kernel
def t62685 : CertTree := (.conflictDup 5 7 8 11)
theorem t62685_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,7,0,9,4,2] [] [] t62685 = true := by
  decide +kernel
def t62684 : CertTree := (.branch false t100553 [(1,t100554),(3,t100555),(8,t100556)])
theorem t62684_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,7,9,0,4,2] [] [] t62684 = true := by
  dsimp only [t62684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100553_ok,t100554_ok,t100555_ok,t100556_ok]
  decide +kernel
def t62683 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t62683_ok : checkTreeNode 12 85 10 [1,0,5,9,3,8,7,0,0,4,2] [] [] t62683 = true := by
  decide +kernel
def t62682 : CertTree := (.conflictDup 0 3 5 7)
theorem t62682_ok : checkTreeNode 12 85 10 [1,9,5,0,3,8,7,0,0,4,2] [] [] t62682 = true := by
  decide +kernel
def t62681 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t62681_ok : checkTreeNode 12 85 10 [1,0,5,0,3,8,7,0,0,4,2] [9] [] t62681 = true := by
  decide +kernel
def t62680 : CertTree := (.branch false t100548 [(3,t100549),(5,t100550),(7,t100551),(8,t100552)])
theorem t62680_ok : checkTreeNode 12 85 10 [1,8,5,0,3,0,7,0,0,4,2] [] [] t62680 = true := by
  dsimp only [t62680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100548_ok,t100549_ok,t100550_ok,t100551_ok,t100552_ok]
  decide +kernel
def t62679 : CertTree := (.dual 8 [(1,p 0x111ce60e728d14830e1882),(1,p 0x111ce60e728b10830e1882)] [])
theorem t62679_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,0,9,8,4,2] [] [] t62679 = true := by
  decide +kernel
def t62678 : CertTree := (.advance 4 6 t100547)
theorem t62678_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,9,0,8,4,2] [] [] t62678 = true := by
  dsimp only [t62678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100547_ok]
  decide +kernel
def t62677 : CertTree := (.conflictDup 2 4 8 11)
theorem t62677_ok : checkTreeNode 12 85 10 [1,0,5,9,3,7,0,0,8,4,2] [] [] t62677 = true := by
  decide +kernel
def t62676 : CertTree := (.conflictDup 1 3 8 11)
theorem t62676_ok : checkTreeNode 12 85 10 [1,9,5,0,3,7,0,0,8,4,2] [] [] t62676 = true := by
  decide +kernel
def t62675 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t62675_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,0,0,8,4,2] [9] [] t62675 = true := by
  decide +kernel
def t62674 : CertTree := (.dual 8 [(1,p 0x111ce60e728d14830e1882),(1,p 0x111ce60e728b10830e1882)] [])
theorem t62674_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,0,8,9,4,2] [] [] t62674 = true := by
  decide +kernel
def t62673 : CertTree := (.advance 4 6 t100546)
theorem t62673_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,9,8,0,4,2] [] [] t62673 = true := by
  dsimp only [t62673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100546_ok]
  decide +kernel
def t62672 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t62672_ok : checkTreeNode 12 85 10 [1,0,5,9,3,7,0,8,0,4,2] [] [] t62672 = true := by
  decide +kernel
def t62671 : CertTree := (.conflictDup 0 2 4 6)
theorem t62671_ok : checkTreeNode 12 85 10 [1,9,5,0,3,7,0,8,0,4,2] [] [] t62671 = true := by
  decide +kernel
def t62670 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62670_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,0,8,0,4,2] [9] [] t62670 = true := by
  decide +kernel
def t62669 : CertTree := (.conflictDup 5 7 8 11)
theorem t62669_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,8,0,9,4,2] [] [] t62669 = true := by
  decide +kernel
def t62668 : CertTree := (.advance 4 6 t100545)
theorem t62668_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,8,9,0,4,2] [] [] t62668 = true := by
  dsimp only [t62668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100545_ok]
  decide +kernel
def t62667 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t62667_ok : checkTreeNode 12 85 10 [1,0,5,9,3,7,8,0,0,4,2] [] [] t62667 = true := by
  decide +kernel
def t62666 : CertTree := (.conflictDup 0 3 5 7)
theorem t62666_ok : checkTreeNode 12 85 10 [1,9,5,0,3,7,8,0,0,4,2] [] [] t62666 = true := by
  decide +kernel
def t62665 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t62665_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,8,0,0,4,2] [9] [] t62665 = true := by
  decide +kernel
def t62664 : CertTree := (.advance 4 6 t100544)
theorem t62664_ok : checkTreeNode 12 85 10 [1,8,5,0,3,7,0,0,0,4,2] [] [] t62664 = true := by
  dsimp only [t62664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100544_ok]
  decide +kernel
def t62663 : CertTree := (.conflictDup 0 3 8 10)
theorem t62663_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,0,9,4,2] [] [] t62663 = true := by
  decide +kernel
def t62662 : CertTree := (.branch false t100539 [(3,t100540),(5,t100541),(6,t100542),(8,t100543)])
theorem t62662_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,9,0,4,2] [] [] t62662 = true := by
  dsimp only [t62662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100539_ok,t100540_ok,t100541_ok,t100542_ok,t100543_ok]
  decide +kernel
def t62661 : CertTree := (.branch false t100534 [(3,t100535),(5,t100536),(7,t100537),(8,t100538)])
theorem t62661_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,9,0,0,4,2] [] [] t62661 = true := by
  dsimp only [t62661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100534_ok,t100535_ok,t100536_ok,t100537_ok,t100538_ok]
  decide +kernel
def t62660 : CertTree := (.conflictDup 1 3 4 6)
theorem t62660_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,0,0,0,4,2] [] [] t62660 = true := by
  decide +kernel
def t62659 : CertTree := (.conflictDup 1 3 3 5)
theorem t62659_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,0,0,0,4,2] [] [] t62659 = true := by
  decide +kernel
def t62658 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t62658_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,0,0,4,2] [9] [] t62658 = true := by
  decide +kernel
def t33423 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t33423_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,0,8,7,4,2] [] [] t33423 = true := by
  decide +kernel
def t33422 : CertTree := (.branch false t62707 [(1,t62708),(3,t62709),(5,t62710),(7,t62711)])
theorem t33422_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,8,0,7,4,2] [] [] t33422 = true := by
  dsimp only [t33422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62707_ok,t62708_ok,t62709_ok,t62710_ok,t62711_ok]
  decide +kernel
def t33421 : CertTree := (.conflictDup 4 6 8 10)
theorem t33421_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,0,0,7,4,2] [] [] t33421 = true := by
  decide +kernel
def t33420 : CertTree := (.conflictDup 2 4 8 11)
theorem t33420_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,0,0,7,4,2] [] [] t33420 = true := by
  decide +kernel
def t33419 : CertTree := (.conflictDup 1 3 8 11)
theorem t33419_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,0,0,7,4,2] [] [] t33419 = true := by
  decide +kernel
def t33418 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t33418_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,0,0,7,4,2] [8] [] t33418 = true := by
  decide +kernel
def t33417 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t33417_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,0,7,8,4,2] [] [] t33417 = true := by
  decide +kernel
def t33416 : CertTree := (.branch false t62702 [(1,t62703),(3,t62704),(5,t62705),(8,t62706)])
theorem t33416_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,8,7,0,4,2] [] [] t33416 = true := by
  dsimp only [t33416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62702_ok,t62703_ok,t62704_ok,t62705_ok,t62706_ok]
  decide +kernel
def t33415 : CertTree := (.branch false t62697 [(1,t62698),(3,t62699),(6,t62700),(8,t62701)])
theorem t33415_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,0,7,0,4,2] [] [] t33415 = true := by
  dsimp only [t33415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62697_ok,t62698_ok,t62699_ok,t62700_ok,t62701_ok]
  decide +kernel
def t33414 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t33414_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,0,7,0,4,2] [] [] t33414 = true := by
  decide +kernel
def t33413 : CertTree := (.advance 0 2 t62696)
theorem t33413_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,0,7,0,4,2] [] [] t33413 = true := by
  dsimp only [t33413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62696_ok]
  decide +kernel
def t33412 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33412_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,0,7,0,4,2] [8] [] t33412 = true := by
  decide +kernel
def t33411 : CertTree := (.branch false t62691 [(1,t62692),(3,t62693),(5,t62694),(7,t62695)])
theorem t33411_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,7,0,8,4,2] [] [] t33411 = true := by
  dsimp only [t33411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62691_ok,t62692_ok,t62693_ok,t62694_ok,t62695_ok]
  decide +kernel
def t33410 : CertTree := (.branch false t62686 [(1,t62687),(3,t62688),(5,t62689),(8,t62690)])
theorem t33410_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,7,8,0,4,2] [] [] t33410 = true := by
  dsimp only [t33410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62686_ok,t62687_ok,t62688_ok,t62689_ok,t62690_ok]
  decide +kernel
def t33409 : CertTree := (.branch false t62681 [(1,t62682),(3,t62683),(7,t62684),(8,t62685)])
theorem t33409_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,7,0,0,4,2] [] [] t33409 = true := by
  dsimp only [t33409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62681_ok,t62682_ok,t62683_ok,t62684_ok,t62685_ok]
  decide +kernel
def t33408 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t33408_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,7,0,0,4,2] [] [] t33408 = true := by
  decide +kernel
def t33407 : CertTree := (.advance 0 2 t62680)
theorem t33407_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,7,0,0,4,2] [] [] t33407 = true := by
  dsimp only [t33407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62680_ok]
  decide +kernel
def t33406 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33406_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,7,0,0,4,2] [8] [] t33406 = true := by
  decide +kernel
def t33405 : CertTree := (.branch false t62675 [(1,t62676),(3,t62677),(6,t62678),(7,t62679)])
theorem t33405_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,0,0,8,4,2] [] [] t33405 = true := by
  dsimp only [t33405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62675_ok,t62676_ok,t62677_ok,t62678_ok,t62679_ok]
  decide +kernel
def t33404 : CertTree := (.branch false t62670 [(1,t62671),(3,t62672),(6,t62673),(8,t62674)])
theorem t33404_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,0,8,0,4,2] [] [] t33404 = true := by
  dsimp only [t33404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62670_ok,t62671_ok,t62672_ok,t62673_ok,t62674_ok]
  decide +kernel
def t33403 : CertTree := (.branch false t62665 [(1,t62666),(3,t62667),(7,t62668),(8,t62669)])
theorem t33403_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,8,0,0,4,2] [] [] t33403 = true := by
  dsimp only [t33403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62665_ok,t62666_ok,t62667_ok,t62668_ok,t62669_ok]
  decide +kernel
def t33402 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t33402_ok : checkTreeNode 12 85 9 [1,0,5,8,3,7,0,0,0,4,2] [] [] t33402 = true := by
  decide +kernel
def t33401 : CertTree := (.advance 0 2 t62664)
theorem t33401_ok : checkTreeNode 12 85 9 [1,8,5,0,3,7,0,0,0,4,2] [] [] t33401 = true := by
  dsimp only [t33401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62664_ok]
  decide +kernel
def t33400 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t33400_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,0,0,0,4,2] [8] [] t33400 = true := by
  decide +kernel
def t33399 : CertTree := (.branch false t62658 [(3,t62659),(5,t62660),(6,t62661),(7,t62662),(8,t62663)])
theorem t33399_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,0,0,0,4,2] [] [] t33399 = true := by
  dsimp only [t33399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62658_ok,t62659_ok,t62660_ok,t62661_ok,t62662_ok,t62663_ok]
  decide +kernel
def t16801 : CertTree := (.branch false t33418 [(1,t33419),(3,t33420),(5,t33421),(6,t33422),(7,t33423)])
theorem t16801_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,0,7,4,2] [] [] t16801 = true := by
  dsimp only [t16801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33418_ok,t33419_ok,t33420_ok,t33421_ok,t33422_ok,t33423_ok]
  decide +kernel
def t16800 : CertTree := (.branch false t33412 [(1,t33413),(3,t33414),(5,t33415),(6,t33416),(8,t33417)])
theorem t16800_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,7,0,4,2] [] [] t16800 = true := by
  dsimp only [t16800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33412_ok,t33413_ok,t33414_ok,t33415_ok,t33416_ok,t33417_ok]
  decide +kernel
def t16799 : CertTree := (.branch false t33406 [(1,t33407),(3,t33408),(5,t33409),(7,t33410),(8,t33411)])
theorem t16799_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,7,0,0,4,2] [] [] t16799 = true := by
  dsimp only [t16799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33406_ok,t33407_ok,t33408_ok,t33409_ok,t33410_ok,t33411_ok]
  decide +kernel
def t16798 : CertTree := (.branch false t33400 [(1,t33401),(3,t33402),(6,t33403),(7,t33404),(8,t33405)])
theorem t16798_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,0,0,0,4,2] [] [] t16798 = true := by
  dsimp only [t16798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33400_ok,t33401_ok,t33402_ok,t33403_ok,t33404_ok,t33405_ok]
  decide +kernel
def t16797 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t16797_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,0,0,0,4,2] [] [] t16797 = true := by
  decide +kernel
def t16796 : CertTree := (.advance 0 2 t33399)
theorem t16796_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,0,0,0,4,2] [] [] t16796 = true := by
  dsimp only [t16796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33399_ok]
  decide +kernel
def t16795 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t16795_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,0,0,4,2] [7] [] t16795 = true := by
  decide +kernel
def t7813 : CertTree := (.branch false t16795 [(1,t16796),(3,t16797),(5,t16798),(6,t16799),(7,t16800),(8,t16801)])
theorem t7813_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,0,0,4,2] [] [] t7813 = true := by
  dsimp only [t7813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16795_ok,t16796_ok,t16797_ok,t16798_ok,t16799_ok,t16800_ok,t16801_ok]
  decide +kernel
def t3004 : CertTree := (.advance 9 11 t7813)
theorem t3004_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,0,0,0,4,2] [] [] t3004 = true := by
  dsimp only [t3004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7813_ok]
  decide +kernel
end Pure12L85
