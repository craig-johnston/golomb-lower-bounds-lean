import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202095 : CertTree := (.conflictDup 1 3 8 10)
theorem t202095_ok : checkTreeNode 12 85 15 [1,6,11,0,2,10,9,4,14,3,5] [] [] t202095 = true := by
  decide +kernel
def t202094 : CertTree := (.conflictDup 2 4 4 8)
theorem t202094_ok : checkTreeNode 12 85 15 [1,6,11,14,2,10,9,4,0,3,5] [] [] t202094 = true := by
  decide +kernel
def t202093 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202093_ok : checkTreeNode 12 85 15 [1,6,11,0,2,10,9,4,0,3,5] [14] [] t202093 = true := by
  decide +kernel
def t187901 : CertTree := (.branch false t202093 [(3,t202094),(8,t202095)])
theorem t187901_ok : checkTreeNode 12 85 14 [1,6,11,0,2,10,9,4,0,3,5] [] [] t187901 = true := by
  dsimp only [t187901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202093_ok,t202094_ok,t202095_ok]
  decide +kernel
def t187900 : CertTree := (.conflictDup 3 6 8 11)
theorem t187900_ok : checkTreeNode 12 85 14 [1,6,0,10,2,9,0,4,13,3,5] [] [] t187900 = true := by
  decide +kernel
def t187899 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t187899_ok : checkTreeNode 12 85 14 [1,6,0,10,2,9,13,4,0,3,5] [] [] t187899 = true := by
  decide +kernel
def t187898 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t187898_ok : checkTreeNode 12 85 14 [1,6,13,10,2,9,0,4,0,3,5] [] [] t187898 = true := by
  decide +kernel
def t187897 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187897_ok : checkTreeNode 12 85 14 [1,6,0,10,2,9,0,4,0,3,5] [13] [] t187897 = true := by
  decide +kernel
def t160621 : CertTree := (.advance 6 8 t187901)
theorem t160621_ok : checkTreeNode 12 85 13 [1,6,11,0,2,10,9,4,0,3,5] [] [] t160621 = true := by
  dsimp only [t160621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187901_ok]
  decide +kernel
def t160620 : CertTree := (.conflictDup 5 7 7 10)
theorem t160620_ok : checkTreeNode 12 85 13 [1,6,0,0,2,9,10,4,12,3,5] [] [] t160620 = true := by
  decide +kernel
def t160619 : CertTree := (.conflictDup 3 5 6 8)
theorem t160619_ok : checkTreeNode 12 85 13 [1,6,0,12,2,9,10,4,0,3,5] [] [] t160619 = true := by
  decide +kernel
def t160618 : CertTree := (.conflictDup 0 3 5 7)
theorem t160618_ok : checkTreeNode 12 85 13 [1,6,12,0,2,9,10,4,0,3,5] [] [] t160618 = true := by
  decide +kernel
def t160617 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160617_ok : checkTreeNode 12 85 13 [1,6,0,0,2,9,10,4,0,3,5] [12] [] t160617 = true := by
  decide +kernel
def t160616 : CertTree := (.branch false t187897 [(2,t187898),(6,t187899),(8,t187900)])
theorem t160616_ok : checkTreeNode 12 85 13 [1,6,0,10,2,9,0,4,0,3,5] [] [] t160616 = true := by
  dsimp only [t160616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187897_ok,t187898_ok,t187899_ok,t187900_ok]
  decide +kernel
def t160615 : CertTree := (.conflictDup 1 3 7 9)
theorem t160615_ok : checkTreeNode 12 85 13 [1,6,10,0,2,9,0,4,12,3,5] [] [] t160615 = true := by
  decide +kernel
def t160614 : CertTree := (.conflictDup 1 3 6 8)
theorem t160614_ok : checkTreeNode 12 85 13 [1,6,10,0,2,9,12,4,0,3,5] [] [] t160614 = true := by
  decide +kernel
def t160613 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t160613_ok : checkTreeNode 12 85 13 [1,6,10,12,2,9,0,4,0,3,5] [] [] t160613 = true := by
  decide +kernel
def t160612 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160612_ok : checkTreeNode 12 85 13 [1,6,10,0,2,9,0,4,0,3,5] [12] [] t160612 = true := by
  decide +kernel
def t160611 : CertTree := (.conflictDup 1 3 8 10)
theorem t160611_ok : checkTreeNode 12 85 13 [1,6,9,0,2,11,10,4,12,3,5] [] [] t160611 = true := by
  decide +kernel
def t160610 : CertTree := (.conflictDup 3 5 6 8)
theorem t160610_ok : checkTreeNode 12 85 13 [1,6,9,12,2,11,10,4,0,3,5] [] [] t160610 = true := by
  decide +kernel
def t160609 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t160609_ok : checkTreeNode 12 85 13 [1,6,9,0,2,11,10,4,0,3,5] [12] [] t160609 = true := by
  decide +kernel
def t160608 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t160608_ok : checkTreeNode 12 85 13 [1,6,0,9,2,0,4,12,10,3,5] [] [] t160608 = true := by
  decide +kernel
def t160607 : CertTree := (.conflictDup 4 7 8 11)
theorem t160607_ok : checkTreeNode 12 85 13 [1,6,0,9,2,12,4,0,10,3,5] [] [] t160607 = true := by
  decide +kernel
def t160606 : CertTree := (.conflictDup 1 3 8 11)
theorem t160606_ok : checkTreeNode 12 85 13 [1,6,12,9,2,0,4,0,10,3,5] [] [] t160606 = true := by
  decide +kernel
def t160605 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160605_ok : checkTreeNode 12 85 13 [1,6,0,9,2,0,4,0,10,3,5] [12] [] t160605 = true := by
  decide +kernel
def t122324 : CertTree := (.conflictDup 5 7 8 11)
theorem t122324_ok : checkTreeNode 12 85 12 [1,6,0,0,2,10,9,4,11,3,5] [] [] t122324 = true := by
  decide +kernel
def t122323 : CertTree := (.conflictDup 3 5 6 8)
theorem t122323_ok : checkTreeNode 12 85 12 [1,6,0,11,2,10,9,4,0,3,5] [] [] t122323 = true := by
  decide +kernel
def t122322 : CertTree := (.advance 4 6 t160621)
theorem t122322_ok : checkTreeNode 12 85 12 [1,6,11,0,2,10,9,4,0,3,5] [] [] t122322 = true := by
  dsimp only [t122322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160621_ok]
  decide +kernel
def t122321 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122321_ok : checkTreeNode 12 85 12 [1,6,0,0,2,10,9,4,0,3,5] [11] [] t122321 = true := by
  decide +kernel
def t122320 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t122320_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,9,4,11,3,5] [] [] t122320 = true := by
  decide +kernel
def t122319 : CertTree := (.conflictDup 4 6 6 8)
theorem t122319_ok : checkTreeNode 12 85 12 [1,6,10,0,2,11,9,4,0,3,5] [] [] t122319 = true := by
  decide +kernel
def t122318 : CertTree := (.conflictDup 3 5 6 8)
theorem t122318_ok : checkTreeNode 12 85 12 [1,6,10,11,2,0,9,4,0,3,5] [] [] t122318 = true := by
  decide +kernel
def t122317 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122317_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,9,4,0,3,5] [11] [] t122317 = true := by
  decide +kernel
def t122316 : CertTree := (.branch false t160617 [(2,t160618),(3,t160619),(8,t160620)])
theorem t122316_ok : checkTreeNode 12 85 12 [1,6,0,0,2,9,10,4,0,3,5] [] [] t122316 = true := by
  dsimp only [t122316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160617_ok,t160618_ok,t160619_ok,t160620_ok]
  decide +kernel
def t122315 : CertTree := (.advance 3 5 t160616)
theorem t122315_ok : checkTreeNode 12 85 12 [1,6,0,10,2,9,0,4,0,3,5] [] [] t122315 = true := by
  dsimp only [t122315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160616_ok]
  decide +kernel
def t122314 : CertTree := (.branch false t160612 [(3,t160613),(6,t160614),(8,t160615)])
theorem t122314_ok : checkTreeNode 12 85 12 [1,6,10,0,2,9,0,4,0,3,5] [] [] t122314 = true := by
  dsimp only [t122314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160612_ok,t160613_ok,t160614_ok,t160615_ok]
  decide +kernel
def t122313 : CertTree := (.conflictDup 6 8 8 10)
theorem t122313_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,10,4,11,3,5] [] [] t122313 = true := by
  decide +kernel
def t122312 : CertTree := (.branch false t160609 [(3,t160610),(8,t160611)])
theorem t122312_ok : checkTreeNode 12 85 12 [1,6,9,0,2,11,10,4,0,3,5] [] [] t122312 = true := by
  dsimp only [t122312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160609_ok,t160610_ok,t160611_ok]
  decide +kernel
def t122311 : CertTree := (.dual 10002 [(833,p 0x5cb4a04a4e4473143188),(834,p 0x2e52504473143188)] [])
theorem t122311_ok : checkTreeNode 12 85 12 [1,6,9,11,2,0,10,4,0,3,5] [] [] t122311 = true := by
  decide +kernel
def t122310 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122310_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,10,4,0,3,5] [11] [] t122310 = true := by
  decide +kernel
def t122309 : CertTree := (.conflictDup 1 3 7 9)
theorem t122309_ok : checkTreeNode 12 85 12 [1,6,9,0,2,10,0,4,11,3,5] [] [] t122309 = true := by
  decide +kernel
def t122308 : CertTree := (.conflictDup 1 3 6 8)
theorem t122308_ok : checkTreeNode 12 85 12 [1,6,9,0,2,10,11,4,0,3,5] [] [] t122308 = true := by
  decide +kernel
def t122307 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t122307_ok : checkTreeNode 12 85 12 [1,6,9,11,2,10,0,4,0,3,5] [] [] t122307 = true := by
  decide +kernel
def t122306 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122306_ok : checkTreeNode 12 85 12 [1,6,9,0,2,10,0,4,0,3,5] [11] [] t122306 = true := by
  decide +kernel
def t122305 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t122305_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,4,9,11,3,5] [] [] t122305 = true := by
  decide +kernel
def t122304 : CertTree := (.conflictDup 4 6 6 8)
theorem t122304_ok : checkTreeNode 12 85 12 [1,6,10,0,2,11,4,9,0,3,5] [] [] t122304 = true := by
  decide +kernel
def t122303 : CertTree := (.conflictDup 3 5 6 8)
theorem t122303_ok : checkTreeNode 12 85 12 [1,6,10,11,2,0,4,9,0,3,5] [] [] t122303 = true := by
  decide +kernel
def t122302 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122302_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,4,9,0,3,5] [11] [] t122302 = true := by
  decide +kernel
def t122301 : CertTree := (.branch false t160605 [(2,t160606),(5,t160607),(7,t160608)])
theorem t122301_ok : checkTreeNode 12 85 12 [1,6,0,9,2,0,4,0,10,3,5] [] [] t122301 = true := by
  dsimp only [t122301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160605_ok,t160606_ok,t160607_ok,t160608_ok]
  decide +kernel
def t122300 : CertTree := (.conflictDup 1 3 6 8)
theorem t122300_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,4,11,10,3,5] [] [] t122300 = true := by
  decide +kernel
def t122299 : CertTree := (.conflictDup 4 6 8 10)
theorem t122299_ok : checkTreeNode 12 85 12 [1,6,9,0,2,11,4,0,10,3,5] [] [] t122299 = true := by
  decide +kernel
def t122298 : CertTree := (.conflictDup 3 5 8 10)
theorem t122298_ok : checkTreeNode 12 85 12 [1,6,9,11,2,0,4,0,10,3,5] [] [] t122298 = true := by
  decide +kernel
def t122297 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122297_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,4,0,10,3,5] [11] [] t122297 = true := by
  decide +kernel
def t122296 : CertTree := (.conflictDup 6 8 8 10)
theorem t122296_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,4,10,11,3,5] [] [] t122296 = true := by
  decide +kernel
def t122295 : CertTree := (.conflictDup 1 3 5 7)
theorem t122295_ok : checkTreeNode 12 85 12 [1,6,9,0,2,11,4,10,0,3,5] [] [] t122295 = true := by
  decide +kernel
def t122294 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t122294_ok : checkTreeNode 12 85 12 [1,6,9,11,2,0,4,10,0,3,5] [] [] t122294 = true := by
  decide +kernel
def t122293 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122293_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,4,10,0,3,5] [11] [] t122293 = true := by
  decide +kernel
def t85365 : CertTree := (.conflictDup 6 8 8 10)
theorem t85365_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,9,4,10,3,5] [] [] t85365 = true := by
  decide +kernel
def t85364 : CertTree := (.branch false t122321 [(2,t122322),(3,t122323),(8,t122324)])
theorem t85364_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,9,4,0,3,5] [] [] t85364 = true := by
  dsimp only [t85364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122321_ok,t122322_ok,t122323_ok,t122324_ok]
  decide +kernel
def t85363 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85363_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,9,4,0,3,5] [] [] t85363 = true := by
  decide +kernel
def t85362 : CertTree := (.branch false t122317 [(3,t122318),(5,t122319),(8,t122320)])
theorem t85362_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,9,4,0,3,5] [] [] t85362 = true := by
  dsimp only [t85362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122317_ok,t122318_ok,t122319_ok,t122320_ok]
  decide +kernel
def t85361 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85361_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,9,4,0,3,5] [10] [] t85361 = true := by
  decide +kernel
def t85360 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t85360_ok : checkTreeNode 12 85 11 [1,6,0,0,2,9,0,4,10,3,5] [] [] t85360 = true := by
  decide +kernel
def t85359 : CertTree := (.advance 4 6 t122316)
theorem t85359_ok : checkTreeNode 12 85 11 [1,6,0,0,2,9,10,4,0,3,5] [] [] t85359 = true := by
  dsimp only [t85359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122316_ok]
  decide +kernel
def t85358 : CertTree := (.advance 4 6 t122315)
theorem t85358_ok : checkTreeNode 12 85 11 [1,6,0,10,2,9,0,4,0,3,5] [] [] t85358 = true := by
  dsimp only [t85358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122315_ok]
  decide +kernel
def t85357 : CertTree := (.advance 4 6 t122314)
theorem t85357_ok : checkTreeNode 12 85 11 [1,6,10,0,2,9,0,4,0,3,5] [] [] t85357 = true := by
  dsimp only [t85357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122314_ok]
  decide +kernel
def t85356 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85356_ok : checkTreeNode 12 85 11 [1,6,0,0,2,9,0,4,0,3,5] [10] [] t85356 = true := by
  decide +kernel
def t85355 : CertTree := (.dual 10 [(1,p 0x1544831431882c518828c2),(1,p 0xf34631418c6),(1,p 0x1e318c)] [])
theorem t85355_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,0,4,10,3,5] [] [] t85355 = true := by
  decide +kernel
def t85354 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85354_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,10,4,0,3,5] [] [] t85354 = true := by
  decide +kernel
def t85353 : CertTree := (.dual 20 [(1,p 0x5cb4a0b90730839441c834518828c2),(1,p 0x5cb4a0a90730839439c834518828c2),(3,p 0x4a52)] [])
theorem t85353_ok : checkTreeNode 12 85 11 [1,6,0,9,2,10,0,4,0,3,5] [] [] t85353 = true := by
  decide +kernel
def t85352 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t85352_ok : checkTreeNode 12 85 11 [1,6,10,9,2,0,0,4,0,3,5] [] [] t85352 = true := by
  decide +kernel
def t85351 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85351_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,0,4,0,3,5] [10] [] t85351 = true := by
  decide +kernel
def t85350 : CertTree := (.dual 2 [(1,p 0xf3463142908)] [])
theorem t85350_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,0,4,10,3,5] [] [] t85350 = true := by
  decide +kernel
def t85349 : CertTree := (.branch false t122310 [(3,t122311),(5,t122312),(8,t122313)])
theorem t85349_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,10,4,0,3,5] [] [] t85349 = true := by
  dsimp only [t85349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122310_ok,t122311_ok,t122312_ok,t122313_ok]
  decide +kernel
def t85348 : CertTree := (.branch false t122306 [(3,t122307),(6,t122308),(8,t122309)])
theorem t85348_ok : checkTreeNode 12 85 11 [1,6,9,0,2,10,0,4,0,3,5] [] [] t85348 = true := by
  dsimp only [t85348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122306_ok,t122307_ok,t122308_ok,t122309_ok]
  decide +kernel
def t85347 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t85347_ok : checkTreeNode 12 85 11 [1,6,9,10,2,0,0,4,0,3,5] [] [] t85347 = true := by
  decide +kernel
def t85346 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85346_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,0,4,0,3,5] [10] [] t85346 = true := by
  decide +kernel
def t85345 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t85345_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,4,10,9,3,5] [] [] t85345 = true := by
  decide +kernel
def t85344 : CertTree := (.conflictDup 4 6 8 10)
theorem t85344_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,4,0,9,3,5] [] [] t85344 = true := by
  decide +kernel
def t85343 : CertTree := (.conflictDup 3 5 8 10)
theorem t85343_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,4,0,9,3,5] [] [] t85343 = true := by
  decide +kernel
def t85342 : CertTree := (.conflictDup 0 3 8 11)
theorem t85342_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,4,0,9,3,5] [] [] t85342 = true := by
  decide +kernel
def t85341 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85341_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,4,0,9,3,5] [10] [] t85341 = true := by
  decide +kernel
def t85340 : CertTree := (.conflictDup 6 8 8 10)
theorem t85340_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,4,9,10,3,5] [] [] t85340 = true := by
  decide +kernel
def t85339 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t85339_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,4,9,0,3,5] [] [] t85339 = true := by
  decide +kernel
def t85338 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85338_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,4,9,0,3,5] [] [] t85338 = true := by
  decide +kernel
def t85337 : CertTree := (.branch false t122302 [(3,t122303),(5,t122304),(8,t122305)])
theorem t85337_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,4,9,0,3,5] [] [] t85337 = true := by
  dsimp only [t85337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122302_ok,t122303_ok,t122304_ok,t122305_ok]
  decide +kernel
def t85336 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85336_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,4,9,0,3,5] [10] [] t85336 = true := by
  decide +kernel
def t85335 : CertTree := (.advance 3 5 t122301)
theorem t85335_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,4,0,10,3,5] [] [] t85335 = true := by
  dsimp only [t85335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122301_ok]
  decide +kernel
def t85334 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85334_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,4,10,0,3,5] [] [] t85334 = true := by
  decide +kernel
def t85333 : CertTree := (.dual 10000 [(106,p 0x5d72d0716830b414420844718838c2),(639,p 0x2eb968388418420a2c518828c2),(851,p 0xba2420e1c318818c2),(106,p 0x4a52)] [])
theorem t85333_ok : checkTreeNode 12 85 11 [1,6,0,9,2,10,4,0,0,3,5] [] [] t85333 = true := by
  decide +kernel
def t85332 : CertTree := (.dual 9998 [(256,p 0x175ca41c89062873103186),(257,p 0xbae4a0e4473143988),(513,p 0xbae4a0e4473143188),(256,p 0xbaa4a0e4473143188),(256,p 0xba6420e3c73143188)] [])
theorem t85332_ok : checkTreeNode 12 85 11 [1,6,10,9,2,0,4,0,0,3,5] [] [] t85332 = true := by
  decide +kernel
def t85331 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85331_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,4,0,0,3,5] [10] [] t85331 = true := by
  decide +kernel
def t85330 : CertTree := (.branch false t122297 [(3,t122298),(5,t122299),(7,t122300)])
theorem t85330_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,4,0,10,3,5] [] [] t85330 = true := by
  dsimp only [t85330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122297_ok,t122298_ok,t122299_ok,t122300_ok]
  decide +kernel
def t85329 : CertTree := (.branch false t122293 [(3,t122294),(5,t122295),(8,t122296)])
theorem t85329_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,4,10,0,3,5] [] [] t85329 = true := by
  dsimp only [t85329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122293_ok,t122294_ok,t122295_ok,t122296_ok]
  decide +kernel
def t85328 : CertTree := (.conflictDup 0 3 4 7)
theorem t85328_ok : checkTreeNode 12 85 11 [1,6,9,0,2,10,4,0,0,3,5] [] [] t85328 = true := by
  decide +kernel
def t85327 : CertTree := (.dual 9998 [(256,p 0x175ca41c89062873103186),(257,p 0xbae4a0e4473143988),(513,p 0xbae4a0e4473143188),(256,p 0xbaa4a0e4473143188),(256,p 0xba6420e3c73143188)] [])
theorem t85327_ok : checkTreeNode 12 85 11 [1,6,9,10,2,0,4,0,0,3,5] [] [] t85327 = true := by
  decide +kernel
def t85326 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85326_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,4,0,0,3,5] [10] [] t85326 = true := by
  decide +kernel
def t49422 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t49422_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,0,4,9,3,5] [] [] t49422 = true := by
  decide +kernel
def t49421 : CertTree := (.branch false t85361 [(2,t85362),(3,t85363),(5,t85364),(8,t85365)])
theorem t49421_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,9,4,0,3,5] [] [] t49421 = true := by
  dsimp only [t49421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85361_ok,t85362_ok,t85363_ok,t85364_ok,t85365_ok]
  decide +kernel
def t49420 : CertTree := (.branch false t85356 [(2,t85357),(3,t85358),(6,t85359),(8,t85360)])
theorem t49420_ok : checkTreeNode 12 85 10 [1,6,0,0,2,9,0,4,0,3,5] [] [] t49420 = true := by
  dsimp only [t49420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85356_ok,t85357_ok,t85358_ok,t85359_ok,t85360_ok]
  decide +kernel
def t49419 : CertTree := (.branch false t85351 [(2,t85352),(5,t85353),(6,t85354),(8,t85355)])
theorem t49419_ok : checkTreeNode 12 85 10 [1,6,0,9,2,0,0,4,0,3,5] [] [] t49419 = true := by
  dsimp only [t49419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85351_ok,t85352_ok,t85353_ok,t85354_ok,t85355_ok]
  decide +kernel
def t49418 : CertTree := (.branch false t85346 [(3,t85347),(5,t85348),(6,t85349),(8,t85350)])
theorem t49418_ok : checkTreeNode 12 85 10 [1,6,9,0,2,0,0,4,0,3,5] [] [] t49418 = true := by
  dsimp only [t49418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85346_ok,t85347_ok,t85348_ok,t85349_ok,t85350_ok]
  decide +kernel
def t49417 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49417_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,0,4,0,3,5] [9] [] t49417 = true := by
  decide +kernel
def t49416 : CertTree := (.branch false t85341 [(2,t85342),(3,t85343),(5,t85344),(7,t85345)])
theorem t49416_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,4,0,9,3,5] [] [] t49416 = true := by
  dsimp only [t49416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85341_ok,t85342_ok,t85343_ok,t85344_ok,t85345_ok]
  decide +kernel
def t49415 : CertTree := (.branch false t85336 [(2,t85337),(3,t85338),(5,t85339),(8,t85340)])
theorem t49415_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,4,9,0,3,5] [] [] t49415 = true := by
  dsimp only [t49415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85336_ok,t85337_ok,t85338_ok,t85339_ok,t85340_ok]
  decide +kernel
def t49414 : CertTree := (.dual 9997 [(370,p 0xbae5a0e29061482913c718838c2),(741,p 0x5d3210710830d1c318818c2),(741,p 0x2e890838b1c318818c2)] [])
theorem t49414_ok : checkTreeNode 12 85 10 [1,6,0,0,2,9,4,0,0,3,5] [] [] t49414 = true := by
  decide +kernel
def t49413 : CertTree := (.branch false t85331 [(2,t85332),(5,t85333),(7,t85334),(8,t85335)])
theorem t49413_ok : checkTreeNode 12 85 10 [1,6,0,9,2,0,4,0,0,3,5] [] [] t49413 = true := by
  dsimp only [t49413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85331_ok,t85332_ok,t85333_ok,t85334_ok,t85335_ok]
  decide +kernel
def t49412 : CertTree := (.branch false t85326 [(3,t85327),(5,t85328),(7,t85329),(8,t85330)])
theorem t49412_ok : checkTreeNode 12 85 10 [1,6,9,0,2,0,4,0,0,3,5] [] [] t49412 = true := by
  dsimp only [t49412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85326_ok,t85327_ok,t85328_ok,t85329_ok,t85330_ok]
  decide +kernel
def t49411 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49411_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,4,0,0,3,5] [9] [] t49411 = true := by
  decide +kernel
def t25545 : CertTree := (.branch false t49417 [(2,t49418),(3,t49419),(5,t49420),(6,t49421),(8,t49422)])
theorem t25545_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,0,4,0,3,5] [] [] t25545 = true := by
  dsimp only [t25545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49417_ok,t49418_ok,t49419_ok,t49420_ok,t49421_ok,t49422_ok]
  decide +kernel
def t25544 : CertTree := (.branch false t49411 [(2,t49412),(3,t49413),(5,t49414),(7,t49415),(8,t49416)])
theorem t25544_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,4,0,0,3,5] [] [] t25544 = true := by
  dsimp only [t25544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49411_ok,t49412_ok,t49413_ok,t49414_ok,t49415_ok,t49416_ok]
  decide +kernel
def t12569 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12569_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,0,4,7,3,5] [] [] t12569 = true := by
  decide +kernel
def t12568 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t12568_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,7,4,0,3,5] [] [] t12568 = true := by
  decide +kernel
def t12567 : CertTree := (.dual 10002 [(714,p 0xb96941520e610728d1883162882),(715,p 0xb96941120e610728b14830e1882),(714,p 0xa1082)] [])
theorem t12567_ok : checkTreeNode 12 85 8 [1,0,6,0,2,7,0,4,0,3,5] [] [] t12567 = true := by
  decide +kernel
def t12566 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t12566_ok : checkTreeNode 12 85 8 [1,0,6,7,2,0,0,4,0,3,5] [] [] t12566 = true := by
  decide +kernel
def t12565 : CertTree := (.conflictDup 0 2 9 11)
theorem t12565_ok : checkTreeNode 12 85 8 [1,7,6,0,2,0,0,4,0,3,5] [] [] t12565 = true := by
  decide +kernel
def t12564 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12564_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,0,4,0,3,5] [7] [] t12564 = true := by
  decide +kernel
def t12563 : CertTree := (.advance 9 11 t25545)
theorem t12563_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,0,4,0,3,5] [] [] t12563 = true := by
  dsimp only [t12563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25545_ok]
  decide +kernel
def t12562 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12562_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,7,6,3,5] [] [] t12562 = true := by
  decide +kernel
def t12561 : CertTree := (.conflictDup 4 6 8 10)
theorem t12561_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,4,0,6,3,5] [] [] t12561 = true := by
  decide +kernel
def t12560 : CertTree := (.conflictDup 3 5 8 10)
theorem t12560_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,4,0,6,3,5] [] [] t12560 = true := by
  decide +kernel
def t12559 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12559_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,4,0,6,3,5] [] [] t12559 = true := by
  decide +kernel
def t12558 : CertTree := (.conflictDup 0 2 9 11)
theorem t12558_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,4,0,6,3,5] [] [] t12558 = true := by
  decide +kernel
def t12557 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12557_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,0,6,3,5] [7] [] t12557 = true := by
  decide +kernel
def t12556 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12556_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,4,0,7,3,5] [] [] t12556 = true := by
  decide +kernel
def t12555 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t12555_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,4,7,0,3,5] [] [] t12555 = true := by
  decide +kernel
def t12554 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t12554_ok : checkTreeNode 12 85 8 [1,0,6,0,2,7,4,0,0,3,5] [] [] t12554 = true := by
  decide +kernel
def t12553 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t12553_ok : checkTreeNode 12 85 8 [1,0,6,7,2,0,4,0,0,3,5] [] [] t12553 = true := by
  decide +kernel
def t12552 : CertTree := (.conflictDup 0 2 9 11)
theorem t12552_ok : checkTreeNode 12 85 8 [1,7,6,0,2,0,4,0,0,3,5] [] [] t12552 = true := by
  decide +kernel
def t12551 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12551_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,4,0,0,3,5] [7] [] t12551 = true := by
  decide +kernel
def t12550 : CertTree := (.advance 9 11 t25544)
theorem t12550_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,4,0,0,3,5] [] [] t12550 = true := by
  dsimp only [t12550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25544_ok]
  decide +kernel
def t5394 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t5394_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,4,6,3,5] [] [] t5394 = true := by
  decide +kernel
def t5393 : CertTree := (.dual 10000 [(60,p 0x172d281693972cc5228a23882),(718,p 0x172d2816939320c51e6962882),(240,p 0x172d2814939120c51658e1882),(599,p 0x38a1082)] [])
theorem t5393_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,4,0,3,5] [] [] t5393 = true := by
  decide +kernel
def t5392 : CertTree := (.conflictDup 4 6 9 11)
theorem t5392_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,4,0,3,5] [] [] t5392 = true := by
  decide +kernel
def t5391 : CertTree := (.conflictDup 3 5 9 11)
theorem t5391_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,4,0,3,5] [] [] t5391 = true := by
  decide +kernel
def t5390 : CertTree := (.branch false t12564 [(1,t12565),(3,t12566),(5,t12567),(6,t12568),(8,t12569)])
theorem t5390_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,4,0,3,5] [] [] t5390 = true := by
  dsimp only [t5390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12564_ok,t12565_ok,t12566_ok,t12567_ok,t12568_ok,t12569_ok]
  decide +kernel
def t5389 : CertTree := (.advance 0 2 t12563)
theorem t5389_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,4,0,3,5] [] [] t5389 = true := by
  dsimp only [t5389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12563_ok]
  decide +kernel
def t5388 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t5388_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,4,0,3,5] [6] [] t5388 = true := by
  decide +kernel
def t5387 : CertTree := (.branch false t12557 [(1,t12558),(2,t12559),(3,t12560),(5,t12561),(7,t12562)])
theorem t5387_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,0,6,3,5] [] [] t5387 = true := by
  dsimp only [t5387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12557_ok,t12558_ok,t12559_ok,t12560_ok,t12561_ok,t12562_ok]
  decide +kernel
def t5386 : CertTree := (.dual 10000 [(60,p 0x172d281693972cc5228a23882),(718,p 0x172d2816939320c51e6962882),(240,p 0x172d2814939120c51658e1882),(599,p 0x38a1082)] [])
theorem t5386_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,6,0,3,5] [] [] t5386 = true := by
  decide +kernel
def t5385 : CertTree := (.conflictDup 4 6 9 11)
theorem t5385_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,4,0,0,3,5] [] [] t5385 = true := by
  decide +kernel
def t5384 : CertTree := (.conflictDup 3 5 9 11)
theorem t5384_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,4,0,0,3,5] [] [] t5384 = true := by
  decide +kernel
def t5383 : CertTree := (.branch false t12551 [(1,t12552),(3,t12553),(5,t12554),(7,t12555),(8,t12556)])
theorem t5383_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,4,0,0,3,5] [] [] t5383 = true := by
  dsimp only [t5383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12551_ok,t12552_ok,t12553_ok,t12554_ok,t12555_ok,t12556_ok]
  decide +kernel
def t5382 : CertTree := (.advance 0 2 t12550)
theorem t5382_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,4,0,0,3,5] [] [] t5382 = true := by
  dsimp only [t5382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12550_ok]
  decide +kernel
def t5381 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t5381_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,0,0,3,5] [6] [] t5381 = true := by
  decide +kernel
def t1954 : CertTree := (.branch false t5388 [(1,t5389),(2,t5390),(3,t5391),(5,t5392),(6,t5393),(8,t5394)])
theorem t1954_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,4,0,3,5] [] [] t1954 = true := by
  dsimp only [t1954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5388_ok,t5389_ok,t5390_ok,t5391_ok,t5392_ok,t5393_ok,t5394_ok]
  decide +kernel
def t1953 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d320c51e6962882),(1,p 0xb96b50b5a45ad04d11cc51a5922082),(2,p 0xb96b50b5a45ad04511cc51a4922082),(3,p 0x5cb5a85ad244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1953_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,4,5,3,0] [] [] t1953 = true := by
  decide +kernel
def t1952 : CertTree := (.dual 9999 [(165,p 0xb96b5172d2816939520c5226962882),(331,p 0xb96b5172d2816939120c51e5962882),(578,p 0xb96b5172d2816939120c51a5922082),(83,p 0x2e5ad41cc61238e1082),(579,p 0x2e5ad418c61238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t1952_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,5,4,0,3,0] [] [] t1952 = true := by
  decide +kernel
def t1951 : CertTree := (.dual 10001 [(326,p 0xb96b5172d282e51cc24e52269a3082),(217,p 0xb96b5172d282641cc20e51a6962882),(653,p 0xb96b5172d282241cc20e51a58e1882),(326,p 0x2e5ad44c94a038a1082),(326,p 0x5cb5a838a1082),(543,p 0x2d6b0a1082)] [])
theorem t1951_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,0,4,0,3,0] [] [] t1951 = true := by
  decide +kernel
def t1950 : CertTree := (.dual 9998 [(588,p 0xb96b5172d282e99062883106962882),(588,p 0xb96b5172d282688c62863105922082),(589,p 0x2e5ad418c60a1082),(294,p 0x2d6b0a1082)] [])
theorem t1950_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,0,4,0,3,0] [] [] t1950 = true := by
  decide +kernel
def t1949 : CertTree := (.dual 20 [(2,p 0xb96b5172d282e990628d1883162882),(1,p 0xb96b50d18c50e1882),(2,p 0x5ad6)] [])
theorem t1949_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,0,4,0,3,0] [] [] t1949 = true := by
  decide +kernel
def t1948 : CertTree := (.dual 10000 [(833,p 0xb96b5172d282a890628d2c518828c2),(417,p 0xb96b5172d282a890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t1948_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,0,4,0,3,0] [] [] t1948 = true := by
  decide +kernel
def t1947 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d320c51e6962882),(1,p 0x172d6a2e5a504d11cc51a5922082),(2,p 0x172d6a2e5a504511cc51a4922082),(3,p 0x5cb5a85a5244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1947_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,4,0,3,0] [5] [] t1947 = true := by
  decide +kernel
def t1946 : CertTree := (.branch false t5381 [(1,t5382),(2,t5383),(3,t5384),(5,t5385),(7,t5386),(8,t5387)])
theorem t1946_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,0,3,5] [] [] t1946 = true := by
  dsimp only [t1946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5381_ok,t5382_ok,t5383_ok,t5384_ok,t5385_ok,t5386_ok,t5387_ok]
  decide +kernel
def t1945 : CertTree := (.dual 10000 [(714,p 0xb96b50b5a4b96839320c51e6962882),(357,p 0xb96b50b5a4990838f1cc51658e1882),(358,p 0xb96b50b5a4990838f1cc51638e1882),(714,p 0x2d6b0a1082),(714,p 0x5ad6)] [])
theorem t1945_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,5,3,0] [] [] t1945 = true := by
  decide +kernel
def t1944 : CertTree := (.dual 9999 [(165,p 0xb96b5172d2816939520c5226962882),(331,p 0xb96b5172d2816939120c51e5962882),(578,p 0xb96b5172d2816939120c51a5922082),(83,p 0x2e5ad41cc61238e1082),(579,p 0x2e5ad418c61238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t1944_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,5,0,3,0] [] [] t1944 = true := by
  decide +kernel
def t1943 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c21051e7962882),(223,p 0xb96b5175cb41c520c21051e6922082),(1000,p 0x5cb5a8ba2420e21061648e1882),(555,p 0x2e5ad425291238a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t1943_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,4,0,0,3,0] [] [] t1943 = true := by
  decide +kernel
def t1942 : CertTree := (.dual 10003 [(1429,p 0xb96b51754a41c88e62873105922082),(714,p 0x2d6b0a1082)] [])
theorem t1942_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,4,0,0,3,0] [] [] t1942 = true := by
  decide +kernel
def t1941 : CertTree := (.dual 10001 [(417,p 0xb96b5175cb41c890628f1883162882),(416,p 0xb96b5175cb41c890628d1483162882),(834,p 0x2e5ad45d121071e398a14840e1882)] [])
theorem t1941_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,4,0,0,3,0] [] [] t1941 = true := by
  decide +kernel
def t1940 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2),(833,p 0x5ad6)] [])
theorem t1940_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,4,0,0,3,0] [] [] t1940 = true := by
  decide +kernel
def t1939 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839320c51e6962882),(1,p 0x172d6a2eb9283911cc51a5922082),(2,p 0x172d6a2eb9083911cc51a4922082),(3,p 0x172d6a2e890838f18c51638e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t1939_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,0,3,0] [5] [] t1939 = true := by
  decide +kernel
def t548 : CertTree := (.dual 400 [(22,p 0xbaebae89062883106962882),(2,p 0xbaebae88e62873105962882),(18,p 0xbaeba678e62873105962882),(13,p 0x2eba279a318a18c40a1082),(19,p 0x5d344f18c60a1082)] [])
theorem t548_ok : checkTreeNode 12 85 5 [1,0,0,4,2,0,0,0,0,0,3] [] [] t548 = true := by
  decide +kernel
def t545 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e6962882),(1,p 0x175d74d11cc51a5922082),(2,p 0x175d74511cc51a4922082),(3,p 0x175d144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t545_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,0,0,0,3] [4] [] t545 = true := by
  decide +kernel
def t543 : CertTree := (.dual 10001 [(1045,p 0x172d6a16b49754f1cc51a58e1882),(298,p 0x172d6a16b49544f1cc51658e1882),(150,p 0x172d6a16b4933cf1cc51658e1882),(298,p 0x172d6a16b4933cf1cc51638e1882),(224,p 0x172d6a16b4913cd18c51638e1882),(373,p 0x172d6a16b4913cd18c51638a1082),(597,p 0x172d6a16b48f18c61638a1082)] [])
theorem t543_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,0,4,3,0] [] [] t543 = true := by
  decide +kernel
def t542 : CertTree := (.branch false t1947 [(1,t1948),(2,t1949),(3,t1950),(5,t1951),(6,t1952),(8,t1953),(10,t1954)])
theorem t542_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,4,0,3,0] [] [] t542 = true := by
  dsimp only [t542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1947_ok,t1948_ok,t1949_ok,t1950_ok,t1951_ok,t1952_ok,t1953_ok,t1954_ok]
  decide +kernel
def t541 : CertTree := (.branch false t1939 [(1,t1940),(2,t1941),(3,t1942),(5,t1943),(7,t1944),(8,t1945),(10,t1946)])
theorem t541_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,4,0,0,3,0] [] [] t541 = true := by
  dsimp only [t541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1939_ok,t1940_ok,t1941_ok,t1942_ok,t1943_ok,t1944_ok,t1945_ok,t1946_ok]
  decide +kernel
end Pure12L85
