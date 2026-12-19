import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211218 : CertTree := (.conflictDup 2 4 7 11)
theorem t211218_ok : checkTreeNode 12 85 20 [1,8,6,19,2,10,11,5,13,4,3] [] [] t211218 = true := by
  decide +kernel
def t211217 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211217_ok : checkTreeNode 12 85 20 [1,8,6,0,2,10,11,5,13,4,3] [19] [] t211217 = true := by
  decide +kernel
def t211132 : CertTree := (.branch false t211217 [(3,t211218)])
theorem t211132_ok : checkTreeNode 12 85 19 [1,8,6,0,2,10,11,5,13,4,3] [] [] t211132 = true := by
  dsimp only [t211132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211217_ok,t211218_ok]
  decide +kernel
def t210942 : CertTree := (.advance 7 9 t211132)
theorem t210942_ok : checkTreeNode 12 85 18 [1,8,6,0,2,10,11,5,13,4,3] [] [] t210942 = true := by
  dsimp only [t210942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211132_ok]
  decide +kernel
def t210275 : CertTree := (.advance 8 10 t210942)
theorem t210275_ok : checkTreeNode 12 85 17 [1,8,6,0,2,10,11,5,13,4,3] [] [] t210275 = true := by
  dsimp only [t210275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210942_ok]
  decide +kernel
def t208456 : CertTree := (.advance 6 8 t210275)
theorem t208456_ok : checkTreeNode 12 85 16 [1,8,6,0,2,10,11,5,13,4,3] [] [] t208456 = true := by
  dsimp only [t208456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210275_ok]
  decide +kernel
def t208455 : CertTree := (.conflictDup 2 5 7 10)
theorem t208455_ok : checkTreeNode 12 85 16 [1,8,11,12,2,0,5,15,6,4,3] [] [] t208455 = true := by
  decide +kernel
def t208454 : CertTree := (.conflictDup 0 3 5 7)
theorem t208454_ok : checkTreeNode 12 85 16 [1,8,11,12,2,15,5,0,6,4,3] [] [] t208454 = true := by
  decide +kernel
def t208453 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t208453_ok : checkTreeNode 12 85 16 [1,8,11,12,2,0,5,0,6,4,3] [15] [] t208453 = true := by
  decide +kernel
def t202319 : CertTree := (.conflictDup 1 3 8 11)
theorem t202319_ok : checkTreeNode 12 85 15 [1,9,12,11,2,6,0,5,14,4,3] [] [] t202319 = true := by
  decide +kernel
def t202318 : CertTree := (.conflictDup 3 6 6 8)
theorem t202318_ok : checkTreeNode 12 85 15 [1,9,12,11,2,6,14,5,0,4,3] [] [] t202318 = true := by
  decide +kernel
def t202317 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202317_ok : checkTreeNode 12 85 15 [1,9,12,11,2,6,0,5,0,4,3] [14] [] t202317 = true := by
  decide +kernel
def t202316 : CertTree := (.advance 0 3 t208456)
theorem t202316_ok : checkTreeNode 12 85 15 [1,8,6,0,2,10,11,5,13,4,3] [] [] t202316 = true := by
  dsimp only [t202316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208456_ok]
  decide +kernel
def t202315 : CertTree := (.branch false t208453 [(5,t208454),(7,t208455)])
theorem t202315_ok : checkTreeNode 12 85 15 [1,8,11,12,2,0,5,0,6,4,3] [] [] t202315 = true := by
  dsimp only [t202315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208453_ok,t208454_ok,t208455_ok]
  decide +kernel
def t188399 : CertTree := (.branch false t202317 [(6,t202318),(8,t202319)])
theorem t188399_ok : checkTreeNode 12 85 14 [1,9,12,11,2,6,0,5,0,4,3] [] [] t188399 = true := by
  dsimp only [t188399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202317_ok,t202318_ok,t202319_ok]
  decide +kernel
def t188398 : CertTree := (.advance 1 3 t202316)
theorem t188398_ok : checkTreeNode 12 85 14 [1,8,6,0,2,10,11,5,13,4,3] [] [] t188398 = true := by
  dsimp only [t188398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202316_ok]
  decide +kernel
def t188397 : CertTree := (.conflictDup 2 5 5 7)
theorem t188397_ok : checkTreeNode 12 85 14 [1,8,6,13,2,10,11,5,0,4,3] [] [] t188397 = true := by
  decide +kernel
def t188396 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188396_ok : checkTreeNode 12 85 14 [1,8,6,0,2,10,11,5,0,4,3] [13] [] t188396 = true := by
  decide +kernel
def t188395 : CertTree := (.advance 3 5 t202315)
theorem t188395_ok : checkTreeNode 12 85 14 [1,8,11,12,2,0,5,0,6,4,3] [] [] t188395 = true := by
  dsimp only [t188395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202315_ok]
  decide +kernel
def t161332 : CertTree := (.conflictDup 1 3 7 9)
theorem t161332_ok : checkTreeNode 12 85 13 [1,9,8,0,2,0,6,5,12,4,3] [] [] t161332 = true := by
  decide +kernel
def t161331 : CertTree := (.conflictDup 0 3 5 7)
theorem t161331_ok : checkTreeNode 12 85 13 [1,9,8,0,2,12,6,5,0,4,3] [] [] t161331 = true := by
  decide +kernel
def t161330 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t161330_ok : checkTreeNode 12 85 13 [1,9,8,12,2,0,6,5,0,4,3] [] [] t161330 = true := by
  decide +kernel
def t161329 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t161329_ok : checkTreeNode 12 85 13 [1,9,8,0,2,0,6,5,0,4,3] [12] [] t161329 = true := by
  decide +kernel
def t161328 : CertTree := (.conflictDup 0 3 8 11)
theorem t161328_ok : checkTreeNode 12 85 13 [1,8,10,0,2,0,6,5,12,4,3] [] [] t161328 = true := by
  decide +kernel
def t161327 : CertTree := (.conflictDup 1 3 5 7)
theorem t161327_ok : checkTreeNode 12 85 13 [1,8,10,0,2,12,6,5,0,4,3] [] [] t161327 = true := by
  decide +kernel
def t161326 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t161326_ok : checkTreeNode 12 85 13 [1,8,10,12,2,0,6,5,0,4,3] [] [] t161326 = true := by
  decide +kernel
def t161325 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t161325_ok : checkTreeNode 12 85 13 [1,8,10,0,2,0,6,5,0,4,3] [12] [] t161325 = true := by
  decide +kernel
def t161324 : CertTree := (.conflictDup 1 3 8 11)
theorem t161324_ok : checkTreeNode 12 85 13 [1,10,9,0,2,6,0,5,12,4,3] [] [] t161324 = true := by
  decide +kernel
def t161323 : CertTree := (.conflictDup 0 3 4 7)
theorem t161323_ok : checkTreeNode 12 85 13 [1,10,9,0,2,6,12,5,0,4,3] [] [] t161323 = true := by
  decide +kernel
def t161322 : CertTree := (.conflictDup 0 3 3 6)
theorem t161322_ok : checkTreeNode 12 85 13 [1,10,9,12,2,6,0,5,0,4,3] [] [] t161322 = true := by
  decide +kernel
def t161321 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161321_ok : checkTreeNode 12 85 13 [1,10,9,0,2,6,0,5,0,4,3] [12] [] t161321 = true := by
  decide +kernel
def t161320 : CertTree := (.conflictDup 3 6 8 11)
theorem t161320_ok : checkTreeNode 12 85 13 [1,9,0,11,2,6,0,5,12,4,3] [] [] t161320 = true := by
  decide +kernel
def t161319 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t161319_ok : checkTreeNode 12 85 13 [1,9,0,11,2,6,12,5,0,4,3] [] [] t161319 = true := by
  decide +kernel
def t161318 : CertTree := (.advance 3 5 t188399)
theorem t161318_ok : checkTreeNode 12 85 13 [1,9,12,11,2,6,0,5,0,4,3] [] [] t161318 = true := by
  dsimp only [t161318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188399_ok]
  decide +kernel
def t161317 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161317_ok : checkTreeNode 12 85 13 [1,9,0,11,2,6,0,5,0,4,3] [12] [] t161317 = true := by
  decide +kernel
def t161316 : CertTree := (.conflictDup 0 3 7 10)
theorem t161316_ok : checkTreeNode 12 85 13 [1,9,11,0,2,6,0,5,12,4,3] [] [] t161316 = true := by
  decide +kernel
def t161315 : CertTree := (.conflictDup 1 3 4 7)
theorem t161315_ok : checkTreeNode 12 85 13 [1,9,11,0,2,6,12,5,0,4,3] [] [] t161315 = true := by
  decide +kernel
def t161314 : CertTree := (.conflictDup 1 3 3 6)
theorem t161314_ok : checkTreeNode 12 85 13 [1,9,11,12,2,6,0,5,0,4,3] [] [] t161314 = true := by
  decide +kernel
def t161313 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161313_ok : checkTreeNode 12 85 13 [1,9,11,0,2,6,0,5,0,4,3] [12] [] t161313 = true := by
  decide +kernel
def t161312 : CertTree := (.branch false t188396 [(3,t188397),(8,t188398)])
theorem t161312_ok : checkTreeNode 12 85 13 [1,8,6,0,2,10,11,5,0,4,3] [] [] t161312 = true := by
  dsimp only [t161312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188396_ok,t188397_ok,t188398_ok]
  decide +kernel
def t161311 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t161311_ok : checkTreeNode 12 85 13 [1,8,11,0,2,0,5,12,6,4,3] [] [] t161311 = true := by
  decide +kernel
def t161310 : CertTree := (.conflictDup 1 3 4 7)
theorem t161310_ok : checkTreeNode 12 85 13 [1,8,11,0,2,12,5,0,6,4,3] [] [] t161310 = true := by
  decide +kernel
def t161309 : CertTree := (.advance 8 11 t188395)
theorem t161309_ok : checkTreeNode 12 85 13 [1,8,11,12,2,0,5,0,6,4,3] [] [] t161309 = true := by
  dsimp only [t161309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188395_ok]
  decide +kernel
def t161308 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t161308_ok : checkTreeNode 12 85 13 [1,8,11,0,2,0,5,0,6,4,3] [12] [] t161308 = true := by
  decide +kernel
def t161307 : CertTree := (.conflictDup 0 3 7 9)
theorem t161307_ok : checkTreeNode 12 85 13 [1,9,8,0,2,0,5,6,12,4,3] [] [] t161307 = true := by
  decide +kernel
def t161306 : CertTree := (.conflictDup 1 3 5 7)
theorem t161306_ok : checkTreeNode 12 85 13 [1,9,8,0,2,12,5,6,0,4,3] [] [] t161306 = true := by
  decide +kernel
def t161305 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t161305_ok : checkTreeNode 12 85 13 [1,9,8,12,2,0,5,6,0,4,3] [] [] t161305 = true := by
  decide +kernel
def t161304 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t161304_ok : checkTreeNode 12 85 13 [1,9,8,0,2,0,5,6,0,4,3] [12] [] t161304 = true := by
  decide +kernel
def t161303 : CertTree := (.conflictDup 0 3 8 11)
theorem t161303_ok : checkTreeNode 12 85 13 [1,8,10,0,2,0,5,6,12,4,3] [] [] t161303 = true := by
  decide +kernel
def t161302 : CertTree := (.conflictDup 0 3 4 7)
theorem t161302_ok : checkTreeNode 12 85 13 [1,8,10,0,2,12,5,6,0,4,3] [] [] t161302 = true := by
  decide +kernel
def t161301 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t161301_ok : checkTreeNode 12 85 13 [1,8,10,12,2,0,5,6,0,4,3] [] [] t161301 = true := by
  decide +kernel
def t161300 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t161300_ok : checkTreeNode 12 85 13 [1,8,10,0,2,0,5,6,0,4,3] [12] [] t161300 = true := by
  decide +kernel
def t123091 : CertTree := (.branch false t161329 [(3,t161330),(5,t161331),(8,t161332)])
theorem t123091_ok : checkTreeNode 12 85 12 [1,9,8,0,2,0,6,5,0,4,3] [] [] t123091 = true := by
  dsimp only [t123091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161329_ok,t161330_ok,t161331_ok,t161332_ok]
  decide +kernel
def t123090 : CertTree := (.branch false t161325 [(3,t161326),(5,t161327),(8,t161328)])
theorem t123090_ok : checkTreeNode 12 85 12 [1,8,10,0,2,0,6,5,0,4,3] [] [] t123090 = true := by
  dsimp only [t123090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161325_ok,t161326_ok,t161327_ok,t161328_ok]
  decide +kernel
def t123089 : CertTree := (.branch false t161321 [(3,t161322),(6,t161323),(8,t161324)])
theorem t123089_ok : checkTreeNode 12 85 12 [1,10,9,0,2,6,0,5,0,4,3] [] [] t123089 = true := by
  dsimp only [t123089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161321_ok,t161322_ok,t161323_ok,t161324_ok]
  decide +kernel
def t123088 : CertTree := (.dual 10001 [(714,p 0x1120e610728d2c318818c2),(715,p 0x111ce60e728d2c318818c2),(714,p 0x111ce60e728d24318818c2)] [])
theorem t123088_ok : checkTreeNode 12 85 12 [1,9,0,0,2,6,0,5,11,4,3] [] [] t123088 = true := by
  decide +kernel
def t123087 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t123087_ok : checkTreeNode 12 85 12 [1,9,0,0,2,6,11,5,0,4,3] [] [] t123087 = true := by
  decide +kernel
def t123086 : CertTree := (.branch false t161317 [(2,t161318),(6,t161319),(8,t161320)])
theorem t123086_ok : checkTreeNode 12 85 12 [1,9,0,11,2,6,0,5,0,4,3] [] [] t123086 = true := by
  dsimp only [t123086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161317_ok,t161318_ok,t161319_ok,t161320_ok]
  decide +kernel
def t123085 : CertTree := (.branch false t161313 [(3,t161314),(6,t161315),(8,t161316)])
theorem t123085_ok : checkTreeNode 12 85 12 [1,9,11,0,2,6,0,5,0,4,3] [] [] t123085 = true := by
  dsimp only [t123085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161313_ok,t161314_ok,t161315_ok,t161316_ok]
  decide +kernel
def t123084 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123084_ok : checkTreeNode 12 85 12 [1,9,0,0,2,6,0,5,0,4,3] [11] [] t123084 = true := by
  decide +kernel
def t123083 : CertTree := (.conflictDup 1 3 8 10)
theorem t123083_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,8,5,11,4,3] [] [] t123083 = true := by
  decide +kernel
def t123082 : CertTree := (.conflictDup 4 6 6 8)
theorem t123082_ok : checkTreeNode 12 85 12 [1,9,6,0,2,11,8,5,0,4,3] [] [] t123082 = true := by
  decide +kernel
def t123081 : CertTree := (.conflictDup 3 5 6 8)
theorem t123081_ok : checkTreeNode 12 85 12 [1,9,6,11,2,0,8,5,0,4,3] [] [] t123081 = true := by
  decide +kernel
def t123080 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t123080_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,8,5,0,4,3] [11] [] t123080 = true := by
  decide +kernel
def t123079 : CertTree := (.conflictDup 0 3 8 10)
theorem t123079_ok : checkTreeNode 12 85 12 [1,8,6,0,2,10,0,5,11,4,3] [] [] t123079 = true := by
  decide +kernel
def t123078 : CertTree := (.advance 4 6 t161312)
theorem t123078_ok : checkTreeNode 12 85 12 [1,8,6,0,2,10,11,5,0,4,3] [] [] t123078 = true := by
  dsimp only [t123078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161312_ok]
  decide +kernel
def t123077 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t123077_ok : checkTreeNode 12 85 12 [1,8,6,11,2,10,0,5,0,4,3] [] [] t123077 = true := by
  decide +kernel
def t123076 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123076_ok : checkTreeNode 12 85 12 [1,8,6,0,2,10,0,5,0,4,3] [11] [] t123076 = true := by
  decide +kernel
def t123075 : CertTree := (.dual 10 [(1,p 0x88e628d2c418820c2),(1,p 0x78e628b1c318818c2)] [])
theorem t123075_ok : checkTreeNode 12 85 12 [1,8,0,0,2,0,5,11,6,4,3] [] [] t123075 = true := by
  decide +kernel
def t123074 : CertTree := (.conflictDup 4 6 8 11)
theorem t123074_ok : checkTreeNode 12 85 12 [1,8,0,0,2,11,5,0,6,4,3] [] [] t123074 = true := by
  decide +kernel
def t123073 : CertTree := (.conflictDup 3 5 8 11)
theorem t123073_ok : checkTreeNode 12 85 12 [1,8,0,11,2,0,5,0,6,4,3] [] [] t123073 = true := by
  decide +kernel
def t123072 : CertTree := (.branch false t161308 [(3,t161309),(5,t161310),(7,t161311)])
theorem t123072_ok : checkTreeNode 12 85 12 [1,8,11,0,2,0,5,0,6,4,3] [] [] t123072 = true := by
  dsimp only [t123072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161308_ok,t161309_ok,t161310_ok,t161311_ok]
  decide +kernel
def t123071 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t123071_ok : checkTreeNode 12 85 12 [1,8,0,0,2,0,5,0,6,4,3] [11] [] t123071 = true := by
  decide +kernel
def t123070 : CertTree := (.branch false t161304 [(3,t161305),(5,t161306),(8,t161307)])
theorem t123070_ok : checkTreeNode 12 85 12 [1,9,8,0,2,0,5,6,0,4,3] [] [] t123070 = true := by
  dsimp only [t123070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161304_ok,t161305_ok,t161306_ok,t161307_ok]
  decide +kernel
def t123069 : CertTree := (.branch false t161300 [(3,t161301),(5,t161302),(8,t161303)])
theorem t123069_ok : checkTreeNode 12 85 12 [1,8,10,0,2,0,5,6,0,4,3] [] [] t123069 = true := by
  dsimp only [t123069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161300_ok,t161301_ok,t161302_ok,t161303_ok]
  decide +kernel
def t123068 : CertTree := (.conflictDup 1 3 8 10)
theorem t123068_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,5,8,11,4,3] [] [] t123068 = true := by
  decide +kernel
def t123067 : CertTree := (.conflictDup 4 6 6 8)
theorem t123067_ok : checkTreeNode 12 85 12 [1,9,6,0,2,11,5,8,0,4,3] [] [] t123067 = true := by
  decide +kernel
def t123066 : CertTree := (.conflictDup 3 5 6 8)
theorem t123066_ok : checkTreeNode 12 85 12 [1,9,6,11,2,0,5,8,0,4,3] [] [] t123066 = true := by
  decide +kernel
def t123065 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t123065_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,5,8,0,4,3] [11] [] t123065 = true := by
  decide +kernel
def t86020 : CertTree := (.advance 6 8 t123091)
theorem t86020_ok : checkTreeNode 12 85 11 [1,9,8,0,2,0,6,5,0,4,3] [] [] t86020 = true := by
  dsimp only [t86020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123091_ok]
  decide +kernel
def t86019 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t86019_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,6,5,10,4,3] [] [] t86019 = true := by
  decide +kernel
def t86018 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t86018_ok : checkTreeNode 12 85 11 [1,8,0,0,2,10,6,5,0,4,3] [] [] t86018 = true := by
  decide +kernel
def t86017 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t86017_ok : checkTreeNode 12 85 11 [1,8,0,10,2,0,6,5,0,4,3] [] [] t86017 = true := by
  decide +kernel
def t86016 : CertTree := (.advance 6 8 t123090)
theorem t86016_ok : checkTreeNode 12 85 11 [1,8,10,0,2,0,6,5,0,4,3] [] [] t86016 = true := by
  dsimp only [t86016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123090_ok]
  decide +kernel
def t86015 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t86015_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,6,5,0,4,3] [10] [] t86015 = true := by
  decide +kernel
def t86014 : CertTree := (.dual 10000 [(333,p 0x1320e610728d14830e1882),(1667,p 0x111ce60e728d14830e1882),(1000,p 0x1ce70a1082)] [])
theorem t86014_ok : checkTreeNode 12 85 11 [1,0,9,0,2,6,0,5,10,4,3] [] [] t86014 = true := by
  decide +kernel
def t86013 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t86013_ok : checkTreeNode 12 85 11 [1,0,9,0,2,6,10,5,0,4,3] [] [] t86013 = true := by
  decide +kernel
def t86012 : CertTree := (.dual 10000 [(345,p 0x172d282e41cc20e5162882),(345,p 0x172d282a41cc20e5162882),(689,p 0x172d282241cc20e50e1882),(1724,p 0x1084)] [])
theorem t86012_ok : checkTreeNode 12 85 11 [1,0,9,10,2,6,0,5,0,4,3] [] [] t86012 = true := by
  decide +kernel
def t86011 : CertTree := (.advance 0 2 t123089)
theorem t86011_ok : checkTreeNode 12 85 11 [1,10,9,0,2,6,0,5,0,4,3] [] [] t86011 = true := by
  dsimp only [t86011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123089_ok]
  decide +kernel
def t86010 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t86010_ok : checkTreeNode 12 85 11 [1,0,9,0,2,6,0,5,0,4,3] [10] [] t86010 = true := by
  decide +kernel
def t86009 : CertTree := (.branch false t123084 [(2,t123085),(3,t123086),(6,t123087),(8,t123088)])
theorem t86009_ok : checkTreeNode 12 85 11 [1,9,0,0,2,6,0,5,0,4,3] [] [] t86009 = true := by
  dsimp only [t86009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123084_ok,t123085_ok,t123086_ok,t123087_ok,t123088_ok]
  decide +kernel
def t86008 : CertTree := (.branch false t123080 [(3,t123081),(5,t123082),(8,t123083)])
theorem t86008_ok : checkTreeNode 12 85 11 [1,9,6,0,2,0,8,5,0,4,3] [] [] t86008 = true := by
  dsimp only [t86008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123080_ok,t123081_ok,t123082_ok,t123083_ok]
  decide +kernel
def t86007 : CertTree := (.conflictDup 1 3 8 10)
theorem t86007_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,0,5,10,4,3] [] [] t86007 = true := by
  decide +kernel
def t86006 : CertTree := (.conflictDup 0 3 6 8)
theorem t86006_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,10,5,0,4,3] [] [] t86006 = true := by
  decide +kernel
def t86005 : CertTree := (.branch false t123076 [(3,t123077),(6,t123078),(8,t123079)])
theorem t86005_ok : checkTreeNode 12 85 11 [1,8,6,0,2,10,0,5,0,4,3] [] [] t86005 = true := by
  dsimp only [t86005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123076_ok,t123077_ok,t123078_ok,t123079_ok]
  decide +kernel
def t86004 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t86004_ok : checkTreeNode 12 85 11 [1,8,6,10,2,0,0,5,0,4,3] [] [] t86004 = true := by
  decide +kernel
def t86003 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t86003_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,0,5,0,4,3] [10] [] t86003 = true := by
  decide +kernel
def t86002 : CertTree := (.branch false t123071 [(2,t123072),(3,t123073),(5,t123074),(7,t123075)])
theorem t86002_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,5,0,6,4,3] [] [] t86002 = true := by
  dsimp only [t86002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123071_ok,t123072_ok,t123073_ok,t123074_ok,t123075_ok]
  decide +kernel
def t86001 : CertTree := (.advance 6 8 t123070)
theorem t86001_ok : checkTreeNode 12 85 11 [1,9,8,0,2,0,5,6,0,4,3] [] [] t86001 = true := by
  dsimp only [t86001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123070_ok]
  decide +kernel
def t86000 : CertTree := (.dual 9999 [(588,p 0x890628d2c518828c2),(1177,p 0x78c628b1c318818c2),(1176,p 0xd18c51618c6)] [])
theorem t86000_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,5,6,10,4,3] [] [] t86000 = true := by
  decide +kernel
def t85999 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t85999_ok : checkTreeNode 12 85 11 [1,8,0,0,2,10,5,6,0,4,3] [] [] t85999 = true := by
  decide +kernel
def t85998 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85998_ok : checkTreeNode 12 85 11 [1,8,0,10,2,0,5,6,0,4,3] [] [] t85998 = true := by
  decide +kernel
def t85997 : CertTree := (.advance 6 8 t123069)
theorem t85997_ok : checkTreeNode 12 85 11 [1,8,10,0,2,0,5,6,0,4,3] [] [] t85997 = true := by
  dsimp only [t85997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123069_ok]
  decide +kernel
def t85996 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85996_ok : checkTreeNode 12 85 11 [1,8,0,0,2,0,5,6,0,4,3] [10] [] t85996 = true := by
  decide +kernel
def t85995 : CertTree := (.branch false t123065 [(3,t123066),(5,t123067),(8,t123068)])
theorem t85995_ok : checkTreeNode 12 85 11 [1,9,6,0,2,0,5,8,0,4,3] [] [] t85995 = true := by
  dsimp only [t85995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123065_ok,t123066_ok,t123067_ok,t123068_ok]
  decide +kernel
def t85994 : CertTree := (.conflictDup 1 3 8 10)
theorem t85994_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,5,0,10,4,3] [] [] t85994 = true := by
  decide +kernel
def t85993 : CertTree := (.conflictDup 0 3 6 8)
theorem t85993_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,5,10,0,4,3] [] [] t85993 = true := by
  decide +kernel
def t85992 : CertTree := (.conflictDup 0 3 5 7)
theorem t85992_ok : checkTreeNode 12 85 11 [1,8,6,0,2,10,5,0,0,4,3] [] [] t85992 = true := by
  decide +kernel
def t85991 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t85991_ok : checkTreeNode 12 85 11 [1,8,6,10,2,0,5,0,0,4,3] [] [] t85991 = true := by
  decide +kernel
def t85990 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85990_ok : checkTreeNode 12 85 11 [1,8,6,0,2,0,5,0,0,4,3] [10] [] t85990 = true := by
  decide +kernel
def t50177 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50177_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,6,5,9,4,3] [] [] t50177 = true := by
  decide +kernel
def t50176 : CertTree := (.conflictDup 4 6 6 8)
theorem t50176_ok : checkTreeNode 12 85 10 [1,0,8,0,2,9,6,5,0,4,3] [] [] t50176 = true := by
  decide +kernel
def t50175 : CertTree := (.conflictDup 3 5 6 8)
theorem t50175_ok : checkTreeNode 12 85 10 [1,0,8,9,2,0,6,5,0,4,3] [] [] t50175 = true := by
  decide +kernel
def t50174 : CertTree := (.advance 0 2 t86020)
theorem t50174_ok : checkTreeNode 12 85 10 [1,9,8,0,2,0,6,5,0,4,3] [] [] t50174 = true := by
  dsimp only [t50174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86020_ok]
  decide +kernel
def t50173 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50173_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,6,5,0,4,3] [9] [] t50173 = true := by
  decide +kernel
def t50172 : CertTree := (.branch false t86015 [(2,t86016),(3,t86017),(5,t86018),(8,t86019)])
theorem t50172_ok : checkTreeNode 12 85 10 [1,8,0,0,2,0,6,5,0,4,3] [] [] t50172 = true := by
  dsimp only [t50172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86015_ok,t86016_ok,t86017_ok,t86018_ok,t86019_ok]
  decide +kernel
def t50171 : CertTree := (.dual 10002 [(1667,p 0x2241cc20e51a58e1882),(833,p 0x1638a1082),(833,p 0x38a1082)] [])
theorem t50171_ok : checkTreeNode 12 85 10 [1,0,0,0,2,6,0,5,9,4,3] [] [] t50171 = true := by
  decide +kernel
def t50170 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082)] [])
theorem t50170_ok : checkTreeNode 12 85 10 [1,0,0,0,2,6,9,5,0,4,3] [] [] t50170 = true := by
  decide +kernel
def t50169 : CertTree := (.dual 10003 [(570,p 0xb96941724e612728839069a3082),(189,p 0x5cb4a099073083946962882),(254,p 0x5cb4a0890730739458e1882),(886,p 0x25290a1082)] [])
theorem t50169_ok : checkTreeNode 12 85 10 [1,0,0,9,2,6,0,5,0,4,3] [] [] t50169 = true := by
  decide +kernel
def t50168 : CertTree := (.branch false t86010 [(1,t86011),(3,t86012),(6,t86013),(8,t86014)])
theorem t50168_ok : checkTreeNode 12 85 10 [1,0,9,0,2,6,0,5,0,4,3] [] [] t50168 = true := by
  dsimp only [t50168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86010_ok,t86011_ok,t86012_ok,t86013_ok,t86014_ok]
  decide +kernel
def t50167 : CertTree := (.advance 0 2 t86009)
theorem t50167_ok : checkTreeNode 12 85 10 [1,9,0,0,2,6,0,5,0,4,3] [] [] t50167 = true := by
  dsimp only [t50167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86009_ok]
  decide +kernel
def t50166 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t50166_ok : checkTreeNode 12 85 10 [1,0,0,0,2,6,0,5,0,4,3] [9] [] t50166 = true := by
  decide +kernel
def t50165 : CertTree := (.conflictDup 6 8 8 10)
theorem t50165_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,8,5,9,4,3] [] [] t50165 = true := by
  decide +kernel
def t50164 : CertTree := (.dual 10006 [(541,p 0x5cb4a05a4e2d2616929120831a3082),(270,p 0x172d2812938d14830e1882),(1757,p 0xa1082)] [])
theorem t50164_ok : checkTreeNode 12 85 10 [1,0,6,0,2,9,8,5,0,4,3] [] [] t50164 = true := by
  decide +kernel
def t50163 : CertTree := (.dual 20 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xe1882)] [])
theorem t50163_ok : checkTreeNode 12 85 10 [1,0,6,9,2,0,8,5,0,4,3] [] [] t50163 = true := by
  decide +kernel
def t50162 : CertTree := (.advance 0 2 t86008)
theorem t50162_ok : checkTreeNode 12 85 10 [1,9,6,0,2,0,8,5,0,4,3] [] [] t50162 = true := by
  dsimp only [t50162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86008_ok]
  decide +kernel
def t50161 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50161_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,8,5,0,4,3] [9] [] t50161 = true := by
  decide +kernel
def t50160 : CertTree := (.dual 16 [(1,p 0x1320e610728d18830e1882),(2,p 0x111ce60e728d14830e1882),(1,p 0x1ce70e1882)] [])
theorem t50160_ok : checkTreeNode 12 85 10 [1,0,6,0,2,8,0,5,9,4,3] [] [] t50160 = true := by
  decide +kernel
def t50159 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1333,p 0xa1082)] [])
theorem t50159_ok : checkTreeNode 12 85 10 [1,0,6,0,2,8,9,5,0,4,3] [] [] t50159 = true := by
  decide +kernel
def t50158 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t50158_ok : checkTreeNode 12 85 10 [1,0,6,9,2,8,0,5,0,4,3] [] [] t50158 = true := by
  decide +kernel
def t50157 : CertTree := (.conflictDup 0 2 4 6)
theorem t50157_ok : checkTreeNode 12 85 10 [1,9,6,0,2,8,0,5,0,4,3] [] [] t50157 = true := by
  decide +kernel
def t50156 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50156_ok : checkTreeNode 12 85 10 [1,0,6,0,2,8,0,5,0,4,3] [9] [] t50156 = true := by
  decide +kernel
def t50155 : CertTree := (.branch false t86003 [(3,t86004),(5,t86005),(6,t86006),(8,t86007)])
theorem t50155_ok : checkTreeNode 12 85 10 [1,8,6,0,2,0,0,5,0,4,3] [] [] t50155 = true := by
  dsimp only [t50155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86003_ok,t86004_ok,t86005_ok,t86006_ok,t86007_ok]
  decide +kernel
def t50154 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50154_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,5,9,6,4,3] [] [] t50154 = true := by
  decide +kernel
def t50153 : CertTree := (.dual 10007 [(455,p 0x2e5a0e2d061682911c831a3082),(1136,p 0x22420e14840e1882),(454,p 0x14840a1082)] [])
theorem t50153_ok : checkTreeNode 12 85 10 [1,0,8,0,2,9,5,0,6,4,3] [] [] t50153 = true := by
  decide +kernel
def t50152 : CertTree := (.dual 10001 [(417,p 0x2e5a0e44831439881cc3162882),(833,p 0x2e520e3c7314398818c3162882)] [])
theorem t50152_ok : checkTreeNode 12 85 10 [1,0,8,9,2,0,5,0,6,4,3] [] [] t50152 = true := by
  decide +kernel
def t50151 : CertTree := (.conflictDup 0 2 8 10)
theorem t50151_ok : checkTreeNode 12 85 10 [1,9,8,0,2,0,5,0,6,4,3] [] [] t50151 = true := by
  decide +kernel
def t50150 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t50150_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,5,0,6,4,3] [9] [] t50150 = true := by
  decide +kernel
def t50149 : CertTree := (.advance 8 10 t86002)
theorem t50149_ok : checkTreeNode 12 85 10 [1,8,0,0,2,0,5,0,6,4,3] [] [] t50149 = true := by
  dsimp only [t50149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86002_ok]
  decide +kernel
def t50148 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50148_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,5,6,9,4,3] [] [] t50148 = true := by
  decide +kernel
def t50147 : CertTree := (.conflictDup 4 6 6 8)
theorem t50147_ok : checkTreeNode 12 85 10 [1,0,8,0,2,9,5,6,0,4,3] [] [] t50147 = true := by
  decide +kernel
def t50146 : CertTree := (.conflictDup 3 5 6 8)
theorem t50146_ok : checkTreeNode 12 85 10 [1,0,8,9,2,0,5,6,0,4,3] [] [] t50146 = true := by
  decide +kernel
def t50145 : CertTree := (.advance 0 2 t86001)
theorem t50145_ok : checkTreeNode 12 85 10 [1,9,8,0,2,0,5,6,0,4,3] [] [] t50145 = true := by
  dsimp only [t50145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86001_ok]
  decide +kernel
def t50144 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50144_ok : checkTreeNode 12 85 10 [1,0,8,0,2,0,5,6,0,4,3] [9] [] t50144 = true := by
  decide +kernel
def t50143 : CertTree := (.branch false t85996 [(2,t85997),(3,t85998),(5,t85999),(8,t86000)])
theorem t50143_ok : checkTreeNode 12 85 10 [1,8,0,0,2,0,5,6,0,4,3] [] [] t50143 = true := by
  dsimp only [t50143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85996_ok,t85997_ok,t85998_ok,t85999_ok,t86000_ok]
  decide +kernel
def t50142 : CertTree := (.dual 10000 [(345,p 0x890628d1883162882),(345,p 0x890628d1483162882),(689,p 0x890628d14830e1882),(1724,p 0x1084)] [])
theorem t50142_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,5,9,8,4,3] [] [] t50142 = true := by
  decide +kernel
def t50141 : CertTree := (.dual 5000 [(223,p 0x2e5a0e2d0614828f1c83162882),(45,p 0x990838b10830e1882),(714,p 0x890838b10830e1882),(45,p 0x22420e10840e1882)] [])
theorem t50141_ok : checkTreeNode 12 85 10 [1,0,6,0,2,9,5,0,8,4,3] [] [] t50141 = true := by
  decide +kernel
def t50140 : CertTree := (.conflictDup 2 4 8 11)
theorem t50140_ok : checkTreeNode 12 85 10 [1,0,6,9,2,0,5,0,8,4,3] [] [] t50140 = true := by
  decide +kernel
def t50139 : CertTree := (.conflictDup 1 3 8 11)
theorem t50139_ok : checkTreeNode 12 85 10 [1,9,6,0,2,0,5,0,8,4,3] [] [] t50139 = true := by
  decide +kernel
def t50138 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t50138_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,5,0,8,4,3] [9] [] t50138 = true := by
  decide +kernel
def t50137 : CertTree := (.conflictDup 6 8 8 10)
theorem t50137_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,5,8,9,4,3] [] [] t50137 = true := by
  decide +kernel
def t50136 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1333,p 0xa1082)] [])
theorem t50136_ok : checkTreeNode 12 85 10 [1,0,6,0,2,9,5,8,0,4,3] [] [] t50136 = true := by
  decide +kernel
def t50135 : CertTree := (.dual 20 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xe1882)] [])
theorem t50135_ok : checkTreeNode 12 85 10 [1,0,6,9,2,0,5,8,0,4,3] [] [] t50135 = true := by
  decide +kernel
def t50134 : CertTree := (.advance 0 2 t85995)
theorem t50134_ok : checkTreeNode 12 85 10 [1,9,6,0,2,0,5,8,0,4,3] [] [] t50134 = true := by
  dsimp only [t50134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85995_ok]
  decide +kernel
def t50133 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t50133_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,5,8,0,4,3] [9] [] t50133 = true := by
  decide +kernel
def t50132 : CertTree := (.branch false t85990 [(3,t85991),(5,t85992),(7,t85993),(8,t85994)])
theorem t50132_ok : checkTreeNode 12 85 10 [1,8,6,0,2,0,5,0,0,4,3] [] [] t50132 = true := by
  dsimp only [t50132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85990_ok,t85991_ok,t85992_ok,t85993_ok,t85994_ok]
  decide +kernel
def t26046 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t26046_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,6,5,8,4,3] [] [] t26046 = true := by
  decide +kernel
def t26045 : CertTree := (.dual 9998 [(588,p 0xb96940b49c5a4c2d25227962882),(1177,p 0x25291638a1082),(1470,p 0xa1082)] [])
theorem t26045_ok : checkTreeNode 12 85 9 [1,0,0,0,2,8,6,5,0,4,3] [] [] t26045 = true := by
  decide +kernel
def t26044 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t26044_ok : checkTreeNode 12 85 9 [1,0,0,8,2,0,6,5,0,4,3] [] [] t26044 = true := by
  decide +kernel
def t26043 : CertTree := (.branch false t50173 [(1,t50174),(3,t50175),(5,t50176),(8,t50177)])
theorem t26043_ok : checkTreeNode 12 85 9 [1,0,8,0,2,0,6,5,0,4,3] [] [] t26043 = true := by
  dsimp only [t26043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50173_ok,t50174_ok,t50175_ok,t50176_ok,t50177_ok]
  decide +kernel
def t26042 : CertTree := (.advance 0 2 t50172)
theorem t26042_ok : checkTreeNode 12 85 9 [1,8,0,0,2,0,6,5,0,4,3] [] [] t26042 = true := by
  dsimp only [t26042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50172_ok]
  decide +kernel
def t26041 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t26041_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,6,5,0,4,3] [8] [] t26041 = true := by
  decide +kernel
def t26040 : CertTree := (.branch false t50166 [(1,t50167),(2,t50168),(3,t50169),(6,t50170),(8,t50171)])
theorem t26040_ok : checkTreeNode 12 85 9 [1,0,0,0,2,6,0,5,0,4,3] [] [] t26040 = true := by
  dsimp only [t26040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50166_ok,t50167_ok,t50168_ok,t50169_ok,t50170_ok,t50171_ok]
  decide +kernel
def t26039 : CertTree := (.dual 10000 [(833,p 0x2688e628b14830e1882),(1667,p 0x2278c628b14830e1882)] [])
theorem t26039_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,0,5,8,4,3] [] [] t26039 = true := by
  decide +kernel
def t26038 : CertTree := (.branch false t50161 [(1,t50162),(3,t50163),(5,t50164),(8,t50165)])
theorem t26038_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,8,5,0,4,3] [] [] t26038 = true := by
  dsimp only [t26038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50161_ok,t50162_ok,t50163_ok,t50164_ok,t50165_ok]
  decide +kernel
def t26037 : CertTree := (.branch false t50156 [(1,t50157),(3,t50158),(6,t50159),(8,t50160)])
theorem t26037_ok : checkTreeNode 12 85 9 [1,0,6,0,2,8,0,5,0,4,3] [] [] t26037 = true := by
  dsimp only [t26037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50156_ok,t50157_ok,t50158_ok,t50159_ok,t50160_ok]
  decide +kernel
def t26036 : CertTree := (.dual 10001 [(417,p 0xb9694174c8314398818c3162882),(833,p 0xb969413447314318818c3162882)] [])
theorem t26036_ok : checkTreeNode 12 85 9 [1,0,6,8,2,0,0,5,0,4,3] [] [] t26036 = true := by
  decide +kernel
def t26035 : CertTree := (.advance 0 2 t50155)
theorem t26035_ok : checkTreeNode 12 85 9 [1,8,6,0,2,0,0,5,0,4,3] [] [] t26035 = true := by
  dsimp only [t26035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50155_ok]
  decide +kernel
def t26034 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t26034_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,0,5,0,4,3] [8] [] t26034 = true := by
  decide +kernel
def t26033 : CertTree := (.conflictDup 6 8 8 11)
theorem t26033_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,5,8,6,4,3] [] [] t26033 = true := by
  decide +kernel
def t26032 : CertTree := (.conflictDup 5 7 8 11)
theorem t26032_ok : checkTreeNode 12 85 9 [1,0,0,0,2,8,5,0,6,4,3] [] [] t26032 = true := by
  decide +kernel
def t26031 : CertTree := (.conflictDup 3 5 8 10)
theorem t26031_ok : checkTreeNode 12 85 9 [1,0,0,8,2,0,5,0,6,4,3] [] [] t26031 = true := by
  decide +kernel
def t26030 : CertTree := (.branch false t50150 [(1,t50151),(3,t50152),(5,t50153),(7,t50154)])
theorem t26030_ok : checkTreeNode 12 85 9 [1,0,8,0,2,0,5,0,6,4,3] [] [] t26030 = true := by
  dsimp only [t26030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50150_ok,t50151_ok,t50152_ok,t50153_ok,t50154_ok]
  decide +kernel
def t26029 : CertTree := (.advance 0 2 t50149)
theorem t26029_ok : checkTreeNode 12 85 9 [1,8,0,0,2,0,5,0,6,4,3] [] [] t26029 = true := by
  dsimp only [t26029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50149_ok]
  decide +kernel
def t26028 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t26028_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,5,0,6,4,3] [8] [] t26028 = true := by
  decide +kernel
def t26027 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t26027_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,5,6,8,4,3] [] [] t26027 = true := by
  decide +kernel
def t26026 : CertTree := (.dual 9998 [(294,p 0xb96940b49c524c29252279a3082),(294,p 0xb96940a49c4a4c25251e69a3082),(588,p 0x1725281a38e1882),(883,p 0x94a438a1082)] [])
theorem t26026_ok : checkTreeNode 12 85 9 [1,0,0,0,2,8,5,6,0,4,3] [] [] t26026 = true := by
  decide +kernel
def t26025 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t26025_ok : checkTreeNode 12 85 9 [1,0,0,8,2,0,5,6,0,4,3] [] [] t26025 = true := by
  decide +kernel
def t26024 : CertTree := (.branch false t50144 [(1,t50145),(3,t50146),(5,t50147),(8,t50148)])
theorem t26024_ok : checkTreeNode 12 85 9 [1,0,8,0,2,0,5,6,0,4,3] [] [] t26024 = true := by
  dsimp only [t26024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50144_ok,t50145_ok,t50146_ok,t50147_ok,t50148_ok]
  decide +kernel
def t26023 : CertTree := (.advance 0 2 t50143)
theorem t26023_ok : checkTreeNode 12 85 9 [1,8,0,0,2,0,5,6,0,4,3] [] [] t26023 = true := by
  dsimp only [t26023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50143_ok]
  decide +kernel
def t26022 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t26022_ok : checkTreeNode 12 85 9 [1,0,0,0,2,0,5,6,0,4,3] [8] [] t26022 = true := by
  decide +kernel
def t26021 : CertTree := (.branch false t50138 [(1,t50139),(3,t50140),(5,t50141),(7,t50142)])
theorem t26021_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,5,0,8,4,3] [] [] t26021 = true := by
  dsimp only [t26021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50138_ok,t50139_ok,t50140_ok,t50141_ok,t50142_ok]
  decide +kernel
def t26020 : CertTree := (.branch false t50133 [(1,t50134),(3,t50135),(5,t50136),(8,t50137)])
theorem t26020_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,5,8,0,4,3] [] [] t26020 = true := by
  dsimp only [t26020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50133_ok,t50134_ok,t50135_ok,t50136_ok,t50137_ok]
  decide +kernel
def t26019 : CertTree := (.dual 10009 [(125,p 0xbae5a0e2d0616829120831e3882),(188,p 0xbae5a0e2d0614829120831e3882),(125,p 0xbae5a0e2d061482911c831a3082),(1250,p 0xba2420e14840e1882)] [])
theorem t26019_ok : checkTreeNode 12 85 9 [1,0,6,0,2,8,5,0,0,4,3] [] [] t26019 = true := by
  decide +kernel
def t26018 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t26018_ok : checkTreeNode 12 85 9 [1,0,6,8,2,0,5,0,0,4,3] [] [] t26018 = true := by
  decide +kernel
def t26017 : CertTree := (.advance 0 2 t50132)
theorem t26017_ok : checkTreeNode 12 85 9 [1,8,6,0,2,0,5,0,0,4,3] [] [] t26017 = true := by
  dsimp only [t26017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50132_ok]
  decide +kernel
def t26016 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t26016_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,5,0,0,4,3] [8] [] t26016 = true := by
  decide +kernel
def t12822 : CertTree := (.branch false t26041 [(1,t26042),(2,t26043),(3,t26044),(5,t26045),(8,t26046)])
theorem t12822_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,5,0,4,3] [] [] t12822 = true := by
  dsimp only [t12822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26041_ok,t26042_ok,t26043_ok,t26044_ok,t26045_ok,t26046_ok]
  decide +kernel
def t12821 : CertTree := (.advance 4 6 t26040)
theorem t12821_ok : checkTreeNode 12 85 8 [1,0,0,0,2,6,0,5,0,4,3] [] [] t12821 = true := by
  dsimp only [t12821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26040_ok]
  decide +kernel
def t12820 : CertTree := (.branch false t26034 [(1,t26035),(3,t26036),(5,t26037),(6,t26038),(8,t26039)])
theorem t12820_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,0,5,0,4,3] [] [] t12820 = true := by
  dsimp only [t12820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26034_ok,t26035_ok,t26036_ok,t26037_ok,t26038_ok,t26039_ok]
  decide +kernel
def t12819 : CertTree := (.branch false t26028 [(1,t26029),(2,t26030),(3,t26031),(5,t26032),(7,t26033)])
theorem t12819_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,5,0,6,4,3] [] [] t12819 = true := by
  dsimp only [t12819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26028_ok,t26029_ok,t26030_ok,t26031_ok,t26032_ok,t26033_ok]
  decide +kernel
def t12818 : CertTree := (.branch false t26022 [(1,t26023),(2,t26024),(3,t26025),(5,t26026),(8,t26027)])
theorem t12818_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,5,6,0,4,3] [] [] t12818 = true := by
  dsimp only [t12818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26022_ok,t26023_ok,t26024_ok,t26025_ok,t26026_ok,t26027_ok]
  decide +kernel
def t12817 : CertTree := (.branch false t26016 [(1,t26017),(3,t26018),(5,t26019),(7,t26020),(8,t26021)])
theorem t12817_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,5,0,0,4,3] [] [] t12817 = true := by
  dsimp only [t12817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26016_ok,t26017_ok,t26018_ok,t26019_ok,t26020_ok,t26021_ok]
  decide +kernel
def t5565 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t5565_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,5,6,4,3] [] [] t5565 = true := by
  decide +kernel
def t5564 : CertTree := (.advance 9 11 t12822)
theorem t5564_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,5,0,4,3] [] [] t5564 = true := by
  dsimp only [t5564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12822_ok]
  decide +kernel
def t5563 : CertTree := (.advance 9 11 t12821)
theorem t5563_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,5,0,4,3] [] [] t5563 = true := by
  dsimp only [t5563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12821_ok]
  decide +kernel
def t5562 : CertTree := (.dual 10 [(1,p 0x172d282e89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t5562_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,5,0,4,3] [] [] t5562 = true := by
  decide +kernel
def t5561 : CertTree := (.advance 9 11 t12820)
theorem t5561_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,5,0,4,3] [] [] t5561 = true := by
  dsimp only [t5561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12820_ok]
  decide +kernel
def t5560 : CertTree := (.conflictDup 0 2 9 11)
theorem t5560_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,5,0,4,3] [] [] t5560 = true := by
  decide +kernel
def t5559 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t5559_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,5,0,4,3] [6] [] t5559 = true := by
  decide +kernel
def t5558 : CertTree := (.advance 9 11 t12819)
theorem t5558_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,0,6,4,3] [] [] t5558 = true := by
  dsimp only [t5558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12819_ok]
  decide +kernel
def t5557 : CertTree := (.advance 9 11 t12818)
theorem t5557_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,6,0,4,3] [] [] t5557 = true := by
  dsimp only [t5557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12818_ok]
  decide +kernel
def t5556 : CertTree := (.dual 10005 [(387,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175ca41c420c21051e58e1882),(77,p 0x5d121071a38e1882),(1109,p 0x5d121071638e1882),(77,p 0x2e421014840a1082),(129,p 0x421010840a1082)] [])
theorem t5556_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,5,0,0,4,3] [] [] t5556 = true := by
  decide +kernel
def t5555 : CertTree := (.dual 10 [(1,p 0x175cb41c89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t5555_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,5,0,0,4,3] [] [] t5555 = true := by
  decide +kernel
def t5554 : CertTree := (.advance 9 11 t12817)
theorem t5554_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,5,0,0,4,3] [] [] t5554 = true := by
  dsimp only [t5554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12817_ok]
  decide +kernel
def t5553 : CertTree := (.conflictDup 0 2 9 11)
theorem t5553_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,5,0,0,4,3] [] [] t5553 = true := by
  decide +kernel
def t5552 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t5552_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,5,0,0,4,3] [6] [] t5552 = true := by
  decide +kernel
def t2010 : CertTree := (.branch false t5559 [(1,t5560),(2,t5561),(3,t5562),(5,t5563),(6,t5564),(8,t5565)])
theorem t2010_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,5,0,4,3] [] [] t2010 = true := by
  dsimp only [t2010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5559_ok,t5560_ok,t5561_ok,t5562_ok,t5563_ok,t5564_ok,t5565_ok]
  decide +kernel
def t2009 : CertTree := (.branch false t5552 [(1,t5553),(2,t5554),(3,t5555),(5,t5556),(7,t5557),(8,t5558)])
theorem t2009_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,5,0,0,4,3] [] [] t2009 = true := by
  dsimp only [t2009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5552_ok,t5553_ok,t5554_ok,t5555_ok,t5556_ok,t5557_ok,t5558_ok]
  decide +kernel
end Pure12L85
