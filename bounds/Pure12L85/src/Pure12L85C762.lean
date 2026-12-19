import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203130 : CertTree := (.conflictDup 1 3 8 11)
theorem t203130_ok : checkTreeNode 12 85 15 [1,3,14,7,13,5,10,12,9,2,6] [] [] t203130 = true := by
  decide +kernel
def t203129 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203129_ok : checkTreeNode 12 85 15 [1,3,0,7,13,5,10,12,9,2,6] [14] [] t203129 = true := by
  decide +kernel
def t203122 : CertTree := (.conflictDup 4 6 8 10)
theorem t203122_ok : checkTreeNode 12 85 15 [1,3,9,0,5,11,10,7,14,2,6] [] [] t203122 = true := by
  decide +kernel
def t203121 : CertTree := (.conflictDup 2 5 5 8)
theorem t203121_ok : checkTreeNode 12 85 15 [1,3,9,14,5,11,10,7,0,2,6] [] [] t203121 = true := by
  decide +kernel
def t203120 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203120_ok : checkTreeNode 12 85 15 [1,3,9,0,5,11,10,7,0,2,6] [14] [] t203120 = true := by
  decide +kernel
def t203119 : CertTree := (.conflictDup 5 7 7 9)
theorem t203119_ok : checkTreeNode 12 85 15 [1,3,9,0,5,10,11,7,14,2,6] [] [] t203119 = true := by
  decide +kernel
def t203118 : CertTree := (.conflictDup 2 5 5 8)
theorem t203118_ok : checkTreeNode 12 85 15 [1,3,9,14,5,10,11,7,0,2,6] [] [] t203118 = true := by
  decide +kernel
def t203117 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203117_ok : checkTreeNode 12 85 15 [1,3,9,0,5,10,11,7,0,2,6] [14] [] t203117 = true := by
  decide +kernel
def t190182 : CertTree := (.branch false t203129 [(2,t203130)])
theorem t190182_ok : checkTreeNode 12 85 14 [1,3,0,7,13,5,10,12,9,2,6] [] [] t190182 = true := by
  dsimp only [t190182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203129_ok,t203130_ok]
  decide +kernel
def t190181 : CertTree := (.conflictDup 0 3 8 11)
theorem t190181_ok : checkTreeNode 12 85 14 [1,3,13,7,0,5,10,12,9,2,6] [] [] t190181 = true := by
  decide +kernel
def t190180 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190180_ok : checkTreeNode 12 85 14 [1,3,0,7,0,5,10,12,9,2,6] [13] [] t190180 = true := by
  decide +kernel
def t190179 : CertTree := (.conflictDup 4 6 8 11)
theorem t190179_ok : checkTreeNode 12 85 14 [1,3,0,7,13,5,11,9,10,2,6] [] [] t190179 = true := by
  decide +kernel
def t190178 : CertTree := (.conflictDup 2 4 6 8)
theorem t190178_ok : checkTreeNode 12 85 14 [1,3,13,7,0,5,11,9,10,2,6] [] [] t190178 = true := by
  decide +kernel
def t190177 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190177_ok : checkTreeNode 12 85 14 [1,3,0,7,0,5,11,9,10,2,6] [13] [] t190177 = true := by
  decide +kernel
def t190176 : CertTree := (.conflictDup 4 6 8 11)
theorem t190176_ok : checkTreeNode 12 85 14 [1,3,0,7,13,5,9,11,10,2,6] [] [] t190176 = true := by
  decide +kernel
def t190175 : CertTree := (.conflictDup 1 4 7 10)
theorem t190175_ok : checkTreeNode 12 85 14 [1,3,13,7,0,5,9,11,10,2,6] [] [] t190175 = true := by
  decide +kernel
def t190174 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190174_ok : checkTreeNode 12 85 14 [1,3,0,7,0,5,9,11,10,2,6] [13] [] t190174 = true := by
  decide +kernel
def t190162 : CertTree := (.branch false t203120 [(3,t203121),(8,t203122)])
theorem t190162_ok : checkTreeNode 12 85 14 [1,3,9,0,5,11,10,7,0,2,6] [] [] t190162 = true := by
  dsimp only [t190162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203120_ok,t203121_ok,t203122_ok]
  decide +kernel
def t190161 : CertTree := (.branch false t203117 [(3,t203118),(8,t203119)])
theorem t190161_ok : checkTreeNode 12 85 14 [1,3,9,0,5,10,11,7,0,2,6] [] [] t190161 = true := by
  dsimp only [t190161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203117_ok,t203118_ok,t203119_ok]
  decide +kernel
def t190160 : CertTree := (.conflictDup 3 6 6 9)
theorem t190160_ok : checkTreeNode 12 85 14 [1,3,0,10,5,13,7,12,9,2,6] [] [] t190160 = true := by
  decide +kernel
def t190159 : CertTree := (.conflictDup 0 3 8 11)
theorem t190159_ok : checkTreeNode 12 85 14 [1,3,13,10,5,0,7,12,9,2,6] [] [] t190159 = true := by
  decide +kernel
def t190158 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190158_ok : checkTreeNode 12 85 14 [1,3,0,10,5,0,7,12,9,2,6] [13] [] t190158 = true := by
  decide +kernel
def t164380 : CertTree := (.conflictDup 5 7 8 11)
theorem t164380_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,12,10,9,2,6] [] [] t164380 = true := by
  decide +kernel
def t164379 : CertTree := (.conflictDup 4 6 8 11)
theorem t164379_ok : checkTreeNode 12 85 13 [1,3,0,7,12,5,0,10,9,2,6] [] [] t164379 = true := by
  decide +kernel
def t164378 : CertTree := (.conflictDup 2 4 7 9)
theorem t164378_ok : checkTreeNode 12 85 13 [1,3,12,7,0,5,0,10,9,2,6] [] [] t164378 = true := by
  decide +kernel
def t164377 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164377_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,0,10,9,2,6] [12] [] t164377 = true := by
  decide +kernel
def t164376 : CertTree := (.branch false t190180 [(2,t190181),(4,t190182)])
theorem t164376_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,10,12,9,2,6] [] [] t164376 = true := by
  dsimp only [t164376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190180_ok,t190181_ok,t190182_ok]
  decide +kernel
def t164375 : CertTree := (.conflictDup 4 6 8 11)
theorem t164375_ok : checkTreeNode 12 85 13 [1,3,0,7,12,5,10,0,9,2,6] [] [] t164375 = true := by
  decide +kernel
def t164374 : CertTree := (.conflictDup 1 3 5 7)
theorem t164374_ok : checkTreeNode 12 85 13 [1,3,12,7,0,5,10,0,9,2,6] [] [] t164374 = true := by
  decide +kernel
def t164373 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164373_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,10,0,9,2,6] [12] [] t164373 = true := by
  decide +kernel
def t164372 : CertTree := (.branch false t190177 [(2,t190178),(4,t190179)])
theorem t164372_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,11,9,10,2,6] [] [] t164372 = true := by
  dsimp only [t164372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190177_ok,t190178_ok,t190179_ok]
  decide +kernel
def t164371 : CertTree := (.conflictDup 3 6 7 10)
theorem t164371_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,10,9,12,2,6] [] [] t164371 = true := by
  decide +kernel
def t164370 : CertTree := (.conflictDup 2 4 6 8)
theorem t164370_ok : checkTreeNode 12 85 13 [1,3,12,7,11,5,10,9,0,2,6] [] [] t164370 = true := by
  decide +kernel
def t164369 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164369_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,10,9,0,2,6] [12] [] t164369 = true := by
  decide +kernel
def t164368 : CertTree := (.conflictDup 6 8 8 11)
theorem t164368_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,11,9,12,2,6] [] [] t164368 = true := by
  decide +kernel
def t164367 : CertTree := (.conflictDup 0 3 5 7)
theorem t164367_ok : checkTreeNode 12 85 13 [1,3,12,7,10,5,11,9,0,2,6] [] [] t164367 = true := by
  decide +kernel
def t164366 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164366_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,11,9,0,2,6] [12] [] t164366 = true := by
  decide +kernel
def t164365 : CertTree := (.branch false t190174 [(2,t190175),(4,t190176)])
theorem t164365_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,9,11,10,2,6] [] [] t164365 = true := by
  dsimp only [t164365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190174_ok,t190175_ok,t190176_ok]
  decide +kernel
def t164364 : CertTree := (.conflictDup 5 7 8 10)
theorem t164364_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,9,10,12,2,6] [] [] t164364 = true := by
  decide +kernel
def t164363 : CertTree := (.conflictDup 2 4 6 8)
theorem t164363_ok : checkTreeNode 12 85 13 [1,3,12,7,11,5,9,10,0,2,6] [] [] t164363 = true := by
  decide +kernel
def t164362 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164362_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,9,10,0,2,6] [12] [] t164362 = true := by
  decide +kernel
def t164361 : CertTree := (.conflictDup 3 7 7 11)
theorem t164361_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,9,12,11,2,6] [] [] t164361 = true := by
  decide +kernel
def t164360 : CertTree := (.conflictDup 2 4 8 11)
theorem t164360_ok : checkTreeNode 12 85 13 [1,3,12,7,10,5,9,0,11,2,6] [] [] t164360 = true := by
  decide +kernel
def t164359 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164359_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,9,0,11,2,6] [12] [] t164359 = true := by
  decide +kernel
def t164358 : CertTree := (.conflictDup 6 8 8 11)
theorem t164358_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,9,11,12,2,6] [] [] t164358 = true := by
  decide +kernel
def t164357 : CertTree := (.conflictDup 1 3 4 6)
theorem t164357_ok : checkTreeNode 12 85 13 [1,3,12,7,10,5,9,11,0,2,6] [] [] t164357 = true := by
  decide +kernel
def t164356 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164356_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,9,11,0,2,6] [12] [] t164356 = true := by
  decide +kernel
def t164355 : CertTree := (.conflictDup 3 7 7 11)
theorem t164355_ok : checkTreeNode 12 85 13 [1,3,0,7,9,5,10,12,11,2,6] [] [] t164355 = true := by
  decide +kernel
def t164354 : CertTree := (.conflictDup 2 4 8 11)
theorem t164354_ok : checkTreeNode 12 85 13 [1,3,12,7,9,5,10,0,11,2,6] [] [] t164354 = true := by
  decide +kernel
def t164353 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164353_ok : checkTreeNode 12 85 13 [1,3,0,7,9,5,10,0,11,2,6] [12] [] t164353 = true := by
  decide +kernel
def t164308 : CertTree := (.conflictDup 4 7 7 11)
theorem t164308_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,9,7,11,2,6] [] [] t164308 = true := by
  decide +kernel
def t164307 : CertTree := (.conflictDup 0 4 7 11)
theorem t164307_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,9,7,11,2,6] [] [] t164307 = true := by
  decide +kernel
def t164306 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164306_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,9,7,11,2,6] [12] [] t164306 = true := by
  decide +kernel
def t164305 : CertTree := (.conflictDup 4 6 8 10)
theorem t164305_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,10,7,12,2,6] [] [] t164305 = true := by
  decide +kernel
def t164304 : CertTree := (.conflictDup 1 4 5 8)
theorem t164304_ok : checkTreeNode 12 85 13 [1,3,12,11,5,9,10,7,0,2,6] [] [] t164304 = true := by
  decide +kernel
def t164303 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164303_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,10,7,0,2,6] [12] [] t164303 = true := by
  decide +kernel
def t164302 : CertTree := (.conflictDup 6 8 8 11)
theorem t164302_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,12,7,11,2,6] [] [] t164302 = true := by
  decide +kernel
def t164301 : CertTree := (.conflictDup 0 4 7 11)
theorem t164301_ok : checkTreeNode 12 85 13 [1,3,12,10,5,9,0,7,11,2,6] [] [] t164301 = true := by
  decide +kernel
def t164300 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t164300_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,0,7,11,2,6] [12] [] t164300 = true := by
  decide +kernel
def t164299 : CertTree := (.conflictDup 5 7 8 11)
theorem t164299_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,11,7,12,2,6] [] [] t164299 = true := by
  decide +kernel
def t164298 : CertTree := (.conflictDup 2 5 5 8)
theorem t164298_ok : checkTreeNode 12 85 13 [1,3,12,10,5,9,11,7,0,2,6] [] [] t164298 = true := by
  decide +kernel
def t164297 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164297_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,11,7,0,2,6] [12] [] t164297 = true := by
  decide +kernel
def t164296 : CertTree := (.conflictDup 3 6 7 11)
theorem t164296_ok : checkTreeNode 12 85 13 [1,3,0,9,5,12,10,7,11,2,6] [] [] t164296 = true := by
  decide +kernel
def t164295 : CertTree := (.conflictDup 2 5 7 11)
theorem t164295_ok : checkTreeNode 12 85 13 [1,3,12,9,5,0,10,7,11,2,6] [] [] t164295 = true := by
  decide +kernel
def t164294 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164294_ok : checkTreeNode 12 85 13 [1,3,0,9,5,0,10,7,11,2,6] [12] [] t164294 = true := by
  decide +kernel
def t164293 : CertTree := (.conflictDup 3 5 8 10)
theorem t164293_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,10,7,12,2,6] [] [] t164293 = true := by
  decide +kernel
def t164292 : CertTree := (.conflictDup 2 4 5 7)
theorem t164292_ok : checkTreeNode 12 85 13 [1,3,12,9,5,11,10,7,0,2,6] [] [] t164292 = true := by
  decide +kernel
def t164291 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164291_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,10,7,0,2,6] [12] [] t164291 = true := by
  decide +kernel
def t164290 : CertTree := (.conflictDup 6 8 8 11)
theorem t164290_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,12,7,11,2,6] [] [] t164290 = true := by
  decide +kernel
def t164289 : CertTree := (.conflictDup 2 5 7 11)
theorem t164289_ok : checkTreeNode 12 85 13 [1,3,12,9,5,10,0,7,11,2,6] [] [] t164289 = true := by
  decide +kernel
def t164288 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t164288_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,0,7,11,2,6] [12] [] t164288 = true := by
  decide +kernel
def t164287 : CertTree := (.conflictDup 3 5 8 10)
theorem t164287_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,11,7,12,2,6] [] [] t164287 = true := by
  decide +kernel
def t164286 : CertTree := (.conflictDup 2 4 5 7)
theorem t164286_ok : checkTreeNode 12 85 13 [1,3,12,9,5,10,11,7,0,2,6] [] [] t164286 = true := by
  decide +kernel
def t164285 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164285_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,11,7,0,2,6] [12] [] t164285 = true := by
  decide +kernel
def t164284 : CertTree := (.advance 0 3 t190162)
theorem t164284_ok : checkTreeNode 12 85 13 [1,3,9,0,5,11,10,7,0,2,6] [] [] t164284 = true := by
  dsimp only [t164284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190162_ok]
  decide +kernel
def t164283 : CertTree := (.advance 0 3 t190161)
theorem t164283_ok : checkTreeNode 12 85 13 [1,3,9,0,5,10,11,7,0,2,6] [] [] t164283 = true := by
  dsimp only [t164283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190161_ok]
  decide +kernel
def t164282 : CertTree := (.branch false t190158 [(2,t190159),(5,t190160)])
theorem t164282_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,7,12,9,2,6] [] [] t164282 = true := by
  dsimp only [t164282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190158_ok,t190159_ok,t190160_ok]
  decide +kernel
def t164281 : CertTree := (.conflictDup 4 6 8 11)
theorem t164281_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,7,0,9,2,6] [] [] t164281 = true := by
  decide +kernel
def t164280 : CertTree := (.conflictDup 1 3 3 5)
theorem t164280_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,7,0,9,2,6] [] [] t164280 = true := by
  decide +kernel
def t164279 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164279_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,7,0,9,2,6] [12] [] t164279 = true := by
  decide +kernel
def t164278 : CertTree := (.conflictDup 5 7 8 11)
theorem t164278_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,7,9,11,2,6] [] [] t164278 = true := by
  decide +kernel
def t164277 : CertTree := (.conflictDup 2 4 7 10)
theorem t164277_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,7,9,11,2,6] [] [] t164277 = true := by
  decide +kernel
def t164276 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164276_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,7,9,11,2,6] [12] [] t164276 = true := by
  decide +kernel
def t164275 : CertTree := (.conflictDup 6 8 8 11)
theorem t164275_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,7,12,11,2,6] [] [] t164275 = true := by
  decide +kernel
def t164274 : CertTree := (.conflictDup 0 3 5 7)
theorem t164274_ok : checkTreeNode 12 85 13 [1,3,12,10,5,9,7,0,11,2,6] [] [] t164274 = true := by
  decide +kernel
def t164273 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164273_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,7,0,11,2,6] [12] [] t164273 = true := by
  decide +kernel
def t164272 : CertTree := (.conflictDup 4 6 8 10)
theorem t164272_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,7,11,12,2,6] [] [] t164272 = true := by
  decide +kernel
def t164271 : CertTree := (.conflictDup 2 5 5 8)
theorem t164271_ok : checkTreeNode 12 85 13 [1,3,12,10,5,9,7,11,0,2,6] [] [] t164271 = true := by
  decide +kernel
def t164270 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164270_ok : checkTreeNode 12 85 13 [1,3,0,10,5,9,7,11,0,2,6] [12] [] t164270 = true := by
  decide +kernel
def t164269 : CertTree := (.conflictDup 5 7 8 11)
theorem t164269_ok : checkTreeNode 12 85 13 [1,3,0,9,5,12,7,10,11,2,6] [] [] t164269 = true := by
  decide +kernel
def t164268 : CertTree := (.conflictDup 1 5 7 11)
theorem t164268_ok : checkTreeNode 12 85 13 [1,3,12,9,5,0,7,10,11,2,6] [] [] t164268 = true := by
  decide +kernel
def t164267 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164267_ok : checkTreeNode 12 85 13 [1,3,0,9,5,0,7,10,11,2,6] [12] [] t164267 = true := by
  decide +kernel
def t164266 : CertTree := (.conflictDup 3 5 8 10)
theorem t164266_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,7,10,12,2,6] [] [] t164266 = true := by
  decide +kernel
def t164265 : CertTree := (.conflictDup 0 3 4 6)
theorem t164265_ok : checkTreeNode 12 85 13 [1,3,12,9,5,11,7,10,0,2,6] [] [] t164265 = true := by
  decide +kernel
def t164264 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164264_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,7,10,0,2,6] [12] [] t164264 = true := by
  decide +kernel
def t164263 : CertTree := (.conflictDup 6 8 8 11)
theorem t164263_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,7,12,11,2,6] [] [] t164263 = true := by
  decide +kernel
def t164262 : CertTree := (.conflictDup 1 3 4 6)
theorem t164262_ok : checkTreeNode 12 85 13 [1,3,12,9,5,10,7,0,11,2,6] [] [] t164262 = true := by
  decide +kernel
def t164261 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164261_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,7,0,11,2,6] [12] [] t164261 = true := by
  decide +kernel
def t164260 : CertTree := (.conflictDup 3 5 8 10)
theorem t164260_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,7,11,12,2,6] [] [] t164260 = true := by
  decide +kernel
def t164259 : CertTree := (.conflictDup 1 3 4 6)
theorem t164259_ok : checkTreeNode 12 85 13 [1,3,12,9,5,10,7,11,0,2,6] [] [] t164259 = true := by
  decide +kernel
def t164258 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164258_ok : checkTreeNode 12 85 13 [1,3,0,9,5,10,7,11,0,2,6] [12] [] t164258 = true := by
  decide +kernel
def t127159 : CertTree := (.branch false t164377 [(2,t164378),(4,t164379),(6,t164380)])
theorem t127159_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,0,10,9,2,6] [] [] t127159 = true := by
  dsimp only [t127159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164377_ok,t164378_ok,t164379_ok,t164380_ok]
  decide +kernel
def t127158 : CertTree := (.branch false t164373 [(2,t164374),(4,t164375),(7,t164376)])
theorem t127158_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,10,0,9,2,6] [] [] t127158 = true := by
  dsimp only [t127158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164373_ok,t164374_ok,t164375_ok,t164376_ok]
  decide +kernel
def t127157 : CertTree := (.advance 8 10 t164372)
theorem t127157_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,11,9,10,2,6] [] [] t127157 = true := by
  dsimp only [t127157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164372_ok]
  decide +kernel
def t127156 : CertTree := (.conflictDup 3 5 8 11)
theorem t127156_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,0,9,10,2,6] [] [] t127156 = true := by
  decide +kernel
def t127155 : CertTree := (.conflictDup 2 4 8 11)
theorem t127155_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,0,9,10,2,6] [] [] t127155 = true := by
  decide +kernel
def t127154 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127154_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,0,9,10,2,6] [11] [] t127154 = true := by
  decide +kernel
def t127153 : CertTree := (.conflictDup 6 8 8 11)
theorem t127153_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,10,9,11,2,6] [] [] t127153 = true := by
  decide +kernel
def t127152 : CertTree := (.branch false t164369 [(2,t164370),(8,t164371)])
theorem t127152_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,10,9,0,2,6] [] [] t127152 = true := by
  dsimp only [t127152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164369_ok,t164370_ok,t164371_ok]
  decide +kernel
def t127151 : CertTree := (.conflictDup 0 3 5 7)
theorem t127151_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,10,9,0,2,6] [] [] t127151 = true := by
  decide +kernel
def t127150 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127150_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,10,9,0,2,6] [11] [] t127150 = true := by
  decide +kernel
def t127149 : CertTree := (.conflictDup 3 6 7 10)
theorem t127149_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,0,9,11,2,6] [] [] t127149 = true := by
  decide +kernel
def t127148 : CertTree := (.branch false t164366 [(2,t164367),(8,t164368)])
theorem t127148_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,11,9,0,2,6] [] [] t127148 = true := by
  dsimp only [t127148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164366_ok,t164367_ok,t164368_ok]
  decide +kernel
def t127147 : CertTree := (.conflictDup 0 3 4 6)
theorem t127147_ok : checkTreeNode 12 85 12 [1,3,11,7,10,5,0,9,0,2,6] [] [] t127147 = true := by
  decide +kernel
def t127146 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127146_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,0,9,0,2,6] [11] [] t127146 = true := by
  decide +kernel
def t127145 : CertTree := (.advance 8 10 t164365)
theorem t127145_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,11,10,2,6] [] [] t127145 = true := by
  dsimp only [t127145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164365_ok]
  decide +kernel
def t127144 : CertTree := (.conflictDup 3 5 8 11)
theorem t127144_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,9,0,10,2,6] [] [] t127144 = true := by
  decide +kernel
def t127143 : CertTree := (.conflictDup 2 4 8 11)
theorem t127143_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,9,0,10,2,6] [] [] t127143 = true := by
  decide +kernel
def t127142 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t127142_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,0,10,2,6] [11] [] t127142 = true := by
  decide +kernel
def t127141 : CertTree := (.conflictDup 6 8 8 11)
theorem t127141_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,10,11,2,6] [] [] t127141 = true := by
  decide +kernel
def t127140 : CertTree := (.branch false t164362 [(2,t164363),(8,t164364)])
theorem t127140_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,9,10,0,2,6] [] [] t127140 = true := by
  dsimp only [t127140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164362_ok,t164363_ok,t164364_ok]
  decide +kernel
def t127139 : CertTree := (.conflictDup 1 3 5 7)
theorem t127139_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,9,10,0,2,6] [] [] t127139 = true := by
  decide +kernel
def t127138 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127138_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,10,0,2,6] [11] [] t127138 = true := by
  decide +kernel
def t127137 : CertTree := (.branch false t164359 [(2,t164360),(7,t164361)])
theorem t127137_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,9,0,11,2,6] [] [] t127137 = true := by
  dsimp only [t127137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164359_ok,t164360_ok,t164361_ok]
  decide +kernel
def t127136 : CertTree := (.branch false t164356 [(2,t164357),(8,t164358)])
theorem t127136_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,9,11,0,2,6] [] [] t127136 = true := by
  dsimp only [t127136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164356_ok,t164357_ok,t164358_ok]
  decide +kernel
def t127135 : CertTree := (.conflictDup 1 3 5 7)
theorem t127135_ok : checkTreeNode 12 85 12 [1,3,11,7,10,5,9,0,0,2,6] [] [] t127135 = true := by
  decide +kernel
def t127134 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127134_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,9,0,0,2,6] [11] [] t127134 = true := by
  decide +kernel
def t127133 : CertTree := (.conflictDup 3 6 7 9)
theorem t127133_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,0,11,10,2,6] [] [] t127133 = true := by
  decide +kernel
def t127132 : CertTree := (.conflictDup 3 5 5 7)
theorem t127132_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,11,0,10,2,6] [] [] t127132 = true := by
  decide +kernel
def t127131 : CertTree := (.conflictDup 2 4 8 11)
theorem t127131_ok : checkTreeNode 12 85 12 [1,3,11,7,9,5,0,0,10,2,6] [] [] t127131 = true := by
  decide +kernel
def t127130 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t127130_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,0,0,10,2,6] [11] [] t127130 = true := by
  decide +kernel
def t127129 : CertTree := (.conflictDup 3 6 7 9)
theorem t127129_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,0,10,11,2,6] [] [] t127129 = true := by
  decide +kernel
def t127128 : CertTree := (.conflictDup 3 6 6 8)
theorem t127128_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,11,10,0,2,6] [] [] t127128 = true := by
  decide +kernel
def t127127 : CertTree := (.conflictDup 1 3 4 6)
theorem t127127_ok : checkTreeNode 12 85 12 [1,3,11,7,9,5,0,10,0,2,6] [] [] t127127 = true := by
  decide +kernel
def t127126 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127126_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,0,10,0,2,6] [11] [] t127126 = true := by
  decide +kernel
def t127125 : CertTree := (.branch false t164353 [(2,t164354),(7,t164355)])
theorem t127125_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,10,0,11,2,6] [] [] t127125 = true := by
  dsimp only [t127125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164353_ok,t164354_ok,t164355_ok]
  decide +kernel
def t127124 : CertTree := (.conflictDup 3 6 6 8)
theorem t127124_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,10,11,0,2,6] [] [] t127124 = true := by
  decide +kernel
def t127123 : CertTree := (.conflictDup 0 3 5 7)
theorem t127123_ok : checkTreeNode 12 85 12 [1,3,11,7,9,5,10,0,0,2,6] [] [] t127123 = true := by
  decide +kernel
def t127122 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127122_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,10,0,0,2,6] [11] [] t127122 = true := by
  decide +kernel
def t127058 : CertTree := (.conflictDup 5 7 8 11)
theorem t127058_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,9,7,11,2,6] [] [] t127058 = true := by
  decide +kernel
def t127057 : CertTree := (.conflictDup 3 5 6 8)
theorem t127057_ok : checkTreeNode 12 85 12 [1,3,0,11,5,10,9,7,0,2,6] [] [] t127057 = true := by
  decide +kernel
def t127056 : CertTree := (.conflictDup 0 3 4 6)
theorem t127056_ok : checkTreeNode 12 85 12 [1,3,11,0,5,10,9,7,0,2,6] [] [] t127056 = true := by
  decide +kernel
def t127055 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127055_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,9,7,0,2,6] [11] [] t127055 = true := by
  decide +kernel
def t127054 : CertTree := (.branch false t164306 [(2,t164307),(5,t164308)])
theorem t127054_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,9,7,11,2,6] [] [] t127054 = true := by
  dsimp only [t127054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164306_ok,t164307_ok,t164308_ok]
  decide +kernel
def t127053 : CertTree := (.conflictDup 4 6 6 8)
theorem t127053_ok : checkTreeNode 12 85 12 [1,3,0,10,5,11,9,7,0,2,6] [] [] t127053 = true := by
  decide +kernel
def t127052 : CertTree := (.conflictDup 0 3 3 5)
theorem t127052_ok : checkTreeNode 12 85 12 [1,3,11,10,5,0,9,7,0,2,6] [] [] t127052 = true := by
  decide +kernel
def t127051 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127051_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,9,7,0,2,6] [11] [] t127051 = true := by
  decide +kernel
def t127050 : CertTree := (.conflictDup 1 3 8 10)
theorem t127050_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,9,7,11,2,6] [] [] t127050 = true := by
  decide +kernel
def t127049 : CertTree := (.conflictDup 4 6 6 8)
theorem t127049_ok : checkTreeNode 12 85 12 [1,3,10,0,5,11,9,7,0,2,6] [] [] t127049 = true := by
  decide +kernel
def t127048 : CertTree := (.conflictDup 3 5 6 8)
theorem t127048_ok : checkTreeNode 12 85 12 [1,3,10,11,5,0,9,7,0,2,6] [] [] t127048 = true := by
  decide +kernel
def t127047 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127047_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,9,7,0,2,6] [11] [] t127047 = true := by
  decide +kernel
def t127046 : CertTree := (.conflictDup 5 7 8 11)
theorem t127046_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,10,7,11,2,6] [] [] t127046 = true := by
  decide +kernel
def t127045 : CertTree := (.branch false t164303 [(2,t164304),(8,t164305)])
theorem t127045_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,10,7,0,2,6] [] [] t127045 = true := by
  dsimp only [t127045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164303_ok,t164304_ok,t164305_ok]
  decide +kernel
def t127044 : CertTree := (.conflictDup 1 3 4 6)
theorem t127044_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,10,7,0,2,6] [] [] t127044 = true := by
  decide +kernel
def t127043 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127043_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,10,7,0,2,6] [11] [] t127043 = true := by
  decide +kernel
def t127042 : CertTree := (.branch false t164300 [(2,t164301),(6,t164302)])
theorem t127042_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,0,7,11,2,6] [] [] t127042 = true := by
  dsimp only [t127042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164300_ok,t164301_ok,t164302_ok]
  decide +kernel
def t127041 : CertTree := (.branch false t164297 [(2,t164298),(8,t164299)])
theorem t127041_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,11,7,0,2,6] [] [] t127041 = true := by
  dsimp only [t127041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164297_ok,t164298_ok,t164299_ok]
  decide +kernel
def t127040 : CertTree := (.conflictDup 1 3 4 6)
theorem t127040_ok : checkTreeNode 12 85 12 [1,3,11,10,5,9,0,7,0,2,6] [] [] t127040 = true := by
  decide +kernel
def t127039 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127039_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,0,7,0,2,6] [11] [] t127039 = true := by
  decide +kernel
def t127038 : CertTree := (.conflictDup 6 8 8 11)
theorem t127038_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,11,7,10,2,6] [] [] t127038 = true := by
  decide +kernel
def t127037 : CertTree := (.conflictDup 3 6 7 11)
theorem t127037_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,0,7,10,2,6] [] [] t127037 = true := by
  decide +kernel
def t127036 : CertTree := (.conflictDup 2 5 7 11)
theorem t127036_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,0,7,10,2,6] [] [] t127036 = true := by
  decide +kernel
def t127035 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t127035_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,0,7,10,2,6] [11] [] t127035 = true := by
  decide +kernel
def t127034 : CertTree := (.branch false t164294 [(2,t164295),(5,t164296)])
theorem t127034_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,10,7,11,2,6] [] [] t127034 = true := by
  dsimp only [t127034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164294_ok,t164295_ok,t164296_ok]
  decide +kernel
def t127033 : CertTree := (.branch false t164291 [(2,t164292),(8,t164293)])
theorem t127033_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,10,7,0,2,6] [] [] t127033 = true := by
  dsimp only [t127033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164291_ok,t164292_ok,t164293_ok]
  decide +kernel
def t127032 : CertTree := (.conflictDup 1 3 3 5)
theorem t127032_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,10,7,0,2,6] [] [] t127032 = true := by
  decide +kernel
def t127031 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127031_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,10,7,0,2,6] [11] [] t127031 = true := by
  decide +kernel
def t127030 : CertTree := (.branch false t164288 [(2,t164289),(6,t164290)])
theorem t127030_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,0,7,11,2,6] [] [] t127030 = true := by
  dsimp only [t127030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164288_ok,t164289_ok,t164290_ok]
  decide +kernel
def t127029 : CertTree := (.branch false t164285 [(2,t164286),(8,t164287)])
theorem t127029_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,11,7,0,2,6] [] [] t127029 = true := by
  dsimp only [t127029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164285_ok,t164286_ok,t164287_ok]
  decide +kernel
def t127028 : CertTree := (.conflictDup 0 3 4 6)
theorem t127028_ok : checkTreeNode 12 85 12 [1,3,11,9,5,10,0,7,0,2,6] [] [] t127028 = true := by
  decide +kernel
def t127027 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127027_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,0,7,0,2,6] [11] [] t127027 = true := by
  decide +kernel
def t127026 : CertTree := (.conflictDup 0 3 8 10)
theorem t127026_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,10,7,11,2,6] [] [] t127026 = true := by
  decide +kernel
def t127025 : CertTree := (.advance 1 3 t164284)
theorem t127025_ok : checkTreeNode 12 85 12 [1,3,9,0,5,11,10,7,0,2,6] [] [] t127025 = true := by
  dsimp only [t127025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164284_ok]
  decide +kernel
def t127024 : CertTree := (.dual 5 [(1,p 0x2e52503c73143188)] [])
theorem t127024_ok : checkTreeNode 12 85 12 [1,3,9,11,5,0,10,7,0,2,6] [] [] t127024 = true := by
  decide +kernel
def t127023 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127023_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,10,7,0,2,6] [11] [] t127023 = true := by
  decide +kernel
def t127022 : CertTree := (.conflictDup 0 3 8 10)
theorem t127022_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,0,7,11,2,6] [] [] t127022 = true := by
  decide +kernel
def t127021 : CertTree := (.advance 1 3 t164283)
theorem t127021_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,11,7,0,2,6] [] [] t127021 = true := by
  dsimp only [t127021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164283_ok]
  decide +kernel
def t127020 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t127020_ok : checkTreeNode 12 85 12 [1,3,9,11,5,10,0,7,0,2,6] [] [] t127020 = true := by
  decide +kernel
def t127019 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127019_ok : checkTreeNode 12 85 12 [1,3,9,0,5,10,0,7,0,2,6] [11] [] t127019 = true := by
  decide +kernel
def t127018 : CertTree := (.branch false t164279 [(2,t164280),(5,t164281),(7,t164282)])
theorem t127018_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,7,0,9,2,6] [] [] t127018 = true := by
  dsimp only [t127018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164279_ok,t164280_ok,t164281_ok,t164282_ok]
  decide +kernel
def t127017 : CertTree := (.conflictDup 5 7 8 11)
theorem t127017_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,7,9,10,2,6] [] [] t127017 = true := by
  decide +kernel
def t127016 : CertTree := (.conflictDup 3 5 6 8)
theorem t127016_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,7,9,10,2,6] [] [] t127016 = true := by
  decide +kernel
def t127015 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t127015_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,7,9,10,2,6] [] [] t127015 = true := by
  decide +kernel
def t127014 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t127014_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,7,9,10,2,6] [11] [] t127014 = true := by
  decide +kernel
def t127013 : CertTree := (.conflictDup 4 7 7 10)
theorem t127013_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,7,9,11,2,6] [] [] t127013 = true := by
  decide +kernel
def t127012 : CertTree := (.conflictDup 3 5 6 8)
theorem t127012_ok : checkTreeNode 12 85 12 [1,3,0,11,5,10,7,9,0,2,6] [] [] t127012 = true := by
  decide +kernel
def t127011 : CertTree := (.conflictDup 0 3 4 6)
theorem t127011_ok : checkTreeNode 12 85 12 [1,3,11,0,5,10,7,9,0,2,6] [] [] t127011 = true := by
  decide +kernel
def t127010 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127010_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,7,9,0,2,6] [11] [] t127010 = true := by
  decide +kernel
def t127009 : CertTree := (.branch false t164276 [(2,t164277),(5,t164278)])
theorem t127009_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,7,9,11,2,6] [] [] t127009 = true := by
  dsimp only [t127009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164276_ok,t164277_ok,t164278_ok]
  decide +kernel
def t127008 : CertTree := (.conflictDup 4 6 6 8)
theorem t127008_ok : checkTreeNode 12 85 12 [1,3,0,10,5,11,7,9,0,2,6] [] [] t127008 = true := by
  decide +kernel
def t127007 : CertTree := (.conflictDup 0 3 3 5)
theorem t127007_ok : checkTreeNode 12 85 12 [1,3,11,10,5,0,7,9,0,2,6] [] [] t127007 = true := by
  decide +kernel
def t127006 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127006_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,7,9,0,2,6] [11] [] t127006 = true := by
  decide +kernel
def t127005 : CertTree := (.conflictDup 1 3 8 10)
theorem t127005_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,7,9,11,2,6] [] [] t127005 = true := by
  decide +kernel
def t127004 : CertTree := (.conflictDup 4 6 6 8)
theorem t127004_ok : checkTreeNode 12 85 12 [1,3,10,0,5,11,7,9,0,2,6] [] [] t127004 = true := by
  decide +kernel
def t127003 : CertTree := (.conflictDup 3 5 6 8)
theorem t127003_ok : checkTreeNode 12 85 12 [1,3,10,11,5,0,7,9,0,2,6] [] [] t127003 = true := by
  decide +kernel
def t127002 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127002_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,7,9,0,2,6] [11] [] t127002 = true := by
  decide +kernel
def t127001 : CertTree := (.conflictDup 6 8 8 11)
theorem t127001_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,7,11,10,2,6] [] [] t127001 = true := by
  decide +kernel
def t127000 : CertTree := (.conflictDup 3 5 5 7)
theorem t127000_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,7,0,10,2,6] [] [] t127000 = true := by
  decide +kernel
def t126999 : CertTree := (.conflictDup 1 3 4 6)
theorem t126999_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,7,0,10,2,6] [] [] t126999 = true := by
  decide +kernel
def t126998 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t126998_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,7,0,10,2,6] [11] [] t126998 = true := by
  decide +kernel
def t126997 : CertTree := (.conflictDup 4 7 7 9)
theorem t126997_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,7,10,11,2,6] [] [] t126997 = true := by
  decide +kernel
def t126996 : CertTree := (.conflictDup 3 5 5 7)
theorem t126996_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,7,10,0,2,6] [] [] t126996 = true := by
  decide +kernel
def t126995 : CertTree := (.conflictDup 1 3 4 6)
theorem t126995_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,7,10,0,2,6] [] [] t126995 = true := by
  decide +kernel
def t126994 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126994_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,7,10,0,2,6] [11] [] t126994 = true := by
  decide +kernel
def t126993 : CertTree := (.branch false t164273 [(2,t164274),(7,t164275)])
theorem t126993_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,7,0,11,2,6] [] [] t126993 = true := by
  dsimp only [t126993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164273_ok,t164274_ok,t164275_ok]
  decide +kernel
def t126992 : CertTree := (.branch false t164270 [(2,t164271),(8,t164272)])
theorem t126992_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,7,11,0,2,6] [] [] t126992 = true := by
  dsimp only [t126992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164270_ok,t164271_ok,t164272_ok]
  decide +kernel
def t126991 : CertTree := (.conflictDup 2 4 4 7)
theorem t126991_ok : checkTreeNode 12 85 12 [1,3,11,10,5,9,7,0,0,2,6] [] [] t126991 = true := by
  decide +kernel
def t126990 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126990_ok : checkTreeNode 12 85 12 [1,3,0,10,5,9,7,0,0,2,6] [11] [] t126990 = true := by
  decide +kernel
def t126989 : CertTree := (.conflictDup 6 8 8 11)
theorem t126989_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,11,10,2,6] [] [] t126989 = true := by
  decide +kernel
def t126988 : CertTree := (.conflictDup 5 7 8 11)
theorem t126988_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,7,0,10,2,6] [] [] t126988 = true := by
  decide +kernel
def t126987 : CertTree := (.conflictDup 1 3 3 5)
theorem t126987_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,7,0,10,2,6] [] [] t126987 = true := by
  decide +kernel
def t126986 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126986_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,0,10,2,6] [11] [] t126986 = true := by
  decide +kernel
def t126985 : CertTree := (.branch false t164267 [(2,t164268),(5,t164269)])
theorem t126985_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,10,11,2,6] [] [] t126985 = true := by
  dsimp only [t126985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164267_ok,t164268_ok,t164269_ok]
  decide +kernel
def t126984 : CertTree := (.branch false t164264 [(2,t164265),(8,t164266)])
theorem t126984_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,7,10,0,2,6] [] [] t126984 = true := by
  dsimp only [t126984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164264_ok,t164265_ok,t164266_ok]
  decide +kernel
def t126983 : CertTree := (.conflictDup 1 3 3 5)
theorem t126983_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,7,10,0,2,6] [] [] t126983 = true := by
  decide +kernel
def t126982 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126982_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,7,10,0,2,6] [11] [] t126982 = true := by
  decide +kernel
def t126981 : CertTree := (.branch false t164261 [(2,t164262),(7,t164263)])
theorem t126981_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,7,0,11,2,6] [] [] t126981 = true := by
  dsimp only [t126981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164261_ok,t164262_ok,t164263_ok]
  decide +kernel
def t126980 : CertTree := (.branch false t164258 [(2,t164259),(8,t164260)])
theorem t126980_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,7,11,0,2,6] [] [] t126980 = true := by
  dsimp only [t126980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164258_ok,t164259_ok,t164260_ok]
  decide +kernel
def t126979 : CertTree := (.conflictDup 0 3 4 6)
theorem t126979_ok : checkTreeNode 12 85 12 [1,3,11,9,5,10,7,0,0,2,6] [] [] t126979 = true := by
  decide +kernel
def t126978 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126978_ok : checkTreeNode 12 85 12 [1,3,0,9,5,10,7,0,0,2,6] [11] [] t126978 = true := by
  decide +kernel
def t126977 : CertTree := (.conflictDup 0 3 8 10)
theorem t126977_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,7,10,11,2,6] [] [] t126977 = true := by
  decide +kernel
def t126976 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t126976_ok : checkTreeNode 12 85 12 [1,3,9,0,5,11,7,10,0,2,6] [] [] t126976 = true := by
  decide +kernel
def t126975 : CertTree := (.dual 5 [(1,p 0x2e52503c73143188)] [])
theorem t126975_ok : checkTreeNode 12 85 12 [1,3,9,11,5,0,7,10,0,2,6] [] [] t126975 = true := by
  decide +kernel
def t126974 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t126974_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,7,10,0,2,6] [11] [] t126974 = true := by
  decide +kernel
def t90208 : CertTree := (.advance 8 10 t127159)
theorem t90208_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,10,9,2,6] [] [] t90208 = true := by
  dsimp only [t90208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127159_ok]
  decide +kernel
def t90207 : CertTree := (.advance 8 10 t127158)
theorem t90207_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,10,0,9,2,6] [] [] t90207 = true := by
  dsimp only [t90207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127158_ok]
  decide +kernel
def t90206 : CertTree := (.conflictDup 3 5 8 11)
theorem t90206_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,0,0,9,2,6] [] [] t90206 = true := by
  decide +kernel
def t90205 : CertTree := (.conflictDup 2 4 8 11)
theorem t90205_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,0,0,9,2,6] [] [] t90205 = true := by
  decide +kernel
def t90204 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t90204_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,0,9,2,6] [10] [] t90204 = true := by
  decide +kernel
def t90203 : CertTree := (.branch false t127154 [(2,t127155),(4,t127156),(6,t127157)])
theorem t90203_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,9,10,2,6] [] [] t90203 = true := by
  dsimp only [t90203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127154_ok,t127155_ok,t127156_ok,t127157_ok]
  decide +kernel
def t90202 : CertTree := (.branch false t127150 [(2,t127151),(4,t127152),(8,t127153)])
theorem t90202_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,10,9,0,2,6] [] [] t90202 = true := by
  dsimp only [t90202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127150_ok,t127151_ok,t127152_ok,t127153_ok]
  decide +kernel
def t90201 : CertTree := (.branch false t127146 [(2,t127147),(6,t127148),(8,t127149)])
theorem t90201_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,0,9,0,2,6] [] [] t90201 = true := by
  dsimp only [t90201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127146_ok,t127147_ok,t127148_ok,t127149_ok]
  decide +kernel
def t90200 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t90200_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,0,9,0,2,6] [] [] t90200 = true := by
  decide +kernel
def t90199 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90199_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,9,0,2,6] [10] [] t90199 = true := by
  decide +kernel
def t90198 : CertTree := (.branch false t127142 [(2,t127143),(4,t127144),(7,t127145)])
theorem t90198_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,9,0,10,2,6] [] [] t90198 = true := by
  dsimp only [t90198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127142_ok,t127143_ok,t127144_ok,t127145_ok]
  decide +kernel
def t90197 : CertTree := (.branch false t127138 [(2,t127139),(4,t127140),(8,t127141)])
theorem t90197_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,9,10,0,2,6] [] [] t90197 = true := by
  dsimp only [t90197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127138_ok,t127139_ok,t127140_ok,t127141_ok]
  decide +kernel
def t90196 : CertTree := (.branch false t127134 [(2,t127135),(7,t127136),(8,t127137)])
theorem t90196_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,9,0,0,2,6] [] [] t90196 = true := by
  dsimp only [t90196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127134_ok,t127135_ok,t127136_ok,t127137_ok]
  decide +kernel
def t90195 : CertTree := (.conflictDup 0 3 5 7)
theorem t90195_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,9,0,0,2,6] [] [] t90195 = true := by
  decide +kernel
def t90194 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90194_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,9,0,0,2,6] [10] [] t90194 = true := by
  decide +kernel
def t90193 : CertTree := (.branch false t127130 [(2,t127131),(6,t127132),(7,t127133)])
theorem t90193_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,0,0,10,2,6] [] [] t90193 = true := by
  dsimp only [t90193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127130_ok,t127131_ok,t127132_ok,t127133_ok]
  decide +kernel
def t90192 : CertTree := (.branch false t127126 [(2,t127127),(6,t127128),(8,t127129)])
theorem t90192_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,0,10,0,2,6] [] [] t90192 = true := by
  dsimp only [t90192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127126_ok,t127127_ok,t127128_ok,t127129_ok]
  decide +kernel
def t90191 : CertTree := (.branch false t127122 [(2,t127123),(7,t127124),(8,t127125)])
theorem t90191_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,10,0,0,2,6] [] [] t90191 = true := by
  dsimp only [t90191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127122_ok,t127123_ok,t127124_ok,t127125_ok]
  decide +kernel
def t90190 : CertTree := (.conflictDup 0 3 4 6)
theorem t90190_ok : checkTreeNode 12 85 11 [1,3,10,7,9,5,0,0,0,2,6] [] [] t90190 = true := by
  decide +kernel
def t90189 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90189_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,0,0,0,2,6] [10] [] t90189 = true := by
  decide +kernel
def t90142 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t90142_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,9,7,10,2,6] [] [] t90142 = true := by
  decide +kernel
def t90141 : CertTree := (.branch false t127055 [(2,t127056),(3,t127057),(8,t127058)])
theorem t90141_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,9,7,0,2,6] [] [] t90141 = true := by
  dsimp only [t90141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127055_ok,t127056_ok,t127057_ok,t127058_ok]
  decide +kernel
def t90140 : CertTree := (.branch false t127051 [(2,t127052),(5,t127053),(8,t127054)])
theorem t90140_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,9,7,0,2,6] [] [] t90140 = true := by
  dsimp only [t90140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127051_ok,t127052_ok,t127053_ok,t127054_ok]
  decide +kernel
def t90139 : CertTree := (.branch false t127047 [(3,t127048),(5,t127049),(8,t127050)])
theorem t90139_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,9,7,0,2,6] [] [] t90139 = true := by
  dsimp only [t90139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127047_ok,t127048_ok,t127049_ok,t127050_ok]
  decide +kernel
def t90138 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90138_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,9,7,0,2,6] [10] [] t90138 = true := by
  decide +kernel
def t90137 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t90137_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,0,7,10,2,6] [] [] t90137 = true := by
  decide +kernel
def t90136 : CertTree := (.branch false t127043 [(2,t127044),(3,t127045),(8,t127046)])
theorem t90136_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,10,7,0,2,6] [] [] t90136 = true := by
  dsimp only [t90136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127043_ok,t127044_ok,t127045_ok,t127046_ok]
  decide +kernel
def t90135 : CertTree := (.branch false t127039 [(2,t127040),(6,t127041),(8,t127042)])
theorem t90135_ok : checkTreeNode 12 85 11 [1,3,0,10,5,9,0,7,0,2,6] [] [] t90135 = true := by
  dsimp only [t90135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127039_ok,t127040_ok,t127041_ok,t127042_ok]
  decide +kernel
def t90134 : CertTree := (.conflictDup 0 3 4 6)
theorem t90134_ok : checkTreeNode 12 85 11 [1,3,10,0,5,9,0,7,0,2,6] [] [] t90134 = true := by
  decide +kernel
def t90133 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90133_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,0,7,0,2,6] [10] [] t90133 = true := by
  decide +kernel
def t90132 : CertTree := (.branch false t127035 [(2,t127036),(5,t127037),(6,t127038)])
theorem t90132_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,0,7,10,2,6] [] [] t90132 = true := by
  dsimp only [t90132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127035_ok,t127036_ok,t127037_ok,t127038_ok]
  decide +kernel
def t90131 : CertTree := (.branch false t127031 [(2,t127032),(5,t127033),(8,t127034)])
theorem t90131_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,10,7,0,2,6] [] [] t90131 = true := by
  dsimp only [t90131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127031_ok,t127032_ok,t127033_ok,t127034_ok]
  decide +kernel
def t90130 : CertTree := (.branch false t127027 [(2,t127028),(6,t127029),(8,t127030)])
theorem t90130_ok : checkTreeNode 12 85 11 [1,3,0,9,5,10,0,7,0,2,6] [] [] t90130 = true := by
  dsimp only [t90130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127027_ok,t127028_ok,t127029_ok,t127030_ok]
  decide +kernel
def t90129 : CertTree := (.conflictDup 0 3 3 5)
theorem t90129_ok : checkTreeNode 12 85 11 [1,3,10,9,5,0,0,7,0,2,6] [] [] t90129 = true := by
  decide +kernel
def t90128 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90128_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,0,7,0,2,6] [10] [] t90128 = true := by
  decide +kernel
def t90127 : CertTree := (.conflictDup 1 3 8 10)
theorem t90127_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,0,7,10,2,6] [] [] t90127 = true := by
  decide +kernel
def t90126 : CertTree := (.branch false t127023 [(3,t127024),(5,t127025),(8,t127026)])
theorem t90126_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,10,7,0,2,6] [] [] t90126 = true := by
  dsimp only [t90126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127023_ok,t127024_ok,t127025_ok,t127026_ok]
  decide +kernel
def t90125 : CertTree := (.branch false t127019 [(3,t127020),(6,t127021),(8,t127022)])
theorem t90125_ok : checkTreeNode 12 85 11 [1,3,9,0,5,10,0,7,0,2,6] [] [] t90125 = true := by
  dsimp only [t90125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127019_ok,t127020_ok,t127021_ok,t127022_ok]
  decide +kernel
def t90124 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t90124_ok : checkTreeNode 12 85 11 [1,3,9,10,5,0,0,7,0,2,6] [] [] t90124 = true := by
  decide +kernel
def t90123 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t90123_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,0,7,0,2,6] [10] [] t90123 = true := by
  decide +kernel
def t90122 : CertTree := (.conflictDup 6 8 8 11)
theorem t90122_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,10,9,2,6] [] [] t90122 = true := by
  decide +kernel
def t90121 : CertTree := (.conflictDup 5 7 8 11)
theorem t90121_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,7,0,9,2,6] [] [] t90121 = true := by
  decide +kernel
def t90120 : CertTree := (.advance 8 10 t127018)
theorem t90120_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,7,0,9,2,6] [] [] t90120 = true := by
  dsimp only [t90120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127018_ok]
  decide +kernel
def t90119 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t90119_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,7,0,9,2,6] [] [] t90119 = true := by
  decide +kernel
def t90118 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t90118_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,0,9,2,6] [10] [] t90118 = true := by
  decide +kernel
def t90117 : CertTree := (.branch false t127014 [(2,t127015),(3,t127016),(5,t127017)])
theorem t90117_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,9,10,2,6] [] [] t90117 = true := by
  dsimp only [t90117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127014_ok,t127015_ok,t127016_ok,t127017_ok]
  decide +kernel
def t90116 : CertTree := (.branch false t127010 [(2,t127011),(3,t127012),(8,t127013)])
theorem t90116_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,7,9,0,2,6] [] [] t90116 = true := by
  dsimp only [t90116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127010_ok,t127011_ok,t127012_ok,t127013_ok]
  decide +kernel
def t90115 : CertTree := (.branch false t127006 [(2,t127007),(5,t127008),(8,t127009)])
theorem t90115_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,7,9,0,2,6] [] [] t90115 = true := by
  dsimp only [t90115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127006_ok,t127007_ok,t127008_ok,t127009_ok]
  decide +kernel
def t90114 : CertTree := (.branch false t127002 [(3,t127003),(5,t127004),(8,t127005)])
theorem t90114_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,7,9,0,2,6] [] [] t90114 = true := by
  dsimp only [t90114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127002_ok,t127003_ok,t127004_ok,t127005_ok]
  decide +kernel
def t90113 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90113_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,7,9,0,2,6] [10] [] t90113 = true := by
  decide +kernel
def t90112 : CertTree := (.branch false t126998 [(2,t126999),(3,t127000),(7,t127001)])
theorem t90112_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,7,0,10,2,6] [] [] t90112 = true := by
  dsimp only [t90112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126998_ok,t126999_ok,t127000_ok,t127001_ok]
  decide +kernel
def t90111 : CertTree := (.branch false t126994 [(2,t126995),(3,t126996),(8,t126997)])
theorem t90111_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,7,10,0,2,6] [] [] t90111 = true := by
  dsimp only [t90111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126994_ok,t126995_ok,t126996_ok,t126997_ok]
  decide +kernel
def t90110 : CertTree := (.branch false t126990 [(2,t126991),(7,t126992),(8,t126993)])
theorem t90110_ok : checkTreeNode 12 85 11 [1,3,0,10,5,9,7,0,0,2,6] [] [] t90110 = true := by
  dsimp only [t90110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126990_ok,t126991_ok,t126992_ok,t126993_ok]
  decide +kernel
def t90109 : CertTree := (.conflictDup 0 3 4 6)
theorem t90109_ok : checkTreeNode 12 85 11 [1,3,10,0,5,9,7,0,0,2,6] [] [] t90109 = true := by
  decide +kernel
def t90108 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90108_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,7,0,0,2,6] [10] [] t90108 = true := by
  decide +kernel
def t90107 : CertTree := (.branch false t126986 [(2,t126987),(5,t126988),(7,t126989)])
theorem t90107_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,7,0,10,2,6] [] [] t90107 = true := by
  dsimp only [t90107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126986_ok,t126987_ok,t126988_ok,t126989_ok]
  decide +kernel
def t90106 : CertTree := (.branch false t126982 [(2,t126983),(5,t126984),(8,t126985)])
theorem t90106_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,7,10,0,2,6] [] [] t90106 = true := by
  dsimp only [t90106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126982_ok,t126983_ok,t126984_ok,t126985_ok]
  decide +kernel
def t90105 : CertTree := (.branch false t126978 [(2,t126979),(7,t126980),(8,t126981)])
theorem t90105_ok : checkTreeNode 12 85 11 [1,3,0,9,5,10,7,0,0,2,6] [] [] t90105 = true := by
  dsimp only [t90105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126978_ok,t126979_ok,t126980_ok,t126981_ok]
  decide +kernel
def t90104 : CertTree := (.conflictDup 0 3 3 5)
theorem t90104_ok : checkTreeNode 12 85 11 [1,3,10,9,5,0,7,0,0,2,6] [] [] t90104 = true := by
  decide +kernel
def t90103 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90103_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,7,0,0,2,6] [10] [] t90103 = true := by
  decide +kernel
def t90102 : CertTree := (.conflictDup 1 3 8 10)
theorem t90102_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,0,10,2,6] [] [] t90102 = true := by
  decide +kernel
def t90101 : CertTree := (.branch false t126974 [(3,t126975),(5,t126976),(8,t126977)])
theorem t90101_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,10,0,2,6] [] [] t90101 = true := by
  dsimp only [t90101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126974_ok,t126975_ok,t126976_ok,t126977_ok]
  decide +kernel
def t90100 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t90100_ok : checkTreeNode 12 85 11 [1,3,9,0,5,10,7,0,0,2,6] [] [] t90100 = true := by
  decide +kernel
def t90099 : CertTree := (.dual 10003 [(714,p 0xbae520e4473143988),(715,p 0xbaa4a0e4473143988)] [])
theorem t90099_ok : checkTreeNode 12 85 11 [1,3,9,10,5,0,7,0,0,2,6] [] [] t90099 = true := by
  decide +kernel
def t90098 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t90098_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,7,0,0,2,6] [10] [] t90098 = true := by
  decide +kernel
def t54342 : CertTree := (.branch false t90204 [(2,t90205),(4,t90206),(6,t90207),(7,t90208)])
theorem t54342_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,0,9,2,6] [] [] t54342 = true := by
  dsimp only [t54342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90204_ok,t90205_ok,t90206_ok,t90207_ok,t90208_ok]
  decide +kernel
def t54341 : CertTree := (.branch false t90199 [(2,t90200),(4,t90201),(6,t90202),(8,t90203)])
theorem t54341_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,9,0,2,6] [] [] t54341 = true := by
  dsimp only [t54341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90199_ok,t90200_ok,t90201_ok,t90202_ok,t90203_ok]
  decide +kernel
def t54340 : CertTree := (.branch false t90194 [(2,t90195),(4,t90196),(7,t90197),(8,t90198)])
theorem t54340_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,9,0,0,2,6] [] [] t54340 = true := by
  dsimp only [t54340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90194_ok,t90195_ok,t90196_ok,t90197_ok,t90198_ok]
  decide +kernel
def t54339 : CertTree := (.branch false t90189 [(2,t90190),(6,t90191),(7,t90192),(8,t90193)])
theorem t54339_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,0,0,0,2,6] [] [] t54339 = true := by
  dsimp only [t54339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90189_ok,t90190_ok,t90191_ok,t90192_ok,t90193_ok]
  decide +kernel
def t54338 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t54338_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,0,0,0,2,6] [] [] t54338 = true := by
  decide +kernel
def t54337 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t54337_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,0,0,2,6] [9] [] t54337 = true := by
  decide +kernel
def t54316 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t54316_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,7,9,2,6] [] [] t54316 = true := by
  decide +kernel
def t54315 : CertTree := (.branch false t90138 [(2,t90139),(3,t90140),(5,t90141),(8,t90142)])
theorem t54315_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,9,7,0,2,6] [] [] t54315 = true := by
  dsimp only [t54315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90138_ok,t90139_ok,t90140_ok,t90141_ok,t90142_ok]
  decide +kernel
def t54314 : CertTree := (.branch false t90133 [(2,t90134),(3,t90135),(6,t90136),(8,t90137)])
theorem t54314_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,0,7,0,2,6] [] [] t54314 = true := by
  dsimp only [t54314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90133_ok,t90134_ok,t90135_ok,t90136_ok,t90137_ok]
  decide +kernel
def t54313 : CertTree := (.branch false t90128 [(2,t90129),(5,t90130),(6,t90131),(8,t90132)])
theorem t54313_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,0,7,0,2,6] [] [] t54313 = true := by
  dsimp only [t54313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90128_ok,t90129_ok,t90130_ok,t90131_ok,t90132_ok]
  decide +kernel
def t54312 : CertTree := (.branch false t90123 [(3,t90124),(5,t90125),(6,t90126),(8,t90127)])
theorem t54312_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,0,7,0,2,6] [] [] t54312 = true := by
  dsimp only [t54312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90123_ok,t90124_ok,t90125_ok,t90126_ok,t90127_ok]
  decide +kernel
def t54311 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t54311_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,7,0,2,6] [9] [] t54311 = true := by
  decide +kernel
def t54310 : CertTree := (.branch false t90118 [(2,t90119),(3,t90120),(5,t90121),(7,t90122)])
theorem t54310_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,0,9,2,6] [] [] t54310 = true := by
  dsimp only [t54310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90118_ok,t90119_ok,t90120_ok,t90121_ok,t90122_ok]
  decide +kernel
def t54309 : CertTree := (.branch false t90113 [(2,t90114),(3,t90115),(5,t90116),(8,t90117)])
theorem t54309_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,9,0,2,6] [] [] t54309 = true := by
  dsimp only [t54309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90113_ok,t90114_ok,t90115_ok,t90116_ok,t90117_ok]
  decide +kernel
def t54308 : CertTree := (.branch false t90108 [(2,t90109),(3,t90110),(7,t90111),(8,t90112)])
theorem t54308_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,7,0,0,2,6] [] [] t54308 = true := by
  dsimp only [t54308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90108_ok,t90109_ok,t90110_ok,t90111_ok,t90112_ok]
  decide +kernel
def t54307 : CertTree := (.branch false t90103 [(2,t90104),(5,t90105),(7,t90106),(8,t90107)])
theorem t54307_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,7,0,0,2,6] [] [] t54307 = true := by
  dsimp only [t54307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90103_ok,t90104_ok,t90105_ok,t90106_ok,t90107_ok]
  decide +kernel
def t54306 : CertTree := (.branch false t90098 [(3,t90099),(5,t90100),(7,t90101),(8,t90102)])
theorem t54306_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,7,0,0,2,6] [] [] t54306 = true := by
  dsimp only [t54306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90098_ok,t90099_ok,t90100_ok,t90101_ok,t90102_ok]
  decide +kernel
def t54305 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54305_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,0,0,2,6] [9] [] t54305 = true := by
  decide +kernel
def t28993 : CertTree := (.branch false t54337 [(2,t54338),(4,t54339),(6,t54340),(7,t54341),(8,t54342)])
theorem t28993_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,0,0,2,6] [] [] t28993 = true := by
  dsimp only [t28993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54337_ok,t54338_ok,t54339_ok,t54340_ok,t54341_ok,t54342_ok]
  decide +kernel
def t28956 : CertTree := (.branch false t54311 [(2,t54312),(3,t54313),(5,t54314),(6,t54315),(8,t54316)])
theorem t28956_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,7,0,2,6] [] [] t28956 = true := by
  dsimp only [t28956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54311_ok,t54312_ok,t54313_ok,t54314_ok,t54315_ok,t54316_ok]
  decide +kernel
def t28955 : CertTree := (.branch false t54305 [(2,t54306),(3,t54307),(5,t54308),(7,t54309),(8,t54310)])
theorem t28955_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,0,0,2,6] [] [] t28955 = true := by
  dsimp only [t28955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54305_ok,t54306_ok,t54307_ok,t54308_ok,t54309_ok,t54310_ok]
  decide +kernel
def t14733 : CertTree := (.advance 9 11 t28993)
theorem t14733_ok : checkTreeNode 12 85 8 [1,3,0,7,0,5,0,0,0,2,6] [] [] t14733 = true := by
  dsimp only [t14733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28993_ok]
  decide +kernel
def t14732 : CertTree := (.dual 10002 [(1429,p 0x175d120e61e68841842082102),(1428,p 0x1344f1ce61a2108)] [])
theorem t14732_ok : checkTreeNode 12 85 8 [1,3,7,0,0,5,0,0,0,2,6] [] [] t14732 = true := by
  decide +kernel
def t14731 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t14731_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,0,0,2,6] [7] [] t14731 = true := by
  decide +kernel
def t14702 : CertTree := (.dual 10000 [(3333,p 0x99e68c628b1c318818c2),(3334,p 0x113c63182108),(3333,p 0x39ce)] [])
theorem t14702_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,0,7,2,6] [] [] t14702 = true := by
  decide +kernel
def t14701 : CertTree := (.advance 9 11 t28956)
theorem t14701_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,7,0,2,6] [] [] t14701 = true := by
  dsimp only [t14701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28956_ok]
  decide +kernel
def t14700 : CertTree := (.advance 9 11 t28955)
theorem t14700_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,7,0,0,2,6] [] [] t14700 = true := by
  dsimp only [t14700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28955_ok]
  decide +kernel
end Pure12L85
