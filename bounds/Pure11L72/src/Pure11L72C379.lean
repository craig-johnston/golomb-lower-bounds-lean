import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220297 : CertTree := (.conflictDup 1 4 7 10)
theorem t220297_ok : checkTreeNode 11 72 15 [1,2,14,4,9,10,6,5,7,8] [] [] t220297 = true := by
  decide +kernel
def t220296 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220296_ok : checkTreeNode 11 72 15 [1,2,0,4,9,10,6,5,7,8] [14] [] t220296 = true := by
  decide +kernel
def t207600 : CertTree := (.branch false t220296 [(2,t220297)])
theorem t207600_ok : checkTreeNode 11 72 14 [1,2,0,4,9,10,6,5,7,8] [] [] t207600 = true := by
  dsimp only [t207600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220296_ok,t220297_ok]
  decide +kernel
def t183231 : CertTree := (.conflictDup 0 3 8 10)
theorem t183231_ok : checkTreeNode 11 72 13 [1,2,12,4,7,10,8,5,9,6] [] [] t183231 = true := by
  decide +kernel
def t183230 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183230_ok : checkTreeNode 11 72 13 [1,2,0,4,7,10,8,5,9,6] [12] [] t183230 = true := by
  decide +kernel
def t183229 : CertTree := (.conflictDup 1 3 8 10)
theorem t183229_ok : checkTreeNode 11 72 13 [1,2,12,4,9,7,10,5,6,8] [] [] t183229 = true := by
  decide +kernel
def t183228 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183228_ok : checkTreeNode 11 72 13 [1,2,0,4,9,7,10,5,6,8] [12] [] t183228 = true := by
  decide +kernel
def t183227 : CertTree := (.advance 3 5 t207600)
theorem t183227_ok : checkTreeNode 11 72 13 [1,2,0,4,9,10,6,5,7,8] [] [] t183227 = true := by
  dsimp only [t183227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207600_ok]
  decide +kernel
def t150402 : CertTree := (.branch false t183230 [(2,t183231)])
theorem t150402_ok : checkTreeNode 11 72 12 [1,2,0,4,7,10,8,5,9,6] [] [] t150402 = true := by
  dsimp only [t150402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183230_ok,t183231_ok]
  decide +kernel
def t150401 : CertTree := (.branch false t183228 [(2,t183229)])
theorem t150401_ok : checkTreeNode 11 72 12 [1,2,0,4,9,7,10,5,6,8] [] [] t150401 = true := by
  dsimp only [t150401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183228_ok,t183229_ok]
  decide +kernel
def t150400 : CertTree := (.advance 7 9 t183227)
theorem t150400_ok : checkTreeNode 11 72 12 [1,2,0,4,9,10,6,5,7,8] [] [] t150400 = true := by
  dsimp only [t150400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183227_ok]
  decide +kernel
def t150399 : CertTree := (.conflictDup 5 7 7 10)
theorem t150399_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,9,5,8,7] [] [] t150399 = true := by
  decide +kernel
def t150398 : CertTree := (.conflictDup 2 4 8 10)
theorem t150398_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,9,5,8,7] [] [] t150398 = true := by
  decide +kernel
def t150397 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150397_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,9,5,8,7] [11] [] t150397 = true := by
  decide +kernel
def t150396 : CertTree := (.conflictDup 3 6 7 10)
theorem t150396_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,8,5,9,7] [] [] t150396 = true := by
  decide +kernel
def t150395 : CertTree := (.conflictDup 2 5 7 10)
theorem t150395_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,8,5,9,7] [] [] t150395 = true := by
  decide +kernel
def t150394 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150394_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,8,5,9,7] [11] [] t150394 = true := by
  decide +kernel
def t150393 : CertTree := (.conflictDup 5 7 7 10)
theorem t150393_ok : checkTreeNode 11 72 12 [1,2,0,4,6,11,9,5,7,8] [] [] t150393 = true := by
  decide +kernel
def t150392 : CertTree := (.conflictDup 2 4 8 10)
theorem t150392_ok : checkTreeNode 11 72 12 [1,2,11,4,6,0,9,5,7,8] [] [] t150392 = true := by
  decide +kernel
def t150391 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150391_ok : checkTreeNode 11 72 12 [1,2,0,4,6,0,9,5,7,8] [11] [] t150391 = true := by
  decide +kernel
def t111371 : CertTree := (.conflictDup 4 6 7 10)
theorem t111371_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,9,5,7,6] [] [] t111371 = true := by
  decide +kernel
def t111370 : CertTree := (.conflictDup 0 3 8 10)
theorem t111370_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,9,5,7,6] [] [] t111370 = true := by
  decide +kernel
def t111369 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111369_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,9,5,7,6] [10] [] t111369 = true := by
  decide +kernel
def t111368 : CertTree := (.conflictDup 3 5 8 10)
theorem t111368_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,7,5,8,6] [] [] t111368 = true := by
  decide +kernel
def t111367 : CertTree := (.conflictDup 2 4 8 10)
theorem t111367_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,7,5,8,6] [] [] t111367 = true := by
  decide +kernel
def t111366 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111366_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,7,5,8,6] [10] [] t111366 = true := by
  decide +kernel
def t111365 : CertTree := (.conflictDup 3 6 7 10)
theorem t111365_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,7,5,10,6] [] [] t111365 = true := by
  decide +kernel
def t111364 : CertTree := (.conflictDup 1 3 6 8)
theorem t111364_ok : checkTreeNode 11 72 11 [1,2,10,4,9,8,7,5,0,6] [] [] t111364 = true := by
  decide +kernel
def t111363 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111363_ok : checkTreeNode 11 72 11 [1,2,0,4,9,8,7,5,0,6] [10] [] t111363 = true := by
  decide +kernel
def t111362 : CertTree := (.conflictDup 5 7 8 10)
theorem t111362_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,9,5,10,6] [] [] t111362 = true := by
  decide +kernel
def t111361 : CertTree := (.conflictDup 2 4 6 8)
theorem t111361_ok : checkTreeNode 11 72 11 [1,2,10,4,8,7,9,5,0,6] [] [] t111361 = true := by
  decide +kernel
def t111360 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111360_ok : checkTreeNode 11 72 11 [1,2,0,4,8,7,9,5,0,6] [10] [] t111360 = true := by
  decide +kernel
def t111359 : CertTree := (.conflictDup 5 7 7 10)
theorem t111359_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,10,5,8,6] [] [] t111359 = true := by
  decide +kernel
def t111358 : CertTree := (.conflictDup 2 4 8 10)
theorem t111358_ok : checkTreeNode 11 72 11 [1,2,10,4,7,9,0,5,8,6] [] [] t111358 = true := by
  decide +kernel
def t111357 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111357_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,0,5,8,6] [10] [] t111357 = true := by
  decide +kernel
def t111356 : CertTree := (.advance 3 5 t150402)
theorem t111356_ok : checkTreeNode 11 72 11 [1,2,0,4,7,10,8,5,9,6] [] [] t111356 = true := by
  dsimp only [t111356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150402_ok]
  decide +kernel
def t111355 : CertTree := (.conflictDup 2 4 7 9)
theorem t111355_ok : checkTreeNode 11 72 11 [1,2,10,4,7,0,8,5,9,6] [] [] t111355 = true := by
  decide +kernel
def t111354 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111354_ok : checkTreeNode 11 72 11 [1,2,0,4,7,0,8,5,9,6] [10] [] t111354 = true := by
  decide +kernel
def t111353 : CertTree := (.conflictDup 4 6 8 10)
theorem t111353_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,8,5,10,6] [] [] t111353 = true := by
  decide +kernel
def t111352 : CertTree := (.conflictDup 0 3 6 8)
theorem t111352_ok : checkTreeNode 11 72 11 [1,2,10,4,7,9,8,5,0,6] [] [] t111352 = true := by
  decide +kernel
def t111351 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111351_ok : checkTreeNode 11 72 11 [1,2,0,4,7,9,8,5,0,6] [10] [] t111351 = true := by
  decide +kernel
def t111350 : CertTree := (.conflictDup 4 6 7 9)
theorem t111350_ok : checkTreeNode 11 72 11 [1,2,0,4,7,8,9,5,10,6] [] [] t111350 = true := by
  decide +kernel
def t111349 : CertTree := (.conflictDup 2 4 6 8)
theorem t111349_ok : checkTreeNode 11 72 11 [1,2,10,4,7,8,9,5,0,6] [] [] t111349 = true := by
  decide +kernel
def t111348 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111348_ok : checkTreeNode 11 72 11 [1,2,0,4,7,8,9,5,0,6] [10] [] t111348 = true := by
  decide +kernel
def t111347 : CertTree := (.conflictDup 4 6 7 10)
theorem t111347_ok : checkTreeNode 11 72 11 [1,2,0,4,10,8,9,5,6,7] [] [] t111347 = true := by
  decide +kernel
def t111346 : CertTree := (.conflictDup 0 3 8 10)
theorem t111346_ok : checkTreeNode 11 72 11 [1,2,10,4,0,8,9,5,6,7] [] [] t111346 = true := by
  decide +kernel
def t111345 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111345_ok : checkTreeNode 11 72 11 [1,2,0,4,0,8,9,5,6,7] [10] [] t111345 = true := by
  decide +kernel
def t111344 : CertTree := (.conflictDup 4 6 7 10)
theorem t111344_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,9,5,6,7] [] [] t111344 = true := by
  decide +kernel
def t111343 : CertTree := (.conflictDup 0 3 8 10)
theorem t111343_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,9,5,6,7] [] [] t111343 = true := by
  decide +kernel
def t111342 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111342_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,9,5,6,7] [10] [] t111342 = true := by
  decide +kernel
def t111341 : CertTree := (.conflictDup 3 6 6 9)
theorem t111341_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,10,5,6,7] [] [] t111341 = true := by
  decide +kernel
def t111340 : CertTree := (.conflictDup 0 3 8 10)
theorem t111340_ok : checkTreeNode 11 72 11 [1,2,10,4,8,9,0,5,6,7] [] [] t111340 = true := by
  decide +kernel
def t111339 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111339_ok : checkTreeNode 11 72 11 [1,2,0,4,8,9,0,5,6,7] [10] [] t111339 = true := by
  decide +kernel
def t111338 : CertTree := (.conflictDup 3 5 8 10)
theorem t111338_ok : checkTreeNode 11 72 11 [1,2,0,4,10,9,7,5,6,8] [] [] t111338 = true := by
  decide +kernel
def t111337 : CertTree := (.conflictDup 2 4 8 10)
theorem t111337_ok : checkTreeNode 11 72 11 [1,2,10,4,0,9,7,5,6,8] [] [] t111337 = true := by
  decide +kernel
def t111336 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111336_ok : checkTreeNode 11 72 11 [1,2,0,4,0,9,7,5,6,8] [10] [] t111336 = true := by
  decide +kernel
def t111335 : CertTree := (.conflictDup 4 6 7 10)
theorem t111335_ok : checkTreeNode 11 72 11 [1,2,0,4,9,10,7,5,6,8] [] [] t111335 = true := by
  decide +kernel
def t111334 : CertTree := (.conflictDup 2 4 8 10)
theorem t111334_ok : checkTreeNode 11 72 11 [1,2,10,4,9,0,7,5,6,8] [] [] t111334 = true := by
  decide +kernel
def t111333 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111333_ok : checkTreeNode 11 72 11 [1,2,0,4,9,0,7,5,6,8] [10] [] t111333 = true := by
  decide +kernel
def t111332 : CertTree := (.advance 7 9 t150401)
theorem t111332_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,10,5,6,8] [] [] t111332 = true := by
  dsimp only [t111332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150401_ok]
  decide +kernel
def t111331 : CertTree := (.conflictDup 2 4 8 10)
theorem t111331_ok : checkTreeNode 11 72 11 [1,2,10,4,9,7,0,5,6,8] [] [] t111331 = true := by
  decide +kernel
def t111330 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111330_ok : checkTreeNode 11 72 11 [1,2,0,4,9,7,0,5,6,8] [10] [] t111330 = true := by
  decide +kernel
def t111329 : CertTree := (.conflictDup 5 7 8 10)
theorem t111329_ok : checkTreeNode 11 72 11 [1,2,0,4,8,10,6,5,9,7] [] [] t111329 = true := by
  decide +kernel
def t111328 : CertTree := (.conflictDup 1 4 8 10)
theorem t111328_ok : checkTreeNode 11 72 11 [1,2,10,4,8,0,6,5,9,7] [] [] t111328 = true := by
  decide +kernel
def t111327 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111327_ok : checkTreeNode 11 72 11 [1,2,0,4,8,0,6,5,9,7] [10] [] t111327 = true := by
  decide +kernel
def t111326 : CertTree := (.advance 6 8 t150400)
theorem t111326_ok : checkTreeNode 11 72 11 [1,2,0,4,9,10,6,5,7,8] [] [] t111326 = true := by
  dsimp only [t111326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150400_ok]
  decide +kernel
def t111325 : CertTree := (.conflictDup 1 3 7 9)
theorem t111325_ok : checkTreeNode 11 72 11 [1,2,10,4,9,0,6,5,7,8] [] [] t111325 = true := by
  decide +kernel
def t111324 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111324_ok : checkTreeNode 11 72 11 [1,2,0,4,9,0,6,5,7,8] [10] [] t111324 = true := by
  decide +kernel
def t111323 : CertTree := (.branch false t150397 [(2,t150398),(5,t150399)])
theorem t111323_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,9,5,8,7] [] [] t111323 = true := by
  dsimp only [t111323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150397_ok,t150398_ok,t150399_ok]
  decide +kernel
def t111322 : CertTree := (.branch false t150394 [(2,t150395),(5,t150396)])
theorem t111322_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,8,5,9,7] [] [] t111322 = true := by
  dsimp only [t111322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150394_ok,t150395_ok,t150396_ok]
  decide +kernel
def t111321 : CertTree := (.branch false t150391 [(2,t150392),(5,t150393)])
theorem t111321_ok : checkTreeNode 11 72 11 [1,2,0,4,6,0,9,5,7,8] [] [] t111321 = true := by
  dsimp only [t111321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150391_ok,t150392_ok,t150393_ok]
  decide +kernel
def t71689 : CertTree := (.branch false t111369 [(2,t111370),(4,t111371)])
theorem t71689_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,9,5,7,6] [] [] t71689 = true := by
  dsimp only [t71689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111369_ok,t111370_ok,t111371_ok]
  decide +kernel
def t71688 : CertTree := (.conflictDup 3 5 8 10)
theorem t71688_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,0,5,7,6] [] [] t71688 = true := by
  decide +kernel
def t71687 : CertTree := (.conflictDup 2 4 8 10)
theorem t71687_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,0,5,7,6] [] [] t71687 = true := by
  decide +kernel
def t71686 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71686_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,0,5,7,6] [9] [] t71686 = true := by
  decide +kernel
def t71685 : CertTree := (.branch false t111366 [(2,t111367),(4,t111368)])
theorem t71685_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,7,5,8,6] [] [] t71685 = true := by
  dsimp only [t71685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111366_ok,t111367_ok,t111368_ok]
  decide +kernel
def t71684 : CertTree := (.conflictDup 3 5 7 9)
theorem t71684_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,7,5,8,6] [] [] t71684 = true := by
  decide +kernel
def t71683 : CertTree := (.conflictDup 2 4 7 9)
theorem t71683_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,7,5,8,6] [] [] t71683 = true := by
  decide +kernel
def t71682 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71682_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,7,5,8,6] [9] [] t71682 = true := by
  decide +kernel
def t71681 : CertTree := (.conflictDup 5 7 8 10)
theorem t71681_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,7,5,9,6] [] [] t71681 = true := by
  decide +kernel
def t71680 : CertTree := (.branch false t111363 [(2,t111364),(8,t111365)])
theorem t71680_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,7,5,0,6] [] [] t71680 = true := by
  dsimp only [t71680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111363_ok,t111364_ok,t111365_ok]
  decide +kernel
def t71679 : CertTree := (.conflictDup 0 3 6 8)
theorem t71679_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,7,5,0,6] [] [] t71679 = true := by
  decide +kernel
def t71678 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71678_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,7,5,0,6] [9] [] t71678 = true := by
  decide +kernel
def t71677 : CertTree := (.conflictDup 6 8 8 10)
theorem t71677_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,9,5,8,6] [] [] t71677 = true := by
  decide +kernel
def t71676 : CertTree := (.conflictDup 3 5 7 9)
theorem t71676_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,0,5,8,6] [] [] t71676 = true := by
  decide +kernel
def t71675 : CertTree := (.conflictDup 2 4 7 9)
theorem t71675_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,0,5,8,6] [] [] t71675 = true := by
  decide +kernel
def t71674 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71674_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,0,5,8,6] [9] [] t71674 = true := by
  decide +kernel
def t71673 : CertTree := (.conflictDup 5 7 8 10)
theorem t71673_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,5,9,6] [] [] t71673 = true := by
  decide +kernel
def t71672 : CertTree := (.conflictDup 3 5 6 8)
theorem t71672_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,8,5,0,6] [] [] t71672 = true := by
  decide +kernel
def t71671 : CertTree := (.conflictDup 2 4 6 8)
theorem t71671_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,8,5,0,6] [] [] t71671 = true := by
  decide +kernel
def t71670 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71670_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,8,5,0,6] [9] [] t71670 = true := by
  decide +kernel
def t71669 : CertTree := (.conflictDup 4 6 8 10)
theorem t71669_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,5,9,6] [] [] t71669 = true := by
  decide +kernel
def t71668 : CertTree := (.branch false t111360 [(2,t111361),(8,t111362)])
theorem t71668_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,9,5,0,6] [] [] t71668 = true := by
  dsimp only [t71668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111360_ok,t111361_ok,t111362_ok]
  decide +kernel
def t71667 : CertTree := (.conflictDup 1 4 4 6)
theorem t71667_ok : checkTreeNode 11 72 10 [1,2,9,4,8,7,0,5,0,6] [] [] t71667 = true := by
  decide +kernel
def t71666 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71666_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,5,0,6] [9] [] t71666 = true := by
  decide +kernel
def t71665 : CertTree := (.conflictDup 6 8 8 10)
theorem t71665_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,9,5,8,6] [] [] t71665 = true := by
  decide +kernel
def t71664 : CertTree := (.branch false t111357 [(2,t111358),(6,t111359)])
theorem t71664_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,0,5,8,6] [] [] t71664 = true := by
  dsimp only [t71664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111357_ok,t111358_ok,t111359_ok]
  decide +kernel
def t71663 : CertTree := (.conflictDup 2 4 7 9)
theorem t71663_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,0,5,8,6] [] [] t71663 = true := by
  decide +kernel
def t71662 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71662_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,0,5,8,6] [9] [] t71662 = true := by
  decide +kernel
def t71661 : CertTree := (.branch false t111354 [(2,t111355),(5,t111356)])
theorem t71661_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,8,5,9,6] [] [] t71661 = true := by
  dsimp only [t71661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111354_ok,t111355_ok,t111356_ok]
  decide +kernel
def t71660 : CertTree := (.branch false t111351 [(2,t111352),(8,t111353)])
theorem t71660_ok : checkTreeNode 11 72 10 [1,2,0,4,7,9,8,5,0,6] [] [] t71660 = true := by
  dsimp only [t71660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111351_ok,t111352_ok,t111353_ok]
  decide +kernel
def t71659 : CertTree := (.conflictDup 2 4 6 8)
theorem t71659_ok : checkTreeNode 11 72 10 [1,2,9,4,7,0,8,5,0,6] [] [] t71659 = true := by
  decide +kernel
def t71658 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71658_ok : checkTreeNode 11 72 10 [1,2,0,4,7,0,8,5,0,6] [9] [] t71658 = true := by
  decide +kernel
def t71657 : CertTree := (.conflictDup 4 6 8 10)
theorem t71657_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,0,5,9,6] [] [] t71657 = true := by
  decide +kernel
def t71656 : CertTree := (.branch false t111348 [(2,t111349),(8,t111350)])
theorem t71656_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,9,5,0,6] [] [] t71656 = true := by
  dsimp only [t71656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111348_ok,t111349_ok,t111350_ok]
  decide +kernel
def t71655 : CertTree := (.conflictDup 1 4 4 6)
theorem t71655_ok : checkTreeNode 11 72 10 [1,2,9,4,7,8,0,5,0,6] [] [] t71655 = true := by
  decide +kernel
def t71654 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71654_ok : checkTreeNode 11 72 10 [1,2,0,4,7,8,0,5,0,6] [9] [] t71654 = true := by
  decide +kernel
def t71653 : CertTree := (.branch false t111345 [(2,t111346),(4,t111347)])
theorem t71653_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,9,5,6,7] [] [] t71653 = true := by
  dsimp only [t71653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111345_ok,t111346_ok,t111347_ok]
  decide +kernel
def t71652 : CertTree := (.conflictDup 3 5 8 10)
theorem t71652_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,0,5,6,7] [] [] t71652 = true := by
  decide +kernel
def t71651 : CertTree := (.conflictDup 2 4 8 10)
theorem t71651_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,0,5,6,7] [] [] t71651 = true := by
  decide +kernel
def t71650 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71650_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,0,5,6,7] [9] [] t71650 = true := by
  decide +kernel
def t71649 : CertTree := (.branch false t111342 [(2,t111343),(5,t111344)])
theorem t71649_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,9,5,6,7] [] [] t71649 = true := by
  dsimp only [t71649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111342_ok,t111343_ok,t111344_ok]
  decide +kernel
def t71648 : CertTree := (.branch false t111339 [(2,t111340),(6,t111341)])
theorem t71648_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,0,5,6,7] [] [] t71648 = true := by
  dsimp only [t71648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111339_ok,t111340_ok,t111341_ok]
  decide +kernel
def t71647 : CertTree := (.conflictDup 2 4 8 10)
theorem t71647_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,0,5,6,7] [] [] t71647 = true := by
  decide +kernel
def t71646 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71646_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,0,5,6,7] [9] [] t71646 = true := by
  decide +kernel
def t71645 : CertTree := (.branch false t111336 [(2,t111337),(4,t111338)])
theorem t71645_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,7,5,6,8] [] [] t71645 = true := by
  dsimp only [t71645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111336_ok,t111337_ok,t111338_ok]
  decide +kernel
def t71644 : CertTree := (.branch false t111333 [(2,t111334),(5,t111335)])
theorem t71644_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,7,5,6,8] [] [] t71644 = true := by
  dsimp only [t71644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111333_ok,t111334_ok,t111335_ok]
  decide +kernel
def t71643 : CertTree := (.conflictDup 1 3 7 9)
theorem t71643_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,7,5,6,8] [] [] t71643 = true := by
  decide +kernel
def t71642 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71642_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,7,5,6,8] [9] [] t71642 = true := by
  decide +kernel
def t71641 : CertTree := (.conflictDup 6 8 8 10)
theorem t71641_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,9,5,6,8] [] [] t71641 = true := by
  decide +kernel
def t71640 : CertTree := (.branch false t111330 [(2,t111331),(6,t111332)])
theorem t71640_ok : checkTreeNode 11 72 10 [1,2,0,4,9,7,0,5,6,8] [] [] t71640 = true := by
  dsimp only [t71640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111330_ok,t111331_ok,t111332_ok]
  decide +kernel
def t71639 : CertTree := (.conflictDup 1 3 7 9)
theorem t71639_ok : checkTreeNode 11 72 10 [1,2,9,4,0,7,0,5,6,8] [] [] t71639 = true := by
  decide +kernel
def t71638 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71638_ok : checkTreeNode 11 72 10 [1,2,0,4,0,7,0,5,6,8] [9] [] t71638 = true := by
  decide +kernel
def t71637 : CertTree := (.conflictDup 4 6 8 10)
theorem t71637_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,5,6,9] [] [] t71637 = true := by
  decide +kernel
def t71636 : CertTree := (.dual 10002 [(645,p 0xa94a48a520528e34618828c2),(323,p 0x54a52452902c518828c2),(645,p 0x5294)] [])
theorem t71636_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,9,5,6,0] [] [] t71636 = true := by
  decide +kernel
def t71635 : CertTree := (.conflictDup 1 3 7 9)
theorem t71635_ok : checkTreeNode 11 72 10 [1,2,9,4,8,7,0,5,6,0] [] [] t71635 = true := by
  decide +kernel
def t71634 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t71634_ok : checkTreeNode 11 72 10 [1,2,0,4,8,7,0,5,6,0] [9] [] t71634 = true := by
  decide +kernel
def t71633 : CertTree := (.conflictDup 5 7 8 10)
theorem t71633_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,6,5,8,7] [] [] t71633 = true := by
  decide +kernel
def t71632 : CertTree := (.conflictDup 3 5 7 9)
theorem t71632_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,6,5,8,7] [] [] t71632 = true := by
  decide +kernel
def t71631 : CertTree := (.conflictDup 1 4 8 10)
theorem t71631_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,6,5,8,7] [] [] t71631 = true := by
  decide +kernel
def t71630 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71630_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,6,5,8,7] [9] [] t71630 = true := by
  decide +kernel
def t71629 : CertTree := (.conflictDup 5 7 7 9)
theorem t71629_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,6,5,9,7] [] [] t71629 = true := by
  decide +kernel
def t71628 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t71628_ok : checkTreeNode 11 72 10 [1,2,0,4,9,8,6,5,0,7] [] [] t71628 = true := by
  decide +kernel
def t71627 : CertTree := (.conflictDup 1 3 6 8)
theorem t71627_ok : checkTreeNode 11 72 10 [1,2,9,4,0,8,6,5,0,7] [] [] t71627 = true := by
  decide +kernel
def t71626 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71626_ok : checkTreeNode 11 72 10 [1,2,0,4,0,8,6,5,0,7] [9] [] t71626 = true := by
  decide +kernel
def t71625 : CertTree := (.branch false t111327 [(2,t111328),(5,t111329)])
theorem t71625_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,6,5,9,7] [] [] t71625 = true := by
  dsimp only [t71625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111327_ok,t111328_ok,t111329_ok]
  decide +kernel
def t71624 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t71624_ok : checkTreeNode 11 72 10 [1,2,0,4,8,9,6,5,0,7] [] [] t71624 = true := by
  decide +kernel
def t71623 : CertTree := (.conflictDup 1 3 6 8)
theorem t71623_ok : checkTreeNode 11 72 10 [1,2,9,4,8,0,6,5,0,7] [] [] t71623 = true := by
  decide +kernel
def t71622 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71622_ok : checkTreeNode 11 72 10 [1,2,0,4,8,0,6,5,0,7] [9] [] t71622 = true := by
  decide +kernel
def t71621 : CertTree := (.conflictDup 5 7 8 10)
theorem t71621_ok : checkTreeNode 11 72 10 [1,2,0,4,0,9,6,5,7,8] [] [] t71621 = true := by
  decide +kernel
def t71620 : CertTree := (.branch false t111324 [(2,t111325),(5,t111326)])
theorem t71620_ok : checkTreeNode 11 72 10 [1,2,0,4,9,0,6,5,7,8] [] [] t71620 = true := by
  dsimp only [t71620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111324_ok,t111325_ok,t111326_ok]
  decide +kernel
def t71619 : CertTree := (.conflictDup 1 4 8 10)
theorem t71619_ok : checkTreeNode 11 72 10 [1,2,9,4,0,0,6,5,7,8] [] [] t71619 = true := by
  decide +kernel
def t71618 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71618_ok : checkTreeNode 11 72 10 [1,2,0,4,0,0,6,5,7,8] [9] [] t71618 = true := by
  decide +kernel
def t71617 : CertTree := (.conflictDup 5 7 8 10)
theorem t71617_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,9,5,8,7] [] [] t71617 = true := by
  decide +kernel
def t71616 : CertTree := (.conflictDup 4 6 8 10)
theorem t71616_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,0,5,8,7] [] [] t71616 = true := by
  decide +kernel
def t71615 : CertTree := (.conflictDup 1 4 8 10)
theorem t71615_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,0,5,8,7] [] [] t71615 = true := by
  decide +kernel
def t71614 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71614_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,0,5,8,7] [9] [] t71614 = true := by
  decide +kernel
def t71613 : CertTree := (.conflictDup 5 7 7 9)
theorem t71613_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,5,9,7] [] [] t71613 = true := by
  decide +kernel
def t71612 : CertTree := (.conflictDup 3 5 6 8)
theorem t71612_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,8,5,0,7] [] [] t71612 = true := by
  decide +kernel
def t71611 : CertTree := (.conflictDup 2 4 6 8)
theorem t71611_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,8,5,0,7] [] [] t71611 = true := by
  decide +kernel
def t71610 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71610_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,8,5,0,7] [9] [] t71610 = true := by
  decide +kernel
def t71609 : CertTree := (.conflictDup 4 6 7 9)
theorem t71609_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,0,5,9,7] [] [] t71609 = true := by
  decide +kernel
def t71608 : CertTree := (.conflictDup 4 6 6 8)
theorem t71608_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,9,5,0,7] [] [] t71608 = true := by
  decide +kernel
def t71607 : CertTree := (.conflictDup 0 3 3 5)
theorem t71607_ok : checkTreeNode 11 72 10 [1,2,9,4,8,6,0,5,0,7] [] [] t71607 = true := by
  decide +kernel
def t71606 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71606_ok : checkTreeNode 11 72 10 [1,2,0,4,8,6,0,5,0,7] [9] [] t71606 = true := by
  decide +kernel
def t71605 : CertTree := (.conflictDup 5 7 8 10)
theorem t71605_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,9,5,7,8] [] [] t71605 = true := by
  decide +kernel
def t71604 : CertTree := (.conflictDup 4 6 8 10)
theorem t71604_ok : checkTreeNode 11 72 10 [1,2,0,4,9,6,0,5,7,8] [] [] t71604 = true := by
  decide +kernel
def t71603 : CertTree := (.conflictDup 1 4 8 10)
theorem t71603_ok : checkTreeNode 11 72 10 [1,2,9,4,0,6,0,5,7,8] [] [] t71603 = true := by
  decide +kernel
def t71602 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71602_ok : checkTreeNode 11 72 10 [1,2,0,4,0,6,0,5,7,8] [9] [] t71602 = true := by
  decide +kernel
def t71601 : CertTree := (.advance 3 5 t111323)
theorem t71601_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,9,5,8,7] [] [] t71601 = true := by
  dsimp only [t71601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111323_ok]
  decide +kernel
def t71600 : CertTree := (.conflictDup 4 6 8 10)
theorem t71600_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,0,5,8,7] [] [] t71600 = true := by
  decide +kernel
def t71599 : CertTree := (.conflictDup 1 4 8 10)
theorem t71599_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,0,5,8,7] [] [] t71599 = true := by
  decide +kernel
def t71598 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71598_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,0,5,8,7] [9] [] t71598 = true := by
  decide +kernel
def t71597 : CertTree := (.advance 3 5 t111322)
theorem t71597_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,5,9,7] [] [] t71597 = true := by
  dsimp only [t71597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111322_ok]
  decide +kernel
def t71596 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t71596_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,8,5,0,7] [] [] t71596 = true := by
  decide +kernel
def t71595 : CertTree := (.conflictDup 2 4 6 8)
theorem t71595_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,8,5,0,7] [] [] t71595 = true := by
  decide +kernel
def t71594 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71594_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,8,5,0,7] [9] [] t71594 = true := by
  decide +kernel
def t71593 : CertTree := (.conflictDup 4 6 7 9)
theorem t71593_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,5,9,7] [] [] t71593 = true := by
  decide +kernel
def t71592 : CertTree := (.conflictDup 4 6 6 8)
theorem t71592_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,9,5,0,7] [] [] t71592 = true := by
  decide +kernel
def t71591 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t71591_ok : checkTreeNode 11 72 10 [1,2,9,4,6,8,0,5,0,7] [] [] t71591 = true := by
  decide +kernel
def t71590 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71590_ok : checkTreeNode 11 72 10 [1,2,0,4,6,8,0,5,0,7] [9] [] t71590 = true := by
  decide +kernel
def t71589 : CertTree := (.advance 3 5 t111321)
theorem t71589_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,9,5,7,8] [] [] t71589 = true := by
  dsimp only [t71589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111321_ok]
  decide +kernel
def t71588 : CertTree := (.conflictDup 4 6 8 10)
theorem t71588_ok : checkTreeNode 11 72 10 [1,2,0,4,6,9,0,5,7,8] [] [] t71588 = true := by
  decide +kernel
def t71587 : CertTree := (.conflictDup 1 4 8 10)
theorem t71587_ok : checkTreeNode 11 72 10 [1,2,9,4,6,0,0,5,7,8] [] [] t71587 = true := by
  decide +kernel
def t71586 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71586_ok : checkTreeNode 11 72 10 [1,2,0,4,6,0,0,5,7,8] [9] [] t71586 = true := by
  decide +kernel
def t39603 : CertTree := (.conflictDup 6 8 8 10)
theorem t39603_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,8,5,7,6] [] [] t39603 = true := by
  decide +kernel
def t39602 : CertTree := (.branch false t71686 [(2,t71687),(4,t71688),(6,t71689)])
theorem t39602_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,0,5,7,6] [] [] t39602 = true := by
  dsimp only [t39602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71686_ok,t71687_ok,t71688_ok,t71689_ok]
  decide +kernel
def t39601 : CertTree := (.conflictDup 3 5 7 9)
theorem t39601_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,0,5,7,6] [] [] t39601 = true := by
  decide +kernel
def t39600 : CertTree := (.conflictDup 2 4 7 9)
theorem t39600_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,0,5,7,6] [] [] t39600 = true := by
  decide +kernel
def t39599 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39599_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,0,5,7,6] [8] [] t39599 = true := by
  decide +kernel
def t39598 : CertTree := (.branch false t71682 [(2,t71683),(4,t71684),(5,t71685)])
theorem t39598_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,5,8,6] [] [] t39598 = true := by
  dsimp only [t39598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71682_ok,t71683_ok,t71684_ok,t71685_ok]
  decide +kernel
def t39597 : CertTree := (.branch false t71678 [(2,t71679),(4,t71680),(8,t71681)])
theorem t39597_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,7,5,0,6] [] [] t39597 = true := by
  dsimp only [t39597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71678_ok,t71679_ok,t71680_ok,t71681_ok]
  decide +kernel
def t39596 : CertTree := (.conflictDup 3 5 6 8)
theorem t39596_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,7,5,0,6] [] [] t39596 = true := by
  decide +kernel
def t39595 : CertTree := (.conflictDup 2 4 6 8)
theorem t39595_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,7,5,0,6] [] [] t39595 = true := by
  decide +kernel
def t39594 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t39594_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,5,0,6] [8] [] t39594 = true := by
  decide +kernel
def t39593 : CertTree := (.branch false t71674 [(2,t71675),(4,t71676),(6,t71677)])
theorem t39593_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,5,8,6] [] [] t39593 = true := by
  dsimp only [t39593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71674_ok,t71675_ok,t71676_ok,t71677_ok]
  decide +kernel
def t39592 : CertTree := (.branch false t71670 [(2,t71671),(4,t71672),(8,t71673)])
theorem t39592_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,8,5,0,6] [] [] t39592 = true := by
  dsimp only [t39592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71670_ok,t71671_ok,t71672_ok,t71673_ok]
  decide +kernel
def t39591 : CertTree := (.branch false t71666 [(2,t71667),(6,t71668),(8,t71669)])
theorem t39591_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,0,5,0,6] [] [] t39591 = true := by
  dsimp only [t39591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71666_ok,t71667_ok,t71668_ok,t71669_ok]
  decide +kernel
def t39590 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t39590_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,0,5,0,6] [] [] t39590 = true := by
  decide +kernel
def t39589 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t39589_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,5,0,6] [8] [] t39589 = true := by
  decide +kernel
def t39588 : CertTree := (.branch false t71662 [(2,t71663),(5,t71664),(6,t71665)])
theorem t39588_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,0,5,8,6] [] [] t39588 = true := by
  dsimp only [t39588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71662_ok,t71663_ok,t71664_ok,t71665_ok]
  decide +kernel
def t39587 : CertTree := (.branch false t71658 [(2,t71659),(5,t71660),(8,t71661)])
theorem t39587_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,8,5,0,6] [] [] t39587 = true := by
  dsimp only [t39587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71658_ok,t71659_ok,t71660_ok,t71661_ok]
  decide +kernel
def t39586 : CertTree := (.branch false t71654 [(2,t71655),(6,t71656),(8,t71657)])
theorem t39586_ok : checkTreeNode 11 72 9 [1,2,0,4,7,8,0,5,0,6] [] [] t39586 = true := by
  dsimp only [t39586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71654_ok,t71655_ok,t71656_ok,t71657_ok]
  decide +kernel
def t39585 : CertTree := (.conflictDup 0 3 3 5)
theorem t39585_ok : checkTreeNode 11 72 9 [1,2,8,4,7,0,0,5,0,6] [] [] t39585 = true := by
  decide +kernel
def t39584 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39584_ok : checkTreeNode 11 72 9 [1,2,0,4,7,0,0,5,0,6] [8] [] t39584 = true := by
  decide +kernel
def t39583 : CertTree := (.conflictDup 6 8 8 10)
theorem t39583_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,8,5,6,7] [] [] t39583 = true := by
  decide +kernel
def t39582 : CertTree := (.branch false t71650 [(2,t71651),(4,t71652),(6,t71653)])
theorem t39582_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,0,5,6,7] [] [] t39582 = true := by
  dsimp only [t39582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71650_ok,t71651_ok,t71652_ok,t71653_ok]
  decide +kernel
def t39581 : CertTree := (.branch false t71646 [(2,t71647),(5,t71648),(6,t71649)])
theorem t39581_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,0,5,6,7] [] [] t39581 = true := by
  dsimp only [t39581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71646_ok,t71647_ok,t71648_ok,t71649_ok]
  decide +kernel
def t39580 : CertTree := (.conflictDup 0 3 7 9)
theorem t39580_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,0,5,6,7] [] [] t39580 = true := by
  decide +kernel
def t39579 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39579_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,0,5,6,7] [8] [] t39579 = true := by
  decide +kernel
def t39578 : CertTree := (.branch false t71642 [(2,t71643),(4,t71644),(5,t71645)])
theorem t39578_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,5,6,8] [] [] t39578 = true := by
  dsimp only [t39578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71642_ok,t71643_ok,t71644_ok,t71645_ok]
  decide +kernel
def t39577 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t39577_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,7,5,6,0] [] [] t39577 = true := by
  decide +kernel
def t39576 : CertTree := (.conflictDup 3 5 6 8)
theorem t39576_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,7,5,6,0] [] [] t39576 = true := by
  decide +kernel
def t39575 : CertTree := (.conflictDup 0 3 7 9)
theorem t39575_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,7,5,6,0] [] [] t39575 = true := by
  decide +kernel
def t39574 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t39574_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,7,5,6,0] [8] [] t39574 = true := by
  decide +kernel
def t39573 : CertTree := (.branch false t71638 [(2,t71639),(4,t71640),(6,t71641)])
theorem t39573_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,5,6,8] [] [] t39573 = true := by
  dsimp only [t39573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71638_ok,t71639_ok,t71640_ok,t71641_ok]
  decide +kernel
def t39572 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t39572_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,8,5,6,0] [] [] t39572 = true := by
  decide +kernel
def t39571 : CertTree := (.branch false t71634 [(2,t71635),(6,t71636),(9,t71637)])
theorem t39571_ok : checkTreeNode 11 72 9 [1,2,0,4,8,7,0,5,6,0] [] [] t39571 = true := by
  dsimp only [t39571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71634_ok,t71635_ok,t71636_ok,t71637_ok]
  decide +kernel
def t39570 : CertTree := (.conflictDup 0 3 7 9)
theorem t39570_ok : checkTreeNode 11 72 9 [1,2,8,4,0,7,0,5,6,0] [] [] t39570 = true := by
  decide +kernel
def t39569 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t39569_ok : checkTreeNode 11 72 9 [1,2,0,4,0,7,0,5,6,0] [8] [] t39569 = true := by
  decide +kernel
def t39568 : CertTree := (.branch false t71630 [(2,t71631),(4,t71632),(5,t71633)])
theorem t39568_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,5,8,7] [] [] t39568 = true := by
  dsimp only [t39568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71630_ok,t71631_ok,t71632_ok,t71633_ok]
  decide +kernel
def t39567 : CertTree := (.branch false t71626 [(2,t71627),(4,t71628),(8,t71629)])
theorem t39567_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,6,5,0,7] [] [] t39567 = true := by
  dsimp only [t39567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71626_ok,t71627_ok,t71628_ok,t71629_ok]
  decide +kernel
def t39566 : CertTree := (.branch false t71622 [(2,t71623),(5,t71624),(8,t71625)])
theorem t39566_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,6,5,0,7] [] [] t39566 = true := by
  dsimp only [t39566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71622_ok,t71623_ok,t71624_ok,t71625_ok]
  decide +kernel
def t39565 : CertTree := (.conflictDup 0 3 6 8)
theorem t39565_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,6,5,0,7] [] [] t39565 = true := by
  decide +kernel
def t39564 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t39564_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,5,0,7] [8] [] t39564 = true := by
  decide +kernel
def t39563 : CertTree := (.branch false t71618 [(2,t71619),(4,t71620),(5,t71621)])
theorem t39563_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,5,7,8] [] [] t39563 = true := by
  dsimp only [t39563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71618_ok,t71619_ok,t71620_ok,t71621_ok]
  decide +kernel
def t39562 : CertTree := (.dual 6 [(1,p 0x2a529229481e394824418820c2)] [])
theorem t39562_ok : checkTreeNode 11 72 9 [1,2,0,4,0,8,6,5,7,0] [] [] t39562 = true := by
  decide +kernel
def t39561 : CertTree := (.conflictDup 3 5 7 9)
theorem t39561_ok : checkTreeNode 11 72 9 [1,2,0,4,8,0,6,5,7,0] [] [] t39561 = true := by
  decide +kernel
def t39560 : CertTree := (.conflictDup 2 4 7 9)
theorem t39560_ok : checkTreeNode 11 72 9 [1,2,8,4,0,0,6,5,7,0] [] [] t39560 = true := by
  decide +kernel
def t39559 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t39559_ok : checkTreeNode 11 72 9 [1,2,0,4,0,0,6,5,7,0] [8] [] t39559 = true := by
  decide +kernel
def t39558 : CertTree := (.branch false t71614 [(2,t71615),(4,t71616),(6,t71617)])
theorem t39558_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,5,8,7] [] [] t39558 = true := by
  dsimp only [t39558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71614_ok,t71615_ok,t71616_ok,t71617_ok]
  decide +kernel
def t39557 : CertTree := (.branch false t71610 [(2,t71611),(4,t71612),(8,t71613)])
theorem t39557_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,8,5,0,7] [] [] t39557 = true := by
  dsimp only [t39557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71610_ok,t71611_ok,t71612_ok,t71613_ok]
  decide +kernel
def t39556 : CertTree := (.branch false t71606 [(2,t71607),(6,t71608),(8,t71609)])
theorem t39556_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,0,5,0,7] [] [] t39556 = true := by
  dsimp only [t39556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71606_ok,t71607_ok,t71608_ok,t71609_ok]
  decide +kernel
def t39555 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t39555_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,0,5,0,7] [] [] t39555 = true := by
  decide +kernel
def t39554 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t39554_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,5,0,7] [8] [] t39554 = true := by
  decide +kernel
def t39553 : CertTree := (.branch false t71602 [(2,t71603),(4,t71604),(6,t71605)])
theorem t39553_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,5,7,8] [] [] t39553 = true := by
  dsimp only [t39553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71602_ok,t71603_ok,t71604_ok,t71605_ok]
  decide +kernel
def t39552 : CertTree := (.dual 6 [(1,p 0x2a529229481e394824418820c2)] [])
theorem t39552_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,8,5,7,0] [] [] t39552 = true := by
  decide +kernel
def t39551 : CertTree := (.conflictDup 3 5 7 9)
theorem t39551_ok : checkTreeNode 11 72 9 [1,2,0,4,8,6,0,5,7,0] [] [] t39551 = true := by
  decide +kernel
def t39550 : CertTree := (.conflictDup 2 4 7 9)
theorem t39550_ok : checkTreeNode 11 72 9 [1,2,8,4,0,6,0,5,7,0] [] [] t39550 = true := by
  decide +kernel
def t39549 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t39549_ok : checkTreeNode 11 72 9 [1,2,0,4,0,6,0,5,7,0] [8] [] t39549 = true := by
  decide +kernel
def t39548 : CertTree := (.branch false t71598 [(2,t71599),(5,t71600),(6,t71601)])
theorem t39548_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,5,8,7] [] [] t39548 = true := by
  dsimp only [t39548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71598_ok,t71599_ok,t71600_ok,t71601_ok]
  decide +kernel
def t39547 : CertTree := (.branch false t71594 [(2,t71595),(5,t71596),(8,t71597)])
theorem t39547_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,8,5,0,7] [] [] t39547 = true := by
  dsimp only [t39547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71594_ok,t71595_ok,t71596_ok,t71597_ok]
  decide +kernel
def t39546 : CertTree := (.branch false t71590 [(2,t71591),(6,t71592),(8,t71593)])
theorem t39546_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,0,5,0,7] [] [] t39546 = true := by
  dsimp only [t39546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71590_ok,t71591_ok,t71592_ok,t71593_ok]
  decide +kernel
def t39545 : CertTree := (.conflictDup 1 3 3 5)
theorem t39545_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,0,5,0,7] [] [] t39545 = true := by
  decide +kernel
def t39544 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39544_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,5,0,7] [8] [] t39544 = true := by
  decide +kernel
def t39543 : CertTree := (.branch false t71586 [(2,t71587),(5,t71588),(6,t71589)])
theorem t39543_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,5,7,8] [] [] t39543 = true := by
  dsimp only [t39543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71586_ok,t71587_ok,t71588_ok,t71589_ok]
  decide +kernel
def t39542 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t39542_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,8,5,7,0] [] [] t39542 = true := by
  decide +kernel
def t39541 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t39541_ok : checkTreeNode 11 72 9 [1,2,0,4,6,8,0,5,7,0] [] [] t39541 = true := by
  decide +kernel
def t39540 : CertTree := (.conflictDup 2 4 7 9)
theorem t39540_ok : checkTreeNode 11 72 9 [1,2,8,4,6,0,0,5,7,0] [] [] t39540 = true := by
  decide +kernel
def t39539 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39539_ok : checkTreeNode 11 72 9 [1,2,0,4,6,0,0,5,7,0] [8] [] t39539 = true := by
  decide +kernel
def t19103 : CertTree := (.branch false t39599 [(2,t39600),(4,t39601),(5,t39602),(6,t39603)])
theorem t19103_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,5,7,6] [] [] t19103 = true := by
  dsimp only [t19103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39599_ok,t39600_ok,t39601_ok,t39602_ok,t39603_ok]
  decide +kernel
def t19102 : CertTree := (.branch false t39594 [(2,t39595),(4,t39596),(5,t39597),(8,t39598)])
theorem t19102_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,7,5,0,6] [] [] t19102 = true := by
  dsimp only [t19102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39594_ok,t39595_ok,t39596_ok,t39597_ok,t39598_ok]
  decide +kernel
def t19101 : CertTree := (.branch false t39589 [(2,t39590),(4,t39591),(6,t39592),(8,t39593)])
theorem t19101_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,0,5,0,6] [] [] t19101 = true := by
  dsimp only [t19101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39589_ok,t39590_ok,t39591_ok,t39592_ok,t39593_ok]
  decide +kernel
def t19100 : CertTree := (.branch false t39584 [(2,t39585),(5,t39586),(6,t39587),(8,t39588)])
theorem t19100_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,0,5,0,6] [] [] t19100 = true := by
  dsimp only [t19100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39584_ok,t39585_ok,t39586_ok,t39587_ok,t39588_ok]
  decide +kernel
def t19099 : CertTree := (.dual 10000 [(833,p 0xa94941144d18a40c51852882942),(1667,p 0x152928228962948)] [])
theorem t19099_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,0,5,0,6] [] [] t19099 = true := by
  decide +kernel
def t19098 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t19098_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,5,0,6] [7] [] t19098 = true := by
  decide +kernel
def t19097 : CertTree := (.branch false t39579 [(2,t39580),(4,t39581),(5,t39582),(6,t39583)])
theorem t19097_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,5,6,7] [] [] t19097 = true := by
  dsimp only [t19097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39579_ok,t39580_ok,t39581_ok,t39582_ok,t39583_ok]
  decide +kernel
def t19096 : CertTree := (.branch false t39574 [(2,t39575),(4,t39576),(5,t39577),(9,t39578)])
theorem t19096_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,7,5,6,0] [] [] t19096 = true := by
  dsimp only [t19096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39574_ok,t39575_ok,t39576_ok,t39577_ok,t39578_ok]
  decide +kernel
def t19095 : CertTree := (.branch false t39569 [(2,t39570),(4,t39571),(6,t39572),(9,t39573)])
theorem t19095_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,0,5,6,0] [] [] t19095 = true := by
  dsimp only [t19095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39569_ok,t39570_ok,t39571_ok,t39572_ok,t39573_ok]
  decide +kernel
def t19094 : CertTree := (.conflictDup 3 5 7 9)
theorem t19094_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,0,5,6,0] [] [] t19094 = true := by
  decide +kernel
def t19093 : CertTree := (.conflictDup 2 4 7 9)
theorem t19093_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,0,5,6,0] [] [] t19093 = true := by
  decide +kernel
def t19092 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t19092_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,0,5,6,0] [7] [] t19092 = true := by
  decide +kernel
def t19091 : CertTree := (.branch false t39564 [(2,t39565),(4,t39566),(5,t39567),(8,t39568)])
theorem t19091_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,5,0,7] [] [] t19091 = true := by
  dsimp only [t19091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39564_ok,t39565_ok,t39566_ok,t39567_ok,t39568_ok]
  decide +kernel
def t19090 : CertTree := (.branch false t39559 [(2,t39560),(4,t39561),(5,t39562),(9,t39563)])
theorem t19090_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,5,7,0] [] [] t19090 = true := by
  dsimp only [t19090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39559_ok,t39560_ok,t39561_ok,t39562_ok,t39563_ok]
  decide +kernel
def t19089 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19089_ok : checkTreeNode 11 72 8 [1,2,0,4,0,7,6,5,0,0] [] [] t19089 = true := by
  decide +kernel
def t19088 : CertTree := (.conflictDup 3 5 6 8)
theorem t19088_ok : checkTreeNode 11 72 8 [1,2,0,4,7,0,6,5,0,0] [] [] t19088 = true := by
  decide +kernel
def t19087 : CertTree := (.conflictDup 2 4 6 8)
theorem t19087_ok : checkTreeNode 11 72 8 [1,2,7,4,0,0,6,5,0,0] [] [] t19087 = true := by
  decide +kernel
def t19086 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t19086_ok : checkTreeNode 11 72 8 [1,2,0,4,0,0,6,5,0,0] [7] [] t19086 = true := by
  decide +kernel
def t19085 : CertTree := (.branch false t39554 [(2,t39555),(4,t39556),(6,t39557),(8,t39558)])
theorem t19085_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,5,0,7] [] [] t19085 = true := by
  dsimp only [t19085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39554_ok,t39555_ok,t39556_ok,t39557_ok,t39558_ok]
  decide +kernel
def t19084 : CertTree := (.branch false t39549 [(2,t39550),(4,t39551),(6,t39552),(9,t39553)])
theorem t19084_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,5,7,0] [] [] t19084 = true := by
  dsimp only [t19084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39549_ok,t39550_ok,t39551_ok,t39552_ok,t39553_ok]
  decide +kernel
def t19083 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19083_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,7,5,0,0] [] [] t19083 = true := by
  decide +kernel
def t19082 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19082_ok : checkTreeNode 11 72 8 [1,2,0,4,7,6,0,5,0,0] [] [] t19082 = true := by
  decide +kernel
def t19081 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19081_ok : checkTreeNode 11 72 8 [1,2,7,4,0,6,0,5,0,0] [] [] t19081 = true := by
  decide +kernel
def t19080 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19080_ok : checkTreeNode 11 72 8 [1,2,0,4,0,6,0,5,0,0] [7] [] t19080 = true := by
  decide +kernel
def t19079 : CertTree := (.branch false t39544 [(2,t39545),(5,t39546),(6,t39547),(8,t39548)])
theorem t19079_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,5,0,7] [] [] t19079 = true := by
  dsimp only [t19079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39544_ok,t39545_ok,t39546_ok,t39547_ok,t39548_ok]
  decide +kernel
def t19078 : CertTree := (.branch false t39539 [(2,t39540),(5,t39541),(6,t39542),(9,t39543)])
theorem t19078_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,5,7,0] [] [] t19078 = true := by
  dsimp only [t19078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39539_ok,t39540_ok,t39541_ok,t39542_ok,t39543_ok]
  decide +kernel
def t19077 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19077_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,7,5,0,0] [] [] t19077 = true := by
  decide +kernel
def t19076 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(3333,p 0x2a4a52)] [])
theorem t19076_ok : checkTreeNode 11 72 8 [1,2,0,4,6,7,0,5,0,0] [] [] t19076 = true := by
  decide +kernel
def t19075 : CertTree := (.conflictDup 0 3 3 5)
theorem t19075_ok : checkTreeNode 11 72 8 [1,2,7,4,6,0,0,5,0,0] [] [] t19075 = true := by
  decide +kernel
def t19074 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t19074_ok : checkTreeNode 11 72 8 [1,2,0,4,6,0,0,5,0,0] [7] [] t19074 = true := by
  decide +kernel
def t6946 : CertTree := (.branch false t19098 [(2,t19099),(4,t19100),(5,t19101),(6,t19102),(8,t19103)])
theorem t6946_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,5,0,6] [] [] t6946 = true := by
  dsimp only [t6946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19098_ok,t19099_ok,t19100_ok,t19101_ok,t19102_ok,t19103_ok]
  decide +kernel
def t6945 : CertTree := (.branch false t19092 [(2,t19093),(4,t19094),(5,t19095),(6,t19096),(9,t19097)])
theorem t6945_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,5,6,0] [] [] t6945 = true := by
  dsimp only [t6945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19092_ok,t19093_ok,t19094_ok,t19095_ok,t19096_ok,t19097_ok]
  decide +kernel
def t6944 : CertTree := (.branch false t19086 [(2,t19087),(4,t19088),(5,t19089),(8,t19090),(9,t19091)])
theorem t6944_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,6,5,0,0] [] [] t6944 = true := by
  dsimp only [t6944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19086_ok,t19087_ok,t19088_ok,t19089_ok,t19090_ok,t19091_ok]
  decide +kernel
def t6943 : CertTree := (.branch false t19080 [(2,t19081),(4,t19082),(6,t19083),(8,t19084),(9,t19085)])
theorem t6943_ok : checkTreeNode 11 72 7 [1,2,0,4,0,6,0,5,0,0] [] [] t6943 = true := by
  dsimp only [t6943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19080_ok,t19081_ok,t19082_ok,t19083_ok,t19084_ok,t19085_ok]
  decide +kernel
def t6942 : CertTree := (.branch false t19074 [(2,t19075),(5,t19076),(6,t19077),(8,t19078),(9,t19079)])
theorem t6942_ok : checkTreeNode 11 72 7 [1,2,0,4,6,0,0,5,0,0] [] [] t6942 = true := by
  dsimp only [t6942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19074_ok,t19075_ok,t19076_ok,t19077_ok,t19078_ok,t19079_ok]
  decide +kernel
def t6941 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t6941_ok : checkTreeNode 11 72 7 [1,2,6,4,0,0,0,5,0,0] [] [] t6941 = true := by
  decide +kernel
def t6940 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t6940_ok : checkTreeNode 11 72 7 [1,2,0,4,0,0,0,5,0,0] [6] [] t6940 = true := by
  decide +kernel
def t1984 : CertTree := (.dual 8 [(1,p 0x5555513c731458a41852082902),(2,p 0x2a9a279a318a),(2,p 0x2a9a239ce)] [])
theorem t1984_ok : checkTreeNode 11 72 6 [1,2,5,0,4,0,0,0,0,0] [] [] t1984 = true := by
  decide +kernel
def t1983 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f34518828c2),(2,p 0xaaaaaa88e628d2c418820c2),(2,p 0xaaaa9e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t1983_ok : checkTreeNode 11 72 6 [1,2,0,0,4,0,0,0,0,0] [5] [] t1983 = true := by
  decide +kernel
def t1980 : CertTree := (.branch false t6940 [(2,t6941),(4,t6942),(5,t6943),(6,t6944),(8,t6945),(9,t6946)])
theorem t1980_ok : checkTreeNode 11 72 6 [1,2,0,4,0,0,0,5,0,0] [] [] t1980 = true := by
  dsimp only [t1980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6940_ok,t6941_ok,t6942_ok,t6943_ok,t6944_ok,t6945_ok,t6946_ok]
  decide +kernel
end Pure11L72
