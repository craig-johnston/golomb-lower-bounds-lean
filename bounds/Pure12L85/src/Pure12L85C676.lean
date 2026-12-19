import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207187 : CertTree := (.conflictDup 1 5 7 11)
theorem t207187_ok : checkTreeNode 12 85 15 [3,1,14,6,9,11,8,13,10,2,5] [] [] t207187 = true := by
  decide +kernel
def t207186 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207186_ok : checkTreeNode 12 85 15 [3,1,0,6,9,11,8,13,10,2,5] [14] [] t207186 = true := by
  decide +kernel
def t199258 : CertTree := (.branch false t207186 [(2,t207187)])
theorem t199258_ok : checkTreeNode 12 85 14 [3,1,0,6,9,11,8,13,10,2,5] [] [] t199258 = true := by
  dsimp only [t199258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207186_ok,t207187_ok]
  decide +kernel
def t199257 : CertTree := (.conflictDup 0 3 8 11)
theorem t199257_ok : checkTreeNode 12 85 14 [3,1,13,6,9,11,8,0,10,2,5] [] [] t199257 = true := by
  decide +kernel
def t199256 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199256_ok : checkTreeNode 12 85 14 [3,1,0,6,9,11,8,0,10,2,5] [13] [] t199256 = true := by
  decide +kernel
def t199255 : CertTree := (.conflictDup 2 4 8 11)
theorem t199255_ok : checkTreeNode 12 85 14 [3,1,13,6,10,8,9,11,12,2,5] [] [] t199255 = true := by
  decide +kernel
def t199254 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199254_ok : checkTreeNode 12 85 14 [3,1,0,6,10,8,9,11,12,2,5] [13] [] t199254 = true := by
  decide +kernel
def t199253 : CertTree := (.conflictDup 3 6 7 10)
theorem t199253_ok : checkTreeNode 12 85 14 [3,1,0,6,8,11,9,13,10,2,5] [] [] t199253 = true := by
  decide +kernel
def t199252 : CertTree := (.conflictDup 0 3 8 11)
theorem t199252_ok : checkTreeNode 12 85 14 [3,1,13,6,8,11,9,0,10,2,5] [] [] t199252 = true := by
  decide +kernel
def t199251 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199251_ok : checkTreeNode 12 85 14 [3,1,0,6,8,11,9,0,10,2,5] [13] [] t199251 = true := by
  decide +kernel
def t181442 : CertTree := (.conflictDup 3 6 7 11)
theorem t181442_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,9,8,12,2,5] [] [] t181442 = true := by
  decide +kernel
def t181441 : CertTree := (.conflictDup 2 5 5 8)
theorem t181441_ok : checkTreeNode 12 85 13 [3,1,12,6,10,11,9,8,0,2,5] [] [] t181441 = true := by
  decide +kernel
def t181440 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181440_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,9,8,0,2,5] [12] [] t181440 = true := by
  decide +kernel
def t181439 : CertTree := (.conflictDup 5 7 8 11)
theorem t181439_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,10,8,12,2,5] [] [] t181439 = true := by
  decide +kernel
def t181438 : CertTree := (.conflictDup 2 4 6 8)
theorem t181438_ok : checkTreeNode 12 85 13 [3,1,12,6,11,9,10,8,0,2,5] [] [] t181438 = true := by
  decide +kernel
def t181437 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181437_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,10,8,0,2,5] [12] [] t181437 = true := by
  decide +kernel
def t181436 : CertTree := (.conflictDup 4 6 7 9)
theorem t181436_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,10,8,12,2,5] [] [] t181436 = true := by
  decide +kernel
def t181435 : CertTree := (.conflictDup 2 4 6 8)
theorem t181435_ok : checkTreeNode 12 85 13 [3,1,12,6,9,11,10,8,0,2,5] [] [] t181435 = true := by
  decide +kernel
def t181434 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181434_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,10,8,0,2,5] [12] [] t181434 = true := by
  decide +kernel
def t181433 : CertTree := (.conflictDup 4 6 7 10)
theorem t181433_ok : checkTreeNode 12 85 13 [3,1,0,6,10,12,8,9,11,2,5] [] [] t181433 = true := by
  decide +kernel
def t181432 : CertTree := (.conflictDup 2 4 8 11)
theorem t181432_ok : checkTreeNode 12 85 13 [3,1,12,6,10,0,8,9,11,2,5] [] [] t181432 = true := by
  decide +kernel
def t181431 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181431_ok : checkTreeNode 12 85 13 [3,1,0,6,10,0,8,9,11,2,5] [12] [] t181431 = true := by
  decide +kernel
def t181430 : CertTree := (.conflictDup 5 7 8 11)
theorem t181430_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,8,9,12,2,5] [] [] t181430 = true := by
  decide +kernel
def t181429 : CertTree := (.conflictDup 2 5 5 8)
theorem t181429_ok : checkTreeNode 12 85 13 [3,1,12,6,10,11,8,9,0,2,5] [] [] t181429 = true := by
  decide +kernel
def t181428 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181428_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,8,9,0,2,5] [12] [] t181428 = true := by
  decide +kernel
def t181427 : CertTree := (.conflictDup 3 6 7 10)
theorem t181427_ok : checkTreeNode 12 85 13 [3,1,0,6,10,9,8,12,11,2,5] [] [] t181427 = true := by
  decide +kernel
def t181426 : CertTree := (.conflictDup 2 4 8 11)
theorem t181426_ok : checkTreeNode 12 85 13 [3,1,12,6,10,9,8,0,11,2,5] [] [] t181426 = true := by
  decide +kernel
def t181425 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181425_ok : checkTreeNode 12 85 13 [3,1,0,6,10,9,8,0,11,2,5] [12] [] t181425 = true := by
  decide +kernel
def t181424 : CertTree := (.branch false t199256 [(2,t199257),(7,t199258)])
theorem t181424_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,8,0,10,2,5] [] [] t181424 = true := by
  dsimp only [t181424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199256_ok,t199257_ok,t199258_ok]
  decide +kernel
def t181423 : CertTree := (.conflictDup 5 7 8 11)
theorem t181423_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,8,10,12,2,5] [] [] t181423 = true := by
  decide +kernel
def t181422 : CertTree := (.conflictDup 2 4 6 8)
theorem t181422_ok : checkTreeNode 12 85 13 [3,1,12,6,9,11,8,10,0,2,5] [] [] t181422 = true := by
  decide +kernel
def t181421 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181421_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,8,10,0,2,5] [12] [] t181421 = true := by
  decide +kernel
def t181420 : CertTree := (.conflictDup 5 7 8 11)
theorem t181420_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,11,9,12,2,5] [] [] t181420 = true := by
  decide +kernel
def t181419 : CertTree := (.conflictDup 2 5 5 8)
theorem t181419_ok : checkTreeNode 12 85 13 [3,1,12,6,10,8,11,9,0,2,5] [] [] t181419 = true := by
  decide +kernel
def t181418 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181418_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,11,9,0,2,5] [12] [] t181418 = true := by
  decide +kernel
def t181417 : CertTree := (.conflictDup 3 5 8 11)
theorem t181417_ok : checkTreeNode 12 85 13 [3,1,0,6,12,8,9,10,11,2,5] [] [] t181417 = true := by
  decide +kernel
def t181416 : CertTree := (.conflictDup 2 4 8 11)
theorem t181416_ok : checkTreeNode 12 85 13 [3,1,12,6,0,8,9,10,11,2,5] [] [] t181416 = true := by
  decide +kernel
def t181415 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181415_ok : checkTreeNode 12 85 13 [3,1,0,6,0,8,9,10,11,2,5] [12] [] t181415 = true := by
  decide +kernel
def t181414 : CertTree := (.branch false t199254 [(2,t199255)])
theorem t181414_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,9,11,12,2,5] [] [] t181414 = true := by
  dsimp only [t181414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199254_ok,t199255_ok]
  decide +kernel
def t181413 : CertTree := (.conflictDup 2 5 5 8)
theorem t181413_ok : checkTreeNode 12 85 13 [3,1,12,6,10,8,9,11,0,2,5] [] [] t181413 = true := by
  decide +kernel
def t181412 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181412_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,9,11,0,2,5] [12] [] t181412 = true := by
  decide +kernel
def t181411 : CertTree := (.conflictDup 5 7 8 11)
theorem t181411_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,11,10,12,2,5] [] [] t181411 = true := by
  decide +kernel
def t181410 : CertTree := (.conflictDup 1 4 5 7)
theorem t181410_ok : checkTreeNode 12 85 13 [3,1,12,6,9,8,11,10,0,2,5] [] [] t181410 = true := by
  decide +kernel
def t181409 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181409_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,11,10,0,2,5] [12] [] t181409 = true := by
  decide +kernel
def t181408 : CertTree := (.conflictDup 3 6 7 9)
theorem t181408_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,10,11,12,2,5] [] [] t181408 = true := by
  decide +kernel
def t181407 : CertTree := (.conflictDup 2 4 5 7)
theorem t181407_ok : checkTreeNode 12 85 13 [3,1,12,6,9,8,10,11,0,2,5] [] [] t181407 = true := by
  decide +kernel
def t181406 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181406_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,10,11,0,2,5] [12] [] t181406 = true := by
  decide +kernel
def t181405 : CertTree := (.conflictDup 5 7 7 10)
theorem t181405_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,10,9,11,2,5] [] [] t181405 = true := by
  decide +kernel
def t181404 : CertTree := (.conflictDup 2 4 8 11)
theorem t181404_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,10,9,11,2,5] [] [] t181404 = true := by
  decide +kernel
def t181403 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181403_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,10,9,11,2,5] [12] [] t181403 = true := by
  decide +kernel
def t181402 : CertTree := (.conflictDup 3 5 8 10)
theorem t181402_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,11,9,12,2,5] [] [] t181402 = true := by
  decide +kernel
def t181401 : CertTree := (.conflictDup 0 5 5 8)
theorem t181401_ok : checkTreeNode 12 85 13 [3,1,12,6,8,10,11,9,0,2,5] [] [] t181401 = true := by
  decide +kernel
def t181400 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181400_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,11,9,0,2,5] [12] [] t181400 = true := by
  decide +kernel
def t181399 : CertTree := (.branch false t199251 [(2,t199252),(7,t199253)])
theorem t181399_ok : checkTreeNode 12 85 13 [3,1,0,6,8,11,9,0,10,2,5] [] [] t181399 = true := by
  dsimp only [t181399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199251_ok,t199252_ok,t199253_ok]
  decide +kernel
def t181398 : CertTree := (.conflictDup 5 7 7 9)
theorem t181398_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,9,10,11,2,5] [] [] t181398 = true := by
  decide +kernel
def t181397 : CertTree := (.conflictDup 2 4 8 11)
theorem t181397_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,9,10,11,2,5] [] [] t181397 = true := by
  decide +kernel
def t181396 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181396_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,9,10,11,2,5] [12] [] t181396 = true := by
  decide +kernel
def t181395 : CertTree := (.conflictDup 5 7 8 11)
theorem t181395_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,9,11,12,2,5] [] [] t181395 = true := by
  decide +kernel
def t181394 : CertTree := (.conflictDup 0 5 5 8)
theorem t181394_ok : checkTreeNode 12 85 13 [3,1,12,6,8,10,9,11,0,2,5] [] [] t181394 = true := by
  decide +kernel
def t181393 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181393_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,9,11,0,2,5] [12] [] t181393 = true := by
  decide +kernel
def t181392 : CertTree := (.conflictDup 3 5 8 10)
theorem t181392_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,11,10,12,2,5] [] [] t181392 = true := by
  decide +kernel
def t181391 : CertTree := (.conflictDup 0 5 5 8)
theorem t181391_ok : checkTreeNode 12 85 13 [3,1,12,6,8,9,11,10,0,2,5] [] [] t181391 = true := by
  decide +kernel
def t181390 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181390_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,11,10,0,2,5] [12] [] t181390 = true := by
  decide +kernel
def t181389 : CertTree := (.conflictDup 3 6 7 9)
theorem t181389_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,10,12,11,2,5] [] [] t181389 = true := by
  decide +kernel
def t181388 : CertTree := (.conflictDup 2 4 8 11)
theorem t181388_ok : checkTreeNode 12 85 13 [3,1,12,6,8,9,10,0,11,2,5] [] [] t181388 = true := by
  decide +kernel
def t181387 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181387_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,10,0,11,2,5] [12] [] t181387 = true := by
  decide +kernel
def t181386 : CertTree := (.conflictDup 5 7 8 11)
theorem t181386_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,10,11,12,2,5] [] [] t181386 = true := by
  decide +kernel
def t181385 : CertTree := (.conflictDup 0 5 5 8)
theorem t181385_ok : checkTreeNode 12 85 13 [3,1,12,6,8,9,10,11,0,2,5] [] [] t181385 = true := by
  decide +kernel
def t181384 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181384_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,10,11,0,2,5] [12] [] t181384 = true := by
  decide +kernel
def t150710 : CertTree := (.conflictDup 5 7 7 9)
theorem t150710_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,9,8,11,2,5] [] [] t150710 = true := by
  decide +kernel
def t150709 : CertTree := (.conflictDup 3 5 6 8)
theorem t150709_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,9,8,0,2,5] [] [] t150709 = true := by
  decide +kernel
def t150708 : CertTree := (.conflictDup 2 4 6 8)
theorem t150708_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,9,8,0,2,5] [] [] t150708 = true := by
  decide +kernel
def t150707 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150707_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,9,8,0,2,5] [11] [] t150707 = true := by
  decide +kernel
def t150706 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t150706_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,9,8,11,2,5] [] [] t150706 = true := by
  decide +kernel
def t150705 : CertTree := (.branch false t181440 [(2,t181441),(8,t181442)])
theorem t150705_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,9,8,0,2,5] [] [] t150705 = true := by
  dsimp only [t150705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181440_ok,t181441_ok,t181442_ok]
  decide +kernel
def t150704 : CertTree := (.conflictDup 2 4 6 8)
theorem t150704_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,9,8,0,2,5] [] [] t150704 = true := by
  decide +kernel
def t150703 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150703_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,9,8,0,2,5] [11] [] t150703 = true := by
  decide +kernel
def t150702 : CertTree := (.conflictDup 6 8 8 11)
theorem t150702_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,10,8,11,2,5] [] [] t150702 = true := by
  decide +kernel
def t150701 : CertTree := (.branch false t181437 [(2,t181438),(8,t181439)])
theorem t150701_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,10,8,0,2,5] [] [] t150701 = true := by
  dsimp only [t150701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181437_ok,t181438_ok,t181439_ok]
  decide +kernel
def t150700 : CertTree := (.conflictDup 1 4 6 8)
theorem t150700_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,10,8,0,2,5] [] [] t150700 = true := by
  decide +kernel
def t150699 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150699_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,10,8,0,2,5] [11] [] t150699 = true := by
  decide +kernel
def t150698 : CertTree := (.conflictDup 4 6 7 9)
theorem t150698_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,0,8,11,2,5] [] [] t150698 = true := by
  decide +kernel
def t150697 : CertTree := (.conflictDup 4 6 6 8)
theorem t150697_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,11,8,0,2,5] [] [] t150697 = true := by
  decide +kernel
def t150696 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t150696_ok : checkTreeNode 12 85 12 [3,1,11,6,10,9,0,8,0,2,5] [] [] t150696 = true := by
  decide +kernel
def t150695 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150695_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,0,8,0,2,5] [11] [] t150695 = true := by
  decide +kernel
def t150694 : CertTree := (.conflictDup 6 8 8 11)
theorem t150694_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,10,8,11,2,5] [] [] t150694 = true := by
  decide +kernel
def t150693 : CertTree := (.branch false t181434 [(2,t181435),(8,t181436)])
theorem t150693_ok : checkTreeNode 12 85 12 [3,1,0,6,9,11,10,8,0,2,5] [] [] t150693 = true := by
  dsimp only [t150693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181434_ok,t181435_ok,t181436_ok]
  decide +kernel
def t150692 : CertTree := (.conflictDup 1 4 6 8)
theorem t150692_ok : checkTreeNode 12 85 12 [3,1,11,6,9,0,10,8,0,2,5] [] [] t150692 = true := by
  decide +kernel
def t150691 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150691_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,10,8,0,2,5] [11] [] t150691 = true := by
  decide +kernel
def t150690 : CertTree := (.conflictDup 4 6 7 9)
theorem t150690_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,0,8,11,2,5] [] [] t150690 = true := by
  decide +kernel
def t150689 : CertTree := (.conflictDup 4 6 6 8)
theorem t150689_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,11,8,0,2,5] [] [] t150689 = true := by
  decide +kernel
def t150688 : CertTree := (.conflictDup 0 3 3 5)
theorem t150688_ok : checkTreeNode 12 85 12 [3,1,11,6,9,10,0,8,0,2,5] [] [] t150688 = true := by
  decide +kernel
def t150687 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150687_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,0,8,0,2,5] [11] [] t150687 = true := by
  decide +kernel
def t150686 : CertTree := (.conflictDup 5 7 8 11)
theorem t150686_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,9,11,2,5] [] [] t150686 = true := by
  decide +kernel
def t150685 : CertTree := (.conflictDup 3 5 6 8)
theorem t150685_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,8,9,0,2,5] [] [] t150685 = true := by
  decide +kernel
def t150684 : CertTree := (.conflictDup 2 4 6 8)
theorem t150684_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,8,9,0,2,5] [] [] t150684 = true := by
  decide +kernel
def t150683 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150683_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,9,0,2,5] [11] [] t150683 = true := by
  decide +kernel
def t150682 : CertTree := (.branch false t181431 [(2,t181432),(5,t181433)])
theorem t150682_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,8,9,11,2,5] [] [] t150682 = true := by
  dsimp only [t150682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181431_ok,t181432_ok,t181433_ok]
  decide +kernel
def t150681 : CertTree := (.branch false t181428 [(2,t181429),(8,t181430)])
theorem t150681_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,8,9,0,2,5] [] [] t150681 = true := by
  dsimp only [t150681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181428_ok,t181429_ok,t181430_ok]
  decide +kernel
def t150680 : CertTree := (.conflictDup 2 4 6 8)
theorem t150680_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,8,9,0,2,5] [] [] t150680 = true := by
  decide +kernel
def t150679 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150679_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,8,9,0,2,5] [11] [] t150679 = true := by
  decide +kernel
def t150678 : CertTree := (.conflictDup 6 8 8 11)
theorem t150678_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,8,10,11,2,5] [] [] t150678 = true := by
  decide +kernel
def t150677 : CertTree := (.conflictDup 3 5 5 7)
theorem t150677_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,8,10,0,2,5] [] [] t150677 = true := by
  decide +kernel
def t150676 : CertTree := (.conflictDup 1 4 6 8)
theorem t150676_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,8,10,0,2,5] [] [] t150676 = true := by
  decide +kernel
def t150675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150675_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,8,10,0,2,5] [11] [] t150675 = true := by
  decide +kernel
def t150674 : CertTree := (.branch false t181425 [(2,t181426),(7,t181427)])
theorem t150674_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,8,0,11,2,5] [] [] t150674 = true := by
  dsimp only [t150674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181425_ok,t181426_ok,t181427_ok]
  decide +kernel
def t150673 : CertTree := (.conflictDup 4 6 6 8)
theorem t150673_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,8,11,0,2,5] [] [] t150673 = true := by
  decide +kernel
def t150672 : CertTree := (.conflictDup 2 4 5 7)
theorem t150672_ok : checkTreeNode 12 85 12 [3,1,11,6,10,9,8,0,0,2,5] [] [] t150672 = true := by
  decide +kernel
def t150671 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150671_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,8,0,0,2,5] [11] [] t150671 = true := by
  decide +kernel
def t150670 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t150670_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,8,11,10,2,5] [] [] t150670 = true := by
  decide +kernel
def t150669 : CertTree := (.advance 8 10 t181424)
theorem t150669_ok : checkTreeNode 12 85 12 [3,1,0,6,9,11,8,0,10,2,5] [] [] t150669 = true := by
  dsimp only [t150669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181424_ok]
  decide +kernel
def t150668 : CertTree := (.conflictDup 2 4 8 11)
theorem t150668_ok : checkTreeNode 12 85 12 [3,1,11,6,9,0,8,0,10,2,5] [] [] t150668 = true := by
  decide +kernel
def t150667 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150667_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,8,0,10,2,5] [11] [] t150667 = true := by
  decide +kernel
def t150666 : CertTree := (.conflictDup 6 8 8 11)
theorem t150666_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,8,10,11,2,5] [] [] t150666 = true := by
  decide +kernel
def t150665 : CertTree := (.branch false t181421 [(2,t181422),(8,t181423)])
theorem t150665_ok : checkTreeNode 12 85 12 [3,1,0,6,9,11,8,10,0,2,5] [] [] t150665 = true := by
  dsimp only [t150665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181421_ok,t181422_ok,t181423_ok]
  decide +kernel
def t150664 : CertTree := (.conflictDup 1 4 6 8)
theorem t150664_ok : checkTreeNode 12 85 12 [3,1,11,6,9,0,8,10,0,2,5] [] [] t150664 = true := by
  decide +kernel
def t150663 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150663_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,8,10,0,2,5] [11] [] t150663 = true := by
  decide +kernel
def t150662 : CertTree := (.conflictDup 5 7 8 11)
theorem t150662_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,8,0,11,2,5] [] [] t150662 = true := by
  decide +kernel
def t150661 : CertTree := (.conflictDup 4 6 6 8)
theorem t150661_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,8,11,0,2,5] [] [] t150661 = true := by
  decide +kernel
def t150660 : CertTree := (.conflictDup 1 4 5 7)
theorem t150660_ok : checkTreeNode 12 85 12 [3,1,11,6,9,10,8,0,0,2,5] [] [] t150660 = true := by
  decide +kernel
def t150659 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150659_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,8,0,0,2,5] [11] [] t150659 = true := by
  decide +kernel
def t150658 : CertTree := (.conflictDup 5 7 8 11)
theorem t150658_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,9,11,2,5] [] [] t150658 = true := by
  decide +kernel
def t150657 : CertTree := (.conflictDup 4 6 6 8)
theorem t150657_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,10,9,0,2,5] [] [] t150657 = true := by
  decide +kernel
def t150656 : CertTree := (.conflictDup 1 4 5 7)
theorem t150656_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,10,9,0,2,5] [] [] t150656 = true := by
  decide +kernel
def t150655 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150655_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,9,0,2,5] [11] [] t150655 = true := by
  decide +kernel
def t150654 : CertTree := (.conflictDup 4 6 8 11)
theorem t150654_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,0,9,11,2,5] [] [] t150654 = true := by
  decide +kernel
def t150653 : CertTree := (.branch false t181418 [(2,t181419),(8,t181420)])
theorem t150653_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,11,9,0,2,5] [] [] t150653 = true := by
  dsimp only [t150653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181418_ok,t181419_ok,t181420_ok]
  decide +kernel
def t150652 : CertTree := (.conflictDup 1 4 4 6)
theorem t150652_ok : checkTreeNode 12 85 12 [3,1,11,6,10,8,0,9,0,2,5] [] [] t150652 = true := by
  decide +kernel
def t150651 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150651_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,0,9,0,2,5] [11] [] t150651 = true := by
  decide +kernel
def t150650 : CertTree := (.branch false t181415 [(2,t181416),(4,t181417)])
theorem t150650_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,9,10,11,2,5] [] [] t150650 = true := by
  dsimp only [t150650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181415_ok,t181416_ok,t181417_ok]
  decide +kernel
def t150649 : CertTree := (.conflictDup 4 6 6 8)
theorem t150649_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,9,10,0,2,5] [] [] t150649 = true := by
  decide +kernel
def t150648 : CertTree := (.conflictDup 2 4 5 7)
theorem t150648_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,9,10,0,2,5] [] [] t150648 = true := by
  decide +kernel
def t150647 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150647_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,9,10,0,2,5] [11] [] t150647 = true := by
  decide +kernel
def t150646 : CertTree := (.conflictDup 4 6 8 11)
theorem t150646_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,9,0,11,2,5] [] [] t150646 = true := by
  decide +kernel
def t150645 : CertTree := (.branch false t181412 [(2,t181413),(8,t181414)])
theorem t150645_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,9,11,0,2,5] [] [] t150645 = true := by
  dsimp only [t150645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181412_ok,t181413_ok,t181414_ok]
  decide +kernel
def t150644 : CertTree := (.conflictDup 2 4 5 7)
theorem t150644_ok : checkTreeNode 12 85 12 [3,1,11,6,10,8,9,0,0,2,5] [] [] t150644 = true := by
  decide +kernel
def t150643 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150643_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,9,0,0,2,5] [11] [] t150643 = true := by
  decide +kernel
def t150642 : CertTree := (.conflictDup 3 6 7 10)
theorem t150642_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,0,10,11,2,5] [] [] t150642 = true := by
  decide +kernel
def t150641 : CertTree := (.branch false t181409 [(2,t181410),(8,t181411)])
theorem t150641_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,11,10,0,2,5] [] [] t150641 = true := by
  dsimp only [t150641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181409_ok,t181410_ok,t181411_ok]
  decide +kernel
def t150640 : CertTree := (.conflictDup 2 4 4 6)
theorem t150640_ok : checkTreeNode 12 85 12 [3,1,11,6,9,8,0,10,0,2,5] [] [] t150640 = true := by
  decide +kernel
def t150639 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150639_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,0,10,0,2,5] [11] [] t150639 = true := by
  decide +kernel
def t150638 : CertTree := (.conflictDup 5 7 8 11)
theorem t150638_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,10,0,11,2,5] [] [] t150638 = true := by
  decide +kernel
def t150637 : CertTree := (.branch false t181406 [(2,t181407),(8,t181408)])
theorem t150637_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,10,11,0,2,5] [] [] t150637 = true := by
  dsimp only [t150637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181406_ok,t181407_ok,t181408_ok]
  decide +kernel
def t150636 : CertTree := (.conflictDup 1 4 5 7)
theorem t150636_ok : checkTreeNode 12 85 12 [3,1,11,6,9,8,10,0,0,2,5] [] [] t150636 = true := by
  decide +kernel
def t150635 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150635_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,10,0,0,2,5] [11] [] t150635 = true := by
  decide +kernel
def t150634 : CertTree := (.branch false t181403 [(2,t181404),(5,t181405)])
theorem t150634_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,10,9,11,2,5] [] [] t150634 = true := by
  dsimp only [t150634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181403_ok,t181404_ok,t181405_ok]
  decide +kernel
def t150633 : CertTree := (.conflictDup 4 6 6 8)
theorem t150633_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,10,9,0,2,5] [] [] t150633 = true := by
  decide +kernel
def t150632 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t150632_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,10,9,0,2,5] [] [] t150632 = true := by
  decide +kernel
def t150631 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150631_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,10,9,0,2,5] [11] [] t150631 = true := by
  decide +kernel
def t150630 : CertTree := (.conflictDup 4 6 8 11)
theorem t150630_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,0,9,11,2,5] [] [] t150630 = true := by
  decide +kernel
def t150629 : CertTree := (.branch false t181400 [(2,t181401),(8,t181402)])
theorem t150629_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,11,9,0,2,5] [] [] t150629 = true := by
  dsimp only [t150629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181400_ok,t181401_ok,t181402_ok]
  decide +kernel
def t150628 : CertTree := (.conflictDup 1 4 4 6)
theorem t150628_ok : checkTreeNode 12 85 12 [3,1,11,6,8,10,0,9,0,2,5] [] [] t150628 = true := by
  decide +kernel
def t150627 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150627_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,0,9,0,2,5] [11] [] t150627 = true := by
  decide +kernel
def t150626 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t150626_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,9,11,10,2,5] [] [] t150626 = true := by
  decide +kernel
def t150625 : CertTree := (.advance 8 10 t181399)
theorem t150625_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,9,0,10,2,5] [] [] t150625 = true := by
  dsimp only [t150625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181399_ok]
  decide +kernel
def t150624 : CertTree := (.conflictDup 2 4 8 11)
theorem t150624_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,9,0,10,2,5] [] [] t150624 = true := by
  decide +kernel
def t150623 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150623_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,9,0,10,2,5] [11] [] t150623 = true := by
  decide +kernel
def t150622 : CertTree := (.branch false t181396 [(2,t181397),(5,t181398)])
theorem t150622_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,9,10,11,2,5] [] [] t150622 = true := by
  dsimp only [t150622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181396_ok,t181397_ok,t181398_ok]
  decide +kernel
def t150621 : CertTree := (.conflictDup 4 6 6 8)
theorem t150621_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,9,10,0,2,5] [] [] t150621 = true := by
  decide +kernel
def t150620 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t150620_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,9,10,0,2,5] [] [] t150620 = true := by
  decide +kernel
def t150619 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150619_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,9,10,0,2,5] [11] [] t150619 = true := by
  decide +kernel
def t150618 : CertTree := (.conflictDup 4 6 8 11)
theorem t150618_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,9,0,11,2,5] [] [] t150618 = true := by
  decide +kernel
def t150617 : CertTree := (.branch false t181393 [(2,t181394),(8,t181395)])
theorem t150617_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,9,11,0,2,5] [] [] t150617 = true := by
  dsimp only [t150617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181393_ok,t181394_ok,t181395_ok]
  decide +kernel
def t150616 : CertTree := (.conflictDup 1 4 4 6)
theorem t150616_ok : checkTreeNode 12 85 12 [3,1,11,6,8,10,9,0,0,2,5] [] [] t150616 = true := by
  decide +kernel
def t150615 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150615_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,9,0,0,2,5] [11] [] t150615 = true := by
  decide +kernel
def t150614 : CertTree := (.conflictDup 3 6 7 10)
theorem t150614_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,0,10,11,2,5] [] [] t150614 = true := by
  decide +kernel
def t150613 : CertTree := (.branch false t181390 [(2,t181391),(8,t181392)])
theorem t150613_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,11,10,0,2,5] [] [] t150613 = true := by
  dsimp only [t150613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181390_ok,t181391_ok,t181392_ok]
  decide +kernel
def t150612 : CertTree := (.conflictDup 2 4 4 6)
theorem t150612_ok : checkTreeNode 12 85 12 [3,1,11,6,8,9,0,10,0,2,5] [] [] t150612 = true := by
  decide +kernel
def t150611 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150611_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,0,10,0,2,5] [11] [] t150611 = true := by
  decide +kernel
def t150610 : CertTree := (.branch false t181387 [(2,t181388),(7,t181389)])
theorem t150610_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,10,0,11,2,5] [] [] t150610 = true := by
  dsimp only [t150610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181387_ok,t181388_ok,t181389_ok]
  decide +kernel
def t150609 : CertTree := (.branch false t181384 [(2,t181385),(8,t181386)])
theorem t150609_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,10,11,0,2,5] [] [] t150609 = true := by
  dsimp only [t150609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181384_ok,t181385_ok,t181386_ok]
  decide +kernel
def t150608 : CertTree := (.conflictDup 2 4 4 6)
theorem t150608_ok : checkTreeNode 12 85 12 [3,1,11,6,8,9,10,0,0,2,5] [] [] t150608 = true := by
  decide +kernel
def t150607 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150607_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,10,0,0,2,5] [11] [] t150607 = true := by
  decide +kernel
def t111173 : CertTree := (.conflictDup 6 8 8 11)
theorem t111173_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,9,8,10,2,5] [] [] t111173 = true := by
  decide +kernel
def t111172 : CertTree := (.branch false t150707 [(2,t150708),(4,t150709),(8,t150710)])
theorem t111172_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,9,8,0,2,5] [] [] t111172 = true := by
  dsimp only [t111172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150707_ok,t150708_ok,t150709_ok,t150710_ok]
  decide +kernel
def t111171 : CertTree := (.branch false t150703 [(2,t150704),(5,t150705),(8,t150706)])
theorem t111171_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,9,8,0,2,5] [] [] t111171 = true := by
  dsimp only [t111171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150703_ok,t150704_ok,t150705_ok,t150706_ok]
  decide +kernel
def t111170 : CertTree := (.conflictDup 1 4 6 8)
theorem t111170_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,9,8,0,2,5] [] [] t111170 = true := by
  decide +kernel
def t111169 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111169_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,9,8,0,2,5] [10] [] t111169 = true := by
  decide +kernel
def t111168 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t111168_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,0,8,10,2,5] [] [] t111168 = true := by
  decide +kernel
def t111167 : CertTree := (.branch false t150699 [(2,t150700),(4,t150701),(8,t150702)])
theorem t111167_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,10,8,0,2,5] [] [] t111167 = true := by
  dsimp only [t111167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150699_ok,t150700_ok,t150701_ok,t150702_ok]
  decide +kernel
def t111166 : CertTree := (.branch false t150695 [(2,t150696),(6,t150697),(8,t150698)])
theorem t111166_ok : checkTreeNode 12 85 11 [3,1,0,6,10,9,0,8,0,2,5] [] [] t111166 = true := by
  dsimp only [t111166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150695_ok,t150696_ok,t150697_ok,t150698_ok]
  decide +kernel
def t111165 : CertTree := (.dual 10003 [(1429,p 0x172d282641cc3c62902946),(1428,p 0x739c294a)] [])
theorem t111165_ok : checkTreeNode 12 85 11 [3,1,10,6,0,9,0,8,0,2,5] [] [] t111165 = true := by
  decide +kernel
def t111164 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111164_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,0,8,0,2,5] [10] [] t111164 = true := by
  decide +kernel
def t111163 : CertTree := (.dual 9 [(1,p 0x1544731431882c518828c2),(2,p 0x1e318c)] [])
theorem t111163_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,0,8,10,2,5] [] [] t111163 = true := by
  decide +kernel
def t111162 : CertTree := (.branch false t150691 [(2,t150692),(5,t150693),(8,t150694)])
theorem t111162_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,10,8,0,2,5] [] [] t111162 = true := by
  dsimp only [t111162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150691_ok,t150692_ok,t150693_ok,t150694_ok]
  decide +kernel
def t111161 : CertTree := (.branch false t150687 [(2,t150688),(6,t150689),(8,t150690)])
theorem t111161_ok : checkTreeNode 12 85 11 [3,1,0,6,9,10,0,8,0,2,5] [] [] t111161 = true := by
  dsimp only [t111161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150687_ok,t150688_ok,t150689_ok,t150690_ok]
  decide +kernel
def t111160 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t111160_ok : checkTreeNode 12 85 11 [3,1,10,6,9,0,0,8,0,2,5] [] [] t111160 = true := by
  decide +kernel
def t111159 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111159_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,0,8,0,2,5] [10] [] t111159 = true := by
  decide +kernel
def t111158 : CertTree := (.conflictDup 6 8 8 11)
theorem t111158_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,9,10,2,5] [] [] t111158 = true := by
  decide +kernel
def t111157 : CertTree := (.branch false t150683 [(2,t150684),(4,t150685),(8,t150686)])
theorem t111157_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,8,9,0,2,5] [] [] t111157 = true := by
  dsimp only [t111157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150683_ok,t150684_ok,t150685_ok,t150686_ok]
  decide +kernel
def t111156 : CertTree := (.branch false t150679 [(2,t150680),(5,t150681),(8,t150682)])
theorem t111156_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,8,9,0,2,5] [] [] t111156 = true := by
  dsimp only [t111156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150679_ok,t150680_ok,t150681_ok,t150682_ok]
  decide +kernel
def t111155 : CertTree := (.conflictDup 1 4 6 8)
theorem t111155_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,8,9,0,2,5] [] [] t111155 = true := by
  decide +kernel
def t111154 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111154_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,9,0,2,5] [10] [] t111154 = true := by
  decide +kernel
def t111153 : CertTree := (.conflictDup 5 7 8 11)
theorem t111153_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,8,0,10,2,5] [] [] t111153 = true := by
  decide +kernel
def t111152 : CertTree := (.branch false t150675 [(2,t150676),(4,t150677),(8,t150678)])
theorem t111152_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,8,10,0,2,5] [] [] t111152 = true := by
  dsimp only [t111152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150675_ok,t150676_ok,t150677_ok,t150678_ok]
  decide +kernel
def t111151 : CertTree := (.branch false t150671 [(2,t150672),(7,t150673),(8,t150674)])
theorem t111151_ok : checkTreeNode 12 85 11 [3,1,0,6,10,9,8,0,0,2,5] [] [] t111151 = true := by
  dsimp only [t111151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150671_ok,t150672_ok,t150673_ok,t150674_ok]
  decide +kernel
def t111150 : CertTree := (.conflictDup 1 4 5 7)
theorem t111150_ok : checkTreeNode 12 85 11 [3,1,10,6,0,9,8,0,0,2,5] [] [] t111150 = true := by
  decide +kernel
def t111149 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111149_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,8,0,0,2,5] [10] [] t111149 = true := by
  decide +kernel
def t111148 : CertTree := (.branch false t150667 [(2,t150668),(5,t150669),(7,t150670)])
theorem t111148_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,8,0,10,2,5] [] [] t111148 = true := by
  dsimp only [t111148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150667_ok,t150668_ok,t150669_ok,t150670_ok]
  decide +kernel
def t111147 : CertTree := (.branch false t150663 [(2,t150664),(5,t150665),(8,t150666)])
theorem t111147_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,8,10,0,2,5] [] [] t111147 = true := by
  dsimp only [t111147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150663_ok,t150664_ok,t150665_ok,t150666_ok]
  decide +kernel
def t111146 : CertTree := (.branch false t150659 [(2,t150660),(7,t150661),(8,t150662)])
theorem t111146_ok : checkTreeNode 12 85 11 [3,1,0,6,9,10,8,0,0,2,5] [] [] t111146 = true := by
  dsimp only [t111146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150659_ok,t150660_ok,t150661_ok,t150662_ok]
  decide +kernel
def t111145 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t111145_ok : checkTreeNode 12 85 11 [3,1,10,6,9,0,8,0,0,2,5] [] [] t111145 = true := by
  decide +kernel
def t111144 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111144_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,8,0,0,2,5] [10] [] t111144 = true := by
  decide +kernel
def t111143 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t111143_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,9,10,2,5] [] [] t111143 = true := by
  decide +kernel
def t111142 : CertTree := (.branch false t150655 [(2,t150656),(4,t150657),(8,t150658)])
theorem t111142_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,10,9,0,2,5] [] [] t111142 = true := by
  dsimp only [t111142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150655_ok,t150656_ok,t150657_ok,t150658_ok]
  decide +kernel
def t111141 : CertTree := (.branch false t150651 [(2,t150652),(6,t150653),(8,t150654)])
theorem t111141_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,0,9,0,2,5] [] [] t111141 = true := by
  dsimp only [t111141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150651_ok,t150652_ok,t150653_ok,t150654_ok]
  decide +kernel
def t111140 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a3148),(1,p 0x739c294a)] [])
theorem t111140_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,0,9,0,2,5] [] [] t111140 = true := by
  decide +kernel
def t111139 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111139_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,9,0,2,5] [10] [] t111139 = true := by
  decide +kernel
def t111138 : CertTree := (.conflictDup 5 7 8 11)
theorem t111138_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,9,0,10,2,5] [] [] t111138 = true := by
  decide +kernel
def t111137 : CertTree := (.branch false t150647 [(2,t150648),(4,t150649),(8,t150650)])
theorem t111137_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,9,10,0,2,5] [] [] t111137 = true := by
  dsimp only [t111137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150647_ok,t150648_ok,t150649_ok,t150650_ok]
  decide +kernel
def t111136 : CertTree := (.branch false t150643 [(2,t150644),(7,t150645),(8,t150646)])
theorem t111136_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,9,0,0,2,5] [] [] t111136 = true := by
  dsimp only [t111136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150643_ok,t150644_ok,t150645_ok,t150646_ok]
  decide +kernel
def t111135 : CertTree := (.conflictDup 1 4 5 7)
theorem t111135_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,9,0,0,2,5] [] [] t111135 = true := by
  decide +kernel
def t111134 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111134_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,9,0,0,2,5] [10] [] t111134 = true := by
  decide +kernel
def t111133 : CertTree := (.conflictDup 4 6 8 11)
theorem t111133_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,0,10,2,5] [] [] t111133 = true := by
  decide +kernel
def t111132 : CertTree := (.branch false t150639 [(2,t150640),(6,t150641),(8,t150642)])
theorem t111132_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,10,0,2,5] [] [] t111132 = true := by
  dsimp only [t111132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150639_ok,t150640_ok,t150641_ok,t150642_ok]
  decide +kernel
def t111131 : CertTree := (.branch false t150635 [(2,t150636),(7,t150637),(8,t150638)])
theorem t111131_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,10,0,0,2,5] [] [] t111131 = true := by
  dsimp only [t111131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150635_ok,t150636_ok,t150637_ok,t150638_ok]
  decide +kernel
def t111130 : CertTree := (.conflictDup 1 4 4 6)
theorem t111130_ok : checkTreeNode 12 85 11 [3,1,10,6,9,8,0,0,0,2,5] [] [] t111130 = true := by
  decide +kernel
def t111129 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111129_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,0,0,2,5] [10] [] t111129 = true := by
  decide +kernel
def t111128 : CertTree := (.dual 9 [(1,p 0x1544731431882c518828c2),(2,p 0x1e318c)] [])
theorem t111128_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,0,9,10,2,5] [] [] t111128 = true := by
  decide +kernel
def t111127 : CertTree := (.branch false t150631 [(2,t150632),(5,t150633),(8,t150634)])
theorem t111127_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,10,9,0,2,5] [] [] t111127 = true := by
  dsimp only [t111127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150631_ok,t150632_ok,t150633_ok,t150634_ok]
  decide +kernel
def t111126 : CertTree := (.branch false t150627 [(2,t150628),(6,t150629),(8,t150630)])
theorem t111126_ok : checkTreeNode 12 85 11 [3,1,0,6,8,10,0,9,0,2,5] [] [] t111126 = true := by
  dsimp only [t111126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150627_ok,t150628_ok,t150629_ok,t150630_ok]
  decide +kernel
def t111125 : CertTree := (.conflictDup 0 3 3 5)
theorem t111125_ok : checkTreeNode 12 85 11 [3,1,10,6,8,0,0,9,0,2,5] [] [] t111125 = true := by
  decide +kernel
def t111124 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111124_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,0,9,0,2,5] [10] [] t111124 = true := by
  decide +kernel
def t111123 : CertTree := (.branch false t150623 [(2,t150624),(5,t150625),(7,t150626)])
theorem t111123_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,9,0,10,2,5] [] [] t111123 = true := by
  dsimp only [t111123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150623_ok,t150624_ok,t150625_ok,t150626_ok]
  decide +kernel
def t111122 : CertTree := (.branch false t150619 [(2,t150620),(5,t150621),(8,t150622)])
theorem t111122_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,9,10,0,2,5] [] [] t111122 = true := by
  dsimp only [t111122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150619_ok,t150620_ok,t150621_ok,t150622_ok]
  decide +kernel
def t111121 : CertTree := (.branch false t150615 [(2,t150616),(7,t150617),(8,t150618)])
theorem t111121_ok : checkTreeNode 12 85 11 [3,1,0,6,8,10,9,0,0,2,5] [] [] t111121 = true := by
  dsimp only [t111121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150615_ok,t150616_ok,t150617_ok,t150618_ok]
  decide +kernel
def t111120 : CertTree := (.conflictDup 0 3 3 5)
theorem t111120_ok : checkTreeNode 12 85 11 [3,1,10,6,8,0,9,0,0,2,5] [] [] t111120 = true := by
  decide +kernel
def t111119 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111119_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,9,0,0,2,5] [10] [] t111119 = true := by
  decide +kernel
def t111118 : CertTree := (.conflictDup 4 6 8 11)
theorem t111118_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,0,10,2,5] [] [] t111118 = true := by
  decide +kernel
def t111117 : CertTree := (.branch false t150611 [(2,t150612),(6,t150613),(8,t150614)])
theorem t111117_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,10,0,2,5] [] [] t111117 = true := by
  dsimp only [t111117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150611_ok,t150612_ok,t150613_ok,t150614_ok]
  decide +kernel
def t111116 : CertTree := (.branch false t150607 [(2,t150608),(7,t150609),(8,t150610)])
theorem t111116_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,10,0,0,2,5] [] [] t111116 = true := by
  dsimp only [t111116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150607_ok,t150608_ok,t150609_ok,t150610_ok]
  decide +kernel
def t111115 : CertTree := (.conflictDup 1 4 4 6)
theorem t111115_ok : checkTreeNode 12 85 11 [3,1,10,6,8,9,0,0,0,2,5] [] [] t111115 = true := by
  decide +kernel
def t111114 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111114_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,0,0,2,5] [10] [] t111114 = true := by
  decide +kernel
def t73004 : CertTree := (.dual 10003 [(1429,p 0x2689e31482c418820c2),(1428,p 0x79a294a)] [])
theorem t73004_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,0,8,9,2,5] [] [] t73004 = true := by
  decide +kernel
def t73003 : CertTree := (.branch false t111169 [(2,t111170),(4,t111171),(5,t111172),(8,t111173)])
theorem t73003_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,9,8,0,2,5] [] [] t73003 = true := by
  dsimp only [t73003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111169_ok,t111170_ok,t111171_ok,t111172_ok,t111173_ok]
  decide +kernel
def t73002 : CertTree := (.branch false t111164 [(2,t111165),(4,t111166),(6,t111167),(8,t111168)])
theorem t73002_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,0,8,0,2,5] [] [] t73002 = true := by
  dsimp only [t73002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111164_ok,t111165_ok,t111166_ok,t111167_ok,t111168_ok]
  decide +kernel
def t73001 : CertTree := (.branch false t111159 [(2,t111160),(5,t111161),(6,t111162),(8,t111163)])
theorem t73001_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,0,8,0,2,5] [] [] t73001 = true := by
  dsimp only [t73001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111159_ok,t111160_ok,t111161_ok,t111162_ok,t111163_ok]
  decide +kernel
def t73000 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t73000_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,0,8,0,2,5] [] [] t73000 = true := by
  decide +kernel
def t72999 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t72999_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,0,8,0,2,5] [9] [] t72999 = true := by
  decide +kernel
def t72998 : CertTree := (.dual 10002 [(1667,p 0x54841c79a294824418820c2),(3333,p 0x21081a294a),(1667,p 0x1a294a)] [])
theorem t72998_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,8,0,9,2,5] [] [] t72998 = true := by
  decide +kernel
def t72997 : CertTree := (.branch false t111154 [(2,t111155),(4,t111156),(5,t111157),(8,t111158)])
theorem t72997_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,8,9,0,2,5] [] [] t72997 = true := by
  dsimp only [t72997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111154_ok,t111155_ok,t111156_ok,t111157_ok,t111158_ok]
  decide +kernel
def t72996 : CertTree := (.branch false t111149 [(2,t111150),(4,t111151),(7,t111152),(8,t111153)])
theorem t72996_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,8,0,0,2,5] [] [] t72996 = true := by
  dsimp only [t72996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111149_ok,t111150_ok,t111151_ok,t111152_ok,t111153_ok]
  decide +kernel
def t72995 : CertTree := (.branch false t111144 [(2,t111145),(5,t111146),(7,t111147),(8,t111148)])
theorem t72995_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,8,0,0,2,5] [] [] t72995 = true := by
  dsimp only [t72995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111144_ok,t111145_ok,t111146_ok,t111147_ok,t111148_ok]
  decide +kernel
def t72994 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t72994_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,8,0,0,2,5] [] [] t72994 = true := by
  decide +kernel
def t72993 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72993_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,8,0,0,2,5] [9] [] t72993 = true := by
  decide +kernel
def t72992 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t72992_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,0,9,2,5] [] [] t72992 = true := by
  decide +kernel
def t72991 : CertTree := (.branch false t111139 [(2,t111140),(4,t111141),(6,t111142),(8,t111143)])
theorem t72991_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,9,0,2,5] [] [] t72991 = true := by
  dsimp only [t72991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111139_ok,t111140_ok,t111141_ok,t111142_ok,t111143_ok]
  decide +kernel
def t72990 : CertTree := (.branch false t111134 [(2,t111135),(4,t111136),(7,t111137),(8,t111138)])
theorem t72990_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,9,0,0,2,5] [] [] t72990 = true := by
  dsimp only [t72990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111134_ok,t111135_ok,t111136_ok,t111137_ok,t111138_ok]
  decide +kernel
def t72989 : CertTree := (.branch false t111129 [(2,t111130),(6,t111131),(7,t111132),(8,t111133)])
theorem t72989_ok : checkTreeNode 12 85 10 [3,1,0,6,9,8,0,0,0,2,5] [] [] t72989 = true := by
  dsimp only [t72989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111129_ok,t111130_ok,t111131_ok,t111132_ok,t111133_ok]
  decide +kernel
def t72988 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t72988_ok : checkTreeNode 12 85 10 [3,1,9,6,0,8,0,0,0,2,5] [] [] t72988 = true := by
  decide +kernel
def t72987 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72987_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,0,0,2,5] [9] [] t72987 = true := by
  decide +kernel
def t72986 : CertTree := (.dual 2 [(1,p 0x44f18c60e18c4),(1,p 0x89e318c)] [])
theorem t72986_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,0,9,2,5] [] [] t72986 = true := by
  decide +kernel
def t72985 : CertTree := (.branch false t111124 [(2,t111125),(5,t111126),(6,t111127),(8,t111128)])
theorem t72985_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,9,0,2,5] [] [] t72985 = true := by
  dsimp only [t72985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111124_ok,t111125_ok,t111126_ok,t111127_ok,t111128_ok]
  decide +kernel
def t72984 : CertTree := (.branch false t111119 [(2,t111120),(5,t111121),(7,t111122),(8,t111123)])
theorem t72984_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,9,0,0,2,5] [] [] t72984 = true := by
  dsimp only [t72984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111119_ok,t111120_ok,t111121_ok,t111122_ok,t111123_ok]
  decide +kernel
def t72983 : CertTree := (.branch false t111114 [(2,t111115),(6,t111116),(7,t111117),(8,t111118)])
theorem t72983_ok : checkTreeNode 12 85 10 [3,1,0,6,8,9,0,0,0,2,5] [] [] t72983 = true := by
  dsimp only [t72983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111114_ok,t111115_ok,t111116_ok,t111117_ok,t111118_ok]
  decide +kernel
def t72982 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t72982_ok : checkTreeNode 12 85 10 [3,1,9,6,8,0,0,0,0,2,5] [] [] t72982 = true := by
  decide +kernel
def t72981 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t72981_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,0,0,2,5] [9] [] t72981 = true := by
  decide +kernel
def t39445 : CertTree := (.dual 10002 [(1667,p 0xaa279a314824418820c2),(3333,p 0x2279a294a)] [])
theorem t39445_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,0,8,2,5] [] [] t39445 = true := by
  decide +kernel
def t39444 : CertTree := (.branch false t72999 [(2,t73000),(4,t73001),(5,t73002),(6,t73003),(8,t73004)])
theorem t39444_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,8,0,2,5] [] [] t39444 = true := by
  dsimp only [t39444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72999_ok,t73000_ok,t73001_ok,t73002_ok,t73003_ok,t73004_ok]
  decide +kernel
def t39443 : CertTree := (.branch false t72993 [(2,t72994),(4,t72995),(5,t72996),(7,t72997),(8,t72998)])
theorem t39443_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,8,0,0,2,5] [] [] t39443 = true := by
  dsimp only [t39443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72993_ok,t72994_ok,t72995_ok,t72996_ok,t72997_ok,t72998_ok]
  decide +kernel
def t39442 : CertTree := (.branch false t72987 [(2,t72988),(4,t72989),(6,t72990),(7,t72991),(8,t72992)])
theorem t39442_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,0,0,0,2,5] [] [] t39442 = true := by
  dsimp only [t39442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72987_ok,t72988_ok,t72989_ok,t72990_ok,t72991_ok,t72992_ok]
  decide +kernel
def t39441 : CertTree := (.branch false t72981 [(2,t72982),(5,t72983),(6,t72984),(7,t72985),(8,t72986)])
theorem t39441_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,0,0,0,2,5] [] [] t39441 = true := by
  dsimp only [t39441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72981_ok,t72982_ok,t72983_ok,t72984_ok,t72985_ok,t72986_ok]
  decide +kernel
def t39440 : CertTree := (.dual 48 [(2,p 0x175d74d11ca40c51852882942),(1,p 0x5d74d13c62902946),(2,p 0x2eba289e3148),(3,p 0x2e8a279a2948),(1,p 0x2279a294a)] [])
theorem t39440_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,0,0,0,2,5] [] [] t39440 = true := by
  decide +kernel
def t39439 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t39439_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,0,0,2,5] [8] [] t39439 = true := by
  decide +kernel
def t19601 : CertTree := (.branch false t39439 [(2,t39440),(4,t39441),(5,t39442),(6,t39443),(7,t39444),(8,t39445)])
theorem t19601_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,0,0,0,2,5] [] [] t19601 = true := by
  dsimp only [t19601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39439_ok,t39440_ok,t39441_ok,t39442_ok,t39443_ok,t39444_ok,t39445_ok]
  decide +kernel
def t9019 : CertTree := (.advance 9 11 t19601)
theorem t9019_ok : checkTreeNode 12 85 7 [3,1,0,6,0,0,0,0,0,2,5] [] [] t9019 = true := by
  dsimp only [t9019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19601_ok]
  decide +kernel
end Pure12L85
