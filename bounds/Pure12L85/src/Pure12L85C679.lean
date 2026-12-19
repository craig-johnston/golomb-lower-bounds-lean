import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207210 : CertTree := (.conflictDup 1 3 8 10)
theorem t207210_ok : checkTreeNode 12 85 15 [3,1,14,5,6,12,13,9,7,8,2] [] [] t207210 = true := by
  decide +kernel
def t207209 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207209_ok : checkTreeNode 12 85 15 [3,1,0,5,6,12,13,9,7,8,2] [14] [] t207209 = true := by
  decide +kernel
def t207208 : CertTree := (.conflictDup 1 3 8 10)
theorem t207208_ok : checkTreeNode 12 85 15 [3,1,14,5,6,12,9,13,7,8,2] [] [] t207208 = true := by
  decide +kernel
def t207207 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207207_ok : checkTreeNode 12 85 15 [3,1,0,5,6,12,9,13,7,8,2] [14] [] t207207 = true := by
  decide +kernel
def t207206 : CertTree := (.conflictDup 2 4 8 11)
theorem t207206_ok : checkTreeNode 12 85 15 [3,1,14,5,6,12,13,7,9,8,2] [] [] t207206 = true := by
  decide +kernel
def t207205 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207205_ok : checkTreeNode 12 85 15 [3,1,0,5,6,12,13,7,9,8,2] [14] [] t207205 = true := by
  decide +kernel
def t207204 : CertTree := (.conflictDup 0 4 8 11)
theorem t207204_ok : checkTreeNode 12 85 15 [3,1,14,5,6,9,7,12,13,8,2] [] [] t207204 = true := by
  decide +kernel
def t207203 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207203_ok : checkTreeNode 12 85 15 [3,1,0,5,6,9,7,12,13,8,2] [14] [] t207203 = true := by
  decide +kernel
def t199418 : CertTree := (.conflictDup 4 7 7 11)
theorem t199418_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,10,12,8,7,2] [] [] t199418 = true := by
  decide +kernel
def t199417 : CertTree := (.conflictDup 0 3 8 11)
theorem t199417_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,10,12,8,7,2] [] [] t199417 = true := by
  decide +kernel
def t199416 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199416_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,10,12,8,7,2] [13] [] t199416 = true := by
  decide +kernel
def t199415 : CertTree := (.conflictDup 4 7 7 10)
theorem t199415_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,10,13,8,7,2] [] [] t199415 = true := by
  decide +kernel
def t199414 : CertTree := (.conflictDup 0 3 8 11)
theorem t199414_ok : checkTreeNode 12 85 14 [3,1,13,5,6,12,10,0,8,7,2] [] [] t199414 = true := by
  decide +kernel
def t199413 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199413_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,10,0,8,7,2] [13] [] t199413 = true := by
  decide +kernel
def t199412 : CertTree := (.conflictDup 4 7 7 11)
theorem t199412_ok : checkTreeNode 12 85 14 [3,1,0,5,6,10,13,12,8,7,2] [] [] t199412 = true := by
  decide +kernel
def t199411 : CertTree := (.conflictDup 0 3 8 11)
theorem t199411_ok : checkTreeNode 12 85 14 [3,1,13,5,6,10,0,12,8,7,2] [] [] t199411 = true := by
  decide +kernel
def t199410 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199410_ok : checkTreeNode 12 85 14 [3,1,0,5,6,10,0,12,8,7,2] [13] [] t199410 = true := by
  decide +kernel
def t199409 : CertTree := (.conflictDup 4 7 7 10)
theorem t199409_ok : checkTreeNode 12 85 14 [3,1,0,5,6,10,12,13,8,7,2] [] [] t199409 = true := by
  decide +kernel
def t199408 : CertTree := (.conflictDup 0 3 8 11)
theorem t199408_ok : checkTreeNode 12 85 14 [3,1,13,5,6,10,12,0,8,7,2] [] [] t199408 = true := by
  decide +kernel
def t199407 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199407_ok : checkTreeNode 12 85 14 [3,1,0,5,6,10,12,0,8,7,2] [13] [] t199407 = true := by
  decide +kernel
def t199406 : CertTree := (.conflictDup 4 6 8 11)
theorem t199406_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,12,8,10,7,2] [] [] t199406 = true := by
  decide +kernel
def t199405 : CertTree := (.conflictDup 1 4 8 11)
theorem t199405_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,12,8,10,7,2] [] [] t199405 = true := by
  decide +kernel
def t199404 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199404_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,12,8,10,7,2] [13] [] t199404 = true := by
  decide +kernel
def t199403 : CertTree := (.conflictDup 4 6 8 10)
theorem t199403_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,10,8,12,7,2] [] [] t199403 = true := by
  decide +kernel
def t199402 : CertTree := (.conflictDup 1 4 8 10)
theorem t199402_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,10,8,12,7,2] [] [] t199402 = true := by
  decide +kernel
def t199401 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199401_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,10,8,12,7,2] [13] [] t199401 = true := by
  decide +kernel
def t199400 : CertTree := (.conflictDup 5 7 8 11)
theorem t199400_ok : checkTreeNode 12 85 14 [3,1,0,5,6,10,12,8,13,7,2] [] [] t199400 = true := by
  decide +kernel
def t199399 : CertTree := (.conflictDup 0 4 5 7)
theorem t199399_ok : checkTreeNode 12 85 14 [3,1,13,5,6,10,12,8,0,7,2] [] [] t199399 = true := by
  decide +kernel
def t199398 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199398_ok : checkTreeNode 12 85 14 [3,1,0,5,6,10,12,8,0,7,2] [13] [] t199398 = true := by
  decide +kernel
def t199397 : CertTree := (.conflictDup 4 6 8 11)
theorem t199397_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,8,12,10,7,2] [] [] t199397 = true := by
  decide +kernel
def t199396 : CertTree := (.conflictDup 1 4 8 11)
theorem t199396_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,8,12,10,7,2] [] [] t199396 = true := by
  decide +kernel
def t199395 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199395_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,8,12,10,7,2] [13] [] t199395 = true := by
  decide +kernel
def t199394 : CertTree := (.conflictDup 3 6 7 9)
theorem t199394_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,8,13,10,7,2] [] [] t199394 = true := by
  decide +kernel
def t199393 : CertTree := (.conflictDup 1 4 8 11)
theorem t199393_ok : checkTreeNode 12 85 14 [3,1,13,5,6,12,8,0,10,7,2] [] [] t199393 = true := by
  decide +kernel
def t199392 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199392_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,8,0,10,7,2] [13] [] t199392 = true := by
  decide +kernel
def t199391 : CertTree := (.conflictDup 5 7 8 11)
theorem t199391_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,8,10,12,7,2] [] [] t199391 = true := by
  decide +kernel
def t199390 : CertTree := (.conflictDup 1 4 8 10)
theorem t199390_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,8,10,12,7,2] [] [] t199390 = true := by
  decide +kernel
def t199389 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199389_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,8,10,12,7,2] [13] [] t199389 = true := by
  decide +kernel
def t199388 : CertTree := (.conflictDup 6 8 8 10)
theorem t199388_ok : checkTreeNode 12 85 14 [3,1,0,5,6,10,8,12,13,7,2] [] [] t199388 = true := by
  decide +kernel
def t199387 : CertTree := (.conflictDup 2 4 5 7)
theorem t199387_ok : checkTreeNode 12 85 14 [3,1,13,5,6,10,8,12,0,7,2] [] [] t199387 = true := by
  decide +kernel
def t199386 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199386_ok : checkTreeNode 12 85 14 [3,1,0,5,6,10,8,12,0,7,2] [13] [] t199386 = true := by
  decide +kernel
def t199385 : CertTree := (.conflictDup 3 6 7 10)
theorem t199385_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,12,9,7,8,2] [] [] t199385 = true := by
  decide +kernel
def t199384 : CertTree := (.conflictDup 0 3 8 11)
theorem t199384_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,12,9,7,8,2] [] [] t199384 = true := by
  decide +kernel
def t199383 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199383_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,12,9,7,8,2] [13] [] t199383 = true := by
  decide +kernel
def t199382 : CertTree := (.branch false t207209 [(2,t207210)])
theorem t199382_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,13,9,7,8,2] [] [] t199382 = true := by
  dsimp only [t199382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207209_ok,t207210_ok]
  decide +kernel
def t199381 : CertTree := (.conflictDup 0 3 8 11)
theorem t199381_ok : checkTreeNode 12 85 14 [3,1,13,5,6,12,0,9,7,8,2] [] [] t199381 = true := by
  decide +kernel
def t199380 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199380_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,0,9,7,8,2] [13] [] t199380 = true := by
  decide +kernel
def t199379 : CertTree := (.conflictDup 4 6 7 9)
theorem t199379_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,9,12,7,8,2] [] [] t199379 = true := by
  decide +kernel
def t199378 : CertTree := (.conflictDup 0 3 8 11)
theorem t199378_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,9,12,7,8,2] [] [] t199378 = true := by
  decide +kernel
def t199377 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199377_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,9,12,7,8,2] [13] [] t199377 = true := by
  decide +kernel
def t199376 : CertTree := (.branch false t207207 [(2,t207208)])
theorem t199376_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,9,13,7,8,2] [] [] t199376 = true := by
  dsimp only [t199376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207207_ok,t207208_ok]
  decide +kernel
def t199375 : CertTree := (.conflictDup 0 3 8 11)
theorem t199375_ok : checkTreeNode 12 85 14 [3,1,13,5,6,12,9,0,7,8,2] [] [] t199375 = true := by
  decide +kernel
def t199374 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199374_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,9,0,7,8,2] [13] [] t199374 = true := by
  decide +kernel
def t199373 : CertTree := (.branch false t207205 [(2,t207206)])
theorem t199373_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,13,7,9,8,2] [] [] t199373 = true := by
  dsimp only [t199373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207205_ok,t207206_ok]
  decide +kernel
def t199372 : CertTree := (.conflictDup 1 4 8 11)
theorem t199372_ok : checkTreeNode 12 85 14 [3,1,13,5,6,12,0,7,9,8,2] [] [] t199372 = true := by
  decide +kernel
def t199371 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199371_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,0,7,9,8,2] [13] [] t199371 = true := by
  decide +kernel
def t199370 : CertTree := (.conflictDup 5 7 8 11)
theorem t199370_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,9,7,12,8,2] [] [] t199370 = true := by
  decide +kernel
def t199369 : CertTree := (.conflictDup 0 4 8 11)
theorem t199369_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,9,7,12,8,2] [] [] t199369 = true := by
  decide +kernel
def t199368 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199368_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,9,7,12,8,2] [13] [] t199368 = true := by
  decide +kernel
def t199367 : CertTree := (.conflictDup 3 6 8 11)
theorem t199367_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,9,7,13,8,2] [] [] t199367 = true := by
  decide +kernel
def t199366 : CertTree := (.conflictDup 0 5 5 8)
theorem t199366_ok : checkTreeNode 12 85 14 [3,1,13,5,6,12,9,7,0,8,2] [] [] t199366 = true := by
  decide +kernel
def t199365 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199365_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,9,7,0,8,2] [13] [] t199365 = true := by
  decide +kernel
def t199364 : CertTree := (.conflictDup 5 7 8 10)
theorem t199364_ok : checkTreeNode 12 85 14 [3,1,0,5,6,9,12,7,13,8,2] [] [] t199364 = true := by
  decide +kernel
def t199363 : CertTree := (.conflictDup 1 4 6 8)
theorem t199363_ok : checkTreeNode 12 85 14 [3,1,13,5,6,9,12,7,0,8,2] [] [] t199363 = true := by
  decide +kernel
def t199362 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199362_ok : checkTreeNode 12 85 14 [3,1,0,5,6,9,12,7,0,8,2] [13] [] t199362 = true := by
  decide +kernel
def t199361 : CertTree := (.conflictDup 5 7 8 10)
theorem t199361_ok : checkTreeNode 12 85 14 [3,1,0,5,6,13,7,9,12,8,2] [] [] t199361 = true := by
  decide +kernel
def t199360 : CertTree := (.conflictDup 0 4 8 11)
theorem t199360_ok : checkTreeNode 12 85 14 [3,1,13,5,6,0,7,9,12,8,2] [] [] t199360 = true := by
  decide +kernel
def t199359 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199359_ok : checkTreeNode 12 85 14 [3,1,0,5,6,0,7,9,12,8,2] [13] [] t199359 = true := by
  decide +kernel
def t199358 : CertTree := (.conflictDup 3 6 8 11)
theorem t199358_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,7,9,13,8,2] [] [] t199358 = true := by
  decide +kernel
def t199357 : CertTree := (.conflictDup 0 5 5 8)
theorem t199357_ok : checkTreeNode 12 85 14 [3,1,13,5,6,12,7,9,0,8,2] [] [] t199357 = true := by
  decide +kernel
def t199356 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199356_ok : checkTreeNode 12 85 14 [3,1,0,5,6,12,7,9,0,8,2] [13] [] t199356 = true := by
  decide +kernel
def t199355 : CertTree := (.branch false t207203 [(2,t207204)])
theorem t199355_ok : checkTreeNode 12 85 14 [3,1,0,5,6,9,7,12,13,8,2] [] [] t199355 = true := by
  dsimp only [t199355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207203_ok,t207204_ok]
  decide +kernel
def t199354 : CertTree := (.conflictDup 1 4 6 8)
theorem t199354_ok : checkTreeNode 12 85 14 [3,1,13,5,6,9,7,12,0,8,2] [] [] t199354 = true := by
  decide +kernel
def t199353 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199353_ok : checkTreeNode 12 85 14 [3,1,0,5,6,9,7,12,0,8,2] [13] [] t199353 = true := by
  decide +kernel
def t181852 : CertTree := (.branch false t199416 [(2,t199417),(5,t199418)])
theorem t181852_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,10,12,8,7,2] [] [] t181852 = true := by
  dsimp only [t181852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199416_ok,t199417_ok,t199418_ok]
  decide +kernel
def t181851 : CertTree := (.branch false t199413 [(2,t199414),(7,t199415)])
theorem t181851_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,10,0,8,7,2] [] [] t181851 = true := by
  dsimp only [t181851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199413_ok,t199414_ok,t199415_ok]
  decide +kernel
def t181850 : CertTree := (.conflictDup 2 4 8 11)
theorem t181850_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,10,0,8,7,2] [] [] t181850 = true := by
  decide +kernel
def t181849 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181849_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,10,0,8,7,2] [12] [] t181849 = true := by
  decide +kernel
def t181848 : CertTree := (.branch false t199410 [(2,t199411),(6,t199412)])
theorem t181848_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,0,12,8,7,2] [] [] t181848 = true := by
  dsimp only [t181848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199410_ok,t199411_ok,t199412_ok]
  decide +kernel
def t181847 : CertTree := (.branch false t199407 [(2,t199408),(7,t199409)])
theorem t181847_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,12,0,8,7,2] [] [] t181847 = true := by
  dsimp only [t181847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199407_ok,t199408_ok,t199409_ok]
  decide +kernel
def t181846 : CertTree := (.conflictDup 2 4 8 11)
theorem t181846_ok : checkTreeNode 12 85 13 [3,1,12,5,6,10,0,0,8,7,2] [] [] t181846 = true := by
  decide +kernel
def t181845 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t181845_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,0,0,8,7,2] [12] [] t181845 = true := by
  decide +kernel
def t181844 : CertTree := (.branch false t199404 [(2,t199405),(5,t199406)])
theorem t181844_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,12,8,10,7,2] [] [] t181844 = true := by
  dsimp only [t181844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199404_ok,t199405_ok,t199406_ok]
  decide +kernel
def t181843 : CertTree := (.conflictDup 4 6 7 9)
theorem t181843_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,0,8,10,7,2] [] [] t181843 = true := by
  decide +kernel
def t181842 : CertTree := (.conflictDup 2 4 8 10)
theorem t181842_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,0,8,10,7,2] [] [] t181842 = true := by
  decide +kernel
def t181841 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t181841_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,0,8,10,7,2] [12] [] t181841 = true := by
  decide +kernel
def t181840 : CertTree := (.branch false t199401 [(2,t199402),(5,t199403)])
theorem t181840_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,10,8,12,7,2] [] [] t181840 = true := by
  dsimp only [t181840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199401_ok,t199402_ok,t199403_ok]
  decide +kernel
def t181839 : CertTree := (.conflictDup 4 6 6 8)
theorem t181839_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,10,8,0,7,2] [] [] t181839 = true := by
  decide +kernel
def t181838 : CertTree := (.conflictDup 1 4 6 8)
theorem t181838_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,10,8,0,7,2] [] [] t181838 = true := by
  decide +kernel
def t181837 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t181837_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,10,8,0,7,2] [12] [] t181837 = true := by
  decide +kernel
def t181836 : CertTree := (.conflictDup 3 6 8 11)
theorem t181836_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,0,8,12,7,2] [] [] t181836 = true := by
  decide +kernel
def t181835 : CertTree := (.branch false t199398 [(2,t199399),(8,t199400)])
theorem t181835_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,12,8,0,7,2] [] [] t181835 = true := by
  dsimp only [t181835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199398_ok,t199399_ok,t199400_ok]
  decide +kernel
def t181834 : CertTree := (.conflictDup 0 3 4 6)
theorem t181834_ok : checkTreeNode 12 85 13 [3,1,12,5,6,10,0,8,0,7,2] [] [] t181834 = true := by
  decide +kernel
def t181833 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181833_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,0,8,0,7,2] [12] [] t181833 = true := by
  decide +kernel
def t181832 : CertTree := (.branch false t199395 [(2,t199396),(5,t199397)])
theorem t181832_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,8,12,10,7,2] [] [] t181832 = true := by
  dsimp only [t181832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199395_ok,t199396_ok,t199397_ok]
  decide +kernel
def t181831 : CertTree := (.branch false t199392 [(2,t199393),(7,t199394)])
theorem t181831_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,8,0,10,7,2] [] [] t181831 = true := by
  dsimp only [t181831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199392_ok,t199393_ok,t199394_ok]
  decide +kernel
def t181830 : CertTree := (.conflictDup 2 4 8 10)
theorem t181830_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,8,0,10,7,2] [] [] t181830 = true := by
  decide +kernel
def t181829 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181829_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,8,0,10,7,2] [12] [] t181829 = true := by
  decide +kernel
def t181828 : CertTree := (.branch false t199389 [(2,t199390),(5,t199391)])
theorem t181828_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,8,10,12,7,2] [] [] t181828 = true := by
  dsimp only [t181828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199389_ok,t199390_ok,t199391_ok]
  decide +kernel
def t181827 : CertTree := (.conflictDup 4 6 6 8)
theorem t181827_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,8,10,0,7,2] [] [] t181827 = true := by
  decide +kernel
def t181826 : CertTree := (.conflictDup 1 4 6 8)
theorem t181826_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,8,10,0,7,2] [] [] t181826 = true := by
  decide +kernel
def t181825 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t181825_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,8,10,0,7,2] [12] [] t181825 = true := by
  decide +kernel
def t181824 : CertTree := (.conflictDup 3 6 8 11)
theorem t181824_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,8,0,12,7,2] [] [] t181824 = true := by
  decide +kernel
def t181823 : CertTree := (.branch false t199386 [(2,t199387),(8,t199388)])
theorem t181823_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,8,12,0,7,2] [] [] t181823 = true := by
  dsimp only [t181823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199386_ok,t199387_ok,t199388_ok]
  decide +kernel
def t181822 : CertTree := (.conflictDup 1 4 5 7)
theorem t181822_ok : checkTreeNode 12 85 13 [3,1,12,5,6,10,8,0,0,7,2] [] [] t181822 = true := by
  decide +kernel
def t181821 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181821_ok : checkTreeNode 12 85 13 [3,1,0,5,6,10,8,0,0,7,2] [12] [] t181821 = true := by
  decide +kernel
def t181820 : CertTree := (.conflictDup 3 6 8 10)
theorem t181820_ok : checkTreeNode 12 85 13 [3,1,0,5,6,8,0,10,12,7,2] [] [] t181820 = true := by
  decide +kernel
def t181819 : CertTree := (.dual 11 [(1,p 0x5cb4a04a4e34618828c2)] [])
theorem t181819_ok : checkTreeNode 12 85 13 [3,1,0,5,6,8,12,10,0,7,2] [] [] t181819 = true := by
  decide +kernel
def t181818 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t181818_ok : checkTreeNode 12 85 13 [3,1,12,5,6,8,0,10,0,7,2] [] [] t181818 = true := by
  decide +kernel
def t181817 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181817_ok : checkTreeNode 12 85 13 [3,1,0,5,6,8,0,10,0,7,2] [12] [] t181817 = true := by
  decide +kernel
def t181816 : CertTree := (.conflictDup 3 6 8 10)
theorem t181816_ok : checkTreeNode 12 85 13 [3,1,0,5,6,8,10,0,12,7,2] [] [] t181816 = true := by
  decide +kernel
def t181815 : CertTree := (.dual 11 [(1,p 0x5cb4a04a4e34618828c2)] [])
theorem t181815_ok : checkTreeNode 12 85 13 [3,1,0,5,6,8,10,12,0,7,2] [] [] t181815 = true := by
  decide +kernel
def t181814 : CertTree := (.conflictDup 1 4 5 7)
theorem t181814_ok : checkTreeNode 12 85 13 [3,1,12,5,6,8,10,0,0,7,2] [] [] t181814 = true := by
  decide +kernel
def t181813 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181813_ok : checkTreeNode 12 85 13 [3,1,0,5,6,8,10,0,0,7,2] [12] [] t181813 = true := by
  decide +kernel
def t181812 : CertTree := (.branch false t199383 [(2,t199384),(5,t199385)])
theorem t181812_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,12,9,7,8,2] [] [] t181812 = true := by
  dsimp only [t181812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199383_ok,t199384_ok,t199385_ok]
  decide +kernel
def t181811 : CertTree := (.branch false t199380 [(2,t199381),(6,t199382)])
theorem t181811_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,0,9,7,8,2] [] [] t181811 = true := by
  dsimp only [t181811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199380_ok,t199381_ok,t199382_ok]
  decide +kernel
def t181810 : CertTree := (.conflictDup 2 4 8 11)
theorem t181810_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,0,9,7,8,2] [] [] t181810 = true := by
  decide +kernel
def t181809 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t181809_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,0,9,7,8,2] [12] [] t181809 = true := by
  decide +kernel
def t181808 : CertTree := (.branch false t199377 [(2,t199378),(5,t199379)])
theorem t181808_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,9,12,7,8,2] [] [] t181808 = true := by
  dsimp only [t181808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199377_ok,t199378_ok,t199379_ok]
  decide +kernel
def t181807 : CertTree := (.branch false t199374 [(2,t199375),(7,t199376)])
theorem t181807_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,9,0,7,8,2] [] [] t181807 = true := by
  dsimp only [t181807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199374_ok,t199375_ok,t199376_ok]
  decide +kernel
def t181806 : CertTree := (.conflictDup 2 4 8 11)
theorem t181806_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,9,0,7,8,2] [] [] t181806 = true := by
  decide +kernel
def t181805 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181805_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,9,0,7,8,2] [12] [] t181805 = true := by
  decide +kernel
def t181804 : CertTree := (.conflictDup 6 8 8 11)
theorem t181804_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,12,7,9,8,2] [] [] t181804 = true := by
  decide +kernel
def t181803 : CertTree := (.branch false t199371 [(2,t199372),(6,t199373)])
theorem t181803_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,0,7,9,8,2] [] [] t181803 = true := by
  dsimp only [t181803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199371_ok,t199372_ok,t199373_ok]
  decide +kernel
def t181802 : CertTree := (.conflictDup 2 4 8 10)
theorem t181802_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,0,7,9,8,2] [] [] t181802 = true := by
  decide +kernel
def t181801 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t181801_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,0,7,9,8,2] [12] [] t181801 = true := by
  decide +kernel
def t181800 : CertTree := (.branch false t199368 [(2,t199369),(5,t199370)])
theorem t181800_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,9,7,12,8,2] [] [] t181800 = true := by
  dsimp only [t181800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199368_ok,t199369_ok,t199370_ok]
  decide +kernel
def t181799 : CertTree := (.branch false t199365 [(2,t199366),(8,t199367)])
theorem t181799_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,9,7,0,8,2] [] [] t181799 = true := by
  dsimp only [t181799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199365_ok,t199366_ok,t199367_ok]
  decide +kernel
def t181798 : CertTree := (.conflictDup 0 3 6 8)
theorem t181798_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,9,7,0,8,2] [] [] t181798 = true := by
  decide +kernel
def t181797 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t181797_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,9,7,0,8,2] [12] [] t181797 = true := by
  decide +kernel
def t181796 : CertTree := (.conflictDup 3 6 8 10)
theorem t181796_ok : checkTreeNode 12 85 13 [3,1,0,5,6,9,0,7,12,8,2] [] [] t181796 = true := by
  decide +kernel
def t181795 : CertTree := (.branch false t199362 [(2,t199363),(8,t199364)])
theorem t181795_ok : checkTreeNode 12 85 13 [3,1,0,5,6,9,12,7,0,8,2] [] [] t181795 = true := by
  dsimp only [t181795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199362_ok,t199363_ok,t199364_ok]
  decide +kernel
def t181794 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t181794_ok : checkTreeNode 12 85 13 [3,1,12,5,6,9,0,7,0,8,2] [] [] t181794 = true := by
  decide +kernel
def t181793 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181793_ok : checkTreeNode 12 85 13 [3,1,0,5,6,9,0,7,0,8,2] [12] [] t181793 = true := by
  decide +kernel
def t181792 : CertTree := (.conflictDup 6 8 8 11)
theorem t181792_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,7,12,9,8,2] [] [] t181792 = true := by
  decide +kernel
def t181791 : CertTree := (.conflictDup 5 7 8 11)
theorem t181791_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,7,0,9,8,2] [] [] t181791 = true := by
  decide +kernel
def t181790 : CertTree := (.conflictDup 2 4 8 10)
theorem t181790_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,7,0,9,8,2] [] [] t181790 = true := by
  decide +kernel
def t181789 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181789_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,7,0,9,8,2] [12] [] t181789 = true := by
  decide +kernel
def t181788 : CertTree := (.branch false t199359 [(2,t199360),(5,t199361)])
theorem t181788_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,7,9,12,8,2] [] [] t181788 = true := by
  dsimp only [t181788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199359_ok,t199360_ok,t199361_ok]
  decide +kernel
def t181787 : CertTree := (.branch false t199356 [(2,t199357),(8,t199358)])
theorem t181787_ok : checkTreeNode 12 85 13 [3,1,0,5,6,12,7,9,0,8,2] [] [] t181787 = true := by
  dsimp only [t181787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199356_ok,t199357_ok,t199358_ok]
  decide +kernel
def t181786 : CertTree := (.conflictDup 0 3 6 8)
theorem t181786_ok : checkTreeNode 12 85 13 [3,1,12,5,6,0,7,9,0,8,2] [] [] t181786 = true := by
  decide +kernel
def t181785 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t181785_ok : checkTreeNode 12 85 13 [3,1,0,5,6,0,7,9,0,8,2] [12] [] t181785 = true := by
  decide +kernel
def t181784 : CertTree := (.conflictDup 4 7 8 11)
theorem t181784_ok : checkTreeNode 12 85 13 [3,1,0,5,6,9,7,0,12,8,2] [] [] t181784 = true := by
  decide +kernel
def t181783 : CertTree := (.branch false t199353 [(2,t199354),(8,t199355)])
theorem t181783_ok : checkTreeNode 12 85 13 [3,1,0,5,6,9,7,12,0,8,2] [] [] t181783 = true := by
  dsimp only [t181783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199353_ok,t199354_ok,t199355_ok]
  decide +kernel
def t181782 : CertTree := (.conflictDup 0 3 5 7)
theorem t181782_ok : checkTreeNode 12 85 13 [3,1,12,5,6,9,7,0,0,8,2] [] [] t181782 = true := by
  decide +kernel
def t181781 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t181781_ok : checkTreeNode 12 85 13 [3,1,0,5,6,9,7,0,0,8,2] [12] [] t181781 = true := by
  decide +kernel
def t151327 : CertTree := (.branch false t181849 [(2,t181850),(5,t181851),(7,t181852)])
theorem t151327_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,10,0,8,7,2] [] [] t151327 = true := by
  dsimp only [t151327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181849_ok,t181850_ok,t181851_ok,t181852_ok]
  decide +kernel
def t151326 : CertTree := (.branch false t181845 [(2,t181846),(6,t181847),(7,t181848)])
theorem t151326_ok : checkTreeNode 12 85 12 [3,1,0,5,6,10,0,0,8,7,2] [] [] t151326 = true := by
  dsimp only [t151326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181845_ok,t181846_ok,t181847_ok,t181848_ok]
  decide +kernel
def t151325 : CertTree := (.branch false t181841 [(2,t181842),(5,t181843),(6,t181844)])
theorem t151325_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,0,8,10,7,2] [] [] t151325 = true := by
  dsimp only [t151325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181841_ok,t181842_ok,t181843_ok,t181844_ok]
  decide +kernel
def t151324 : CertTree := (.branch false t181837 [(2,t181838),(5,t181839),(8,t181840)])
theorem t151324_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,10,8,0,7,2] [] [] t151324 = true := by
  dsimp only [t151324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181837_ok,t181838_ok,t181839_ok,t181840_ok]
  decide +kernel
def t151323 : CertTree := (.branch false t181833 [(2,t181834),(6,t181835),(8,t181836)])
theorem t151323_ok : checkTreeNode 12 85 12 [3,1,0,5,6,10,0,8,0,7,2] [] [] t151323 = true := by
  dsimp only [t151323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181833_ok,t181834_ok,t181835_ok,t181836_ok]
  decide +kernel
def t151322 : CertTree := (.branch false t181829 [(2,t181830),(5,t181831),(7,t181832)])
theorem t151322_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,8,0,10,7,2] [] [] t151322 = true := by
  dsimp only [t151322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181829_ok,t181830_ok,t181831_ok,t181832_ok]
  decide +kernel
def t151321 : CertTree := (.branch false t181825 [(2,t181826),(5,t181827),(8,t181828)])
theorem t151321_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,8,10,0,7,2] [] [] t151321 = true := by
  dsimp only [t151321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181825_ok,t181826_ok,t181827_ok,t181828_ok]
  decide +kernel
def t151320 : CertTree := (.branch false t181821 [(2,t181822),(7,t181823),(8,t181824)])
theorem t151320_ok : checkTreeNode 12 85 12 [3,1,0,5,6,10,8,0,0,7,2] [] [] t151320 = true := by
  dsimp only [t151320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181821_ok,t181822_ok,t181823_ok,t181824_ok]
  decide +kernel
def t151319 : CertTree := (.branch false t181817 [(2,t181818),(6,t181819),(8,t181820)])
theorem t151319_ok : checkTreeNode 12 85 12 [3,1,0,5,6,8,0,10,0,7,2] [] [] t151319 = true := by
  dsimp only [t151319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181817_ok,t181818_ok,t181819_ok,t181820_ok]
  decide +kernel
def t151318 : CertTree := (.branch false t181813 [(2,t181814),(7,t181815),(8,t181816)])
theorem t151318_ok : checkTreeNode 12 85 12 [3,1,0,5,6,8,10,0,0,7,2] [] [] t151318 = true := by
  dsimp only [t151318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181813_ok,t181814_ok,t181815_ok,t181816_ok]
  decide +kernel
def t151317 : CertTree := (.branch false t181809 [(2,t181810),(5,t181811),(6,t181812)])
theorem t151317_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,0,9,7,8,2] [] [] t151317 = true := by
  dsimp only [t151317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181809_ok,t181810_ok,t181811_ok,t181812_ok]
  decide +kernel
def t151316 : CertTree := (.branch false t181805 [(2,t181806),(5,t181807),(7,t181808)])
theorem t151316_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,9,0,7,8,2] [] [] t151316 = true := by
  dsimp only [t151316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181805_ok,t181806_ok,t181807_ok,t181808_ok]
  decide +kernel
def t151315 : CertTree := (.branch false t181801 [(2,t181802),(5,t181803),(6,t181804)])
theorem t151315_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,0,7,9,8,2] [] [] t151315 = true := by
  dsimp only [t151315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181801_ok,t181802_ok,t181803_ok,t181804_ok]
  decide +kernel
def t151314 : CertTree := (.branch false t181797 [(2,t181798),(5,t181799),(8,t181800)])
theorem t151314_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,9,7,0,8,2] [] [] t151314 = true := by
  dsimp only [t151314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181797_ok,t181798_ok,t181799_ok,t181800_ok]
  decide +kernel
def t151313 : CertTree := (.branch false t181793 [(2,t181794),(6,t181795),(8,t181796)])
theorem t151313_ok : checkTreeNode 12 85 12 [3,1,0,5,6,9,0,7,0,8,2] [] [] t151313 = true := by
  dsimp only [t151313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181793_ok,t181794_ok,t181795_ok,t181796_ok]
  decide +kernel
def t151312 : CertTree := (.branch false t181789 [(2,t181790),(5,t181791),(7,t181792)])
theorem t151312_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,7,0,9,8,2] [] [] t151312 = true := by
  dsimp only [t151312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181789_ok,t181790_ok,t181791_ok,t181792_ok]
  decide +kernel
def t151311 : CertTree := (.branch false t181785 [(2,t181786),(5,t181787),(8,t181788)])
theorem t151311_ok : checkTreeNode 12 85 12 [3,1,0,5,6,0,7,9,0,8,2] [] [] t151311 = true := by
  dsimp only [t151311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181785_ok,t181786_ok,t181787_ok,t181788_ok]
  decide +kernel
def t151310 : CertTree := (.branch false t181781 [(2,t181782),(7,t181783),(8,t181784)])
theorem t151310_ok : checkTreeNode 12 85 12 [3,1,0,5,6,9,7,0,0,8,2] [] [] t151310 = true := by
  dsimp only [t151310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181781_ok,t181782_ok,t181783_ok,t181784_ok]
  decide +kernel
def t111618 : CertTree := (.dual 10000 [(1111,p 0x133c731431882c518828c2),(4445,p 0x1e318c)] [])
theorem t111618_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,0,10,8,7,2] [] [] t111618 = true := by
  decide +kernel
def t111617 : CertTree := (.advance 3 5 t151327)
theorem t111617_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,10,0,8,7,2] [] [] t111617 = true := by
  dsimp only [t111617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151327_ok]
  decide +kernel
def t111616 : CertTree := (.advance 3 5 t151326)
theorem t111616_ok : checkTreeNode 12 85 11 [3,1,0,5,6,10,0,0,8,7,2] [] [] t111616 = true := by
  dsimp only [t111616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151326_ok]
  decide +kernel
def t111615 : CertTree := (.conflictDup 2 4 8 10)
theorem t111615_ok : checkTreeNode 12 85 11 [3,1,10,5,6,0,0,0,8,7,2] [] [] t111615 = true := by
  decide +kernel
def t111614 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t111614_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,0,0,8,7,2] [10] [] t111614 = true := by
  decide +kernel
def t111613 : CertTree := (.advance 3 5 t151325)
theorem t111613_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,0,8,10,7,2] [] [] t111613 = true := by
  dsimp only [t111613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151325_ok]
  decide +kernel
def t111612 : CertTree := (.advance 3 5 t151324)
theorem t111612_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,10,8,0,7,2] [] [] t111612 = true := by
  dsimp only [t111612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151324_ok]
  decide +kernel
def t111611 : CertTree := (.advance 3 5 t151323)
theorem t111611_ok : checkTreeNode 12 85 11 [3,1,0,5,6,10,0,8,0,7,2] [] [] t111611 = true := by
  dsimp only [t111611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151323_ok]
  decide +kernel
def t111610 : CertTree := (.conflictDup 1 3 3 5)
theorem t111610_ok : checkTreeNode 12 85 11 [3,1,10,5,6,0,0,8,0,7,2] [] [] t111610 = true := by
  decide +kernel
def t111609 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111609_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,0,8,0,7,2] [10] [] t111609 = true := by
  decide +kernel
def t111608 : CertTree := (.advance 3 5 t151322)
theorem t111608_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,8,0,10,7,2] [] [] t111608 = true := by
  dsimp only [t111608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151322_ok]
  decide +kernel
def t111607 : CertTree := (.advance 3 5 t151321)
theorem t111607_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,8,10,0,7,2] [] [] t111607 = true := by
  dsimp only [t111607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151321_ok]
  decide +kernel
def t111606 : CertTree := (.advance 3 5 t151320)
theorem t111606_ok : checkTreeNode 12 85 11 [3,1,0,5,6,10,8,0,0,7,2] [] [] t111606 = true := by
  dsimp only [t111606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151320_ok]
  decide +kernel
def t111605 : CertTree := (.conflictDup 1 3 3 5)
theorem t111605_ok : checkTreeNode 12 85 11 [3,1,10,5,6,0,8,0,0,7,2] [] [] t111605 = true := by
  decide +kernel
def t111604 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111604_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,8,0,0,7,2] [10] [] t111604 = true := by
  decide +kernel
def t111603 : CertTree := (.conflictDup 3 6 8 11)
theorem t111603_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,0,0,10,7,2] [] [] t111603 = true := by
  decide +kernel
def t111602 : CertTree := (.advance 3 5 t151319)
theorem t111602_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,0,10,0,7,2] [] [] t111602 = true := by
  dsimp only [t111602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151319_ok]
  decide +kernel
def t111601 : CertTree := (.advance 3 5 t151318)
theorem t111601_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,10,0,0,7,2] [] [] t111601 = true := by
  dsimp only [t111601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151318_ok]
  decide +kernel
def t111600 : CertTree := (.conflictDup 0 3 4 6)
theorem t111600_ok : checkTreeNode 12 85 11 [3,1,10,5,6,8,0,0,0,7,2] [] [] t111600 = true := by
  decide +kernel
def t111599 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111599_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,0,0,0,7,2] [10] [] t111599 = true := by
  decide +kernel
def t111598 : CertTree := (.advance 3 5 t151317)
theorem t111598_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,0,9,7,8,2] [] [] t111598 = true := by
  dsimp only [t111598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151317_ok]
  decide +kernel
def t111597 : CertTree := (.advance 3 5 t151316)
theorem t111597_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,9,0,7,8,2] [] [] t111597 = true := by
  dsimp only [t111597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151316_ok]
  decide +kernel
def t111596 : CertTree := (.conflictDup 5 7 8 10)
theorem t111596_ok : checkTreeNode 12 85 11 [3,1,0,5,6,9,8,0,7,10,2] [] [] t111596 = true := by
  decide +kernel
def t111595 : CertTree := (.conflictDup 5 7 7 9)
theorem t111595_ok : checkTreeNode 12 85 11 [3,1,0,5,6,9,8,10,7,0,2] [] [] t111595 = true := by
  decide +kernel
def t111594 : CertTree := (.conflictDup 2 4 4 6)
theorem t111594_ok : checkTreeNode 12 85 11 [3,1,10,5,6,9,8,0,7,0,2] [] [] t111594 = true := by
  decide +kernel
def t111593 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111593_ok : checkTreeNode 12 85 11 [3,1,0,5,6,9,8,0,7,0,2] [10] [] t111593 = true := by
  decide +kernel
def t111592 : CertTree := (.conflictDup 3 6 8 11)
theorem t111592_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,0,9,7,10,2] [] [] t111592 = true := by
  decide +kernel
def t111591 : CertTree := (.conflictDup 3 6 6 8)
theorem t111591_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,10,9,7,0,2] [] [] t111591 = true := by
  decide +kernel
def t111590 : CertTree := (.conflictDup 1 4 7 9)
theorem t111590_ok : checkTreeNode 12 85 11 [3,1,10,5,6,8,0,9,7,0,2] [] [] t111590 = true := by
  decide +kernel
def t111589 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111589_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,0,9,7,0,2] [10] [] t111589 = true := by
  decide +kernel
def t111588 : CertTree := (.conflictDup 3 6 8 11)
theorem t111588_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,9,0,7,10,2] [] [] t111588 = true := by
  decide +kernel
def t111587 : CertTree := (.conflictDup 5 7 7 9)
theorem t111587_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,9,10,7,0,2] [] [] t111587 = true := by
  decide +kernel
def t111586 : CertTree := (.conflictDup 0 3 4 6)
theorem t111586_ok : checkTreeNode 12 85 11 [3,1,10,5,6,8,9,0,7,0,2] [] [] t111586 = true := by
  decide +kernel
def t111585 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111585_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,9,0,7,0,2] [10] [] t111585 = true := by
  decide +kernel
def t111584 : CertTree := (.advance 3 5 t151315)
theorem t111584_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,0,7,9,8,2] [] [] t111584 = true := by
  dsimp only [t111584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151315_ok]
  decide +kernel
def t111583 : CertTree := (.advance 3 5 t151314)
theorem t111583_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,9,7,0,8,2] [] [] t111583 = true := by
  dsimp only [t111583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151314_ok]
  decide +kernel
def t111582 : CertTree := (.advance 3 5 t151313)
theorem t111582_ok : checkTreeNode 12 85 11 [3,1,0,5,6,9,0,7,0,8,2] [] [] t111582 = true := by
  dsimp only [t111582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151313_ok]
  decide +kernel
def t111581 : CertTree := (.conflictDup 3 6 8 10)
theorem t111581_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,0,7,9,10,2] [] [] t111581 = true := by
  decide +kernel
def t111580 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t111580_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,10,7,9,0,2] [] [] t111580 = true := by
  decide +kernel
def t111579 : CertTree := (.conflictDup 1 4 7 9)
theorem t111579_ok : checkTreeNode 12 85 11 [3,1,10,5,6,8,0,7,9,0,2] [] [] t111579 = true := by
  decide +kernel
def t111578 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111578_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,0,7,9,0,2] [10] [] t111578 = true := by
  decide +kernel
def t111577 : CertTree := (.advance 3 5 t151312)
theorem t111577_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,7,0,9,8,2] [] [] t111577 = true := by
  dsimp only [t111577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151312_ok]
  decide +kernel
def t111576 : CertTree := (.advance 3 5 t151311)
theorem t111576_ok : checkTreeNode 12 85 11 [3,1,0,5,6,0,7,9,0,8,2] [] [] t111576 = true := by
  dsimp only [t111576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151311_ok]
  decide +kernel
def t111575 : CertTree := (.advance 3 5 t151310)
theorem t111575_ok : checkTreeNode 12 85 11 [3,1,0,5,6,9,7,0,0,8,2] [] [] t111575 = true := by
  dsimp only [t111575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151310_ok]
  decide +kernel
def t111574 : CertTree := (.conflictDup 3 6 8 11)
theorem t111574_ok : checkTreeNode 12 85 11 [3,1,0,5,6,9,7,0,8,10,2] [] [] t111574 = true := by
  decide +kernel
def t111573 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t111573_ok : checkTreeNode 12 85 11 [3,1,0,5,6,9,7,10,8,0,2] [] [] t111573 = true := by
  decide +kernel
def t111572 : CertTree := (.conflictDup 1 4 5 7)
theorem t111572_ok : checkTreeNode 12 85 11 [3,1,10,5,6,9,7,0,8,0,2] [] [] t111572 = true := by
  decide +kernel
def t111571 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111571_ok : checkTreeNode 12 85 11 [3,1,0,5,6,9,7,0,8,0,2] [10] [] t111571 = true := by
  decide +kernel
def t111570 : CertTree := (.conflictDup 4 7 8 11)
theorem t111570_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,7,0,9,10,2] [] [] t111570 = true := by
  decide +kernel
def t111569 : CertTree := (.conflictDup 3 6 7 9)
theorem t111569_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,7,10,9,0,2] [] [] t111569 = true := by
  decide +kernel
def t111568 : CertTree := (.conflictDup 2 4 5 7)
theorem t111568_ok : checkTreeNode 12 85 11 [3,1,10,5,6,8,7,0,9,0,2] [] [] t111568 = true := by
  decide +kernel
def t111567 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111567_ok : checkTreeNode 12 85 11 [3,1,0,5,6,8,7,0,9,0,2] [10] [] t111567 = true := by
  decide +kernel
def t111566 : CertTree := (.conflictDup 3 6 8 10)
theorem t111566_ok : checkTreeNode 12 85 11 [3,1,0,5,6,7,0,9,8,10,2] [] [] t111566 = true := by
  decide +kernel
def t111565 : CertTree := (.conflictDup 5 7 7 9)
theorem t111565_ok : checkTreeNode 12 85 11 [3,1,0,5,6,7,10,9,8,0,2] [] [] t111565 = true := by
  decide +kernel
def t111564 : CertTree := (.conflictDup 1 3 3 5)
theorem t111564_ok : checkTreeNode 12 85 11 [3,1,10,5,6,7,0,9,8,0,2] [] [] t111564 = true := by
  decide +kernel
def t111563 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111563_ok : checkTreeNode 12 85 11 [3,1,0,5,6,7,0,9,8,0,2] [10] [] t111563 = true := by
  decide +kernel
def t111562 : CertTree := (.conflictDup 3 6 8 10)
theorem t111562_ok : checkTreeNode 12 85 11 [3,1,0,5,6,7,9,0,8,10,2] [] [] t111562 = true := by
  decide +kernel
def t111561 : CertTree := (.conflictDup 3 6 7 9)
theorem t111561_ok : checkTreeNode 12 85 11 [3,1,0,5,6,7,9,10,8,0,2] [] [] t111561 = true := by
  decide +kernel
def t111560 : CertTree := (.conflictDup 1 4 5 7)
theorem t111560_ok : checkTreeNode 12 85 11 [3,1,10,5,6,7,9,0,8,0,2] [] [] t111560 = true := by
  decide +kernel
def t111559 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111559_ok : checkTreeNode 12 85 11 [3,1,0,5,6,7,9,0,8,0,2] [10] [] t111559 = true := by
  decide +kernel
def t73219 : CertTree := (.branch false t111614 [(2,t111615),(5,t111616),(6,t111617),(7,t111618)])
theorem t73219_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,0,8,7,2] [] [] t73219 = true := by
  dsimp only [t73219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111614_ok,t111615_ok,t111616_ok,t111617_ok,t111618_ok]
  decide +kernel
def t73218 : CertTree := (.branch false t111609 [(2,t111610),(5,t111611),(6,t111612),(8,t111613)])
theorem t73218_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,8,0,7,2] [] [] t73218 = true := by
  dsimp only [t73218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111609_ok,t111610_ok,t111611_ok,t111612_ok,t111613_ok]
  decide +kernel
def t73217 : CertTree := (.branch false t111604 [(2,t111605),(5,t111606),(7,t111607),(8,t111608)])
theorem t73217_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,8,0,0,7,2] [] [] t73217 = true := by
  dsimp only [t73217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111604_ok,t111605_ok,t111606_ok,t111607_ok,t111608_ok]
  decide +kernel
def t73216 : CertTree := (.branch false t111599 [(2,t111600),(6,t111601),(7,t111602),(8,t111603)])
theorem t73216_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,0,0,0,7,2] [] [] t73216 = true := by
  dsimp only [t73216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111599_ok,t111600_ok,t111601_ok,t111602_ok,t111603_ok]
  decide +kernel
def t73215 : CertTree := (.advance 9 11 t111598)
theorem t73215_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,9,7,8,2] [] [] t73215 = true := by
  dsimp only [t73215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111598_ok]
  decide +kernel
def t73214 : CertTree := (.advance 9 11 t111597)
theorem t73214_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,9,0,7,8,2] [] [] t73214 = true := by
  dsimp only [t73214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111597_ok]
  decide +kernel
def t73213 : CertTree := (.conflictDup 4 6 8 10)
theorem t73213_ok : checkTreeNode 12 85 10 [3,1,0,5,6,9,0,0,7,8,2] [] [] t73213 = true := by
  decide +kernel
def t73212 : CertTree := (.conflictDup 1 3 9 11)
theorem t73212_ok : checkTreeNode 12 85 10 [3,1,9,5,6,0,0,0,7,8,2] [] [] t73212 = true := by
  decide +kernel
def t73211 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t73211_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,0,7,8,2] [9] [] t73211 = true := by
  decide +kernel
def t73210 : CertTree := (.conflictDup 3 5 9 11)
theorem t73210_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,8,7,9,2] [] [] t73210 = true := by
  decide +kernel
def t73209 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t73209_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,9,8,7,0,2] [] [] t73209 = true := by
  decide +kernel
def t73208 : CertTree := (.conflictDup 4 6 7 9)
theorem t73208_ok : checkTreeNode 12 85 10 [3,1,0,5,6,9,0,8,7,0,2] [] [] t73208 = true := by
  decide +kernel
def t73207 : CertTree := (.conflictDup 1 4 7 9)
theorem t73207_ok : checkTreeNode 12 85 10 [3,1,9,5,6,0,0,8,7,0,2] [] [] t73207 = true := by
  decide +kernel
def t73206 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t73206_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,8,7,0,2] [9] [] t73206 = true := by
  decide +kernel
def t73205 : CertTree := (.conflictDup 3 5 9 11)
theorem t73205_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,8,0,7,9,2] [] [] t73205 = true := by
  decide +kernel
def t73204 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t73204_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,8,9,7,0,2] [] [] t73204 = true := by
  decide +kernel
def t73203 : CertTree := (.branch false t111593 [(2,t111594),(7,t111595),(9,t111596)])
theorem t73203_ok : checkTreeNode 12 85 10 [3,1,0,5,6,9,8,0,7,0,2] [] [] t73203 = true := by
  dsimp only [t73203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111593_ok,t111594_ok,t111595_ok,t111596_ok]
  decide +kernel
def t73202 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t73202_ok : checkTreeNode 12 85 10 [3,1,9,5,6,0,8,0,7,0,2] [] [] t73202 = true := by
  decide +kernel
def t73201 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73201_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,8,0,7,0,2] [9] [] t73201 = true := by
  decide +kernel
def t73200 : CertTree := (.conflictDup 3 5 9 11)
theorem t73200_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,0,0,7,9,2] [] [] t73200 = true := by
  decide +kernel
def t73199 : CertTree := (.branch false t111589 [(2,t111590),(6,t111591),(9,t111592)])
theorem t73199_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,0,9,7,0,2] [] [] t73199 = true := by
  dsimp only [t73199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111589_ok,t111590_ok,t111591_ok,t111592_ok]
  decide +kernel
def t73198 : CertTree := (.branch false t111585 [(2,t111586),(7,t111587),(9,t111588)])
theorem t73198_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,9,0,7,0,2] [] [] t73198 = true := by
  dsimp only [t73198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111585_ok,t111586_ok,t111587_ok,t111588_ok]
  decide +kernel
def t73197 : CertTree := (.conflictDup 2 4 4 6)
theorem t73197_ok : checkTreeNode 12 85 10 [3,1,9,5,6,8,0,0,7,0,2] [] [] t73197 = true := by
  decide +kernel
def t73196 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73196_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,0,0,7,0,2] [9] [] t73196 = true := by
  decide +kernel
def t73195 : CertTree := (.advance 9 11 t111584)
theorem t73195_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,7,9,8,2] [] [] t73195 = true := by
  dsimp only [t73195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111584_ok]
  decide +kernel
def t73194 : CertTree := (.advance 9 11 t111583)
theorem t73194_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,9,7,0,8,2] [] [] t73194 = true := by
  dsimp only [t73194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111583_ok]
  decide +kernel
def t73193 : CertTree := (.advance 9 11 t111582)
theorem t73193_ok : checkTreeNode 12 85 10 [3,1,0,5,6,9,0,7,0,8,2] [] [] t73193 = true := by
  dsimp only [t73193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111582_ok]
  decide +kernel
def t73192 : CertTree := (.conflictDup 1 3 9 11)
theorem t73192_ok : checkTreeNode 12 85 10 [3,1,9,5,6,0,0,7,0,8,2] [] [] t73192 = true := by
  decide +kernel
def t73191 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t73191_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,7,0,8,2] [9] [] t73191 = true := by
  decide +kernel
def t73190 : CertTree := (.conflictDup 3 5 9 11)
theorem t73190_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,7,8,9,2] [] [] t73190 = true := by
  decide +kernel
def t73189 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t73189_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,9,7,8,0,2] [] [] t73189 = true := by
  decide +kernel
def t73188 : CertTree := (.conflictDup 4 6 7 9)
theorem t73188_ok : checkTreeNode 12 85 10 [3,1,0,5,6,9,0,7,8,0,2] [] [] t73188 = true := by
  decide +kernel
def t73187 : CertTree := (.conflictDup 1 4 7 9)
theorem t73187_ok : checkTreeNode 12 85 10 [3,1,9,5,6,0,0,7,8,0,2] [] [] t73187 = true := by
  decide +kernel
def t73186 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t73186_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,0,7,8,0,2] [9] [] t73186 = true := by
  decide +kernel
def t73185 : CertTree := (.conflictDup 3 5 9 11)
theorem t73185_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,0,7,0,9,2] [] [] t73185 = true := by
  decide +kernel
def t73184 : CertTree := (.branch false t111578 [(2,t111579),(6,t111580),(9,t111581)])
theorem t73184_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,0,7,9,0,2] [] [] t73184 = true := by
  dsimp only [t73184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111578_ok,t111579_ok,t111580_ok,t111581_ok]
  decide +kernel
def t73183 : CertTree := (.dual 10000 [(81,p 0x2eb96940b49c4a4c34618830c2),(651,p 0x2eb96940b49c4a4c34518828c2),(81,p 0x175cb4a04a4e34518828c2),(163,p 0x175cb4a04a4e2c418820c2),(81,p 0xbae52502c418820c2),(163,p 0x2e5a52)] [])
theorem t73183_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,9,7,0,0,2] [] [] t73183 = true := by
  decide +kernel
def t73182 : CertTree := (.conflictDup 2 4 4 6)
theorem t73182_ok : checkTreeNode 12 85 10 [3,1,9,5,6,8,0,7,0,0,2] [] [] t73182 = true := by
  decide +kernel
def t73181 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73181_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,0,7,0,0,2] [9] [] t73181 = true := by
  decide +kernel
def t73180 : CertTree := (.advance 9 11 t111577)
theorem t73180_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,7,0,9,8,2] [] [] t73180 = true := by
  dsimp only [t73180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111577_ok]
  decide +kernel
def t73179 : CertTree := (.advance 9 11 t111576)
theorem t73179_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,7,9,0,8,2] [] [] t73179 = true := by
  dsimp only [t73179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111576_ok]
  decide +kernel
def t73178 : CertTree := (.advance 9 11 t111575)
theorem t73178_ok : checkTreeNode 12 85 10 [3,1,0,5,6,9,7,0,0,8,2] [] [] t73178 = true := by
  dsimp only [t73178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111575_ok]
  decide +kernel
def t73177 : CertTree := (.conflictDup 1 3 9 11)
theorem t73177_ok : checkTreeNode 12 85 10 [3,1,9,5,6,0,7,0,0,8,2] [] [] t73177 = true := by
  decide +kernel
def t73176 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t73176_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,7,0,0,8,2] [9] [] t73176 = true := by
  decide +kernel
def t73175 : CertTree := (.conflictDup 3 5 9 11)
theorem t73175_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,7,0,8,9,2] [] [] t73175 = true := by
  decide +kernel
def t73174 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t73174_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,7,9,8,0,2] [] [] t73174 = true := by
  decide +kernel
def t73173 : CertTree := (.branch false t111571 [(2,t111572),(7,t111573),(9,t111574)])
theorem t73173_ok : checkTreeNode 12 85 10 [3,1,0,5,6,9,7,0,8,0,2] [] [] t73173 = true := by
  dsimp only [t73173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111571_ok,t111572_ok,t111573_ok,t111574_ok]
  decide +kernel
def t73172 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t73172_ok : checkTreeNode 12 85 10 [3,1,9,5,6,0,7,0,8,0,2] [] [] t73172 = true := by
  decide +kernel
def t73171 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73171_ok : checkTreeNode 12 85 10 [3,1,0,5,6,0,7,0,8,0,2] [9] [] t73171 = true := by
  decide +kernel
def t73170 : CertTree := (.conflictDup 3 5 9 11)
theorem t73170_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,7,0,0,9,2] [] [] t73170 = true := by
  decide +kernel
def t73169 : CertTree := (.branch false t111567 [(2,t111568),(7,t111569),(9,t111570)])
theorem t73169_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,7,0,9,0,2] [] [] t73169 = true := by
  dsimp only [t73169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111567_ok,t111568_ok,t111569_ok,t111570_ok]
  decide +kernel
def t73168 : CertTree := (.dual 10000 [(81,p 0x2eb96940b49c4a4c34618830c2),(651,p 0x2eb96940b49c4a4c34518828c2),(81,p 0x175cb4a04a4e34518828c2),(163,p 0x175cb4a04a4e2c418820c2),(81,p 0xbae52502c418820c2),(163,p 0x2e5a52)] [])
theorem t73168_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,7,9,0,0,2] [] [] t73168 = true := by
  decide +kernel
def t73167 : CertTree := (.conflictDup 1 4 5 7)
theorem t73167_ok : checkTreeNode 12 85 10 [3,1,9,5,6,8,7,0,0,0,2] [] [] t73167 = true := by
  decide +kernel
def t73166 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t73166_ok : checkTreeNode 12 85 10 [3,1,0,5,6,8,7,0,0,0,2] [9] [] t73166 = true := by
  decide +kernel
def t73165 : CertTree := (.conflictDup 3 5 9 11)
theorem t73165_ok : checkTreeNode 12 85 10 [3,1,0,5,6,7,0,0,8,9,2] [] [] t73165 = true := by
  decide +kernel
def t73164 : CertTree := (.branch false t111563 [(2,t111564),(6,t111565),(9,t111566)])
theorem t73164_ok : checkTreeNode 12 85 10 [3,1,0,5,6,7,0,9,8,0,2] [] [] t73164 = true := by
  dsimp only [t73164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111563_ok,t111564_ok,t111565_ok,t111566_ok]
  decide +kernel
def t73163 : CertTree := (.branch false t111559 [(2,t111560),(7,t111561),(9,t111562)])
theorem t73163_ok : checkTreeNode 12 85 10 [3,1,0,5,6,7,9,0,8,0,2] [] [] t73163 = true := by
  dsimp only [t73163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111559_ok,t111560_ok,t111561_ok,t111562_ok]
  decide +kernel
def t73162 : CertTree := (.conflictDup 0 3 4 6)
theorem t73162_ok : checkTreeNode 12 85 10 [3,1,9,5,6,7,0,0,8,0,2] [] [] t73162 = true := by
  decide +kernel
def t73161 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73161_ok : checkTreeNode 12 85 10 [3,1,0,5,6,7,0,0,8,0,2] [9] [] t73161 = true := by
  decide +kernel
def t39524 : CertTree := (.advance 9 11 t73219)
theorem t39524_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,0,8,7,2] [] [] t39524 = true := by
  dsimp only [t39524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73219_ok]
  decide +kernel
def t39523 : CertTree := (.advance 9 11 t73218)
theorem t39523_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,8,0,7,2] [] [] t39523 = true := by
  dsimp only [t39523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73218_ok]
  decide +kernel
def t39522 : CertTree := (.advance 9 11 t73217)
theorem t39522_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,8,0,0,7,2] [] [] t39522 = true := by
  dsimp only [t39522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73217_ok]
  decide +kernel
def t39521 : CertTree := (.advance 9 11 t73216)
theorem t39521_ok : checkTreeNode 12 85 9 [3,1,0,5,6,8,0,0,0,7,2] [] [] t39521 = true := by
  dsimp only [t39521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73216_ok]
  decide +kernel
def t39520 : CertTree := (.conflictDup 1 3 9 11)
theorem t39520_ok : checkTreeNode 12 85 9 [3,1,8,5,6,0,0,0,0,7,2] [] [] t39520 = true := by
  decide +kernel
def t39519 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t39519_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,0,0,7,2] [8] [] t39519 = true := by
  decide +kernel
def t39518 : CertTree := (.branch false t73211 [(2,t73212),(5,t73213),(6,t73214),(7,t73215)])
theorem t39518_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,0,7,8,2] [] [] t39518 = true := by
  dsimp only [t39518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73211_ok,t73212_ok,t73213_ok,t73214_ok,t73215_ok]
  decide +kernel
def t39517 : CertTree := (.branch false t73206 [(2,t73207),(5,t73208),(6,t73209),(9,t73210)])
theorem t39517_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,8,7,0,2] [] [] t39517 = true := by
  dsimp only [t39517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73206_ok,t73207_ok,t73208_ok,t73209_ok,t73210_ok]
  decide +kernel
def t39516 : CertTree := (.branch false t73201 [(2,t73202),(5,t73203),(7,t73204),(9,t73205)])
theorem t39516_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,8,0,7,0,2] [] [] t39516 = true := by
  dsimp only [t39516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73201_ok,t73202_ok,t73203_ok,t73204_ok,t73205_ok]
  decide +kernel
def t39515 : CertTree := (.branch false t73196 [(2,t73197),(6,t73198),(7,t73199),(9,t73200)])
theorem t39515_ok : checkTreeNode 12 85 9 [3,1,0,5,6,8,0,0,7,0,2] [] [] t39515 = true := by
  dsimp only [t39515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73196_ok,t73197_ok,t73198_ok,t73199_ok,t73200_ok]
  decide +kernel
def t39514 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t39514_ok : checkTreeNode 12 85 9 [3,1,8,5,6,0,0,0,7,0,2] [] [] t39514 = true := by
  decide +kernel
def t39513 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t39513_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,0,7,0,2] [8] [] t39513 = true := by
  decide +kernel
def t39512 : CertTree := (.branch false t73191 [(2,t73192),(5,t73193),(6,t73194),(8,t73195)])
theorem t39512_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,7,0,8,2] [] [] t39512 = true := by
  dsimp only [t39512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73191_ok,t73192_ok,t73193_ok,t73194_ok,t73195_ok]
  decide +kernel
def t39511 : CertTree := (.branch false t73186 [(2,t73187),(5,t73188),(6,t73189),(9,t73190)])
theorem t39511_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,7,8,0,2] [] [] t39511 = true := by
  dsimp only [t39511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73186_ok,t73187_ok,t73188_ok,t73189_ok,t73190_ok]
  decide +kernel
def t39510 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39510_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,8,7,0,0,2] [] [] t39510 = true := by
  decide +kernel
def t39509 : CertTree := (.branch false t73181 [(2,t73182),(6,t73183),(8,t73184),(9,t73185)])
theorem t39509_ok : checkTreeNode 12 85 9 [3,1,0,5,6,8,0,7,0,0,2] [] [] t39509 = true := by
  dsimp only [t39509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73181_ok,t73182_ok,t73183_ok,t73184_ok,t73185_ok]
  decide +kernel
def t39508 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t39508_ok : checkTreeNode 12 85 9 [3,1,8,5,6,0,0,7,0,0,2] [] [] t39508 = true := by
  decide +kernel
def t39507 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t39507_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,0,7,0,0,2] [8] [] t39507 = true := by
  decide +kernel
def t39506 : CertTree := (.branch false t73176 [(2,t73177),(5,t73178),(7,t73179),(8,t73180)])
theorem t39506_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,7,0,0,8,2] [] [] t39506 = true := by
  dsimp only [t39506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73176_ok,t73177_ok,t73178_ok,t73179_ok,t73180_ok]
  decide +kernel
def t39505 : CertTree := (.branch false t73171 [(2,t73172),(5,t73173),(7,t73174),(9,t73175)])
theorem t39505_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,7,0,8,0,2] [] [] t39505 = true := by
  dsimp only [t39505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73171_ok,t73172_ok,t73173_ok,t73174_ok,t73175_ok]
  decide +kernel
def t39504 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39504_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,7,8,0,0,2] [] [] t39504 = true := by
  decide +kernel
def t39503 : CertTree := (.branch false t73166 [(2,t73167),(7,t73168),(8,t73169),(9,t73170)])
theorem t39503_ok : checkTreeNode 12 85 9 [3,1,0,5,6,8,7,0,0,0,2] [] [] t39503 = true := by
  dsimp only [t39503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73166_ok,t73167_ok,t73168_ok,t73169_ok,t73170_ok]
  decide +kernel
def t39502 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t39502_ok : checkTreeNode 12 85 9 [3,1,8,5,6,0,7,0,0,0,2] [] [] t39502 = true := by
  decide +kernel
def t39501 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t39501_ok : checkTreeNode 12 85 9 [3,1,0,5,6,0,7,0,0,0,2] [8] [] t39501 = true := by
  decide +kernel
def t39500 : CertTree := (.dual 11 [(1,p 0xbae990730839439c834618828c2),(3,p 0x9a239ce)] [])
theorem t39500_ok : checkTreeNode 12 85 9 [3,1,0,5,6,7,0,0,0,8,2] [] [] t39500 = true := by
  decide +kernel
def t39499 : CertTree := (.branch false t73161 [(2,t73162),(6,t73163),(7,t73164),(9,t73165)])
theorem t39499_ok : checkTreeNode 12 85 9 [3,1,0,5,6,7,0,0,8,0,2] [] [] t39499 = true := by
  dsimp only [t39499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73161_ok,t73162_ok,t73163_ok,t73164_ok,t73165_ok]
  decide +kernel
def t39498 : CertTree := (.dual 9999 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t39498_ok : checkTreeNode 12 85 9 [3,1,0,5,6,7,0,8,0,0,2] [] [] t39498 = true := by
  decide +kernel
def t39497 : CertTree := (.dual 9999 [(833,p 0x175d72907128308414420834618830c2),(834,p 0xba64210),(1250,p 0x2e4a52)] [])
theorem t39497_ok : checkTreeNode 12 85 9 [3,1,0,5,6,7,8,0,0,0,2] [] [] t39497 = true := by
  decide +kernel
def t39496 : CertTree := (.conflictDup 2 4 4 6)
theorem t39496_ok : checkTreeNode 12 85 9 [3,1,8,5,6,7,0,0,0,0,2] [] [] t39496 = true := by
  decide +kernel
def t39495 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t39495_ok : checkTreeNode 12 85 9 [3,1,0,5,6,7,0,0,0,0,2] [8] [] t39495 = true := by
  decide +kernel
def t19615 : CertTree := (.branch false t39519 [(2,t39520),(5,t39521),(6,t39522),(7,t39523),(8,t39524)])
theorem t19615_ok : checkTreeNode 12 85 8 [3,1,0,5,6,0,0,0,0,7,2] [] [] t19615 = true := by
  dsimp only [t19615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39519_ok,t39520_ok,t39521_ok,t39522_ok,t39523_ok,t39524_ok]
  decide +kernel
def t19614 : CertTree := (.branch false t39513 [(2,t39514),(5,t39515),(6,t39516),(7,t39517),(9,t39518)])
theorem t19614_ok : checkTreeNode 12 85 8 [3,1,0,5,6,0,0,0,7,0,2] [] [] t19614 = true := by
  dsimp only [t19614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39513_ok,t39514_ok,t39515_ok,t39516_ok,t39517_ok,t39518_ok]
  decide +kernel
def t19613 : CertTree := (.branch false t39507 [(2,t39508),(5,t39509),(6,t39510),(8,t39511),(9,t39512)])
theorem t19613_ok : checkTreeNode 12 85 8 [3,1,0,5,6,0,0,7,0,0,2] [] [] t19613 = true := by
  dsimp only [t19613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39507_ok,t39508_ok,t39509_ok,t39510_ok,t39511_ok,t39512_ok]
  decide +kernel
def t19612 : CertTree := (.branch false t39501 [(2,t39502),(5,t39503),(7,t39504),(8,t39505),(9,t39506)])
theorem t19612_ok : checkTreeNode 12 85 8 [3,1,0,5,6,0,7,0,0,0,2] [] [] t19612 = true := by
  dsimp only [t19612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39501_ok,t39502_ok,t39503_ok,t39504_ok,t39505_ok,t39506_ok]
  decide +kernel
def t19611 : CertTree := (.branch false t39495 [(2,t39496),(6,t39497),(7,t39498),(8,t39499),(9,t39500)])
theorem t19611_ok : checkTreeNode 12 85 8 [3,1,0,5,6,7,0,0,0,0,2] [] [] t19611 = true := by
  dsimp only [t19611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39495_ok,t39496_ok,t39497_ok,t39498_ok,t39499_ok,t39500_ok]
  decide +kernel
def t19610 : CertTree := (.conflictDup 0 3 3 5)
theorem t19610_ok : checkTreeNode 12 85 8 [3,1,7,5,6,0,0,0,0,0,2] [] [] t19610 = true := by
  decide +kernel
def t19609 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t19609_ok : checkTreeNode 12 85 8 [3,1,0,5,6,0,0,0,0,0,2] [7] [] t19609 = true := by
  decide +kernel
def t9051 : CertTree := (.branch false t19609 [(2,t19610),(5,t19611),(6,t19612),(7,t19613),(8,t19614),(9,t19615)])
theorem t9051_ok : checkTreeNode 12 85 7 [3,1,0,5,6,0,0,0,0,0,2] [] [] t9051 = true := by
  dsimp only [t9051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19609_ok,t19610_ok,t19611_ok,t19612_ok,t19613_ok,t19614_ok,t19615_ok]
  decide +kernel
end Pure12L85
