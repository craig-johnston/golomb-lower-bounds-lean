import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204058 : CertTree := (.conflictDup 1 3 8 11)
theorem t204058_ok : checkTreeNode 12 85 15 [1,3,14,6,5,13,10,12,8,7,2] [] [] t204058 = true := by
  decide +kernel
def t204057 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204057_ok : checkTreeNode 12 85 15 [1,3,0,6,5,13,10,12,8,7,2] [14] [] t204057 = true := by
  decide +kernel
def t204056 : CertTree := (.conflictDup 1 3 8 10)
theorem t204056_ok : checkTreeNode 12 85 15 [1,3,14,6,5,13,8,12,10,7,2] [] [] t204056 = true := by
  decide +kernel
def t204055 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204055_ok : checkTreeNode 12 85 15 [1,3,0,6,5,13,8,12,10,7,2] [14] [] t204055 = true := by
  decide +kernel
def t204054 : CertTree := (.conflictDup 3 7 7 10)
theorem t204054_ok : checkTreeNode 12 85 15 [1,3,0,6,5,8,12,10,14,7,2] [] [] t204054 = true := by
  decide +kernel
def t204053 : CertTree := (.conflictDup 2 4 5 7)
theorem t204053_ok : checkTreeNode 12 85 15 [1,3,14,6,5,8,12,10,0,7,2] [] [] t204053 = true := by
  decide +kernel
def t204052 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204052_ok : checkTreeNode 12 85 15 [1,3,0,6,5,8,12,10,0,7,2] [14] [] t204052 = true := by
  decide +kernel
def t204051 : CertTree := (.conflictDup 4 7 8 11)
theorem t204051_ok : checkTreeNode 12 85 15 [1,3,0,6,5,8,10,12,14,7,2] [] [] t204051 = true := by
  decide +kernel
def t204050 : CertTree := (.conflictDup 0 3 5 7)
theorem t204050_ok : checkTreeNode 12 85 15 [1,3,14,6,5,8,10,12,0,7,2] [] [] t204050 = true := by
  decide +kernel
def t204049 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204049_ok : checkTreeNode 12 85 15 [1,3,0,6,5,8,10,12,0,7,2] [14] [] t204049 = true := by
  decide +kernel
def t192467 : CertTree := (.conflictDup 5 7 7 10)
theorem t192467_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,12,10,8,7,2] [] [] t192467 = true := by
  decide +kernel
def t192466 : CertTree := (.conflictDup 0 3 8 11)
theorem t192466_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,12,10,8,7,2] [] [] t192466 = true := by
  decide +kernel
def t192465 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192465_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,12,10,8,7,2] [13] [] t192465 = true := by
  decide +kernel
def t192464 : CertTree := (.branch false t204057 [(2,t204058)])
theorem t192464_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,10,12,8,7,2] [] [] t192464 = true := by
  dsimp only [t192464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204057_ok,t204058_ok]
  decide +kernel
def t192463 : CertTree := (.conflictDup 0 3 8 11)
theorem t192463_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,10,12,8,7,2] [] [] t192463 = true := by
  decide +kernel
def t192462 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192462_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,10,12,8,7,2] [13] [] t192462 = true := by
  decide +kernel
def t192461 : CertTree := (.conflictDup 5 7 7 10)
theorem t192461_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,12,8,10,7,2] [] [] t192461 = true := by
  decide +kernel
def t192460 : CertTree := (.conflictDup 2 4 8 11)
theorem t192460_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,12,8,10,7,2] [] [] t192460 = true := by
  decide +kernel
def t192459 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192459_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,12,8,10,7,2] [13] [] t192459 = true := by
  decide +kernel
def t192458 : CertTree := (.conflictDup 4 6 6 8)
theorem t192458_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,10,8,12,7,2] [] [] t192458 = true := by
  decide +kernel
def t192457 : CertTree := (.conflictDup 2 4 8 10)
theorem t192457_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,10,8,12,7,2] [] [] t192457 = true := by
  decide +kernel
def t192456 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192456_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,10,8,12,7,2] [13] [] t192456 = true := by
  decide +kernel
def t192455 : CertTree := (.conflictDup 5 7 8 11)
theorem t192455_ok : checkTreeNode 12 85 14 [1,3,0,6,5,12,10,8,13,7,2] [] [] t192455 = true := by
  decide +kernel
def t192454 : CertTree := (.conflictDup 1 4 5 7)
theorem t192454_ok : checkTreeNode 12 85 14 [1,3,13,6,5,12,10,8,0,7,2] [] [] t192454 = true := by
  decide +kernel
def t192453 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192453_ok : checkTreeNode 12 85 14 [1,3,0,6,5,12,10,8,0,7,2] [13] [] t192453 = true := by
  decide +kernel
def t192452 : CertTree := (.conflictDup 5 7 8 11)
theorem t192452_ok : checkTreeNode 12 85 14 [1,3,0,6,5,10,12,8,13,7,2] [] [] t192452 = true := by
  decide +kernel
def t192451 : CertTree := (.conflictDup 1 4 5 7)
theorem t192451_ok : checkTreeNode 12 85 14 [1,3,13,6,5,10,12,8,0,7,2] [] [] t192451 = true := by
  decide +kernel
def t192450 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192450_ok : checkTreeNode 12 85 14 [1,3,0,6,5,10,12,8,0,7,2] [13] [] t192450 = true := by
  decide +kernel
def t192449 : CertTree := (.branch false t204055 [(2,t204056)])
theorem t192449_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,8,12,10,7,2] [] [] t192449 = true := by
  dsimp only [t192449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204055_ok,t204056_ok]
  decide +kernel
def t192448 : CertTree := (.conflictDup 2 4 8 11)
theorem t192448_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,8,12,10,7,2] [] [] t192448 = true := by
  decide +kernel
def t192447 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192447_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,8,12,10,7,2] [13] [] t192447 = true := by
  decide +kernel
def t192446 : CertTree := (.conflictDup 5 7 8 11)
theorem t192446_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,8,10,12,7,2] [] [] t192446 = true := by
  decide +kernel
def t192445 : CertTree := (.conflictDup 2 4 8 10)
theorem t192445_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,8,10,12,7,2] [] [] t192445 = true := by
  decide +kernel
def t192444 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192444_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,8,10,12,7,2] [13] [] t192444 = true := by
  decide +kernel
def t192443 : CertTree := (.conflictDup 5 7 8 10)
theorem t192443_ok : checkTreeNode 12 85 14 [1,3,0,6,5,12,8,10,13,7,2] [] [] t192443 = true := by
  decide +kernel
def t192442 : CertTree := (.conflictDup 0 3 4 6)
theorem t192442_ok : checkTreeNode 12 85 14 [1,3,13,6,5,12,8,10,0,7,2] [] [] t192442 = true := by
  decide +kernel
def t192441 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192441_ok : checkTreeNode 12 85 14 [1,3,0,6,5,12,8,10,0,7,2] [13] [] t192441 = true := by
  decide +kernel
def t192440 : CertTree := (.conflictDup 6 8 8 10)
theorem t192440_ok : checkTreeNode 12 85 14 [1,3,0,6,5,10,8,12,13,7,2] [] [] t192440 = true := by
  decide +kernel
def t192439 : CertTree := (.conflictDup 0 4 4 7)
theorem t192439_ok : checkTreeNode 12 85 14 [1,3,13,6,5,10,8,12,0,7,2] [] [] t192439 = true := by
  decide +kernel
def t192438 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192438_ok : checkTreeNode 12 85 14 [1,3,0,6,5,10,8,12,0,7,2] [13] [] t192438 = true := by
  decide +kernel
def t192437 : CertTree := (.branch false t204052 [(2,t204053),(8,t204054)])
theorem t192437_ok : checkTreeNode 12 85 14 [1,3,0,6,5,8,12,10,0,7,2] [] [] t192437 = true := by
  dsimp only [t192437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204052_ok,t204053_ok,t204054_ok]
  decide +kernel
def t192436 : CertTree := (.branch false t204049 [(2,t204050),(8,t204051)])
theorem t192436_ok : checkTreeNode 12 85 14 [1,3,0,6,5,8,10,12,0,7,2] [] [] t192436 = true := by
  dsimp only [t192436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204049_ok,t204050_ok,t204051_ok]
  decide +kernel
def t192435 : CertTree := (.conflictDup 3 6 7 10)
theorem t192435_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,12,9,7,8,2] [] [] t192435 = true := by
  decide +kernel
def t192434 : CertTree := (.conflictDup 0 3 8 11)
theorem t192434_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,12,9,7,8,2] [] [] t192434 = true := by
  decide +kernel
def t192433 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192433_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,12,9,7,8,2] [13] [] t192433 = true := by
  decide +kernel
def t192432 : CertTree := (.conflictDup 4 7 7 10)
theorem t192432_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,9,12,7,8,2] [] [] t192432 = true := by
  decide +kernel
def t192431 : CertTree := (.conflictDup 0 3 8 11)
theorem t192431_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,9,12,7,8,2] [] [] t192431 = true := by
  decide +kernel
def t192430 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192430_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,9,12,7,8,2] [13] [] t192430 = true := by
  decide +kernel
def t192429 : CertTree := (.conflictDup 4 7 7 10)
theorem t192429_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,13,12,7,8,2] [] [] t192429 = true := by
  decide +kernel
def t192428 : CertTree := (.conflictDup 0 3 8 11)
theorem t192428_ok : checkTreeNode 12 85 14 [1,3,13,6,5,9,0,12,7,8,2] [] [] t192428 = true := by
  decide +kernel
def t192427 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192427_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,0,12,7,8,2] [13] [] t192427 = true := by
  decide +kernel
def t192426 : CertTree := (.conflictDup 3 6 7 9)
theorem t192426_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,12,13,7,8,2] [] [] t192426 = true := by
  decide +kernel
def t192425 : CertTree := (.conflictDup 0 3 8 11)
theorem t192425_ok : checkTreeNode 12 85 14 [1,3,13,6,5,9,12,0,7,8,2] [] [] t192425 = true := by
  decide +kernel
def t192424 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192424_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,12,0,7,8,2] [13] [] t192424 = true := by
  decide +kernel
def t192423 : CertTree := (.conflictDup 4 7 7 11)
theorem t192423_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,13,8,7,10,2] [] [] t192423 = true := by
  decide +kernel
def t192422 : CertTree := (.conflictDup 2 4 8 11)
theorem t192422_ok : checkTreeNode 12 85 14 [1,3,13,6,5,9,0,8,7,10,2] [] [] t192422 = true := by
  decide +kernel
def t192421 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192421_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,0,8,7,10,2] [13] [] t192421 = true := by
  decide +kernel
def t192420 : CertTree := (.conflictDup 5 7 8 11)
theorem t192420_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,9,7,12,8,2] [] [] t192420 = true := by
  decide +kernel
def t192419 : CertTree := (.conflictDup 1 4 8 11)
theorem t192419_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,9,7,12,8,2] [] [] t192419 = true := by
  decide +kernel
def t192418 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192418_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,9,7,12,8,2] [13] [] t192418 = true := by
  decide +kernel
def t192417 : CertTree := (.conflictDup 3 6 8 11)
theorem t192417_ok : checkTreeNode 12 85 14 [1,3,0,6,5,12,9,7,13,8,2] [] [] t192417 = true := by
  decide +kernel
def t192416 : CertTree := (.conflictDup 1 3 6 8)
theorem t192416_ok : checkTreeNode 12 85 14 [1,3,13,6,5,12,9,7,0,8,2] [] [] t192416 = true := by
  decide +kernel
def t192415 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192415_ok : checkTreeNode 12 85 14 [1,3,0,6,5,12,9,7,0,8,2] [13] [] t192415 = true := by
  decide +kernel
def t192414 : CertTree := (.conflictDup 5 7 8 10)
theorem t192414_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,12,7,13,8,2] [] [] t192414 = true := by
  decide +kernel
def t192413 : CertTree := (.conflictDup 2 4 6 8)
theorem t192413_ok : checkTreeNode 12 85 14 [1,3,13,6,5,9,12,7,0,8,2] [] [] t192413 = true := by
  decide +kernel
def t192412 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192412_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,12,7,0,8,2] [13] [] t192412 = true := by
  decide +kernel
def t192411 : CertTree := (.conflictDup 4 6 8 10)
theorem t192411_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,9,7,8,10,2] [] [] t192411 = true := by
  decide +kernel
def t192410 : CertTree := (.conflictDup 1 5 7 11)
theorem t192410_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,9,7,8,10,2] [] [] t192410 = true := by
  decide +kernel
def t192409 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192409_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,9,7,8,10,2] [13] [] t192409 = true := by
  decide +kernel
def t192408 : CertTree := (.conflictDup 5 7 8 11)
theorem t192408_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,8,7,9,10,2] [] [] t192408 = true := by
  decide +kernel
def t192407 : CertTree := (.conflictDup 2 4 8 10)
theorem t192407_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,8,7,9,10,2] [] [] t192407 = true := by
  decide +kernel
def t192406 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192406_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,8,7,9,10,2] [13] [] t192406 = true := by
  decide +kernel
def t168892 : CertTree := (.branch false t192465 [(2,t192466),(5,t192467)])
theorem t168892_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,12,10,8,7,2] [] [] t168892 = true := by
  dsimp only [t168892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192465_ok,t192466_ok,t192467_ok]
  decide +kernel
def t168891 : CertTree := (.conflictDup 4 6 8 11)
theorem t168891_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,0,10,8,7,2] [] [] t168891 = true := by
  decide +kernel
def t168890 : CertTree := (.conflictDup 1 3 8 10)
theorem t168890_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,0,10,8,7,2] [] [] t168890 = true := by
  decide +kernel
def t168889 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t168889_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,0,10,8,7,2] [12] [] t168889 = true := by
  decide +kernel
def t168888 : CertTree := (.branch false t192462 [(2,t192463),(5,t192464)])
theorem t168888_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,10,12,8,7,2] [] [] t168888 = true := by
  dsimp only [t168888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192462_ok,t192463_ok,t192464_ok]
  decide +kernel
def t168887 : CertTree := (.conflictDup 4 6 8 11)
theorem t168887_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,10,0,8,7,2] [] [] t168887 = true := by
  decide +kernel
def t168886 : CertTree := (.conflictDup 1 3 8 10)
theorem t168886_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,10,0,8,7,2] [] [] t168886 = true := by
  decide +kernel
def t168885 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t168885_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,10,0,8,7,2] [12] [] t168885 = true := by
  decide +kernel
def t168884 : CertTree := (.branch false t192459 [(2,t192460),(5,t192461)])
theorem t168884_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,12,8,10,7,2] [] [] t168884 = true := by
  dsimp only [t168884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192459_ok,t192460_ok,t192461_ok]
  decide +kernel
def t168883 : CertTree := (.conflictDup 4 6 8 10)
theorem t168883_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,0,8,10,7,2] [] [] t168883 = true := by
  decide +kernel
def t168882 : CertTree := (.conflictDup 0 5 7 11)
theorem t168882_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,0,8,10,7,2] [] [] t168882 = true := by
  decide +kernel
def t168881 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t168881_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,0,8,10,7,2] [12] [] t168881 = true := by
  decide +kernel
def t168880 : CertTree := (.branch false t192456 [(2,t192457),(5,t192458)])
theorem t168880_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,10,8,12,7,2] [] [] t168880 = true := by
  dsimp only [t168880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192456_ok,t192457_ok,t192458_ok]
  decide +kernel
def t168879 : CertTree := (.branch false t192453 [(2,t192454),(8,t192455)])
theorem t168879_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,10,8,0,7,2] [] [] t168879 = true := by
  dsimp only [t168879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192453_ok,t192454_ok,t192455_ok]
  decide +kernel
def t168878 : CertTree := (.conflictDup 2 4 6 8)
theorem t168878_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,10,8,0,7,2] [] [] t168878 = true := by
  decide +kernel
def t168877 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168877_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,10,8,0,7,2] [12] [] t168877 = true := by
  decide +kernel
def t168876 : CertTree := (.conflictDup 3 6 8 11)
theorem t168876_ok : checkTreeNode 12 85 13 [1,3,0,6,5,10,0,8,12,7,2] [] [] t168876 = true := by
  decide +kernel
def t168875 : CertTree := (.branch false t192450 [(2,t192451),(8,t192452)])
theorem t168875_ok : checkTreeNode 12 85 13 [1,3,0,6,5,10,12,8,0,7,2] [] [] t168875 = true := by
  dsimp only [t168875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192450_ok,t192451_ok,t192452_ok]
  decide +kernel
def t168874 : CertTree := (.conflictDup 1 3 4 6)
theorem t168874_ok : checkTreeNode 12 85 13 [1,3,12,6,5,10,0,8,0,7,2] [] [] t168874 = true := by
  decide +kernel
def t168873 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168873_ok : checkTreeNode 12 85 13 [1,3,0,6,5,10,0,8,0,7,2] [12] [] t168873 = true := by
  decide +kernel
def t168872 : CertTree := (.branch false t192447 [(2,t192448),(5,t192449)])
theorem t168872_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,8,12,10,7,2] [] [] t168872 = true := by
  dsimp only [t168872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192447_ok,t192448_ok,t192449_ok]
  decide +kernel
def t168871 : CertTree := (.conflictDup 4 6 8 10)
theorem t168871_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,8,0,10,7,2] [] [] t168871 = true := by
  decide +kernel
def t168870 : CertTree := (.dual 5 [(1,p 0x2e420e3c73143188)] [])
theorem t168870_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,8,0,10,7,2] [] [] t168870 = true := by
  decide +kernel
def t168869 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t168869_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,8,0,10,7,2] [12] [] t168869 = true := by
  decide +kernel
def t168868 : CertTree := (.branch false t192444 [(2,t192445),(5,t192446)])
theorem t168868_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,8,10,12,7,2] [] [] t168868 = true := by
  dsimp only [t168868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192444_ok,t192445_ok,t192446_ok]
  decide +kernel
def t168867 : CertTree := (.branch false t192441 [(2,t192442),(8,t192443)])
theorem t168867_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,8,10,0,7,2] [] [] t168867 = true := by
  dsimp only [t168867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192441_ok,t192442_ok,t192443_ok]
  decide +kernel
def t168866 : CertTree := (.conflictDup 2 4 6 8)
theorem t168866_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,8,10,0,7,2] [] [] t168866 = true := by
  decide +kernel
def t168865 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168865_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,8,10,0,7,2] [12] [] t168865 = true := by
  decide +kernel
def t168864 : CertTree := (.conflictDup 3 6 8 11)
theorem t168864_ok : checkTreeNode 12 85 13 [1,3,0,6,5,10,8,0,12,7,2] [] [] t168864 = true := by
  decide +kernel
def t168863 : CertTree := (.branch false t192438 [(2,t192439),(8,t192440)])
theorem t168863_ok : checkTreeNode 12 85 13 [1,3,0,6,5,10,8,12,0,7,2] [] [] t168863 = true := by
  dsimp only [t168863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192438_ok,t192439_ok,t192440_ok]
  decide +kernel
def t168862 : CertTree := (.conflictDup 2 4 5 7)
theorem t168862_ok : checkTreeNode 12 85 13 [1,3,12,6,5,10,8,0,0,7,2] [] [] t168862 = true := by
  decide +kernel
def t168861 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168861_ok : checkTreeNode 12 85 13 [1,3,0,6,5,10,8,0,0,7,2] [12] [] t168861 = true := by
  decide +kernel
def t168860 : CertTree := (.conflictDup 3 6 8 10)
theorem t168860_ok : checkTreeNode 12 85 13 [1,3,0,6,5,8,0,10,12,7,2] [] [] t168860 = true := by
  decide +kernel
def t168859 : CertTree := (.advance 4 6 t192437)
theorem t168859_ok : checkTreeNode 12 85 13 [1,3,0,6,5,8,12,10,0,7,2] [] [] t168859 = true := by
  dsimp only [t168859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192437_ok]
  decide +kernel
def t168858 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168858_ok : checkTreeNode 12 85 13 [1,3,12,6,5,8,0,10,0,7,2] [] [] t168858 = true := by
  decide +kernel
def t168857 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168857_ok : checkTreeNode 12 85 13 [1,3,0,6,5,8,0,10,0,7,2] [12] [] t168857 = true := by
  decide +kernel
def t168856 : CertTree := (.conflictDup 3 6 8 10)
theorem t168856_ok : checkTreeNode 12 85 13 [1,3,0,6,5,8,10,0,12,7,2] [] [] t168856 = true := by
  decide +kernel
def t168855 : CertTree := (.advance 4 6 t192436)
theorem t168855_ok : checkTreeNode 12 85 13 [1,3,0,6,5,8,10,12,0,7,2] [] [] t168855 = true := by
  dsimp only [t168855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192436_ok]
  decide +kernel
def t168854 : CertTree := (.conflictDup 2 4 5 7)
theorem t168854_ok : checkTreeNode 12 85 13 [1,3,12,6,5,8,10,0,0,7,2] [] [] t168854 = true := by
  decide +kernel
def t168853 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168853_ok : checkTreeNode 12 85 13 [1,3,0,6,5,8,10,0,0,7,2] [12] [] t168853 = true := by
  decide +kernel
def t168852 : CertTree := (.branch false t192433 [(2,t192434),(5,t192435)])
theorem t168852_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,12,9,7,8,2] [] [] t168852 = true := by
  dsimp only [t168852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192433_ok,t192434_ok,t192435_ok]
  decide +kernel
def t168851 : CertTree := (.conflictDup 4 6 8 11)
theorem t168851_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,0,9,7,8,2] [] [] t168851 = true := by
  decide +kernel
def t168850 : CertTree := (.conflictDup 1 3 8 10)
theorem t168850_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,0,9,7,8,2] [] [] t168850 = true := by
  decide +kernel
def t168849 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t168849_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,0,9,7,8,2] [12] [] t168849 = true := by
  decide +kernel
def t168848 : CertTree := (.branch false t192430 [(2,t192431),(5,t192432)])
theorem t168848_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,9,12,7,8,2] [] [] t168848 = true := by
  dsimp only [t168848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192430_ok,t192431_ok,t192432_ok]
  decide +kernel
def t168847 : CertTree := (.conflictDup 4 6 8 11)
theorem t168847_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,9,0,7,8,2] [] [] t168847 = true := by
  decide +kernel
def t168846 : CertTree := (.conflictDup 1 3 8 10)
theorem t168846_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,9,0,7,8,2] [] [] t168846 = true := by
  decide +kernel
def t168845 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t168845_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,9,0,7,8,2] [12] [] t168845 = true := by
  decide +kernel
def t168844 : CertTree := (.branch false t192427 [(2,t192428),(6,t192429)])
theorem t168844_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,0,12,7,8,2] [] [] t168844 = true := by
  dsimp only [t168844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192427_ok,t192428_ok,t192429_ok]
  decide +kernel
def t168843 : CertTree := (.branch false t192424 [(2,t192425),(7,t192426)])
theorem t168843_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,12,0,7,8,2] [] [] t168843 = true := by
  dsimp only [t168843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192424_ok,t192425_ok,t192426_ok]
  decide +kernel
def t168842 : CertTree := (.conflictDup 1 3 8 10)
theorem t168842_ok : checkTreeNode 12 85 13 [1,3,12,6,5,9,0,0,7,8,2] [] [] t168842 = true := by
  decide +kernel
def t168841 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t168841_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,0,0,7,8,2] [12] [] t168841 = true := by
  decide +kernel
def t168840 : CertTree := (.branch false t192421 [(2,t192422),(6,t192423)])
theorem t168840_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,0,8,7,10,2] [] [] t168840 = true := by
  dsimp only [t168840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192421_ok,t192422_ok,t192423_ok]
  decide +kernel
def t168839 : CertTree := (.conflictDup 6 8 8 11)
theorem t168839_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,12,7,9,8,2] [] [] t168839 = true := by
  decide +kernel
def t168838 : CertTree := (.conflictDup 4 6 8 10)
theorem t168838_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,0,7,9,8,2] [] [] t168838 = true := by
  decide +kernel
def t168837 : CertTree := (.conflictDup 1 5 7 11)
theorem t168837_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,0,7,9,8,2] [] [] t168837 = true := by
  decide +kernel
def t168836 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t168836_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,0,7,9,8,2] [12] [] t168836 = true := by
  decide +kernel
def t168835 : CertTree := (.branch false t192418 [(2,t192419),(5,t192420)])
theorem t168835_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,9,7,12,8,2] [] [] t168835 = true := by
  dsimp only [t168835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192418_ok,t192419_ok,t192420_ok]
  decide +kernel
def t168834 : CertTree := (.branch false t192415 [(2,t192416),(8,t192417)])
theorem t168834_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,9,7,0,8,2] [] [] t168834 = true := by
  dsimp only [t168834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192415_ok,t192416_ok,t192417_ok]
  decide +kernel
def t168833 : CertTree := (.conflictDup 0 3 6 8)
theorem t168833_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,9,7,0,8,2] [] [] t168833 = true := by
  decide +kernel
def t168832 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168832_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,9,7,0,8,2] [12] [] t168832 = true := by
  decide +kernel
def t168831 : CertTree := (.conflictDup 3 6 8 10)
theorem t168831_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,0,7,12,8,2] [] [] t168831 = true := by
  decide +kernel
def t168830 : CertTree := (.branch false t192412 [(2,t192413),(8,t192414)])
theorem t168830_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,12,7,0,8,2] [] [] t168830 = true := by
  dsimp only [t168830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192412_ok,t192413_ok,t192414_ok]
  decide +kernel
def t168829 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168829_ok : checkTreeNode 12 85 13 [1,3,12,6,5,9,0,7,0,8,2] [] [] t168829 = true := by
  decide +kernel
def t168828 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168828_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,0,7,0,8,2] [12] [] t168828 = true := by
  decide +kernel
def t168827 : CertTree := (.branch false t192409 [(2,t192410),(5,t192411)])
theorem t168827_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,9,7,8,10,2] [] [] t168827 = true := by
  dsimp only [t168827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192409_ok,t192410_ok,t192411_ok]
  decide +kernel
def t168826 : CertTree := (.branch false t192406 [(2,t192407),(5,t192408)])
theorem t168826_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,8,7,9,10,2] [] [] t168826 = true := by
  dsimp only [t168826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192406_ok,t192407_ok,t192408_ok]
  decide +kernel
def t133482 : CertTree := (.branch false t168889 [(2,t168890),(5,t168891),(6,t168892)])
theorem t133482_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,0,10,8,7,2] [] [] t133482 = true := by
  dsimp only [t133482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168889_ok,t168890_ok,t168891_ok,t168892_ok]
  decide +kernel
def t133481 : CertTree := (.branch false t168885 [(2,t168886),(5,t168887),(7,t168888)])
theorem t133481_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,10,0,8,7,2] [] [] t133481 = true := by
  dsimp only [t133481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168885_ok,t168886_ok,t168887_ok,t168888_ok]
  decide +kernel
def t133480 : CertTree := (.branch false t168881 [(2,t168882),(5,t168883),(6,t168884)])
theorem t133480_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,0,8,10,7,2] [] [] t133480 = true := by
  dsimp only [t133480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168881_ok,t168882_ok,t168883_ok,t168884_ok]
  decide +kernel
def t133479 : CertTree := (.branch false t168877 [(2,t168878),(5,t168879),(8,t168880)])
theorem t133479_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,10,8,0,7,2] [] [] t133479 = true := by
  dsimp only [t133479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168877_ok,t168878_ok,t168879_ok,t168880_ok]
  decide +kernel
def t133478 : CertTree := (.branch false t168873 [(2,t168874),(6,t168875),(8,t168876)])
theorem t133478_ok : checkTreeNode 12 85 12 [1,3,0,6,5,10,0,8,0,7,2] [] [] t133478 = true := by
  dsimp only [t133478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168873_ok,t168874_ok,t168875_ok,t168876_ok]
  decide +kernel
def t133477 : CertTree := (.branch false t168869 [(2,t168870),(5,t168871),(7,t168872)])
theorem t133477_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,8,0,10,7,2] [] [] t133477 = true := by
  dsimp only [t133477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168869_ok,t168870_ok,t168871_ok,t168872_ok]
  decide +kernel
def t133476 : CertTree := (.branch false t168865 [(2,t168866),(5,t168867),(8,t168868)])
theorem t133476_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,8,10,0,7,2] [] [] t133476 = true := by
  dsimp only [t133476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168865_ok,t168866_ok,t168867_ok,t168868_ok]
  decide +kernel
def t133475 : CertTree := (.branch false t168861 [(2,t168862),(7,t168863),(8,t168864)])
theorem t133475_ok : checkTreeNode 12 85 12 [1,3,0,6,5,10,8,0,0,7,2] [] [] t133475 = true := by
  dsimp only [t133475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168861_ok,t168862_ok,t168863_ok,t168864_ok]
  decide +kernel
def t133474 : CertTree := (.branch false t168857 [(2,t168858),(6,t168859),(8,t168860)])
theorem t133474_ok : checkTreeNode 12 85 12 [1,3,0,6,5,8,0,10,0,7,2] [] [] t133474 = true := by
  dsimp only [t133474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168857_ok,t168858_ok,t168859_ok,t168860_ok]
  decide +kernel
def t133473 : CertTree := (.branch false t168853 [(2,t168854),(7,t168855),(8,t168856)])
theorem t133473_ok : checkTreeNode 12 85 12 [1,3,0,6,5,8,10,0,0,7,2] [] [] t133473 = true := by
  dsimp only [t133473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168853_ok,t168854_ok,t168855_ok,t168856_ok]
  decide +kernel
def t133472 : CertTree := (.branch false t168849 [(2,t168850),(5,t168851),(6,t168852)])
theorem t133472_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,0,9,7,8,2] [] [] t133472 = true := by
  dsimp only [t133472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168849_ok,t168850_ok,t168851_ok,t168852_ok]
  decide +kernel
def t133471 : CertTree := (.branch false t168845 [(2,t168846),(5,t168847),(7,t168848)])
theorem t133471_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,9,0,7,8,2] [] [] t133471 = true := by
  dsimp only [t133471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168845_ok,t168846_ok,t168847_ok,t168848_ok]
  decide +kernel
def t133470 : CertTree := (.branch false t168841 [(2,t168842),(6,t168843),(7,t168844)])
theorem t133470_ok : checkTreeNode 12 85 12 [1,3,0,6,5,9,0,0,7,8,2] [] [] t133470 = true := by
  dsimp only [t133470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168841_ok,t168842_ok,t168843_ok,t168844_ok]
  decide +kernel
def t133469 : CertTree := (.advance 9 11 t168840)
theorem t133469_ok : checkTreeNode 12 85 12 [1,3,0,6,5,9,0,8,7,10,2] [] [] t133469 = true := by
  dsimp only [t133469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168840_ok]
  decide +kernel
def t133468 : CertTree := (.branch false t168836 [(2,t168837),(5,t168838),(6,t168839)])
theorem t133468_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,0,7,9,8,2] [] [] t133468 = true := by
  dsimp only [t133468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168836_ok,t168837_ok,t168838_ok,t168839_ok]
  decide +kernel
def t133467 : CertTree := (.branch false t168832 [(2,t168833),(5,t168834),(8,t168835)])
theorem t133467_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,9,7,0,8,2] [] [] t133467 = true := by
  dsimp only [t133467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168832_ok,t168833_ok,t168834_ok,t168835_ok]
  decide +kernel
def t133466 : CertTree := (.branch false t168828 [(2,t168829),(6,t168830),(8,t168831)])
theorem t133466_ok : checkTreeNode 12 85 12 [1,3,0,6,5,9,0,7,0,8,2] [] [] t133466 = true := by
  dsimp only [t133466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168828_ok,t168829_ok,t168830_ok,t168831_ok]
  decide +kernel
def t133465 : CertTree := (.advance 9 11 t168827)
theorem t133465_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,9,7,8,10,2] [] [] t133465 = true := by
  dsimp only [t133465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168827_ok]
  decide +kernel
def t133464 : CertTree := (.advance 9 11 t168826)
theorem t133464_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,8,7,9,10,2] [] [] t133464 = true := by
  dsimp only [t133464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168826_ok]
  decide +kernel
def t95044 : CertTree := (.advance 3 5 t133482)
theorem t95044_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,0,10,8,7,2] [] [] t95044 = true := by
  dsimp only [t95044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133482_ok]
  decide +kernel
def t95043 : CertTree := (.advance 3 5 t133481)
theorem t95043_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,10,0,8,7,2] [] [] t95043 = true := by
  dsimp only [t95043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133481_ok]
  decide +kernel
def t95042 : CertTree := (.conflictDup 4 6 8 10)
theorem t95042_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,0,0,8,7,2] [] [] t95042 = true := by
  decide +kernel
def t95041 : CertTree := (.dual 48 [(2,p 0xbae99062873103186),(1,p 0x5d34473143188),(2,p 0x5d14473143188),(3,p 0x2289e318a),(1,p 0x89e318c)] [])
theorem t95041_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,0,0,8,7,2] [] [] t95041 = true := by
  decide +kernel
def t95040 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t95040_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,0,0,8,7,2] [10] [] t95040 = true := by
  decide +kernel
def t95039 : CertTree := (.advance 3 5 t133480)
theorem t95039_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,0,8,10,7,2] [] [] t95039 = true := by
  dsimp only [t95039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133480_ok]
  decide +kernel
def t95038 : CertTree := (.advance 3 5 t133479)
theorem t95038_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,10,8,0,7,2] [] [] t95038 = true := by
  dsimp only [t95038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133479_ok]
  decide +kernel
def t95037 : CertTree := (.advance 3 5 t133478)
theorem t95037_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,0,8,0,7,2] [] [] t95037 = true := by
  dsimp only [t95037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133478_ok]
  decide +kernel
def t95036 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t95036_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,0,8,0,7,2] [] [] t95036 = true := by
  decide +kernel
def t95035 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95035_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,0,8,0,7,2] [10] [] t95035 = true := by
  decide +kernel
def t95034 : CertTree := (.advance 3 5 t133477)
theorem t95034_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,8,0,10,7,2] [] [] t95034 = true := by
  dsimp only [t95034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133477_ok]
  decide +kernel
def t95033 : CertTree := (.advance 3 5 t133476)
theorem t95033_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,8,10,0,7,2] [] [] t95033 = true := by
  dsimp only [t95033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133476_ok]
  decide +kernel
def t95032 : CertTree := (.advance 3 5 t133475)
theorem t95032_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,8,0,0,7,2] [] [] t95032 = true := by
  dsimp only [t95032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133475_ok]
  decide +kernel
def t95031 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t95031_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,8,0,0,7,2] [] [] t95031 = true := by
  decide +kernel
def t95030 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t95030_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,8,0,0,7,2] [10] [] t95030 = true := by
  decide +kernel
def t95029 : CertTree := (.conflictDup 3 6 8 11)
theorem t95029_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,0,0,10,7,2] [] [] t95029 = true := by
  decide +kernel
def t95028 : CertTree := (.advance 3 5 t133474)
theorem t95028_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,0,10,0,7,2] [] [] t95028 = true := by
  dsimp only [t95028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133474_ok]
  decide +kernel
def t95027 : CertTree := (.advance 3 5 t133473)
theorem t95027_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,10,0,0,7,2] [] [] t95027 = true := by
  dsimp only [t95027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133473_ok]
  decide +kernel
def t95026 : CertTree := (.conflictDup 1 3 4 6)
theorem t95026_ok : checkTreeNode 12 85 11 [1,3,10,6,5,8,0,0,0,7,2] [] [] t95026 = true := by
  decide +kernel
def t95025 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95025_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,0,0,0,7,2] [10] [] t95025 = true := by
  decide +kernel
def t95024 : CertTree := (.advance 3 5 t133472)
theorem t95024_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,0,9,7,8,2] [] [] t95024 = true := by
  dsimp only [t95024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133472_ok]
  decide +kernel
def t95023 : CertTree := (.advance 3 5 t133471)
theorem t95023_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,9,0,7,8,2] [] [] t95023 = true := by
  dsimp only [t95023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133471_ok]
  decide +kernel
def t95022 : CertTree := (.advance 3 5 t133470)
theorem t95022_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,0,0,7,8,2] [] [] t95022 = true := by
  dsimp only [t95022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133470_ok]
  decide +kernel
def t95021 : CertTree := (.conflictDup 6 8 8 10)
theorem t95021_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,9,8,7,10,2] [] [] t95021 = true := by
  decide +kernel
def t95020 : CertTree := (.conflictDup 4 6 7 9)
theorem t95020_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,9,8,7,0,2] [] [] t95020 = true := by
  decide +kernel
def t95019 : CertTree := (.conflictDup 1 5 6 9)
theorem t95019_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,9,8,7,0,2] [] [] t95019 = true := by
  decide +kernel
def t95018 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95018_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,9,8,7,0,2] [10] [] t95018 = true := by
  decide +kernel
def t95017 : CertTree := (.advance 3 5 t133469)
theorem t95017_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,0,8,7,10,2] [] [] t95017 = true := by
  dsimp only [t95017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133469_ok]
  decide +kernel
def t95016 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2),(1,p 0x5a94)] [])
theorem t95016_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,10,8,7,0,2] [] [] t95016 = true := by
  decide +kernel
def t95015 : CertTree := (.conflictDup 0 3 4 6)
theorem t95015_ok : checkTreeNode 12 85 11 [1,3,10,6,5,9,0,8,7,0,2] [] [] t95015 = true := by
  decide +kernel
def t95014 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95014_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,0,8,7,0,2] [10] [] t95014 = true := by
  decide +kernel
def t95013 : CertTree := (.conflictDup 6 8 8 10)
theorem t95013_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,8,9,7,10,2] [] [] t95013 = true := by
  decide +kernel
def t95012 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95012_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,8,9,7,0,2] [] [] t95012 = true := by
  decide +kernel
def t95011 : CertTree := (.conflictDup 2 4 7 9)
theorem t95011_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,8,9,7,0,2] [] [] t95011 = true := by
  decide +kernel
def t95010 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95010_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,8,9,7,0,2] [10] [] t95010 = true := by
  decide +kernel
def t95009 : CertTree := (.conflictDup 5 7 8 10)
theorem t95009_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,8,0,7,10,2] [] [] t95009 = true := by
  decide +kernel
def t95008 : CertTree := (.conflictDup 5 7 7 9)
theorem t95008_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,8,10,7,0,2] [] [] t95008 = true := by
  decide +kernel
def t95007 : CertTree := (.conflictDup 0 3 4 6)
theorem t95007_ok : checkTreeNode 12 85 11 [1,3,10,6,5,9,8,0,7,0,2] [] [] t95007 = true := by
  decide +kernel
def t95006 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95006_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,8,0,7,0,2] [10] [] t95006 = true := by
  decide +kernel
def t95005 : CertTree := (.conflictDup 3 6 8 11)
theorem t95005_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,0,9,7,10,2] [] [] t95005 = true := by
  decide +kernel
def t95004 : CertTree := (.conflictDup 3 6 6 8)
theorem t95004_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,10,9,7,0,2] [] [] t95004 = true := by
  decide +kernel
def t95003 : CertTree := (.conflictDup 2 4 7 9)
theorem t95003_ok : checkTreeNode 12 85 11 [1,3,10,6,5,8,0,9,7,0,2] [] [] t95003 = true := by
  decide +kernel
def t95002 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95002_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,0,9,7,0,2] [10] [] t95002 = true := by
  decide +kernel
def t95001 : CertTree := (.conflictDup 3 6 8 11)
theorem t95001_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,9,0,7,10,2] [] [] t95001 = true := by
  decide +kernel
def t95000 : CertTree := (.conflictDup 5 7 7 9)
theorem t95000_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,9,10,7,0,2] [] [] t95000 = true := by
  decide +kernel
def t94999 : CertTree := (.conflictDup 1 3 4 6)
theorem t94999_ok : checkTreeNode 12 85 11 [1,3,10,6,5,8,9,0,7,0,2] [] [] t94999 = true := by
  decide +kernel
def t94998 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94998_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,9,0,7,0,2] [10] [] t94998 = true := by
  decide +kernel
def t94997 : CertTree := (.advance 3 5 t133468)
theorem t94997_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,0,7,9,8,2] [] [] t94997 = true := by
  dsimp only [t94997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133468_ok]
  decide +kernel
def t94996 : CertTree := (.advance 3 5 t133467)
theorem t94996_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,9,7,0,8,2] [] [] t94996 = true := by
  dsimp only [t94996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133467_ok]
  decide +kernel
def t94995 : CertTree := (.advance 3 5 t133466)
theorem t94995_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,0,7,0,8,2] [] [] t94995 = true := by
  dsimp only [t94995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133466_ok]
  decide +kernel
def t94994 : CertTree := (.advance 3 5 t133465)
theorem t94994_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,9,7,8,10,2] [] [] t94994 = true := by
  dsimp only [t94994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133465_ok]
  decide +kernel
def t94993 : CertTree := (.conflictDup 4 6 7 9)
theorem t94993_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,9,7,8,0,2] [] [] t94993 = true := by
  decide +kernel
def t94992 : CertTree := (.conflictDup 1 5 6 9)
theorem t94992_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,9,7,8,0,2] [] [] t94992 = true := by
  decide +kernel
def t94991 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94991_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,9,7,8,0,2] [10] [] t94991 = true := by
  decide +kernel
def t94990 : CertTree := (.conflictDup 3 6 8 11)
theorem t94990_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,0,7,8,10,2] [] [] t94990 = true := by
  decide +kernel
def t94989 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t94989_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,10,7,8,0,2] [] [] t94989 = true := by
  decide +kernel
def t94988 : CertTree := (.conflictDup 0 3 4 6)
theorem t94988_ok : checkTreeNode 12 85 11 [1,3,10,6,5,9,0,7,8,0,2] [] [] t94988 = true := by
  decide +kernel
def t94987 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94987_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,0,7,8,0,2] [10] [] t94987 = true := by
  decide +kernel
def t94986 : CertTree := (.advance 3 5 t133464)
theorem t94986_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,8,7,9,10,2] [] [] t94986 = true := by
  dsimp only [t94986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133464_ok]
  decide +kernel
def t94985 : CertTree := (.conflictDup 4 6 6 8)
theorem t94985_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,8,7,9,0,2] [] [] t94985 = true := by
  decide +kernel
def t94984 : CertTree := (.conflictDup 2 4 7 9)
theorem t94984_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,8,7,9,0,2] [] [] t94984 = true := by
  decide +kernel
def t94983 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94983_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,8,7,9,0,2] [10] [] t94983 = true := by
  decide +kernel
def t94982 : CertTree := (.conflictDup 3 6 8 10)
theorem t94982_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,0,7,9,10,2] [] [] t94982 = true := by
  decide +kernel
def t94981 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t94981_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,10,7,9,0,2] [] [] t94981 = true := by
  decide +kernel
def t94980 : CertTree := (.conflictDup 2 4 7 9)
theorem t94980_ok : checkTreeNode 12 85 11 [1,3,10,6,5,8,0,7,9,0,2] [] [] t94980 = true := by
  decide +kernel
def t94979 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94979_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,0,7,9,0,2] [10] [] t94979 = true := by
  decide +kernel
def t57953 : CertTree := (.branch false t95040 [(2,t95041),(5,t95042),(6,t95043),(7,t95044)])
theorem t57953_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,0,8,7,2] [] [] t57953 = true := by
  dsimp only [t57953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95040_ok,t95041_ok,t95042_ok,t95043_ok,t95044_ok]
  decide +kernel
def t57952 : CertTree := (.branch false t95035 [(2,t95036),(5,t95037),(6,t95038),(8,t95039)])
theorem t57952_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,8,0,7,2] [] [] t57952 = true := by
  dsimp only [t57952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95035_ok,t95036_ok,t95037_ok,t95038_ok,t95039_ok]
  decide +kernel
def t57951 : CertTree := (.branch false t95030 [(2,t95031),(5,t95032),(7,t95033),(8,t95034)])
theorem t57951_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,8,0,0,7,2] [] [] t57951 = true := by
  dsimp only [t57951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95030_ok,t95031_ok,t95032_ok,t95033_ok,t95034_ok]
  decide +kernel
def t57950 : CertTree := (.branch false t95025 [(2,t95026),(6,t95027),(7,t95028),(8,t95029)])
theorem t57950_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,0,0,0,7,2] [] [] t57950 = true := by
  dsimp only [t57950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95025_ok,t95026_ok,t95027_ok,t95028_ok,t95029_ok]
  decide +kernel
def t57949 : CertTree := (.advance 9 11 t95024)
theorem t57949_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,9,7,8,2] [] [] t57949 = true := by
  dsimp only [t57949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95024_ok]
  decide +kernel
def t57948 : CertTree := (.advance 9 11 t95023)
theorem t57948_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,9,0,7,8,2] [] [] t57948 = true := by
  dsimp only [t57948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95023_ok]
  decide +kernel
def t57947 : CertTree := (.advance 9 11 t95022)
theorem t57947_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,0,0,7,8,2] [] [] t57947 = true := by
  dsimp only [t57947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95022_ok]
  decide +kernel
def t57946 : CertTree := (.conflictDup 2 4 8 10)
theorem t57946_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,0,0,7,8,2] [] [] t57946 = true := by
  decide +kernel
def t57945 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t57945_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,0,7,8,2] [9] [] t57945 = true := by
  decide +kernel
def t57944 : CertTree := (.conflictDup 3 5 9 11)
theorem t57944_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,8,7,9,2] [] [] t57944 = true := by
  decide +kernel
def t57943 : CertTree := (.branch false t95018 [(2,t95019),(5,t95020),(9,t95021)])
theorem t57943_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,9,8,7,0,2] [] [] t57943 = true := by
  dsimp only [t57943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95018_ok,t95019_ok,t95020_ok,t95021_ok]
  decide +kernel
def t57942 : CertTree := (.branch false t95014 [(2,t95015),(6,t95016),(9,t95017)])
theorem t57942_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,0,8,7,0,2] [] [] t57942 = true := by
  dsimp only [t57942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95014_ok,t95015_ok,t95016_ok,t95017_ok]
  decide +kernel
def t57941 : CertTree := (.conflictDup 2 4 7 9)
theorem t57941_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,0,8,7,0,2] [] [] t57941 = true := by
  decide +kernel
def t57940 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t57940_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,8,7,0,2] [9] [] t57940 = true := by
  decide +kernel
def t57939 : CertTree := (.conflictDup 3 5 9 11)
theorem t57939_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,8,0,7,9,2] [] [] t57939 = true := by
  decide +kernel
def t57938 : CertTree := (.branch false t95010 [(2,t95011),(5,t95012),(9,t95013)])
theorem t57938_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,8,9,7,0,2] [] [] t57938 = true := by
  dsimp only [t57938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95010_ok,t95011_ok,t95012_ok,t95013_ok]
  decide +kernel
def t57937 : CertTree := (.branch false t95006 [(2,t95007),(7,t95008),(9,t95009)])
theorem t57937_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,8,0,7,0,2] [] [] t57937 = true := by
  dsimp only [t57937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95006_ok,t95007_ok,t95008_ok,t95009_ok]
  decide +kernel
def t57936 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t57936_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,8,0,7,0,2] [] [] t57936 = true := by
  decide +kernel
def t57935 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t57935_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,8,0,7,0,2] [9] [] t57935 = true := by
  decide +kernel
def t57934 : CertTree := (.conflictDup 3 5 9 11)
theorem t57934_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,0,0,7,9,2] [] [] t57934 = true := by
  decide +kernel
def t57933 : CertTree := (.branch false t95002 [(2,t95003),(6,t95004),(9,t95005)])
theorem t57933_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,0,9,7,0,2] [] [] t57933 = true := by
  dsimp only [t57933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95002_ok,t95003_ok,t95004_ok,t95005_ok]
  decide +kernel
def t57932 : CertTree := (.branch false t94998 [(2,t94999),(7,t95000),(9,t95001)])
theorem t57932_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,9,0,7,0,2] [] [] t57932 = true := by
  dsimp only [t57932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94998_ok,t94999_ok,t95000_ok,t95001_ok]
  decide +kernel
def t57931 : CertTree := (.conflictDup 0 3 4 6)
theorem t57931_ok : checkTreeNode 12 85 10 [1,3,9,6,5,8,0,0,7,0,2] [] [] t57931 = true := by
  decide +kernel
def t57930 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57930_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,0,0,7,0,2] [9] [] t57930 = true := by
  decide +kernel
def t57929 : CertTree := (.advance 9 11 t94997)
theorem t57929_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,7,9,8,2] [] [] t57929 = true := by
  dsimp only [t57929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94997_ok]
  decide +kernel
def t57928 : CertTree := (.advance 9 11 t94996)
theorem t57928_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,9,7,0,8,2] [] [] t57928 = true := by
  dsimp only [t57928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94996_ok]
  decide +kernel
def t57927 : CertTree := (.advance 9 11 t94995)
theorem t57927_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,0,7,0,8,2] [] [] t57927 = true := by
  dsimp only [t57927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94995_ok]
  decide +kernel
def t57926 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t57926_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,0,7,0,8,2] [] [] t57926 = true := by
  decide +kernel
def t57925 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t57925_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,7,0,8,2] [9] [] t57925 = true := by
  decide +kernel
def t57924 : CertTree := (.conflictDup 3 5 9 11)
theorem t57924_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,7,8,9,2] [] [] t57924 = true := by
  decide +kernel
def t57923 : CertTree := (.branch false t94991 [(2,t94992),(5,t94993),(9,t94994)])
theorem t57923_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,9,7,8,0,2] [] [] t57923 = true := by
  dsimp only [t57923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94991_ok,t94992_ok,t94993_ok,t94994_ok]
  decide +kernel
def t57922 : CertTree := (.branch false t94987 [(2,t94988),(6,t94989),(9,t94990)])
theorem t57922_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,0,7,8,0,2] [] [] t57922 = true := by
  dsimp only [t57922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94987_ok,t94988_ok,t94989_ok,t94990_ok]
  decide +kernel
def t57921 : CertTree := (.conflictDup 2 4 7 9)
theorem t57921_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,0,7,8,0,2] [] [] t57921 = true := by
  decide +kernel
def t57920 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t57920_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,0,7,8,0,2] [9] [] t57920 = true := by
  decide +kernel
def t57919 : CertTree := (.conflictDup 3 5 9 11)
theorem t57919_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,8,7,0,9,2] [] [] t57919 = true := by
  decide +kernel
def t57918 : CertTree := (.branch false t94983 [(2,t94984),(5,t94985),(9,t94986)])
theorem t57918_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,8,7,9,0,2] [] [] t57918 = true := by
  dsimp only [t57918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94983_ok,t94984_ok,t94985_ok,t94986_ok]
  decide +kernel
def t57917 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t57917_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,8,7,0,0,2] [] [] t57917 = true := by
  decide +kernel
def t57916 : CertTree := (.conflictDup 2 4 6 8)
theorem t57916_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,8,7,0,0,2] [] [] t57916 = true := by
  decide +kernel
def t57915 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t57915_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,8,7,0,0,2] [9] [] t57915 = true := by
  decide +kernel
def t57914 : CertTree := (.conflictDup 3 5 9 11)
theorem t57914_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,0,7,0,9,2] [] [] t57914 = true := by
  decide +kernel
def t57913 : CertTree := (.branch false t94979 [(2,t94980),(6,t94981),(9,t94982)])
theorem t57913_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,0,7,9,0,2] [] [] t57913 = true := by
  dsimp only [t57913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94979_ok,t94980_ok,t94981_ok,t94982_ok]
  decide +kernel
def t57912 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57912_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,9,7,0,0,2] [] [] t57912 = true := by
  decide +kernel
def t57911 : CertTree := (.conflictDup 0 3 4 6)
theorem t57911_ok : checkTreeNode 12 85 10 [1,3,9,6,5,8,0,7,0,0,2] [] [] t57911 = true := by
  decide +kernel
def t57910 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57910_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,0,7,0,0,2] [9] [] t57910 = true := by
  decide +kernel
def t30849 : CertTree := (.advance 9 11 t57953)
theorem t30849_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,0,8,7,2] [] [] t30849 = true := by
  dsimp only [t30849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57953_ok]
  decide +kernel
def t30848 : CertTree := (.advance 9 11 t57952)
theorem t30848_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,8,0,7,2] [] [] t30848 = true := by
  dsimp only [t30848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57952_ok]
  decide +kernel
def t30847 : CertTree := (.advance 9 11 t57951)
theorem t30847_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,8,0,0,7,2] [] [] t30847 = true := by
  dsimp only [t30847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57951_ok]
  decide +kernel
def t30846 : CertTree := (.advance 9 11 t57950)
theorem t30846_ok : checkTreeNode 12 85 9 [1,3,0,6,5,8,0,0,0,7,2] [] [] t30846 = true := by
  dsimp only [t30846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57950_ok]
  decide +kernel
def t30845 : CertTree := (.conflictDup 1 3 3 5)
theorem t30845_ok : checkTreeNode 12 85 9 [1,3,8,6,5,0,0,0,0,7,2] [] [] t30845 = true := by
  decide +kernel
def t30844 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t30844_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,0,0,7,2] [8] [] t30844 = true := by
  decide +kernel
def t30843 : CertTree := (.branch false t57945 [(2,t57946),(5,t57947),(6,t57948),(7,t57949)])
theorem t30843_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,0,7,8,2] [] [] t30843 = true := by
  dsimp only [t30843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57945_ok,t57946_ok,t57947_ok,t57948_ok,t57949_ok]
  decide +kernel
def t30842 : CertTree := (.branch false t57940 [(2,t57941),(5,t57942),(6,t57943),(9,t57944)])
theorem t30842_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,8,7,0,2] [] [] t30842 = true := by
  dsimp only [t30842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57940_ok,t57941_ok,t57942_ok,t57943_ok,t57944_ok]
  decide +kernel
def t30841 : CertTree := (.branch false t57935 [(2,t57936),(5,t57937),(7,t57938),(9,t57939)])
theorem t30841_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,8,0,7,0,2] [] [] t30841 = true := by
  dsimp only [t30841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57935_ok,t57936_ok,t57937_ok,t57938_ok,t57939_ok]
  decide +kernel
def t30840 : CertTree := (.branch false t57930 [(2,t57931),(6,t57932),(7,t57933),(9,t57934)])
theorem t30840_ok : checkTreeNode 12 85 9 [1,3,0,6,5,8,0,0,7,0,2] [] [] t30840 = true := by
  dsimp only [t30840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57930_ok,t57931_ok,t57932_ok,t57933_ok,t57934_ok]
  decide +kernel
def t30839 : CertTree := (.conflictDup 1 3 3 5)
theorem t30839_ok : checkTreeNode 12 85 9 [1,3,8,6,5,0,0,0,7,0,2] [] [] t30839 = true := by
  decide +kernel
def t30838 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t30838_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,0,7,0,2] [8] [] t30838 = true := by
  decide +kernel
def t30837 : CertTree := (.branch false t57925 [(2,t57926),(5,t57927),(6,t57928),(8,t57929)])
theorem t30837_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,7,0,8,2] [] [] t30837 = true := by
  dsimp only [t30837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57925_ok,t57926_ok,t57927_ok,t57928_ok,t57929_ok]
  decide +kernel
def t30836 : CertTree := (.branch false t57920 [(2,t57921),(5,t57922),(6,t57923),(9,t57924)])
theorem t30836_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,7,8,0,2] [] [] t30836 = true := by
  dsimp only [t30836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57920_ok,t57921_ok,t57922_ok,t57923_ok,t57924_ok]
  decide +kernel
def t30835 : CertTree := (.branch false t57915 [(2,t57916),(5,t57917),(8,t57918),(9,t57919)])
theorem t30835_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,8,7,0,0,2] [] [] t30835 = true := by
  dsimp only [t30835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57915_ok,t57916_ok,t57917_ok,t57918_ok,t57919_ok]
  decide +kernel
def t30834 : CertTree := (.branch false t57910 [(2,t57911),(6,t57912),(8,t57913),(9,t57914)])
theorem t30834_ok : checkTreeNode 12 85 9 [1,3,0,6,5,8,0,7,0,0,2] [] [] t30834 = true := by
  dsimp only [t30834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57910_ok,t57911_ok,t57912_ok,t57913_ok,t57914_ok]
  decide +kernel
def t30833 : CertTree := (.conflictDup 1 3 3 5)
theorem t30833_ok : checkTreeNode 12 85 9 [1,3,8,6,5,0,0,7,0,0,2] [] [] t30833 = true := by
  decide +kernel
def t30832 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t30832_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,0,7,0,0,2] [8] [] t30832 = true := by
  decide +kernel
def t15492 : CertTree := (.conflictDup 0 3 4 6)
theorem t15492_ok : checkTreeNode 12 85 8 [1,3,7,0,5,6,0,0,0,0,2] [] [] t15492 = true := by
  decide +kernel
def t15491 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t15491_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,0,0,0,0,2] [7] [] t15491 = true := by
  decide +kernel
def t15490 : CertTree := (.branch false t30844 [(2,t30845),(5,t30846),(6,t30847),(7,t30848),(8,t30849)])
theorem t15490_ok : checkTreeNode 12 85 8 [1,3,0,6,5,0,0,0,0,7,2] [] [] t15490 = true := by
  dsimp only [t15490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30844_ok,t30845_ok,t30846_ok,t30847_ok,t30848_ok,t30849_ok]
  decide +kernel
def t15489 : CertTree := (.branch false t30838 [(2,t30839),(5,t30840),(6,t30841),(7,t30842),(9,t30843)])
theorem t15489_ok : checkTreeNode 12 85 8 [1,3,0,6,5,0,0,0,7,0,2] [] [] t15489 = true := by
  dsimp only [t15489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30838_ok,t30839_ok,t30840_ok,t30841_ok,t30842_ok,t30843_ok]
  decide +kernel
def t15488 : CertTree := (.branch false t30832 [(2,t30833),(5,t30834),(6,t30835),(8,t30836),(9,t30837)])
theorem t15488_ok : checkTreeNode 12 85 8 [1,3,0,6,5,0,0,7,0,0,2] [] [] t15488 = true := by
  dsimp only [t15488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30832_ok,t30833_ok,t30834_ok,t30835_ok,t30836_ok,t30837_ok]
  decide +kernel
end Pure12L85
