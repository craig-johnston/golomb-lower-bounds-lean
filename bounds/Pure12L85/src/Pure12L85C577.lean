import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211237 : CertTree := (.conflictDup 1 4 7 11)
theorem t211237_ok : checkTreeNode 12 85 20 [1,3,19,6,7,8,10,12,5,9,2] [] [] t211237 = true := by
  decide +kernel
def t211236 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211236_ok : checkTreeNode 12 85 20 [1,3,0,6,7,8,10,12,5,9,2] [19] [] t211236 = true := by
  decide +kernel
def t211162 : CertTree := (.branch false t211236 [(2,t211237)])
theorem t211162_ok : checkTreeNode 12 85 19 [1,3,0,6,7,8,10,12,5,9,2] [] [] t211162 = true := by
  dsimp only [t211162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211236_ok,t211237_ok]
  decide +kernel
def t211000 : CertTree := (.conflictDup 1 4 7 11)
theorem t211000_ok : checkTreeNode 12 85 18 [1,3,17,6,7,12,8,10,5,9,2] [] [] t211000 = true := by
  decide +kernel
def t210999 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210999_ok : checkTreeNode 12 85 18 [1,3,0,6,7,12,8,10,5,9,2] [17] [] t210999 = true := by
  decide +kernel
def t210998 : CertTree := (.advance 5 7 t211162)
theorem t210998_ok : checkTreeNode 12 85 18 [1,3,0,6,7,8,10,12,5,9,2] [] [] t210998 = true := by
  dsimp only [t210998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211162_ok]
  decide +kernel
def t210484 : CertTree := (.conflictDup 2 4 7 10)
theorem t210484_ok : checkTreeNode 12 85 17 [1,3,16,6,11,8,13,10,5,7,2] [] [] t210484 = true := by
  decide +kernel
def t210483 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210483_ok : checkTreeNode 12 85 17 [1,3,0,6,11,8,13,10,5,7,2] [16] [] t210483 = true := by
  decide +kernel
def t210482 : CertTree := (.branch false t210999 [(2,t211000)])
theorem t210482_ok : checkTreeNode 12 85 17 [1,3,0,6,7,12,8,10,5,9,2] [] [] t210482 = true := by
  dsimp only [t210482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210999_ok,t211000_ok]
  decide +kernel
def t210481 : CertTree := (.advance 7 9 t210998)
theorem t210481_ok : checkTreeNode 12 85 17 [1,3,0,6,7,8,10,12,5,9,2] [] [] t210481 = true := by
  dsimp only [t210481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210998_ok]
  decide +kernel
def t209043 : CertTree := (.branch false t210483 [(2,t210484)])
theorem t209043_ok : checkTreeNode 12 85 16 [1,3,0,6,11,8,13,10,5,7,2] [] [] t209043 = true := by
  dsimp only [t209043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210483_ok,t210484_ok]
  decide +kernel
def t209042 : CertTree := (.advance 8 11 t210482)
theorem t209042_ok : checkTreeNode 12 85 16 [1,3,0,6,7,12,8,10,5,9,2] [] [] t209042 = true := by
  dsimp only [t209042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210482_ok]
  decide +kernel
def t209041 : CertTree := (.advance 8 11 t210481)
theorem t209041_ok : checkTreeNode 12 85 16 [1,3,0,6,7,8,10,12,5,9,2] [] [] t209041 = true := by
  dsimp only [t209041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210481_ok]
  decide +kernel
def t204522 : CertTree := (.advance 7 9 t209043)
theorem t204522_ok : checkTreeNode 12 85 15 [1,3,0,6,11,8,13,10,5,7,2] [] [] t204522 = true := by
  dsimp only [t204522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209043_ok]
  decide +kernel
def t204521 : CertTree := (.advance 7 9 t209042)
theorem t204521_ok : checkTreeNode 12 85 15 [1,3,0,6,7,12,8,10,5,9,2] [] [] t204521 = true := by
  dsimp only [t204521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209042_ok]
  decide +kernel
def t204520 : CertTree := (.advance 4 6 t209041)
theorem t204520_ok : checkTreeNode 12 85 15 [1,3,0,6,7,8,10,12,5,9,2] [] [] t204520 = true := by
  dsimp only [t204520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209041_ok]
  decide +kernel
def t193452 : CertTree := (.conflictDup 4 6 7 11)
theorem t193452_ok : checkTreeNode 12 85 14 [1,3,0,6,13,11,8,10,5,7,2] [] [] t193452 = true := by
  decide +kernel
def t193451 : CertTree := (.conflictDup 1 4 7 10)
theorem t193451_ok : checkTreeNode 12 85 14 [1,3,13,6,0,11,8,10,5,7,2] [] [] t193451 = true := by
  decide +kernel
def t193450 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193450_ok : checkTreeNode 12 85 14 [1,3,0,6,0,11,8,10,5,7,2] [13] [] t193450 = true := by
  decide +kernel
def t193449 : CertTree := (.conflictDup 4 6 7 11)
theorem t193449_ok : checkTreeNode 12 85 14 [1,3,0,6,11,13,8,10,5,7,2] [] [] t193449 = true := by
  decide +kernel
def t193448 : CertTree := (.conflictDup 1 4 7 10)
theorem t193448_ok : checkTreeNode 12 85 14 [1,3,13,6,11,0,8,10,5,7,2] [] [] t193448 = true := by
  decide +kernel
def t193447 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193447_ok : checkTreeNode 12 85 14 [1,3,0,6,11,0,8,10,5,7,2] [13] [] t193447 = true := by
  decide +kernel
def t193446 : CertTree := (.conflictDup 4 6 7 10)
theorem t193446_ok : checkTreeNode 12 85 14 [1,3,0,6,13,10,8,11,5,7,2] [] [] t193446 = true := by
  decide +kernel
def t193445 : CertTree := (.conflictDup 0 4 7 10)
theorem t193445_ok : checkTreeNode 12 85 14 [1,3,13,6,0,10,8,11,5,7,2] [] [] t193445 = true := by
  decide +kernel
def t193444 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193444_ok : checkTreeNode 12 85 14 [1,3,0,6,0,10,8,11,5,7,2] [13] [] t193444 = true := by
  decide +kernel
def t193443 : CertTree := (.conflictDup 3 6 7 11)
theorem t193443_ok : checkTreeNode 12 85 14 [1,3,0,6,11,10,8,13,5,7,2] [] [] t193443 = true := by
  decide +kernel
def t193442 : CertTree := (.conflictDup 0 3 3 5)
theorem t193442_ok : checkTreeNode 12 85 14 [1,3,13,6,11,10,8,0,5,7,2] [] [] t193442 = true := by
  decide +kernel
def t193441 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193441_ok : checkTreeNode 12 85 14 [1,3,0,6,11,10,8,0,5,7,2] [13] [] t193441 = true := by
  decide +kernel
def t193440 : CertTree := (.conflictDup 3 6 7 11)
theorem t193440_ok : checkTreeNode 12 85 14 [1,3,0,6,10,11,8,13,5,7,2] [] [] t193440 = true := by
  decide +kernel
def t193439 : CertTree := (.conflictDup 2 4 5 7)
theorem t193439_ok : checkTreeNode 12 85 14 [1,3,13,6,10,11,8,0,5,7,2] [] [] t193439 = true := by
  decide +kernel
def t193438 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193438_ok : checkTreeNode 12 85 14 [1,3,0,6,10,11,8,0,5,7,2] [13] [] t193438 = true := by
  decide +kernel
def t193437 : CertTree := (.conflictDup 4 6 6 8)
theorem t193437_ok : checkTreeNode 12 85 14 [1,3,0,6,13,8,11,10,5,7,2] [] [] t193437 = true := by
  decide +kernel
def t193436 : CertTree := (.conflictDup 1 4 7 10)
theorem t193436_ok : checkTreeNode 12 85 14 [1,3,13,6,0,8,11,10,5,7,2] [] [] t193436 = true := by
  decide +kernel
def t193435 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193435_ok : checkTreeNode 12 85 14 [1,3,0,6,0,8,11,10,5,7,2] [13] [] t193435 = true := by
  decide +kernel
def t193434 : CertTree := (.advance 8 11 t204522)
theorem t193434_ok : checkTreeNode 12 85 14 [1,3,0,6,11,8,13,10,5,7,2] [] [] t193434 = true := by
  dsimp only [t193434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204522_ok]
  decide +kernel
def t193433 : CertTree := (.conflictDup 1 4 7 10)
theorem t193433_ok : checkTreeNode 12 85 14 [1,3,13,6,11,8,0,10,5,7,2] [] [] t193433 = true := by
  decide +kernel
def t193432 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193432_ok : checkTreeNode 12 85 14 [1,3,0,6,11,8,0,10,5,7,2] [13] [] t193432 = true := by
  decide +kernel
def t193431 : CertTree := (.conflictDup 4 6 6 8)
theorem t193431_ok : checkTreeNode 12 85 14 [1,3,0,6,13,8,10,11,5,7,2] [] [] t193431 = true := by
  decide +kernel
def t193430 : CertTree := (.conflictDup 0 4 7 10)
theorem t193430_ok : checkTreeNode 12 85 14 [1,3,13,6,0,8,10,11,5,7,2] [] [] t193430 = true := by
  decide +kernel
def t193429 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193429_ok : checkTreeNode 12 85 14 [1,3,0,6,0,8,10,11,5,7,2] [13] [] t193429 = true := by
  decide +kernel
def t193428 : CertTree := (.conflictDup 3 6 7 10)
theorem t193428_ok : checkTreeNode 12 85 14 [1,3,0,6,11,8,10,13,5,7,2] [] [] t193428 = true := by
  decide +kernel
def t193427 : CertTree := (.conflictDup 2 4 4 6)
theorem t193427_ok : checkTreeNode 12 85 14 [1,3,13,6,11,8,10,0,5,7,2] [] [] t193427 = true := by
  decide +kernel
def t193426 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193426_ok : checkTreeNode 12 85 14 [1,3,0,6,11,8,10,0,5,7,2] [13] [] t193426 = true := by
  decide +kernel
def t193425 : CertTree := (.conflictDup 4 6 7 9)
theorem t193425_ok : checkTreeNode 12 85 14 [1,3,0,6,10,8,11,13,5,7,2] [] [] t193425 = true := by
  decide +kernel
def t193424 : CertTree := (.conflictDup 2 4 5 7)
theorem t193424_ok : checkTreeNode 12 85 14 [1,3,13,6,10,8,11,0,5,7,2] [] [] t193424 = true := by
  decide +kernel
def t193423 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193423_ok : checkTreeNode 12 85 14 [1,3,0,6,10,8,11,0,5,7,2] [13] [] t193423 = true := by
  decide +kernel
def t193422 : CertTree := (.advance 8 10 t204521)
theorem t193422_ok : checkTreeNode 12 85 14 [1,3,0,6,7,12,8,10,5,9,2] [] [] t193422 = true := by
  dsimp only [t193422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204521_ok]
  decide +kernel
def t193421 : CertTree := (.advance 8 10 t204520)
theorem t193421_ok : checkTreeNode 12 85 14 [1,3,0,6,7,8,10,12,5,9,2] [] [] t193421 = true := by
  dsimp only [t193421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204520_ok]
  decide +kernel
def t170531 : CertTree := (.branch false t193450 [(2,t193451),(4,t193452)])
theorem t170531_ok : checkTreeNode 12 85 13 [1,3,0,6,0,11,8,10,5,7,2] [] [] t170531 = true := by
  dsimp only [t170531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193450_ok,t193451_ok,t193452_ok]
  decide +kernel
def t170530 : CertTree := (.branch false t193447 [(2,t193448),(5,t193449)])
theorem t170530_ok : checkTreeNode 12 85 13 [1,3,0,6,11,0,8,10,5,7,2] [] [] t170530 = true := by
  dsimp only [t170530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193447_ok,t193448_ok,t193449_ok]
  decide +kernel
def t170529 : CertTree := (.branch false t193444 [(2,t193445),(4,t193446)])
theorem t170529_ok : checkTreeNode 12 85 13 [1,3,0,6,0,10,8,11,5,7,2] [] [] t170529 = true := by
  dsimp only [t170529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193444_ok,t193445_ok,t193446_ok]
  decide +kernel
def t170528 : CertTree := (.branch false t193441 [(2,t193442),(7,t193443)])
theorem t170528_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,8,0,5,7,2] [] [] t170528 = true := by
  dsimp only [t170528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193441_ok,t193442_ok,t193443_ok]
  decide +kernel
def t170527 : CertTree := (.branch false t193438 [(2,t193439),(7,t193440)])
theorem t170527_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,8,0,5,7,2] [] [] t170527 = true := by
  dsimp only [t170527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193438_ok,t193439_ok,t193440_ok]
  decide +kernel
def t170526 : CertTree := (.branch false t193435 [(2,t193436),(4,t193437)])
theorem t170526_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,11,10,5,7,2] [] [] t170526 = true := by
  dsimp only [t170526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193435_ok,t193436_ok,t193437_ok]
  decide +kernel
def t170525 : CertTree := (.branch false t193432 [(2,t193433),(6,t193434)])
theorem t170525_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,0,10,5,7,2] [] [] t170525 = true := by
  dsimp only [t170525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193432_ok,t193433_ok,t193434_ok]
  decide +kernel
def t170524 : CertTree := (.branch false t193429 [(2,t193430),(4,t193431)])
theorem t170524_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,10,11,5,7,2] [] [] t170524 = true := by
  dsimp only [t170524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193429_ok,t193430_ok,t193431_ok]
  decide +kernel
def t170523 : CertTree := (.branch false t193426 [(2,t193427),(7,t193428)])
theorem t170523_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,10,0,5,7,2] [] [] t170523 = true := by
  dsimp only [t170523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193426_ok,t193427_ok,t193428_ok]
  decide +kernel
def t170522 : CertTree := (.branch false t193423 [(2,t193424),(7,t193425)])
theorem t170522_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,11,0,5,7,2] [] [] t170522 = true := by
  dsimp only [t170522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193423_ok,t193424_ok,t193425_ok]
  decide +kernel
def t170521 : CertTree := (.conflictDup 3 6 6 10)
theorem t170521_ok : checkTreeNode 12 85 13 [1,3,0,6,11,12,7,9,5,8,2] [] [] t170521 = true := by
  decide +kernel
def t170520 : CertTree := (.conflictDup 1 3 8 11)
theorem t170520_ok : checkTreeNode 12 85 13 [1,3,12,6,11,0,7,9,5,8,2] [] [] t170520 = true := by
  decide +kernel
def t170519 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170519_ok : checkTreeNode 12 85 13 [1,3,0,6,11,0,7,9,5,8,2] [12] [] t170519 = true := by
  decide +kernel
def t170518 : CertTree := (.conflictDup 4 7 7 11)
theorem t170518_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,7,12,5,8,2] [] [] t170518 = true := by
  decide +kernel
def t170517 : CertTree := (.conflictDup 1 3 8 11)
theorem t170517_ok : checkTreeNode 12 85 13 [1,3,12,6,11,9,7,0,5,8,2] [] [] t170517 = true := by
  decide +kernel
def t170516 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170516_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,7,0,5,8,2] [12] [] t170516 = true := by
  decide +kernel
def t170515 : CertTree := (.conflictDup 3 6 6 9)
theorem t170515_ok : checkTreeNode 12 85 13 [1,3,0,6,12,7,11,9,5,8,2] [] [] t170515 = true := by
  decide +kernel
def t170514 : CertTree := (.conflictDup 1 3 8 11)
theorem t170514_ok : checkTreeNode 12 85 13 [1,3,12,6,0,7,11,9,5,8,2] [] [] t170514 = true := by
  decide +kernel
def t170513 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170513_ok : checkTreeNode 12 85 13 [1,3,0,6,0,7,11,9,5,8,2] [12] [] t170513 = true := by
  decide +kernel
def t170512 : CertTree := (.conflictDup 4 7 7 11)
theorem t170512_ok : checkTreeNode 12 85 13 [1,3,0,6,11,7,9,12,5,8,2] [] [] t170512 = true := by
  decide +kernel
def t170511 : CertTree := (.conflictDup 1 3 8 11)
theorem t170511_ok : checkTreeNode 12 85 13 [1,3,12,6,11,7,9,0,5,8,2] [] [] t170511 = true := by
  decide +kernel
def t170510 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170510_ok : checkTreeNode 12 85 13 [1,3,0,6,11,7,9,0,5,8,2] [12] [] t170510 = true := by
  decide +kernel
def t170509 : CertTree := (.conflictDup 3 5 6 8)
theorem t170509_ok : checkTreeNode 12 85 13 [1,3,0,6,12,7,10,8,5,9,2] [] [] t170509 = true := by
  decide +kernel
def t170508 : CertTree := (.conflictDup 0 3 8 11)
theorem t170508_ok : checkTreeNode 12 85 13 [1,3,12,6,0,7,10,8,5,9,2] [] [] t170508 = true := by
  decide +kernel
def t170507 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170507_ok : checkTreeNode 12 85 13 [1,3,0,6,0,7,10,8,5,9,2] [12] [] t170507 = true := by
  decide +kernel
def t170506 : CertTree := (.advance 3 5 t193422)
theorem t170506_ok : checkTreeNode 12 85 13 [1,3,0,6,7,12,8,10,5,9,2] [] [] t170506 = true := by
  dsimp only [t170506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193422_ok]
  decide +kernel
def t170505 : CertTree := (.conflictDup 0 3 8 11)
theorem t170505_ok : checkTreeNode 12 85 13 [1,3,12,6,7,0,8,10,5,9,2] [] [] t170505 = true := by
  decide +kernel
def t170504 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170504_ok : checkTreeNode 12 85 13 [1,3,0,6,7,0,8,10,5,9,2] [12] [] t170504 = true := by
  decide +kernel
def t170503 : CertTree := (.conflictDup 4 6 7 9)
theorem t170503_ok : checkTreeNode 12 85 13 [1,3,0,6,7,10,8,12,5,9,2] [] [] t170503 = true := by
  decide +kernel
def t170502 : CertTree := (.conflictDup 0 3 8 11)
theorem t170502_ok : checkTreeNode 12 85 13 [1,3,12,6,7,10,8,0,5,9,2] [] [] t170502 = true := by
  decide +kernel
def t170501 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170501_ok : checkTreeNode 12 85 13 [1,3,0,6,7,10,8,0,5,9,2] [12] [] t170501 = true := by
  decide +kernel
def t170500 : CertTree := (.advance 3 5 t193421)
theorem t170500_ok : checkTreeNode 12 85 13 [1,3,0,6,7,8,10,12,5,9,2] [] [] t170500 = true := by
  dsimp only [t170500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193421_ok]
  decide +kernel
def t170499 : CertTree := (.conflictDup 0 3 8 11)
theorem t170499_ok : checkTreeNode 12 85 13 [1,3,12,6,7,8,10,0,5,9,2] [] [] t170499 = true := by
  decide +kernel
def t170498 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170498_ok : checkTreeNode 12 85 13 [1,3,0,6,7,8,10,0,5,9,2] [12] [] t170498 = true := by
  decide +kernel
def t135485 : CertTree := (.advance 8 10 t170531)
theorem t135485_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,8,10,5,7,2] [] [] t135485 = true := by
  dsimp only [t135485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170531_ok]
  decide +kernel
def t135484 : CertTree := (.advance 8 10 t170530)
theorem t135484_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,8,10,5,7,2] [] [] t135484 = true := by
  dsimp only [t135484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170530_ok]
  decide +kernel
def t135483 : CertTree := (.conflictDup 1 3 8 11)
theorem t135483_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,8,10,5,7,2] [] [] t135483 = true := by
  decide +kernel
def t135482 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135482_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,8,10,5,7,2] [11] [] t135482 = true := by
  decide +kernel
def t135481 : CertTree := (.advance 8 10 t170529)
theorem t135481_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,11,5,7,2] [] [] t135481 = true := by
  dsimp only [t135481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170529_ok]
  decide +kernel
def t135480 : CertTree := (.advance 8 10 t170528)
theorem t135480_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,8,0,5,7,2] [] [] t135480 = true := by
  dsimp only [t135480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170528_ok]
  decide +kernel
def t135479 : CertTree := (.conflictDup 1 3 8 11)
theorem t135479_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,8,0,5,7,2] [] [] t135479 = true := by
  decide +kernel
def t135478 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135478_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,0,5,7,2] [11] [] t135478 = true := by
  decide +kernel
def t135477 : CertTree := (.conflictDup 3 5 7 9)
theorem t135477_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,11,5,7,2] [] [] t135477 = true := by
  decide +kernel
def t135476 : CertTree := (.advance 8 10 t170527)
theorem t135476_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,8,0,5,7,2] [] [] t135476 = true := by
  dsimp only [t135476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170527_ok]
  decide +kernel
def t135475 : CertTree := (.conflictDup 1 3 8 11)
theorem t135475_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,8,0,5,7,2] [] [] t135475 = true := by
  decide +kernel
def t135474 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135474_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,0,5,7,2] [11] [] t135474 = true := by
  decide +kernel
def t135473 : CertTree := (.advance 8 10 t170526)
theorem t135473_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,11,10,5,7,2] [] [] t135473 = true := by
  dsimp only [t135473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170526_ok]
  decide +kernel
def t135472 : CertTree := (.advance 8 10 t170525)
theorem t135472_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,0,10,5,7,2] [] [] t135472 = true := by
  dsimp only [t135472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170525_ok]
  decide +kernel
def t135471 : CertTree := (.conflictDup 1 3 8 11)
theorem t135471_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,0,10,5,7,2] [] [] t135471 = true := by
  decide +kernel
def t135470 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135470_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,0,10,5,7,2] [11] [] t135470 = true := by
  decide +kernel
def t135469 : CertTree := (.advance 8 10 t170524)
theorem t135469_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,11,5,7,2] [] [] t135469 = true := by
  dsimp only [t135469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170524_ok]
  decide +kernel
def t135468 : CertTree := (.advance 8 10 t170523)
theorem t135468_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,10,0,5,7,2] [] [] t135468 = true := by
  dsimp only [t135468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170523_ok]
  decide +kernel
def t135467 : CertTree := (.conflictDup 1 3 8 11)
theorem t135467_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,10,0,5,7,2] [] [] t135467 = true := by
  decide +kernel
def t135466 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135466_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,0,5,7,2] [11] [] t135466 = true := by
  decide +kernel
def t135465 : CertTree := (.conflictDup 3 5 7 9)
theorem t135465_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,11,5,7,2] [] [] t135465 = true := by
  decide +kernel
def t135464 : CertTree := (.advance 8 10 t170522)
theorem t135464_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,11,0,5,7,2] [] [] t135464 = true := by
  dsimp only [t135464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170522_ok]
  decide +kernel
def t135463 : CertTree := (.conflictDup 1 3 8 11)
theorem t135463_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,0,0,5,7,2] [] [] t135463 = true := by
  decide +kernel
def t135462 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t135462_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,0,5,7,2] [11] [] t135462 = true := by
  decide +kernel
def t135461 : CertTree := (.conflictDup 5 7 7 10)
theorem t135461_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,11,7,5,8,2] [] [] t135461 = true := by
  decide +kernel
def t135460 : CertTree := (.conflictDup 4 6 7 10)
theorem t135460_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,0,7,5,8,2] [] [] t135460 = true := by
  decide +kernel
def t135459 : CertTree := (.conflictDup 0 3 8 11)
theorem t135459_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,0,7,5,8,2] [] [] t135459 = true := by
  decide +kernel
def t135458 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135458_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,0,7,5,8,2] [11] [] t135458 = true := by
  decide +kernel
def t135457 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t135457_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,7,9,5,8,2] [] [] t135457 = true := by
  decide +kernel
def t135456 : CertTree := (.branch false t170519 [(2,t170520),(5,t170521)])
theorem t135456_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,7,9,5,8,2] [] [] t135456 = true := by
  dsimp only [t135456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170519_ok,t170520_ok,t170521_ok]
  decide +kernel
def t135455 : CertTree := (.conflictDup 0 3 8 11)
theorem t135455_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,7,9,5,8,2] [] [] t135455 = true := by
  decide +kernel
def t135454 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135454_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,7,9,5,8,2] [11] [] t135454 = true := by
  decide +kernel
def t135453 : CertTree := (.conflictDup 5 7 7 9)
theorem t135453_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,7,11,5,8,2] [] [] t135453 = true := by
  decide +kernel
def t135452 : CertTree := (.branch false t170516 [(2,t170517),(7,t170518)])
theorem t135452_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,7,0,5,8,2] [] [] t135452 = true := by
  dsimp only [t135452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170516_ok,t170517_ok,t170518_ok]
  decide +kernel
def t135451 : CertTree := (.conflictDup 0 3 8 11)
theorem t135451_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,7,0,5,8,2] [] [] t135451 = true := by
  decide +kernel
def t135450 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135450_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,7,0,5,8,2] [11] [] t135450 = true := by
  decide +kernel
def t135449 : CertTree := (.branch false t170513 [(2,t170514),(4,t170515)])
theorem t135449_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,11,9,5,8,2] [] [] t135449 = true := by
  dsimp only [t135449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170513_ok,t170514_ok,t170515_ok]
  decide +kernel
def t135448 : CertTree := (.conflictDup 3 6 7 11)
theorem t135448_ok : checkTreeNode 12 85 12 [1,3,0,6,11,7,0,9,5,8,2] [] [] t135448 = true := by
  decide +kernel
def t135447 : CertTree := (.conflictDup 0 3 8 11)
theorem t135447_ok : checkTreeNode 12 85 12 [1,3,11,6,0,7,0,9,5,8,2] [] [] t135447 = true := by
  decide +kernel
def t135446 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135446_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,0,9,5,8,2] [11] [] t135446 = true := by
  decide +kernel
def t135445 : CertTree := (.conflictDup 5 7 7 9)
theorem t135445_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,9,11,5,8,2] [] [] t135445 = true := by
  decide +kernel
def t135444 : CertTree := (.branch false t170510 [(2,t170511),(7,t170512)])
theorem t135444_ok : checkTreeNode 12 85 12 [1,3,0,6,11,7,9,0,5,8,2] [] [] t135444 = true := by
  dsimp only [t135444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170510_ok,t170511_ok,t170512_ok]
  decide +kernel
def t135443 : CertTree := (.conflictDup 0 3 8 11)
theorem t135443_ok : checkTreeNode 12 85 12 [1,3,11,6,0,7,9,0,5,8,2] [] [] t135443 = true := by
  decide +kernel
def t135442 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135442_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,9,0,5,8,2] [11] [] t135442 = true := by
  decide +kernel
def t135441 : CertTree := (.branch false t170507 [(2,t170508),(4,t170509)])
theorem t135441_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,10,8,5,9,2] [] [] t135441 = true := by
  dsimp only [t135441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170507_ok,t170508_ok,t170509_ok]
  decide +kernel
def t135440 : CertTree := (.conflictDup 7 9 9 11)
theorem t135440_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,10,8,5,11,2] [] [] t135440 = true := by
  decide +kernel
def t135439 : CertTree := (.conflictDup 0 5 5 9)
theorem t135439_ok : checkTreeNode 12 85 12 [1,3,11,6,9,7,10,8,5,0,2] [] [] t135439 = true := by
  decide +kernel
def t135438 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t135438_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,10,8,5,0,2] [11] [] t135438 = true := by
  decide +kernel
def t135437 : CertTree := (.branch false t170504 [(2,t170505),(5,t170506)])
theorem t135437_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,8,10,5,9,2] [] [] t135437 = true := by
  dsimp only [t135437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170504_ok,t170505_ok,t170506_ok]
  decide +kernel
def t135436 : CertTree := (.branch false t170501 [(2,t170502),(7,t170503)])
theorem t135436_ok : checkTreeNode 12 85 12 [1,3,0,6,7,10,8,0,5,9,2] [] [] t135436 = true := by
  dsimp only [t135436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170501_ok,t170502_ok,t170503_ok]
  decide +kernel
def t135435 : CertTree := (.conflictDup 3 5 9 11)
theorem t135435_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,8,10,5,11,2] [] [] t135435 = true := by
  decide +kernel
def t135434 : CertTree := (.conflictDup 0 3 7 9)
theorem t135434_ok : checkTreeNode 12 85 12 [1,3,11,6,7,9,8,10,5,0,2] [] [] t135434 = true := by
  decide +kernel
def t135433 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t135433_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,8,10,5,0,2] [11] [] t135433 = true := by
  decide +kernel
def t135432 : CertTree := (.branch false t170498 [(2,t170499),(7,t170500)])
theorem t135432_ok : checkTreeNode 12 85 12 [1,3,0,6,7,8,10,0,5,9,2] [] [] t135432 = true := by
  dsimp only [t135432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170498_ok,t170499_ok,t170500_ok]
  decide +kernel
def t135431 : CertTree := (.conflictDup 3 5 9 11)
theorem t135431_ok : checkTreeNode 12 85 12 [1,3,0,6,7,8,10,9,5,11,2] [] [] t135431 = true := by
  decide +kernel
def t135430 : CertTree := (.conflictDup 1 3 7 9)
theorem t135430_ok : checkTreeNode 12 85 12 [1,3,11,6,7,8,10,9,5,0,2] [] [] t135430 = true := by
  decide +kernel
def t135429 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t135429_ok : checkTreeNode 12 85 12 [1,3,0,6,7,8,10,9,5,0,2] [11] [] t135429 = true := by
  decide +kernel
def t97203 : CertTree := (.branch false t135482 [(2,t135483),(4,t135484),(5,t135485)])
theorem t97203_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,10,5,7,2] [] [] t97203 = true := by
  dsimp only [t97203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135482_ok,t135483_ok,t135484_ok,t135485_ok]
  decide +kernel
def t97202 : CertTree := (.branch false t135478 [(2,t135479),(4,t135480),(7,t135481)])
theorem t97202_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,8,0,5,7,2] [] [] t97202 = true := by
  dsimp only [t97202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135478_ok,t135479_ok,t135480_ok,t135481_ok]
  decide +kernel
def t97201 : CertTree := (.branch false t135474 [(2,t135475),(5,t135476),(7,t135477)])
theorem t97201_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,8,0,5,7,2] [] [] t97201 = true := by
  dsimp only [t97201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135474_ok,t135475_ok,t135476_ok,t135477_ok]
  decide +kernel
def t97200 : CertTree := (.conflictDup 0 3 8 11)
theorem t97200_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,8,0,5,7,2] [] [] t97200 = true := by
  decide +kernel
def t97199 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t97199_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,0,5,7,2] [10] [] t97199 = true := by
  decide +kernel
def t97198 : CertTree := (.branch false t135470 [(2,t135471),(4,t135472),(6,t135473)])
theorem t97198_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,10,5,7,2] [] [] t97198 = true := by
  dsimp only [t97198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135470_ok,t135471_ok,t135472_ok,t135473_ok]
  decide +kernel
def t97197 : CertTree := (.branch false t135466 [(2,t135467),(4,t135468),(7,t135469)])
theorem t97197_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,0,5,7,2] [] [] t97197 = true := by
  dsimp only [t97197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135466_ok,t135467_ok,t135468_ok,t135469_ok]
  decide +kernel
def t97196 : CertTree := (.branch false t135462 [(2,t135463),(6,t135464),(7,t135465)])
theorem t97196_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,0,5,7,2] [] [] t97196 = true := by
  dsimp only [t97196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135462_ok,t135463_ok,t135464_ok,t135465_ok]
  decide +kernel
def t97195 : CertTree := (.conflictDup 0 3 8 11)
theorem t97195_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,0,5,7,2] [] [] t97195 = true := by
  decide +kernel
def t97194 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t97194_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,0,5,7,2] [10] [] t97194 = true := by
  decide +kernel
def t97193 : CertTree := (.branch false t135458 [(2,t135459),(4,t135460),(6,t135461)])
theorem t97193_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,0,7,5,8,2] [] [] t97193 = true := by
  dsimp only [t97193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135458_ok,t135459_ok,t135460_ok,t135461_ok]
  decide +kernel
def t97192 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t97192_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,7,5,9,2] [] [] t97192 = true := by
  decide +kernel
def t97191 : CertTree := (.conflictDup 3 5 8 11)
theorem t97191_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,7,5,9,2] [] [] t97191 = true := by
  decide +kernel
def t97190 : CertTree := (.conflictDup 2 4 8 11)
theorem t97190_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,7,5,9,2] [] [] t97190 = true := by
  decide +kernel
def t97189 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97189_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,7,5,9,2] [10] [] t97189 = true := by
  decide +kernel
def t97188 : CertTree := (.conflictDup 7 9 9 11)
theorem t97188_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,9,7,5,10,2] [] [] t97188 = true := by
  decide +kernel
def t97187 : CertTree := (.conflictDup 3 5 6 8)
theorem t97187_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,9,7,5,0,2] [] [] t97187 = true := by
  decide +kernel
def t97186 : CertTree := (.conflictDup 2 4 6 8)
theorem t97186_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,9,7,5,0,2] [] [] t97186 = true := by
  decide +kernel
def t97185 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t97185_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,9,7,5,0,2] [10] [] t97185 = true := by
  decide +kernel
def t97184 : CertTree := (.conflictDup 7 9 9 11)
theorem t97184_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,7,5,10,2] [] [] t97184 = true := by
  decide +kernel
def t97183 : CertTree := (.conflictDup 4 6 6 8)
theorem t97183_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,10,7,5,0,2] [] [] t97183 = true := by
  decide +kernel
def t97182 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t97182_ok : checkTreeNode 12 85 11 [1,3,10,6,9,8,0,7,5,0,2] [] [] t97182 = true := by
  decide +kernel
def t97181 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97181_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,7,5,0,2] [10] [] t97181 = true := by
  decide +kernel
def t97180 : CertTree := (.conflictDup 7 9 9 11)
theorem t97180_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,9,7,5,10,2] [] [] t97180 = true := by
  decide +kernel
def t97179 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t97179_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,9,7,5,0,2] [] [] t97179 = true := by
  decide +kernel
def t97178 : CertTree := (.conflictDup 2 4 6 8)
theorem t97178_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,9,7,5,0,2] [] [] t97178 = true := by
  decide +kernel
def t97177 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t97177_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,9,7,5,0,2] [10] [] t97177 = true := by
  decide +kernel
def t97176 : CertTree := (.conflictDup 7 9 9 11)
theorem t97176_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,7,5,10,2] [] [] t97176 = true := by
  decide +kernel
def t97175 : CertTree := (.conflictDup 4 6 6 8)
theorem t97175_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,10,7,5,0,2] [] [] t97175 = true := by
  decide +kernel
def t97174 : CertTree := (.conflictDup 0 3 3 5)
theorem t97174_ok : checkTreeNode 12 85 11 [1,3,10,6,8,9,0,7,5,0,2] [] [] t97174 = true := by
  decide +kernel
def t97173 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97173_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,7,5,0,2] [10] [] t97173 = true := by
  decide +kernel
def t97172 : CertTree := (.branch false t135454 [(2,t135455),(4,t135456),(5,t135457)])
theorem t97172_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,7,9,5,8,2] [] [] t97172 = true := by
  dsimp only [t97172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135454_ok,t135455_ok,t135456_ok,t135457_ok]
  decide +kernel
def t97171 : CertTree := (.branch false t135450 [(2,t135451),(4,t135452),(7,t135453)])
theorem t97171_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,7,0,5,8,2] [] [] t97171 = true := by
  dsimp only [t97171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135450_ok,t135451_ok,t135452_ok,t135453_ok]
  decide +kernel
def t97170 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t97170_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,7,8,5,9,2] [] [] t97170 = true := by
  decide +kernel
def t97169 : CertTree := (.conflictDup 3 5 8 11)
theorem t97169_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,7,8,5,9,2] [] [] t97169 = true := by
  decide +kernel
def t97168 : CertTree := (.conflictDup 2 4 8 11)
theorem t97168_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,7,8,5,9,2] [] [] t97168 = true := by
  decide +kernel
def t97167 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97167_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,7,8,5,9,2] [10] [] t97167 = true := by
  decide +kernel
def t97166 : CertTree := (.conflictDup 6 8 8 10)
theorem t97166_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,7,8,5,10,2] [] [] t97166 = true := by
  decide +kernel
def t97165 : CertTree := (.conflictDup 3 5 5 7)
theorem t97165_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,7,8,5,0,2] [] [] t97165 = true := by
  decide +kernel
def t97164 : CertTree := (.conflictDup 1 3 7 9)
theorem t97164_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,7,8,5,0,2] [] [] t97164 = true := by
  decide +kernel
def t97163 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t97163_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,7,8,5,0,2] [10] [] t97163 = true := by
  decide +kernel
def t97162 : CertTree := (.conflictDup 5 7 7 9)
theorem t97162_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,7,10,5,9,2] [] [] t97162 = true := by
  decide +kernel
def t97161 : CertTree := (.conflictDup 3 5 8 11)
theorem t97161_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,7,0,5,9,2] [] [] t97161 = true := by
  decide +kernel
def t97160 : CertTree := (.conflictDup 2 4 8 11)
theorem t97160_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,7,0,5,9,2] [] [] t97160 = true := by
  decide +kernel
def t97159 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97159_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,7,0,5,9,2] [10] [] t97159 = true := by
  decide +kernel
def t97158 : CertTree := (.conflictDup 5 7 8 10)
theorem t97158_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,7,9,5,10,2] [] [] t97158 = true := by
  decide +kernel
def t97157 : CertTree := (.conflictDup 3 5 6 8)
theorem t97157_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,7,9,5,0,2] [] [] t97157 = true := by
  decide +kernel
def t97156 : CertTree := (.conflictDup 0 3 7 9)
theorem t97156_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,7,9,5,0,2] [] [] t97156 = true := by
  decide +kernel
def t97155 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t97155_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,7,9,5,0,2] [10] [] t97155 = true := by
  decide +kernel
def t97154 : CertTree := (.conflictDup 4 6 8 11)
theorem t97154_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,7,0,5,10,2] [] [] t97154 = true := by
  decide +kernel
def t97153 : CertTree := (.conflictDup 4 6 6 8)
theorem t97153_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,7,10,5,0,2] [] [] t97153 = true := by
  decide +kernel
def t97152 : CertTree := (.conflictDup 2 4 5 7)
theorem t97152_ok : checkTreeNode 12 85 11 [1,3,10,6,8,9,7,0,5,0,2] [] [] t97152 = true := by
  decide +kernel
def t97151 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97151_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,7,0,5,0,2] [10] [] t97151 = true := by
  decide +kernel
def t97150 : CertTree := (.branch false t135446 [(2,t135447),(4,t135448),(6,t135449)])
theorem t97150_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,0,9,5,8,2] [] [] t97150 = true := by
  dsimp only [t97150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135446_ok,t135447_ok,t135448_ok,t135449_ok]
  decide +kernel
def t97149 : CertTree := (.branch false t135442 [(2,t135443),(4,t135444),(7,t135445)])
theorem t97149_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,9,0,5,8,2] [] [] t97149 = true := by
  dsimp only [t97149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135442_ok,t135443_ok,t135444_ok,t135445_ok]
  decide +kernel
def t97148 : CertTree := (.advance 9 11 t135441)
theorem t97148_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,10,8,5,9,2] [] [] t97148 = true := by
  dsimp only [t97148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135441_ok]
  decide +kernel
def t97147 : CertTree := (.conflictDup 3 5 8 11)
theorem t97147_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,0,8,5,9,2] [] [] t97147 = true := by
  decide +kernel
def t97146 : CertTree := (.conflictDup 2 4 8 11)
theorem t97146_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,0,8,5,9,2] [] [] t97146 = true := by
  decide +kernel
def t97145 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97145_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,0,8,5,9,2] [10] [] t97145 = true := by
  decide +kernel
def t97144 : CertTree := (.conflictDup 6 8 8 11)
theorem t97144_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,9,8,5,10,2] [] [] t97144 = true := by
  decide +kernel
def t97143 : CertTree := (.conflictDup 4 6 6 8)
theorem t97143_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,9,8,5,0,2] [] [] t97143 = true := by
  decide +kernel
def t97142 : CertTree := (.conflictDup 1 3 7 9)
theorem t97142_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,9,8,5,0,2] [] [] t97142 = true := by
  decide +kernel
def t97141 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t97141_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,9,8,5,0,2] [10] [] t97141 = true := by
  decide +kernel
def t97140 : CertTree := (.conflictDup 3 5 8 10)
theorem t97140_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,0,8,5,10,2] [] [] t97140 = true := by
  decide +kernel
def t97139 : CertTree := (.branch false t135438 [(2,t135439),(9,t135440)])
theorem t97139_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,10,8,5,0,2] [] [] t97139 = true := by
  dsimp only [t97139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135438_ok,t135439_ok,t135440_ok]
  decide +kernel
def t97138 : CertTree := (.conflictDup 1 3 7 9)
theorem t97138_ok : checkTreeNode 12 85 11 [1,3,10,6,9,7,0,8,5,0,2] [] [] t97138 = true := by
  decide +kernel
def t97137 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97137_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,0,8,5,0,2] [10] [] t97137 = true := by
  decide +kernel
def t97136 : CertTree := (.conflictDup 5 7 7 9)
theorem t97136_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,10,5,9,2] [] [] t97136 = true := by
  decide +kernel
def t97135 : CertTree := (.conflictDup 3 5 8 11)
theorem t97135_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,8,0,5,9,2] [] [] t97135 = true := by
  decide +kernel
def t97134 : CertTree := (.conflictDup 2 4 8 11)
theorem t97134_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,8,0,5,9,2] [] [] t97134 = true := by
  decide +kernel
def t97133 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97133_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,0,5,9,2] [10] [] t97133 = true := by
  decide +kernel
def t97132 : CertTree := (.conflictDup 6 8 8 11)
theorem t97132_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,9,5,10,2] [] [] t97132 = true := by
  decide +kernel
def t97131 : CertTree := (.conflictDup 4 6 6 8)
theorem t97131_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,8,9,5,0,2] [] [] t97131 = true := by
  decide +kernel
def t97130 : CertTree := (.conflictDup 0 3 7 9)
theorem t97130_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,8,9,5,0,2] [] [] t97130 = true := by
  decide +kernel
def t97129 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t97129_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,9,5,0,2] [10] [] t97129 = true := by
  decide +kernel
def t97128 : CertTree := (.conflictDup 4 6 8 10)
theorem t97128_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,9,0,5,10,2] [] [] t97128 = true := by
  decide +kernel
def t97127 : CertTree := (.conflictDup 4 6 7 9)
theorem t97127_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,9,10,5,0,2] [] [] t97127 = true := by
  decide +kernel
def t97126 : CertTree := (.conflictDup 2 4 5 7)
theorem t97126_ok : checkTreeNode 12 85 11 [1,3,10,6,8,7,9,0,5,0,2] [] [] t97126 = true := by
  decide +kernel
def t97125 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97125_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,9,0,5,0,2] [10] [] t97125 = true := by
  decide +kernel
def t97124 : CertTree := (.advance 9 11 t135437)
theorem t97124_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,8,10,5,9,2] [] [] t97124 = true := by
  dsimp only [t97124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135437_ok]
  decide +kernel
def t97123 : CertTree := (.advance 9 11 t135436)
theorem t97123_ok : checkTreeNode 12 85 11 [1,3,0,6,7,10,8,0,5,9,2] [] [] t97123 = true := by
  dsimp only [t97123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135436_ok]
  decide +kernel
def t97122 : CertTree := (.conflictDup 2 4 8 11)
theorem t97122_ok : checkTreeNode 12 85 11 [1,3,10,6,7,0,8,0,5,9,2] [] [] t97122 = true := by
  decide +kernel
def t97121 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97121_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,8,0,5,9,2] [10] [] t97121 = true := by
  decide +kernel
def t97120 : CertTree := (.conflictDup 6 8 8 11)
theorem t97120_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,8,9,5,10,2] [] [] t97120 = true := by
  decide +kernel
def t97119 : CertTree := (.conflictDup 4 6 6 8)
theorem t97119_ok : checkTreeNode 12 85 11 [1,3,0,6,7,10,8,9,5,0,2] [] [] t97119 = true := by
  decide +kernel
def t97118 : CertTree := (.conflictDup 0 3 7 9)
theorem t97118_ok : checkTreeNode 12 85 11 [1,3,10,6,7,0,8,9,5,0,2] [] [] t97118 = true := by
  decide +kernel
def t97117 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t97117_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,8,9,5,0,2] [10] [] t97117 = true := by
  decide +kernel
def t97116 : CertTree := (.conflictDup 5 7 8 11)
theorem t97116_ok : checkTreeNode 12 85 11 [1,3,0,6,7,9,8,0,5,10,2] [] [] t97116 = true := by
  decide +kernel
def t97115 : CertTree := (.branch false t135433 [(2,t135434),(9,t135435)])
theorem t97115_ok : checkTreeNode 12 85 11 [1,3,0,6,7,9,8,10,5,0,2] [] [] t97115 = true := by
  dsimp only [t97115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135433_ok,t135434_ok,t135435_ok]
  decide +kernel
def t97114 : CertTree := (.conflictDup 2 4 4 6)
theorem t97114_ok : checkTreeNode 12 85 11 [1,3,10,6,7,9,8,0,5,0,2] [] [] t97114 = true := by
  decide +kernel
def t97113 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97113_ok : checkTreeNode 12 85 11 [1,3,0,6,7,9,8,0,5,0,2] [10] [] t97113 = true := by
  decide +kernel
def t97112 : CertTree := (.conflictDup 4 6 7 9)
theorem t97112_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,10,5,9,2] [] [] t97112 = true := by
  decide +kernel
def t97111 : CertTree := (.advance 9 11 t135432)
theorem t97111_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,10,0,5,9,2] [] [] t97111 = true := by
  dsimp only [t97111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135432_ok]
  decide +kernel
def t97110 : CertTree := (.conflictDup 2 4 8 11)
theorem t97110_ok : checkTreeNode 12 85 11 [1,3,10,6,7,8,0,0,5,9,2] [] [] t97110 = true := by
  decide +kernel
def t97109 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t97109_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,0,5,9,2] [10] [] t97109 = true := by
  decide +kernel
def t97108 : CertTree := (.conflictDup 4 6 8 10)
theorem t97108_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,9,5,10,2] [] [] t97108 = true := by
  decide +kernel
def t97107 : CertTree := (.branch false t135429 [(2,t135430),(9,t135431)])
theorem t97107_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,10,9,5,0,2] [] [] t97107 = true := by
  dsimp only [t97107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135429_ok,t135430_ok,t135431_ok]
  decide +kernel
def t97106 : CertTree := (.conflictDup 0 3 7 9)
theorem t97106_ok : checkTreeNode 12 85 11 [1,3,10,6,7,8,0,9,5,0,2] [] [] t97106 = true := by
  decide +kernel
def t97105 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97105_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,9,5,0,2] [10] [] t97105 = true := by
  decide +kernel
def t97104 : CertTree := (.conflictDup 5 7 8 11)
theorem t97104_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,9,0,5,10,2] [] [] t97104 = true := by
  decide +kernel
def t97103 : CertTree := (.conflictDup 4 6 7 9)
theorem t97103_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,9,10,5,0,2] [] [] t97103 = true := by
  decide +kernel
def t97102 : CertTree := (.conflictDup 1 3 3 5)
theorem t97102_ok : checkTreeNode 12 85 11 [1,3,10,6,7,8,9,0,5,0,2] [] [] t97102 = true := by
  decide +kernel
def t97101 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97101_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,9,0,5,0,2] [10] [] t97101 = true := by
  decide +kernel
def t59584 : CertTree := (.branch false t97199 [(2,t97200),(4,t97201),(5,t97202),(7,t97203)])
theorem t59584_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,0,5,7,2] [] [] t59584 = true := by
  dsimp only [t59584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97199_ok,t97200_ok,t97201_ok,t97202_ok,t97203_ok]
  decide +kernel
def t59583 : CertTree := (.branch false t97194 [(2,t97195),(4,t97196),(6,t97197),(7,t97198)])
theorem t59583_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,0,5,7,2] [] [] t59583 = true := by
  dsimp only [t59583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97194_ok,t97195_ok,t97196_ok,t97197_ok,t97198_ok]
  decide +kernel
def t59582 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t59582_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,9,7,5,8,2] [] [] t59582 = true := by
  decide +kernel
def t59581 : CertTree := (.advance 9 11 t97193)
theorem t59581_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,0,7,5,8,2] [] [] t59581 = true := by
  dsimp only [t59581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97193_ok]
  decide +kernel
def t59580 : CertTree := (.conflictDup 3 5 8 11)
theorem t59580_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,0,7,5,8,2] [] [] t59580 = true := by
  decide +kernel
def t59579 : CertTree := (.conflictDup 2 4 8 11)
theorem t59579_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,0,7,5,8,2] [] [] t59579 = true := by
  decide +kernel
def t59578 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59578_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,7,5,8,2] [9] [] t59578 = true := by
  decide +kernel
def t59577 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t59577_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,7,5,9,2] [] [] t59577 = true := by
  decide +kernel
def t59576 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59576_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,8,7,5,0,2] [] [] t59576 = true := by
  decide +kernel
def t59575 : CertTree := (.conflictDup 3 5 6 8)
theorem t59575_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,8,7,5,0,2] [] [] t59575 = true := by
  decide +kernel
def t59574 : CertTree := (.conflictDup 1 3 7 9)
theorem t59574_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,8,7,5,0,2] [] [] t59574 = true := by
  decide +kernel
def t59573 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t59573_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,7,5,0,2] [9] [] t59573 = true := by
  decide +kernel
def t59572 : CertTree := (.branch false t97189 [(2,t97190),(4,t97191),(6,t97192)])
theorem t59572_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,7,5,9,2] [] [] t59572 = true := by
  dsimp only [t59572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97189_ok,t97190_ok,t97191_ok,t97192_ok]
  decide +kernel
def t59571 : CertTree := (.branch false t97185 [(2,t97186),(4,t97187),(9,t97188)])
theorem t59571_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,9,7,5,0,2] [] [] t59571 = true := by
  dsimp only [t59571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97185_ok,t97186_ok,t97187_ok,t97188_ok]
  decide +kernel
def t59570 : CertTree := (.branch false t97181 [(2,t97182),(6,t97183),(9,t97184)])
theorem t59570_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,0,7,5,0,2] [] [] t59570 = true := by
  dsimp only [t59570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97181_ok,t97182_ok,t97183_ok,t97184_ok]
  decide +kernel
def t59569 : CertTree := (.conflictDup 1 3 7 9)
theorem t59569_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,0,7,5,0,2] [] [] t59569 = true := by
  decide +kernel
def t59568 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59568_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,7,5,0,2] [9] [] t59568 = true := by
  decide +kernel
def t59567 : CertTree := (.conflictDup 3 5 8 10)
theorem t59567_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,7,5,9,2] [] [] t59567 = true := by
  decide +kernel
def t59566 : CertTree := (.branch false t97177 [(2,t97178),(5,t97179),(9,t97180)])
theorem t59566_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,9,7,5,0,2] [] [] t59566 = true := by
  dsimp only [t59566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97177_ok,t97178_ok,t97179_ok,t97180_ok]
  decide +kernel
def t59565 : CertTree := (.branch false t97173 [(2,t97174),(6,t97175),(9,t97176)])
theorem t59565_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,0,7,5,0,2] [] [] t59565 = true := by
  dsimp only [t59565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97173_ok,t97174_ok,t97175_ok,t97176_ok]
  decide +kernel
def t59564 : CertTree := (.conflictDup 1 3 7 9)
theorem t59564_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,0,7,5,0,2] [] [] t59564 = true := by
  decide +kernel
def t59563 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t59563_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,7,5,0,2] [9] [] t59563 = true := by
  decide +kernel
def t59562 : CertTree := (.advance 9 11 t97172)
theorem t59562_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,9,5,8,2] [] [] t59562 = true := by
  dsimp only [t59562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97172_ok]
  decide +kernel
def t59561 : CertTree := (.advance 9 11 t97171)
theorem t59561_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,7,0,5,8,2] [] [] t59561 = true := by
  dsimp only [t59561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97171_ok]
  decide +kernel
def t59560 : CertTree := (.conflictDup 3 5 8 11)
theorem t59560_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,7,0,5,8,2] [] [] t59560 = true := by
  decide +kernel
def t59559 : CertTree := (.conflictDup 2 4 8 11)
theorem t59559_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,7,0,5,8,2] [] [] t59559 = true := by
  decide +kernel
def t59558 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t59558_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,0,5,8,2] [9] [] t59558 = true := by
  decide +kernel
def t59557 : CertTree := (.branch false t97167 [(2,t97168),(4,t97169),(5,t97170)])
theorem t59557_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,8,5,9,2] [] [] t59557 = true := by
  dsimp only [t59557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97167_ok,t97168_ok,t97169_ok,t97170_ok]
  decide +kernel
def t59556 : CertTree := (.branch false t97163 [(2,t97164),(4,t97165),(9,t97166)])
theorem t59556_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,7,8,5,0,2] [] [] t59556 = true := by
  dsimp only [t59556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97163_ok,t97164_ok,t97165_ok,t97166_ok]
  decide +kernel
def t59555 : CertTree := (.conflictDup 3 5 6 8)
theorem t59555_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,7,8,5,0,2] [] [] t59555 = true := by
  decide +kernel
def t59554 : CertTree := (.conflictDup 0 3 7 9)
theorem t59554_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,7,8,5,0,2] [] [] t59554 = true := by
  decide +kernel
def t59553 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t59553_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,8,5,0,2] [9] [] t59553 = true := by
  decide +kernel
def t59552 : CertTree := (.branch false t97159 [(2,t97160),(4,t97161),(7,t97162)])
theorem t59552_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,0,5,9,2] [] [] t59552 = true := by
  dsimp only [t59552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97159_ok,t97160_ok,t97161_ok,t97162_ok]
  decide +kernel
def t59551 : CertTree := (.branch false t97155 [(2,t97156),(4,t97157),(9,t97158)])
theorem t59551_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,9,5,0,2] [] [] t59551 = true := by
  dsimp only [t59551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97155_ok,t97156_ok,t97157_ok,t97158_ok]
  decide +kernel
def t59550 : CertTree := (.conflictDup 3 5 5 7)
theorem t59550_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,7,0,5,0,2] [] [] t59550 = true := by
  decide +kernel
def t59549 : CertTree := (.conflictDup 2 4 5 7)
theorem t59549_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,7,0,5,0,2] [] [] t59549 = true := by
  decide +kernel
def t59548 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t59548_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,0,5,0,2] [9] [] t59548 = true := by
  decide +kernel
def t59547 : CertTree := (.conflictDup 3 5 8 10)
theorem t59547_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,7,0,5,9,2] [] [] t59547 = true := by
  decide +kernel
def t59546 : CertTree := (.conflictDup 3 5 7 9)
theorem t59546_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,7,9,5,0,2] [] [] t59546 = true := by
  decide +kernel
def t59545 : CertTree := (.branch false t97151 [(2,t97152),(7,t97153),(9,t97154)])
theorem t59545_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,7,0,5,0,2] [] [] t59545 = true := by
  dsimp only [t59545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97151_ok,t97152_ok,t97153_ok,t97154_ok]
  decide +kernel
def t59544 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t59544_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,7,0,5,0,2] [] [] t59544 = true := by
  decide +kernel
def t59543 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t59543_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,7,0,5,0,2] [9] [] t59543 = true := by
  decide +kernel
def t59542 : CertTree := (.advance 9 11 t97150)
theorem t59542_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,9,5,8,2] [] [] t59542 = true := by
  dsimp only [t59542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97150_ok]
  decide +kernel
def t59541 : CertTree := (.advance 9 11 t97149)
theorem t59541_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,9,0,5,8,2] [] [] t59541 = true := by
  dsimp only [t59541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97149_ok]
  decide +kernel
def t59540 : CertTree := (.conflictDup 3 5 8 11)
theorem t59540_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,0,0,5,8,2] [] [] t59540 = true := by
  decide +kernel
def t59539 : CertTree := (.conflictDup 2 4 8 11)
theorem t59539_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,0,0,5,8,2] [] [] t59539 = true := by
  decide +kernel
def t59538 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t59538_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,0,5,8,2] [9] [] t59538 = true := by
  decide +kernel
def t59537 : CertTree := (.branch false t97145 [(2,t97146),(4,t97147),(6,t97148)])
theorem t59537_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,8,5,9,2] [] [] t59537 = true := by
  dsimp only [t59537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97145_ok,t97146_ok,t97147_ok,t97148_ok]
  decide +kernel
def t59536 : CertTree := (.branch false t97141 [(2,t97142),(4,t97143),(9,t97144)])
theorem t59536_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,9,8,5,0,2] [] [] t59536 = true := by
  dsimp only [t59536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97141_ok,t97142_ok,t97143_ok,t97144_ok]
  decide +kernel
def t59535 : CertTree := (.branch false t97137 [(2,t97138),(6,t97139),(9,t97140)])
theorem t59535_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,0,8,5,0,2] [] [] t59535 = true := by
  dsimp only [t59535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97137_ok,t97138_ok,t97139_ok,t97140_ok]
  decide +kernel
def t59534 : CertTree := (.conflictDup 0 3 7 9)
theorem t59534_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,0,8,5,0,2] [] [] t59534 = true := by
  decide +kernel
def t59533 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59533_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,8,5,0,2] [9] [] t59533 = true := by
  decide +kernel
def t59532 : CertTree := (.branch false t97133 [(2,t97134),(4,t97135),(7,t97136)])
theorem t59532_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,0,5,9,2] [] [] t59532 = true := by
  dsimp only [t59532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97133_ok,t97134_ok,t97135_ok,t97136_ok]
  decide +kernel
def t59531 : CertTree := (.branch false t97129 [(2,t97130),(4,t97131),(9,t97132)])
theorem t59531_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,9,5,0,2] [] [] t59531 = true := by
  dsimp only [t59531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97129_ok,t97130_ok,t97131_ok,t97132_ok]
  decide +kernel
def t59530 : CertTree := (.conflictDup 3 5 5 7)
theorem t59530_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,8,0,5,0,2] [] [] t59530 = true := by
  decide +kernel
def t59529 : CertTree := (.conflictDup 2 4 5 7)
theorem t59529_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,8,0,5,0,2] [] [] t59529 = true := by
  decide +kernel
def t59528 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t59528_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,0,5,0,2] [9] [] t59528 = true := by
  decide +kernel
def t59527 : CertTree := (.conflictDup 3 5 8 10)
theorem t59527_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,0,5,9,2] [] [] t59527 = true := by
  decide +kernel
def t59526 : CertTree := (.conflictDup 3 5 7 9)
theorem t59526_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,9,5,0,2] [] [] t59526 = true := by
  decide +kernel
def t59525 : CertTree := (.branch false t97125 [(2,t97126),(7,t97127),(9,t97128)])
theorem t59525_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,9,0,5,0,2] [] [] t59525 = true := by
  dsimp only [t59525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97125_ok,t97126_ok,t97127_ok,t97128_ok]
  decide +kernel
def t59524 : CertTree := (.conflictDup 2 4 4 6)
theorem t59524_ok : checkTreeNode 12 85 10 [1,3,9,6,8,7,0,0,5,0,2] [] [] t59524 = true := by
  decide +kernel
def t59523 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t59523_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,0,5,0,2] [9] [] t59523 = true := by
  decide +kernel
def t59522 : CertTree := (.branch false t97121 [(2,t97122),(5,t97123),(7,t97124)])
theorem t59522_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,8,0,5,9,2] [] [] t59522 = true := by
  dsimp only [t59522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97121_ok,t97122_ok,t97123_ok,t97124_ok]
  decide +kernel
def t59521 : CertTree := (.branch false t97117 [(2,t97118),(5,t97119),(9,t97120)])
theorem t59521_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,8,9,5,0,2] [] [] t59521 = true := by
  dsimp only [t59521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97117_ok,t97118_ok,t97119_ok,t97120_ok]
  decide +kernel
def t59520 : CertTree := (.branch false t97113 [(2,t97114),(7,t97115),(9,t97116)])
theorem t59520_ok : checkTreeNode 12 85 10 [1,3,0,6,7,9,8,0,5,0,2] [] [] t59520 = true := by
  dsimp only [t59520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97113_ok,t97114_ok,t97115_ok,t97116_ok]
  decide +kernel
def t59519 : CertTree := (.conflictDup 0 3 3 5)
theorem t59519_ok : checkTreeNode 12 85 10 [1,3,9,6,7,0,8,0,5,0,2] [] [] t59519 = true := by
  decide +kernel
def t59518 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t59518_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,8,0,5,0,2] [9] [] t59518 = true := by
  decide +kernel
def t59517 : CertTree := (.branch false t97109 [(2,t97110),(6,t97111),(7,t97112)])
theorem t59517_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,0,5,9,2] [] [] t59517 = true := by
  dsimp only [t59517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97109_ok,t97110_ok,t97111_ok,t97112_ok]
  decide +kernel
def t59516 : CertTree := (.branch false t97105 [(2,t97106),(6,t97107),(9,t97108)])
theorem t59516_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,9,5,0,2] [] [] t59516 = true := by
  dsimp only [t59516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97105_ok,t97106_ok,t97107_ok,t97108_ok]
  decide +kernel
def t59515 : CertTree := (.branch false t97101 [(2,t97102),(7,t97103),(9,t97104)])
theorem t59515_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,9,0,5,0,2] [] [] t59515 = true := by
  dsimp only [t59515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97101_ok,t97102_ok,t97103_ok,t97104_ok]
  decide +kernel
def t59514 : CertTree := (.conflictDup 2 4 4 6)
theorem t59514_ok : checkTreeNode 12 85 10 [1,3,9,6,7,8,0,0,5,0,2] [] [] t59514 = true := by
  decide +kernel
def t59513 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t59513_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,0,5,0,2] [9] [] t59513 = true := by
  decide +kernel
def t31546 : CertTree := (.dual 10002 [(833,p 0x2679a314824418820c2),(834,p 0x2279a294824418820c2),(4166,p 0x79a294a)] [])
theorem t31546_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,8,5,7,2] [] [] t31546 = true := by
  decide +kernel
def t31545 : CertTree := (.advance 9 11 t59584)
theorem t31545_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,0,5,7,2] [] [] t31545 = true := by
  dsimp only [t31545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59584_ok]
  decide +kernel
def t31544 : CertTree := (.advance 9 11 t59583)
theorem t31544_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,0,5,7,2] [] [] t31544 = true := by
  dsimp only [t31544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59583_ok]
  decide +kernel
def t31543 : CertTree := (.conflictDup 3 5 8 11)
theorem t31543_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,0,5,7,2] [] [] t31543 = true := by
  decide +kernel
def t31542 : CertTree := (.conflictDup 2 4 8 11)
theorem t31542_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,0,5,7,2] [] [] t31542 = true := by
  decide +kernel
def t31541 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t31541_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,0,5,7,2] [8] [] t31541 = true := by
  decide +kernel
def t31540 : CertTree := (.branch false t59578 [(2,t59579),(4,t59580),(5,t59581),(6,t59582)])
theorem t31540_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,7,5,8,2] [] [] t31540 = true := by
  dsimp only [t31540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59578_ok,t59579_ok,t59580_ok,t59581_ok,t59582_ok]
  decide +kernel
def t31539 : CertTree := (.branch false t59573 [(2,t59574),(4,t59575),(5,t59576),(9,t59577)])
theorem t31539_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,7,5,0,2] [] [] t31539 = true := by
  dsimp only [t31539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59573_ok,t59574_ok,t59575_ok,t59576_ok,t59577_ok]
  decide +kernel
def t31538 : CertTree := (.branch false t59568 [(2,t59569),(4,t59570),(6,t59571),(9,t59572)])
theorem t31538_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,7,5,0,2] [] [] t31538 = true := by
  dsimp only [t31538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59568_ok,t59569_ok,t59570_ok,t59571_ok,t59572_ok]
  decide +kernel
def t31537 : CertTree := (.branch false t59563 [(2,t59564),(5,t59565),(6,t59566),(9,t59567)])
theorem t31537_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,7,5,0,2] [] [] t31537 = true := by
  dsimp only [t31537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59563_ok,t59564_ok,t59565_ok,t59566_ok,t59567_ok]
  decide +kernel
def t31536 : CertTree := (.conflictDup 0 3 7 9)
theorem t31536_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,7,5,0,2] [] [] t31536 = true := by
  decide +kernel
def t31535 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t31535_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,7,5,0,2] [8] [] t31535 = true := by
  decide +kernel
def t31534 : CertTree := (.branch false t59558 [(2,t59559),(4,t59560),(5,t59561),(7,t59562)])
theorem t31534_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,0,5,8,2] [] [] t31534 = true := by
  dsimp only [t31534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59558_ok,t59559_ok,t59560_ok,t59561_ok,t59562_ok]
  decide +kernel
def t31533 : CertTree := (.branch false t59553 [(2,t59554),(4,t59555),(5,t59556),(9,t59557)])
theorem t31533_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,8,5,0,2] [] [] t31533 = true := by
  dsimp only [t31533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59553_ok,t59554_ok,t59555_ok,t59556_ok,t59557_ok]
  decide +kernel
def t31532 : CertTree := (.branch false t59548 [(2,t59549),(4,t59550),(7,t59551),(9,t59552)])
theorem t31532_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,7,0,5,0,2] [] [] t31532 = true := by
  dsimp only [t31532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59548_ok,t59549_ok,t59550_ok,t59551_ok,t59552_ok]
  decide +kernel
def t31531 : CertTree := (.branch false t59543 [(2,t59544),(5,t59545),(7,t59546),(9,t59547)])
theorem t31531_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,7,0,5,0,2] [] [] t31531 = true := by
  dsimp only [t31531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59543_ok,t59544_ok,t59545_ok,t59546_ok,t59547_ok]
  decide +kernel
def t31530 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t31530_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,7,0,5,0,2] [] [] t31530 = true := by
  decide +kernel
def t31529 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t31529_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,0,5,0,2] [8] [] t31529 = true := by
  decide +kernel
def t31528 : CertTree := (.branch false t59538 [(2,t59539),(4,t59540),(6,t59541),(7,t59542)])
theorem t31528_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,0,5,8,2] [] [] t31528 = true := by
  dsimp only [t31528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59538_ok,t59539_ok,t59540_ok,t59541_ok,t59542_ok]
  decide +kernel
def t31527 : CertTree := (.branch false t59533 [(2,t59534),(4,t59535),(6,t59536),(9,t59537)])
theorem t31527_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,8,5,0,2] [] [] t31527 = true := by
  dsimp only [t31527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59533_ok,t59534_ok,t59535_ok,t59536_ok,t59537_ok]
  decide +kernel
def t31526 : CertTree := (.branch false t59528 [(2,t59529),(4,t59530),(7,t59531),(9,t59532)])
theorem t31526_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,8,0,5,0,2] [] [] t31526 = true := by
  dsimp only [t31526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59528_ok,t59529_ok,t59530_ok,t59531_ok,t59532_ok]
  decide +kernel
def t31525 : CertTree := (.branch false t59523 [(2,t59524),(6,t59525),(7,t59526),(9,t59527)])
theorem t31525_ok : checkTreeNode 12 85 9 [1,3,0,6,8,7,0,0,5,0,2] [] [] t31525 = true := by
  dsimp only [t31525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59523_ok,t59524_ok,t59525_ok,t59526_ok,t59527_ok]
  decide +kernel
def t31524 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31524_ok : checkTreeNode 12 85 9 [1,3,8,6,0,7,0,0,5,0,2] [] [] t31524 = true := by
  decide +kernel
def t31523 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t31523_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,0,5,0,2] [8] [] t31523 = true := by
  decide +kernel
def t31522 : CertTree := (.conflictDup 3 5 8 10)
theorem t31522_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,0,5,8,2] [] [] t31522 = true := by
  decide +kernel
def t31521 : CertTree := (.conflictDup 3 5 7 9)
theorem t31521_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,8,5,0,2] [] [] t31521 = true := by
  decide +kernel
def t31520 : CertTree := (.branch false t59518 [(2,t59519),(5,t59520),(7,t59521),(9,t59522)])
theorem t31520_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,8,0,5,0,2] [] [] t31520 = true := by
  dsimp only [t31520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59518_ok,t59519_ok,t59520_ok,t59521_ok,t59522_ok]
  decide +kernel
def t31519 : CertTree := (.branch false t59513 [(2,t59514),(6,t59515),(7,t59516),(9,t59517)])
theorem t31519_ok : checkTreeNode 12 85 9 [1,3,0,6,7,8,0,0,5,0,2] [] [] t31519 = true := by
  dsimp only [t31519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59513_ok,t59514_ok,t59515_ok,t59516_ok,t59517_ok]
  decide +kernel
def t31518 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t31518_ok : checkTreeNode 12 85 9 [1,3,8,6,7,0,0,0,5,0,2] [] [] t31518 = true := by
  decide +kernel
def t31517 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t31517_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,0,5,0,2] [8] [] t31517 = true := by
  decide +kernel
def t15686 : CertTree := (.branch false t31541 [(2,t31542),(4,t31543),(5,t31544),(6,t31545),(7,t31546)])
theorem t15686_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,0,5,7,2] [] [] t15686 = true := by
  dsimp only [t15686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31541_ok,t31542_ok,t31543_ok,t31544_ok,t31545_ok,t31546_ok]
  decide +kernel
def t15685 : CertTree := (.branch false t31535 [(2,t31536),(4,t31537),(5,t31538),(6,t31539),(9,t31540)])
theorem t15685_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,7,5,0,2] [] [] t15685 = true := by
  dsimp only [t15685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31535_ok,t31536_ok,t31537_ok,t31538_ok,t31539_ok,t31540_ok]
  decide +kernel
def t15684 : CertTree := (.branch false t31529 [(2,t31530),(4,t31531),(5,t31532),(7,t31533),(9,t31534)])
theorem t15684_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,7,0,5,0,2] [] [] t15684 = true := by
  dsimp only [t15684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31529_ok,t31530_ok,t31531_ok,t31532_ok,t31533_ok,t31534_ok]
  decide +kernel
def t15683 : CertTree := (.branch false t31523 [(2,t31524),(4,t31525),(6,t31526),(7,t31527),(9,t31528)])
theorem t15683_ok : checkTreeNode 12 85 8 [1,3,0,6,0,7,0,0,5,0,2] [] [] t15683 = true := by
  dsimp only [t15683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31523_ok,t31524_ok,t31525_ok,t31526_ok,t31527_ok,t31528_ok]
  decide +kernel
def t15682 : CertTree := (.branch false t31517 [(2,t31518),(5,t31519),(6,t31520),(7,t31521),(9,t31522)])
theorem t15682_ok : checkTreeNode 12 85 8 [1,3,0,6,7,0,0,0,5,0,2] [] [] t15682 = true := by
  dsimp only [t15682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31517_ok,t31518_ok,t31519_ok,t31520_ok,t31521_ok,t31522_ok]
  decide +kernel
def t15681 : CertTree := (.dual 10000 [(111,p 0x2e5a925d34cf1ca40c51862883142),(1111,p 0xb96a4974d13c62902946),(667,p 0x5cb5248a279a2948)] [])
theorem t15681_ok : checkTreeNode 12 85 8 [1,3,7,6,0,0,0,0,5,0,2] [] [] t15681 = true := by
  decide +kernel
def t15680 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t15680_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,0,5,0,2] [7] [] t15680 = true := by
  decide +kernel
def t7243 : CertTree := (.branch false t15680 [(2,t15681),(4,t15682),(5,t15683),(6,t15684),(7,t15685),(9,t15686)])
theorem t7243_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,0,0,5,0,2] [] [] t7243 = true := by
  dsimp only [t7243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15680_ok,t15681_ok,t15682_ok,t15683_ok,t15684_ok,t15685_ok,t15686_ok]
  decide +kernel
end Pure12L85
