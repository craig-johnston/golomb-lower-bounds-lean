import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211224 : CertTree := (.conflictDup 1 4 8 10)
theorem t211224_ok : checkTreeNode 12 85 20 [1,5,10,8,9,11,2,12,19,4,3] [] [] t211224 = true := by
  decide +kernel
def t211223 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211223_ok : checkTreeNode 12 85 20 [1,5,10,8,9,11,2,12,0,4,3] [19] [] t211223 = true := by
  decide +kernel
def t211141 : CertTree := (.branch false t211223 [(8,t211224)])
theorem t211141_ok : checkTreeNode 12 85 19 [1,5,10,8,9,11,2,12,0,4,3] [] [] t211141 = true := by
  dsimp only [t211141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211223_ok,t211224_ok]
  decide +kernel
def t210950 : CertTree := (.advance 2 4 t211141)
theorem t210950_ok : checkTreeNode 12 85 18 [1,5,10,8,9,11,2,12,0,4,3] [] [] t210950 = true := by
  dsimp only [t210950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211141_ok]
  decide +kernel
def t210291 : CertTree := (.advance 3 5 t210950)
theorem t210291_ok : checkTreeNode 12 85 17 [1,5,10,8,9,11,2,12,0,4,3] [] [] t210291 = true := by
  dsimp only [t210291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210950_ok]
  decide +kernel
def t208597 : CertTree := (.advance 0 3 t210291)
theorem t208597_ok : checkTreeNode 12 85 16 [1,5,10,8,9,11,2,12,0,4,3] [] [] t208597 = true := by
  dsimp only [t208597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210291_ok]
  decide +kernel
def t202795 : CertTree := (.conflictDup 6 8 8 11)
theorem t202795_ok : checkTreeNode 12 85 15 [1,5,0,11,8,10,2,14,9,4,3] [] [] t202795 = true := by
  decide +kernel
def t202794 : CertTree := (.conflictDup 0 3 4 7)
theorem t202794_ok : checkTreeNode 12 85 15 [1,5,14,11,8,10,2,0,9,4,3] [] [] t202794 = true := by
  decide +kernel
def t202793 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202793_ok : checkTreeNode 12 85 15 [1,5,0,11,8,10,2,0,9,4,3] [14] [] t202793 = true := by
  decide +kernel
def t202792 : CertTree := (.conflictDup 4 7 8 11)
theorem t202792_ok : checkTreeNode 12 85 15 [1,5,0,9,8,11,2,10,14,4,3] [] [] t202792 = true := by
  decide +kernel
def t202791 : CertTree := (.conflictDup 2 4 5 8)
theorem t202791_ok : checkTreeNode 12 85 15 [1,5,14,9,8,11,2,10,0,4,3] [] [] t202791 = true := by
  decide +kernel
def t202790 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202790_ok : checkTreeNode 12 85 15 [1,5,0,9,8,11,2,10,0,4,3] [14] [] t202790 = true := by
  decide +kernel
def t202789 : CertTree := (.conflictDup 4 6 8 10)
theorem t202789_ok : checkTreeNode 12 85 15 [1,5,0,9,8,10,2,11,14,4,3] [] [] t202789 = true := by
  decide +kernel
def t202788 : CertTree := (.conflictDup 2 4 5 8)
theorem t202788_ok : checkTreeNode 12 85 15 [1,5,14,9,8,10,2,11,0,4,3] [] [] t202788 = true := by
  decide +kernel
def t202787 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202787_ok : checkTreeNode 12 85 15 [1,5,0,9,8,10,2,11,0,4,3] [14] [] t202787 = true := by
  decide +kernel
def t202786 : CertTree := (.conflictDup 6 8 8 11)
theorem t202786_ok : checkTreeNode 12 85 15 [1,5,0,8,11,10,2,14,9,4,3] [] [] t202786 = true := by
  decide +kernel
def t202785 : CertTree := (.conflictDup 1 3 3 5)
theorem t202785_ok : checkTreeNode 12 85 15 [1,5,14,8,11,10,2,0,9,4,3] [] [] t202785 = true := by
  decide +kernel
def t202784 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202784_ok : checkTreeNode 12 85 15 [1,5,0,8,11,10,2,0,9,4,3] [14] [] t202784 = true := by
  decide +kernel
def t202783 : CertTree := (.conflictDup 4 7 7 10)
theorem t202783_ok : checkTreeNode 12 85 15 [1,5,0,8,14,10,2,9,13,4,3] [] [] t202783 = true := by
  decide +kernel
def t202782 : CertTree := (.conflictDup 0 3 8 11)
theorem t202782_ok : checkTreeNode 12 85 15 [1,5,14,8,0,10,2,9,13,4,3] [] [] t202782 = true := by
  decide +kernel
def t202781 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202781_ok : checkTreeNode 12 85 15 [1,5,0,8,0,10,2,9,13,4,3] [14] [] t202781 = true := by
  decide +kernel
def t202780 : CertTree := (.conflictDup 4 6 7 9)
theorem t202780_ok : checkTreeNode 12 85 15 [1,5,0,8,14,9,2,10,13,4,3] [] [] t202780 = true := by
  decide +kernel
def t202779 : CertTree := (.conflictDup 0 3 8 11)
theorem t202779_ok : checkTreeNode 12 85 15 [1,5,14,8,0,9,2,10,13,4,3] [] [] t202779 = true := by
  decide +kernel
def t202778 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202778_ok : checkTreeNode 12 85 15 [1,5,0,8,0,9,2,10,13,4,3] [14] [] t202778 = true := by
  decide +kernel
def t202777 : CertTree := (.conflictDup 3 6 7 10)
theorem t202777_ok : checkTreeNode 12 85 15 [1,5,0,8,9,11,2,10,14,4,3] [] [] t202777 = true := by
  decide +kernel
def t202776 : CertTree := (.conflictDup 2 4 4 7)
theorem t202776_ok : checkTreeNode 12 85 15 [1,5,14,8,9,11,2,10,0,4,3] [] [] t202776 = true := by
  decide +kernel
def t202775 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202775_ok : checkTreeNode 12 85 15 [1,5,0,8,9,11,2,10,0,4,3] [14] [] t202775 = true := by
  decide +kernel
def t202774 : CertTree := (.conflictDup 4 7 8 11)
theorem t202774_ok : checkTreeNode 12 85 15 [1,5,0,8,9,10,2,11,14,4,3] [] [] t202774 = true := by
  decide +kernel
def t202773 : CertTree := (.conflictDup 1 3 4 6)
theorem t202773_ok : checkTreeNode 12 85 15 [1,5,14,8,9,10,2,11,0,4,3] [] [] t202773 = true := by
  decide +kernel
def t202772 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202772_ok : checkTreeNode 12 85 15 [1,5,0,8,9,10,2,11,0,4,3] [14] [] t202772 = true := by
  decide +kernel
def t202771 : CertTree := (.advance 1 3 t208597)
theorem t202771_ok : checkTreeNode 12 85 15 [1,5,10,8,9,11,2,12,0,4,3] [] [] t202771 = true := by
  dsimp only [t202771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208597_ok]
  decide +kernel
def t189460 : CertTree := (.branch false t202793 [(2,t202794),(7,t202795)])
theorem t189460_ok : checkTreeNode 12 85 14 [1,5,0,11,8,10,2,0,9,4,3] [] [] t189460 = true := by
  dsimp only [t189460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202793_ok,t202794_ok,t202795_ok]
  decide +kernel
def t189459 : CertTree := (.conflictDup 4 7 8 11)
theorem t189459_ok : checkTreeNode 12 85 14 [1,5,0,0,8,10,2,9,13,4,3] [] [] t189459 = true := by
  decide +kernel
def t189458 : CertTree := (.conflictDup 3 5 5 8)
theorem t189458_ok : checkTreeNode 12 85 14 [1,5,0,13,8,10,2,9,0,4,3] [] [] t189458 = true := by
  decide +kernel
def t189457 : CertTree := (.conflictDup 1 3 4 6)
theorem t189457_ok : checkTreeNode 12 85 14 [1,5,13,0,8,10,2,9,0,4,3] [] [] t189457 = true := by
  decide +kernel
def t189456 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t189456_ok : checkTreeNode 12 85 14 [1,5,0,0,8,10,2,9,0,4,3] [13] [] t189456 = true := by
  decide +kernel
def t189455 : CertTree := (.conflictDup 4 6 7 9)
theorem t189455_ok : checkTreeNode 12 85 14 [1,5,0,10,8,13,2,9,12,4,3] [] [] t189455 = true := by
  decide +kernel
def t189454 : CertTree := (.conflictDup 0 3 8 11)
theorem t189454_ok : checkTreeNode 12 85 14 [1,5,13,10,8,0,2,9,12,4,3] [] [] t189454 = true := by
  decide +kernel
def t189453 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189453_ok : checkTreeNode 12 85 14 [1,5,0,10,8,0,2,9,12,4,3] [13] [] t189453 = true := by
  decide +kernel
def t189452 : CertTree := (.conflictDup 4 6 8 11)
theorem t189452_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,2,9,13,4,3] [] [] t189452 = true := by
  decide +kernel
def t189451 : CertTree := (.conflictDup 2 4 5 8)
theorem t189451_ok : checkTreeNode 12 85 14 [1,5,13,10,8,12,2,9,0,4,3] [] [] t189451 = true := by
  decide +kernel
def t189450 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189450_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,2,9,0,4,3] [13] [] t189450 = true := by
  decide +kernel
def t189449 : CertTree := (.conflictDup 4 6 8 11)
theorem t189449_ok : checkTreeNode 12 85 14 [1,5,10,0,8,12,2,9,13,4,3] [] [] t189449 = true := by
  decide +kernel
def t189448 : CertTree := (.conflictDup 2 4 5 8)
theorem t189448_ok : checkTreeNode 12 85 14 [1,5,10,13,8,12,2,9,0,4,3] [] [] t189448 = true := by
  decide +kernel
def t189447 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189447_ok : checkTreeNode 12 85 14 [1,5,10,0,8,12,2,9,0,4,3] [13] [] t189447 = true := by
  decide +kernel
def t189446 : CertTree := (.conflictDup 3 5 8 11)
theorem t189446_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,2,9,13,4,3] [] [] t189446 = true := by
  decide +kernel
def t189445 : CertTree := (.conflictDup 1 3 5 7)
theorem t189445_ok : checkTreeNode 12 85 14 [1,5,10,12,8,13,2,9,0,4,3] [] [] t189445 = true := by
  decide +kernel
def t189444 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189444_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,2,9,0,4,3] [13] [] t189444 = true := by
  decide +kernel
def t189443 : CertTree := (.conflictDup 4 6 8 10)
theorem t189443_ok : checkTreeNode 12 85 14 [1,5,0,0,8,9,2,10,13,4,3] [] [] t189443 = true := by
  decide +kernel
def t189442 : CertTree := (.conflictDup 3 5 5 8)
theorem t189442_ok : checkTreeNode 12 85 14 [1,5,0,13,8,9,2,10,0,4,3] [] [] t189442 = true := by
  decide +kernel
def t189441 : CertTree := (.conflictDup 0 3 4 7)
theorem t189441_ok : checkTreeNode 12 85 14 [1,5,13,0,8,9,2,10,0,4,3] [] [] t189441 = true := by
  decide +kernel
def t189440 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t189440_ok : checkTreeNode 12 85 14 [1,5,0,0,8,9,2,10,0,4,3] [13] [] t189440 = true := by
  decide +kernel
def t189439 : CertTree := (.conflictDup 4 6 8 10)
theorem t189439_ok : checkTreeNode 12 85 14 [1,5,0,10,8,9,2,12,13,4,3] [] [] t189439 = true := by
  decide +kernel
def t189438 : CertTree := (.conflictDup 2 4 5 8)
theorem t189438_ok : checkTreeNode 12 85 14 [1,5,13,10,8,9,2,12,0,4,3] [] [] t189438 = true := by
  decide +kernel
def t189437 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189437_ok : checkTreeNode 12 85 14 [1,5,0,10,8,9,2,12,0,4,3] [13] [] t189437 = true := by
  decide +kernel
def t189436 : CertTree := (.conflictDup 3 5 8 11)
theorem t189436_ok : checkTreeNode 12 85 14 [1,5,10,12,8,9,2,0,13,4,3] [] [] t189436 = true := by
  decide +kernel
def t189435 : CertTree := (.conflictDup 1 3 6 8)
theorem t189435_ok : checkTreeNode 12 85 14 [1,5,10,12,8,9,2,13,0,4,3] [] [] t189435 = true := by
  decide +kernel
def t189434 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t189434_ok : checkTreeNode 12 85 14 [1,5,10,12,8,9,2,0,0,4,3] [13] [] t189434 = true := by
  decide +kernel
def t189433 : CertTree := (.conflictDup 5 7 8 10)
theorem t189433_ok : checkTreeNode 12 85 14 [1,5,0,9,8,13,2,10,11,4,3] [] [] t189433 = true := by
  decide +kernel
def t189432 : CertTree := (.conflictDup 1 3 8 11)
theorem t189432_ok : checkTreeNode 12 85 14 [1,5,13,9,8,0,2,10,11,4,3] [] [] t189432 = true := by
  decide +kernel
def t189431 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189431_ok : checkTreeNode 12 85 14 [1,5,0,9,8,0,2,10,11,4,3] [13] [] t189431 = true := by
  decide +kernel
def t189430 : CertTree := (.branch false t202790 [(2,t202791),(8,t202792)])
theorem t189430_ok : checkTreeNode 12 85 14 [1,5,0,9,8,11,2,10,0,4,3] [] [] t189430 = true := by
  dsimp only [t189430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202790_ok,t202791_ok,t202792_ok]
  decide +kernel
def t189429 : CertTree := (.branch false t202787 [(2,t202788),(8,t202789)])
theorem t189429_ok : checkTreeNode 12 85 14 [1,5,0,9,8,10,2,11,0,4,3] [] [] t189429 = true := by
  dsimp only [t189429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202787_ok,t202788_ok,t202789_ok]
  decide +kernel
def t189428 : CertTree := (.conflictDup 2 4 8 11)
theorem t189428_ok : checkTreeNode 12 85 14 [1,5,9,11,8,0,2,10,13,4,3] [] [] t189428 = true := by
  decide +kernel
def t189427 : CertTree := (.conflictDup 1 4 5 8)
theorem t189427_ok : checkTreeNode 12 85 14 [1,5,9,11,8,13,2,10,0,4,3] [] [] t189427 = true := by
  decide +kernel
def t189426 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189426_ok : checkTreeNode 12 85 14 [1,5,9,11,8,0,2,10,0,4,3] [13] [] t189426 = true := by
  decide +kernel
def t189425 : CertTree := (.branch false t202784 [(2,t202785),(7,t202786)])
theorem t189425_ok : checkTreeNode 12 85 14 [1,5,0,8,11,10,2,0,9,4,3] [] [] t189425 = true := by
  dsimp only [t189425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202784_ok,t202785_ok,t202786_ok]
  decide +kernel
def t189424 : CertTree := (.branch false t202781 [(2,t202782),(4,t202783)])
theorem t189424_ok : checkTreeNode 12 85 14 [1,5,0,8,0,10,2,9,13,4,3] [] [] t189424 = true := by
  dsimp only [t189424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202781_ok,t202782_ok,t202783_ok]
  decide +kernel
def t189423 : CertTree := (.conflictDup 3 5 5 8)
theorem t189423_ok : checkTreeNode 12 85 14 [1,5,0,8,13,10,2,9,0,4,3] [] [] t189423 = true := by
  decide +kernel
def t189422 : CertTree := (.conflictDup 2 4 5 8)
theorem t189422_ok : checkTreeNode 12 85 14 [1,5,13,8,0,10,2,9,0,4,3] [] [] t189422 = true := by
  decide +kernel
def t189421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189421_ok : checkTreeNode 12 85 14 [1,5,0,8,0,10,2,9,0,4,3] [13] [] t189421 = true := by
  decide +kernel
def t189420 : CertTree := (.conflictDup 4 7 7 10)
theorem t189420_ok : checkTreeNode 12 85 14 [1,5,0,8,10,13,2,9,12,4,3] [] [] t189420 = true := by
  decide +kernel
def t189419 : CertTree := (.conflictDup 0 3 8 11)
theorem t189419_ok : checkTreeNode 12 85 14 [1,5,13,8,10,0,2,9,12,4,3] [] [] t189419 = true := by
  decide +kernel
def t189418 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189418_ok : checkTreeNode 12 85 14 [1,5,0,8,10,0,2,9,12,4,3] [13] [] t189418 = true := by
  decide +kernel
def t189417 : CertTree := (.conflictDup 4 6 7 9)
theorem t189417_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,2,9,13,4,3] [] [] t189417 = true := by
  decide +kernel
def t189416 : CertTree := (.conflictDup 1 3 3 5)
theorem t189416_ok : checkTreeNode 12 85 14 [1,5,13,8,10,12,2,9,0,4,3] [] [] t189416 = true := by
  decide +kernel
def t189415 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189415_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,2,9,0,4,3] [13] [] t189415 = true := by
  decide +kernel
def t189414 : CertTree := (.conflictDup 3 5 8 11)
theorem t189414_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,2,9,13,4,3] [] [] t189414 = true := by
  decide +kernel
def t189413 : CertTree := (.conflictDup 0 4 5 8)
theorem t189413_ok : checkTreeNode 12 85 14 [1,5,10,8,12,13,2,9,0,4,3] [] [] t189413 = true := by
  decide +kernel
def t189412 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189412_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,2,9,0,4,3] [13] [] t189412 = true := by
  decide +kernel
def t189411 : CertTree := (.conflictDup 4 7 7 9)
theorem t189411_ok : checkTreeNode 12 85 14 [1,5,0,8,12,9,2,13,10,4,3] [] [] t189411 = true := by
  decide +kernel
def t189410 : CertTree := (.conflictDup 2 4 4 6)
theorem t189410_ok : checkTreeNode 12 85 14 [1,5,13,8,12,9,2,0,10,4,3] [] [] t189410 = true := by
  decide +kernel
def t189409 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189409_ok : checkTreeNode 12 85 14 [1,5,0,8,12,9,2,0,10,4,3] [13] [] t189409 = true := by
  decide +kernel
def t189408 : CertTree := (.branch false t202778 [(2,t202779),(4,t202780)])
theorem t189408_ok : checkTreeNode 12 85 14 [1,5,0,8,0,9,2,10,13,4,3] [] [] t189408 = true := by
  dsimp only [t189408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202778_ok,t202779_ok,t202780_ok]
  decide +kernel
def t189407 : CertTree := (.conflictDup 3 5 5 8)
theorem t189407_ok : checkTreeNode 12 85 14 [1,5,0,8,13,9,2,10,0,4,3] [] [] t189407 = true := by
  decide +kernel
def t189406 : CertTree := (.conflictDup 2 4 5 8)
theorem t189406_ok : checkTreeNode 12 85 14 [1,5,13,8,0,9,2,10,0,4,3] [] [] t189406 = true := by
  decide +kernel
def t189405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189405_ok : checkTreeNode 12 85 14 [1,5,0,8,0,9,2,10,0,4,3] [13] [] t189405 = true := by
  decide +kernel
def t189404 : CertTree := (.conflictDup 3 7 7 10)
theorem t189404_ok : checkTreeNode 12 85 14 [1,5,0,8,10,9,2,12,13,4,3] [] [] t189404 = true := by
  decide +kernel
def t189403 : CertTree := (.conflictDup 2 4 4 7)
theorem t189403_ok : checkTreeNode 12 85 14 [1,5,13,8,10,9,2,12,0,4,3] [] [] t189403 = true := by
  decide +kernel
def t189402 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189402_ok : checkTreeNode 12 85 14 [1,5,0,8,10,9,2,12,0,4,3] [13] [] t189402 = true := by
  decide +kernel
def t189401 : CertTree := (.conflictDup 5 7 8 10)
theorem t189401_ok : checkTreeNode 12 85 14 [1,5,0,8,9,13,2,10,11,4,3] [] [] t189401 = true := by
  decide +kernel
def t189400 : CertTree := (.conflictDup 1 3 8 11)
theorem t189400_ok : checkTreeNode 12 85 14 [1,5,13,8,9,0,2,10,11,4,3] [] [] t189400 = true := by
  decide +kernel
def t189399 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189399_ok : checkTreeNode 12 85 14 [1,5,0,8,9,0,2,10,11,4,3] [13] [] t189399 = true := by
  decide +kernel
def t189398 : CertTree := (.branch false t202775 [(2,t202776),(8,t202777)])
theorem t189398_ok : checkTreeNode 12 85 14 [1,5,0,8,9,11,2,10,0,4,3] [] [] t189398 = true := by
  dsimp only [t189398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202775_ok,t202776_ok,t202777_ok]
  decide +kernel
def t189397 : CertTree := (.conflictDup 6 8 8 10)
theorem t189397_ok : checkTreeNode 12 85 14 [1,5,0,8,9,10,2,13,11,4,3] [] [] t189397 = true := by
  decide +kernel
def t189396 : CertTree := (.conflictDup 1 3 8 11)
theorem t189396_ok : checkTreeNode 12 85 14 [1,5,13,8,9,10,2,0,11,4,3] [] [] t189396 = true := by
  decide +kernel
def t189395 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189395_ok : checkTreeNode 12 85 14 [1,5,0,8,9,10,2,0,11,4,3] [13] [] t189395 = true := by
  decide +kernel
def t189394 : CertTree := (.branch false t202772 [(2,t202773),(8,t202774)])
theorem t189394_ok : checkTreeNode 12 85 14 [1,5,0,8,9,10,2,11,0,4,3] [] [] t189394 = true := by
  dsimp only [t189394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202772_ok,t202773_ok,t202774_ok]
  decide +kernel
def t189393 : CertTree := (.advance 6 8 t202771)
theorem t189393_ok : checkTreeNode 12 85 14 [1,5,10,8,9,11,2,12,0,4,3] [] [] t189393 = true := by
  dsimp only [t189393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202771_ok]
  decide +kernel
def t189392 : CertTree := (.conflictDup 2 4 8 10)
theorem t189392_ok : checkTreeNode 12 85 14 [1,5,9,8,11,0,2,10,13,4,3] [] [] t189392 = true := by
  decide +kernel
def t189391 : CertTree := (.conflictDup 0 3 5 7)
theorem t189391_ok : checkTreeNode 12 85 14 [1,5,9,8,11,13,2,10,0,4,3] [] [] t189391 = true := by
  decide +kernel
def t189390 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189390_ok : checkTreeNode 12 85 14 [1,5,9,8,11,0,2,10,0,4,3] [13] [] t189390 = true := by
  decide +kernel
def t163032 : CertTree := (.advance 8 10 t189460)
theorem t163032_ok : checkTreeNode 12 85 13 [1,5,0,11,8,10,2,0,9,4,3] [] [] t163032 = true := by
  dsimp only [t163032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189460_ok]
  decide +kernel
def t163031 : CertTree := (.branch false t189456 [(2,t189457),(3,t189458),(8,t189459)])
theorem t163031_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,2,9,0,4,3] [] [] t163031 = true := by
  dsimp only [t163031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189456_ok,t189457_ok,t189458_ok,t189459_ok]
  decide +kernel
def t163030 : CertTree := (.branch false t189453 [(2,t189454),(5,t189455)])
theorem t163030_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,2,9,12,4,3] [] [] t163030 = true := by
  dsimp only [t163030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189453_ok,t189454_ok,t189455_ok]
  decide +kernel
def t163029 : CertTree := (.branch false t189450 [(2,t189451),(8,t189452)])
theorem t163029_ok : checkTreeNode 12 85 13 [1,5,0,10,8,12,2,9,0,4,3] [] [] t163029 = true := by
  dsimp only [t163029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189450_ok,t189451_ok,t189452_ok]
  decide +kernel
def t163028 : CertTree := (.conflictDup 0 3 3 5)
theorem t163028_ok : checkTreeNode 12 85 13 [1,5,12,10,8,0,2,9,0,4,3] [] [] t163028 = true := by
  decide +kernel
def t163027 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163027_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,2,9,0,4,3] [12] [] t163027 = true := by
  decide +kernel
def t163026 : CertTree := (.conflictDup 0 3 8 10)
theorem t163026_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,2,9,12,4,3] [] [] t163026 = true := by
  decide +kernel
def t163025 : CertTree := (.branch false t189447 [(3,t189448),(8,t189449)])
theorem t163025_ok : checkTreeNode 12 85 13 [1,5,10,0,8,12,2,9,0,4,3] [] [] t163025 = true := by
  dsimp only [t163025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189447_ok,t189448_ok,t189449_ok]
  decide +kernel
def t163024 : CertTree := (.branch false t189444 [(5,t189445),(8,t189446)])
theorem t163024_ok : checkTreeNode 12 85 13 [1,5,10,12,8,0,2,9,0,4,3] [] [] t163024 = true := by
  dsimp only [t163024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189444_ok,t189445_ok,t189446_ok]
  decide +kernel
def t163023 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163023_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,2,9,0,4,3] [12] [] t163023 = true := by
  decide +kernel
def t163022 : CertTree := (.branch false t189440 [(2,t189441),(3,t189442),(8,t189443)])
theorem t163022_ok : checkTreeNode 12 85 13 [1,5,0,0,8,9,2,10,0,4,3] [] [] t163022 = true := by
  dsimp only [t163022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189440_ok,t189441_ok,t189442_ok,t189443_ok]
  decide +kernel
def t163021 : CertTree := (.conflictDup 4 7 8 11)
theorem t163021_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,2,0,12,4,3] [] [] t163021 = true := by
  decide +kernel
def t163020 : CertTree := (.branch false t189437 [(2,t189438),(8,t189439)])
theorem t163020_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,2,12,0,4,3] [] [] t163020 = true := by
  dsimp only [t163020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189437_ok,t189438_ok,t189439_ok]
  decide +kernel
def t163019 : CertTree := (.conflictDup 1 3 4 6)
theorem t163019_ok : checkTreeNode 12 85 13 [1,5,12,10,8,9,2,0,0,4,3] [] [] t163019 = true := by
  decide +kernel
def t163018 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t163018_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,2,0,0,4,3] [12] [] t163018 = true := by
  decide +kernel
def t163017 : CertTree := (.conflictDup 4 7 8 11)
theorem t163017_ok : checkTreeNode 12 85 13 [1,5,10,0,8,9,2,0,12,4,3] [] [] t163017 = true := by
  decide +kernel
def t163016 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t163016_ok : checkTreeNode 12 85 13 [1,5,10,0,8,9,2,12,0,4,3] [] [] t163016 = true := by
  decide +kernel
def t163015 : CertTree := (.branch false t189434 [(7,t189435),(8,t189436)])
theorem t163015_ok : checkTreeNode 12 85 13 [1,5,10,12,8,9,2,0,0,4,3] [] [] t163015 = true := by
  dsimp only [t163015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189434_ok,t189435_ok,t189436_ok]
  decide +kernel
def t163014 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t163014_ok : checkTreeNode 12 85 13 [1,5,10,0,8,9,2,0,0,4,3] [12] [] t163014 = true := by
  decide +kernel
def t163013 : CertTree := (.branch false t189431 [(2,t189432),(5,t189433)])
theorem t163013_ok : checkTreeNode 12 85 13 [1,5,0,9,8,0,2,10,11,4,3] [] [] t163013 = true := by
  dsimp only [t163013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189431_ok,t189432_ok,t189433_ok]
  decide +kernel
def t163012 : CertTree := (.advance 5 7 t189430)
theorem t163012_ok : checkTreeNode 12 85 13 [1,5,0,9,8,11,2,10,0,4,3] [] [] t163012 = true := by
  dsimp only [t163012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189430_ok]
  decide +kernel
def t163011 : CertTree := (.advance 6 8 t189429)
theorem t163011_ok : checkTreeNode 12 85 13 [1,5,0,9,8,10,2,11,0,4,3] [] [] t163011 = true := by
  dsimp only [t163011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189429_ok]
  decide +kernel
def t163010 : CertTree := (.conflictDup 2 4 8 11)
theorem t163010_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,2,11,12,4,3] [] [] t163010 = true := by
  decide +kernel
def t163009 : CertTree := (.conflictDup 0 4 5 8)
theorem t163009_ok : checkTreeNode 12 85 13 [1,5,10,9,8,12,2,11,0,4,3] [] [] t163009 = true := by
  decide +kernel
def t163008 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163008_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,2,11,0,4,3] [12] [] t163008 = true := by
  decide +kernel
def t163007 : CertTree := (.branch false t189426 [(5,t189427),(8,t189428)])
theorem t163007_ok : checkTreeNode 12 85 13 [1,5,9,11,8,0,2,10,0,4,3] [] [] t163007 = true := by
  dsimp only [t163007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189426_ok,t189427_ok,t189428_ok]
  decide +kernel
def t163006 : CertTree := (.conflictDup 2 4 8 11)
theorem t163006_ok : checkTreeNode 12 85 13 [1,5,9,10,8,0,2,11,12,4,3] [] [] t163006 = true := by
  decide +kernel
def t163005 : CertTree := (.conflictDup 0 4 5 8)
theorem t163005_ok : checkTreeNode 12 85 13 [1,5,9,10,8,12,2,11,0,4,3] [] [] t163005 = true := by
  decide +kernel
def t163004 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163004_ok : checkTreeNode 12 85 13 [1,5,9,10,8,0,2,11,0,4,3] [12] [] t163004 = true := by
  decide +kernel
def t163003 : CertTree := (.advance 8 10 t189425)
theorem t163003_ok : checkTreeNode 12 85 13 [1,5,0,8,11,10,2,0,9,4,3] [] [] t163003 = true := by
  dsimp only [t163003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189425_ok]
  decide +kernel
def t163002 : CertTree := (.branch false t189421 [(2,t189422),(4,t189423),(8,t189424)])
theorem t163002_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,2,9,0,4,3] [] [] t163002 = true := by
  dsimp only [t163002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189421_ok,t189422_ok,t189423_ok,t189424_ok]
  decide +kernel
def t163001 : CertTree := (.branch false t189418 [(2,t189419),(5,t189420)])
theorem t163001_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,2,9,12,4,3] [] [] t163001 = true := by
  dsimp only [t163001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189418_ok,t189419_ok,t189420_ok]
  decide +kernel
def t163000 : CertTree := (.branch false t189415 [(2,t189416),(8,t189417)])
theorem t163000_ok : checkTreeNode 12 85 13 [1,5,0,8,10,12,2,9,0,4,3] [] [] t163000 = true := by
  dsimp only [t163000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189415_ok,t189416_ok,t189417_ok]
  decide +kernel
def t162999 : CertTree := (.conflictDup 0 3 3 5)
theorem t162999_ok : checkTreeNode 12 85 13 [1,5,12,8,10,0,2,9,0,4,3] [] [] t162999 = true := by
  decide +kernel
def t162998 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162998_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,2,9,0,4,3] [12] [] t162998 = true := by
  decide +kernel
def t162997 : CertTree := (.conflictDup 0 3 8 10)
theorem t162997_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,2,9,12,4,3] [] [] t162997 = true := by
  decide +kernel
def t162996 : CertTree := (.conflictDup 1 4 5 8)
theorem t162996_ok : checkTreeNode 12 85 13 [1,5,10,8,0,12,2,9,0,4,3] [] [] t162996 = true := by
  decide +kernel
def t162995 : CertTree := (.branch false t189412 [(5,t189413),(8,t189414)])
theorem t162995_ok : checkTreeNode 12 85 13 [1,5,10,8,12,0,2,9,0,4,3] [] [] t162995 = true := by
  dsimp only [t162995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189412_ok,t189413_ok,t189414_ok]
  decide +kernel
def t162994 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t162994_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,2,9,0,4,3] [12] [] t162994 = true := by
  decide +kernel
def t162993 : CertTree := (.conflictDup 6 8 8 10)
theorem t162993_ok : checkTreeNode 12 85 13 [1,5,0,8,0,9,2,12,10,4,3] [] [] t162993 = true := by
  decide +kernel
def t162992 : CertTree := (.branch false t189409 [(2,t189410),(7,t189411)])
theorem t162992_ok : checkTreeNode 12 85 13 [1,5,0,8,12,9,2,0,10,4,3] [] [] t162992 = true := by
  dsimp only [t162992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189409_ok,t189410_ok,t189411_ok]
  decide +kernel
def t162991 : CertTree := (.conflictDup 1 3 8 11)
theorem t162991_ok : checkTreeNode 12 85 13 [1,5,12,8,0,9,2,0,10,4,3] [] [] t162991 = true := by
  decide +kernel
def t162990 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162990_ok : checkTreeNode 12 85 13 [1,5,0,8,0,9,2,0,10,4,3] [12] [] t162990 = true := by
  decide +kernel
def t162989 : CertTree := (.branch false t189405 [(2,t189406),(4,t189407),(8,t189408)])
theorem t162989_ok : checkTreeNode 12 85 13 [1,5,0,8,0,9,2,10,0,4,3] [] [] t162989 = true := by
  dsimp only [t162989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189405_ok,t189406_ok,t189407_ok,t189408_ok]
  decide +kernel
def t162988 : CertTree := (.conflictDup 4 6 8 11)
theorem t162988_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,2,0,12,4,3] [] [] t162988 = true := by
  decide +kernel
def t162987 : CertTree := (.branch false t189402 [(2,t189403),(8,t189404)])
theorem t162987_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,2,12,0,4,3] [] [] t162987 = true := by
  dsimp only [t162987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189402_ok,t189403_ok,t189404_ok]
  decide +kernel
def t162986 : CertTree := (.conflictDup 0 3 3 5)
theorem t162986_ok : checkTreeNode 12 85 13 [1,5,12,8,10,9,2,0,0,4,3] [] [] t162986 = true := by
  decide +kernel
def t162985 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162985_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,2,0,0,4,3] [12] [] t162985 = true := by
  decide +kernel
def t162984 : CertTree := (.conflictDup 0 3 8 10)
theorem t162984_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,2,0,12,4,3] [] [] t162984 = true := by
  decide +kernel
def t162983 : CertTree := (.conflictDup 1 4 5 8)
theorem t162983_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,2,12,0,4,3] [] [] t162983 = true := by
  decide +kernel
def t162982 : CertTree := (.conflictDup 1 4 4 7)
theorem t162982_ok : checkTreeNode 12 85 13 [1,5,10,8,12,9,2,0,0,4,3] [] [] t162982 = true := by
  decide +kernel
def t162981 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162981_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,2,0,0,4,3] [12] [] t162981 = true := by
  decide +kernel
def t162980 : CertTree := (.branch false t189399 [(2,t189400),(5,t189401)])
theorem t162980_ok : checkTreeNode 12 85 13 [1,5,0,8,9,0,2,10,11,4,3] [] [] t162980 = true := by
  dsimp only [t162980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189399_ok,t189400_ok,t189401_ok]
  decide +kernel
def t162979 : CertTree := (.advance 5 7 t189398)
theorem t162979_ok : checkTreeNode 12 85 13 [1,5,0,8,9,11,2,10,0,4,3] [] [] t162979 = true := by
  dsimp only [t162979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189398_ok]
  decide +kernel
def t162978 : CertTree := (.branch false t189395 [(2,t189396),(7,t189397)])
theorem t162978_ok : checkTreeNode 12 85 13 [1,5,0,8,9,10,2,0,11,4,3] [] [] t162978 = true := by
  dsimp only [t162978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189395_ok,t189396_ok,t189397_ok]
  decide +kernel
def t162977 : CertTree := (.advance 6 8 t189394)
theorem t162977_ok : checkTreeNode 12 85 13 [1,5,0,8,9,10,2,11,0,4,3] [] [] t162977 = true := by
  dsimp only [t162977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189394_ok]
  decide +kernel
def t162976 : CertTree := (.conflictDup 0 3 8 10)
theorem t162976_ok : checkTreeNode 12 85 13 [1,5,10,8,9,0,2,11,12,4,3] [] [] t162976 = true := by
  decide +kernel
def t162975 : CertTree := (.conflictDup 1 4 4 7)
theorem t162975_ok : checkTreeNode 12 85 13 [1,5,10,8,9,12,2,11,0,4,3] [] [] t162975 = true := by
  decide +kernel
def t162974 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t162974_ok : checkTreeNode 12 85 13 [1,5,10,8,9,0,2,11,0,4,3] [12] [] t162974 = true := by
  decide +kernel
def t162973 : CertTree := (.conflictDup 0 3 8 10)
theorem t162973_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,2,0,12,4,3] [] [] t162973 = true := by
  decide +kernel
def t162972 : CertTree := (.advance 5 7 t189393)
theorem t162972_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,2,12,0,4,3] [] [] t162972 = true := by
  dsimp only [t162972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189393_ok]
  decide +kernel
def t162971 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t162971_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,2,0,0,4,3] [12] [] t162971 = true := by
  decide +kernel
def t162970 : CertTree := (.branch false t189390 [(5,t189391),(8,t189392)])
theorem t162970_ok : checkTreeNode 12 85 13 [1,5,9,8,11,0,2,10,0,4,3] [] [] t162970 = true := by
  dsimp only [t162970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189390_ok,t189391_ok,t189392_ok]
  decide +kernel
def t162969 : CertTree := (.conflictDup 2 5 7 10)
theorem t162969_ok : checkTreeNode 12 85 13 [1,5,9,8,10,0,2,11,12,4,3] [] [] t162969 = true := by
  decide +kernel
def t162968 : CertTree := (.conflictDup 1 3 5 7)
theorem t162968_ok : checkTreeNode 12 85 13 [1,5,9,8,10,12,2,11,0,4,3] [] [] t162968 = true := by
  decide +kernel
def t162967 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t162967_ok : checkTreeNode 12 85 13 [1,5,9,8,10,0,2,11,0,4,3] [12] [] t162967 = true := by
  decide +kernel
def t125155 : CertTree := (.conflictDup 6 8 8 10)
theorem t125155_ok : checkTreeNode 12 85 12 [1,5,0,0,8,10,2,11,9,4,3] [] [] t125155 = true := by
  decide +kernel
def t125154 : CertTree := (.advance 5 7 t163032)
theorem t125154_ok : checkTreeNode 12 85 12 [1,5,0,11,8,10,2,0,9,4,3] [] [] t125154 = true := by
  dsimp only [t125154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163032_ok]
  decide +kernel
def t125153 : CertTree := (.conflictDup 1 3 8 11)
theorem t125153_ok : checkTreeNode 12 85 12 [1,5,11,0,8,10,2,0,9,4,3] [] [] t125153 = true := by
  decide +kernel
def t125152 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t125152_ok : checkTreeNode 12 85 12 [1,5,0,0,8,10,2,0,9,4,3] [11] [] t125152 = true := by
  decide +kernel
def t125151 : CertTree := (.conflictDup 6 8 8 10)
theorem t125151_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,2,11,9,4,3] [] [] t125151 = true := by
  decide +kernel
def t125150 : CertTree := (.conflictDup 5 7 8 10)
theorem t125150_ok : checkTreeNode 12 85 12 [1,5,0,10,8,11,2,0,9,4,3] [] [] t125150 = true := by
  decide +kernel
def t125149 : CertTree := (.conflictDup 1 3 8 11)
theorem t125149_ok : checkTreeNode 12 85 12 [1,5,11,10,8,0,2,0,9,4,3] [] [] t125149 = true := by
  decide +kernel
def t125148 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t125148_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,2,0,9,4,3] [11] [] t125148 = true := by
  decide +kernel
def t125147 : CertTree := (.advance 5 7 t163031)
theorem t125147_ok : checkTreeNode 12 85 12 [1,5,0,0,8,10,2,9,0,4,3] [] [] t125147 = true := by
  dsimp only [t125147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163031_ok]
  decide +kernel
def t125146 : CertTree := (.branch false t163027 [(2,t163028),(5,t163029),(8,t163030)])
theorem t125146_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,2,9,0,4,3] [] [] t125146 = true := by
  dsimp only [t125146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163027_ok,t163028_ok,t163029_ok,t163030_ok]
  decide +kernel
def t125145 : CertTree := (.branch false t163023 [(3,t163024),(5,t163025),(8,t163026)])
theorem t125145_ok : checkTreeNode 12 85 12 [1,5,10,0,8,0,2,9,0,4,3] [] [] t125145 = true := by
  dsimp only [t125145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163023_ok,t163024_ok,t163025_ok,t163026_ok]
  decide +kernel
def t125144 : CertTree := (.advance 6 8 t163022)
theorem t125144_ok : checkTreeNode 12 85 12 [1,5,0,0,8,9,2,10,0,4,3] [] [] t125144 = true := by
  dsimp only [t125144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163022_ok]
  decide +kernel
def t125143 : CertTree := (.branch false t163018 [(2,t163019),(7,t163020),(8,t163021)])
theorem t125143_ok : checkTreeNode 12 85 12 [1,5,0,10,8,9,2,0,0,4,3] [] [] t125143 = true := by
  dsimp only [t125143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163018_ok,t163019_ok,t163020_ok,t163021_ok]
  decide +kernel
def t125142 : CertTree := (.branch false t163014 [(3,t163015),(7,t163016),(8,t163017)])
theorem t125142_ok : checkTreeNode 12 85 12 [1,5,10,0,8,9,2,0,0,4,3] [] [] t125142 = true := by
  dsimp only [t125142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163014_ok,t163015_ok,t163016_ok,t163017_ok]
  decide +kernel
def t125141 : CertTree := (.advance 6 8 t163013)
theorem t125141_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,2,10,11,4,3] [] [] t125141 = true := by
  dsimp only [t125141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163013_ok]
  decide +kernel
def t125140 : CertTree := (.advance 6 8 t163012)
theorem t125140_ok : checkTreeNode 12 85 12 [1,5,0,9,8,11,2,10,0,4,3] [] [] t125140 = true := by
  dsimp only [t125140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163012_ok]
  decide +kernel
def t125139 : CertTree := (.conflictDup 0 3 3 5)
theorem t125139_ok : checkTreeNode 12 85 12 [1,5,11,9,8,0,2,10,0,4,3] [] [] t125139 = true := by
  decide +kernel
def t125138 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t125138_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,2,10,0,4,3] [11] [] t125138 = true := by
  decide +kernel
def t125137 : CertTree := (.conflictDup 4 6 8 11)
theorem t125137_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,2,0,11,4,3] [] [] t125137 = true := by
  decide +kernel
def t125136 : CertTree := (.advance 5 7 t163011)
theorem t125136_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,2,11,0,4,3] [] [] t125136 = true := by
  dsimp only [t125136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163011_ok]
  decide +kernel
def t125135 : CertTree := (.conflictDup 2 4 4 7)
theorem t125135_ok : checkTreeNode 12 85 12 [1,5,11,9,8,10,2,0,0,4,3] [] [] t125135 = true := by
  decide +kernel
def t125134 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t125134_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,2,0,0,4,3] [11] [] t125134 = true := by
  decide +kernel
def t125133 : CertTree := (.conflictDup 1 3 8 10)
theorem t125133_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,2,0,11,4,3] [] [] t125133 = true := by
  decide +kernel
def t125132 : CertTree := (.branch false t163008 [(5,t163009),(8,t163010)])
theorem t125132_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,2,11,0,4,3] [] [] t125132 = true := by
  dsimp only [t125132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163008_ok,t163009_ok,t163010_ok]
  decide +kernel
def t125131 : CertTree := (.conflictDup 2 4 4 6)
theorem t125131_ok : checkTreeNode 12 85 12 [1,5,10,9,8,11,2,0,0,4,3] [] [] t125131 = true := by
  decide +kernel
def t125130 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t125130_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,2,0,0,4,3] [11] [] t125130 = true := by
  decide +kernel
def t125129 : CertTree := (.conflictDup 0 3 8 10)
theorem t125129_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,2,10,11,4,3] [] [] t125129 = true := by
  decide +kernel
def t125128 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t125128_ok : checkTreeNode 12 85 12 [1,5,9,0,8,11,2,10,0,4,3] [] [] t125128 = true := by
  decide +kernel
def t125127 : CertTree := (.advance 6 8 t163007)
theorem t125127_ok : checkTreeNode 12 85 12 [1,5,9,11,8,0,2,10,0,4,3] [] [] t125127 = true := by
  dsimp only [t125127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163007_ok]
  decide +kernel
def t125126 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125126_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,2,10,0,4,3] [11] [] t125126 = true := by
  decide +kernel
def t125125 : CertTree := (.conflictDup 4 6 8 11)
theorem t125125_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,2,0,11,4,3] [] [] t125125 = true := by
  decide +kernel
def t125124 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t125124_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,2,11,0,4,3] [] [] t125124 = true := by
  decide +kernel
def t125123 : CertTree := (.conflictDup 2 4 4 7)
theorem t125123_ok : checkTreeNode 12 85 12 [1,5,9,11,8,10,2,0,0,4,3] [] [] t125123 = true := by
  decide +kernel
def t125122 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t125122_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,2,0,0,4,3] [11] [] t125122 = true := by
  decide +kernel
def t125121 : CertTree := (.conflictDup 3 5 8 11)
theorem t125121_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,2,0,11,4,3] [] [] t125121 = true := by
  decide +kernel
def t125120 : CertTree := (.branch false t163004 [(5,t163005),(8,t163006)])
theorem t125120_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,2,11,0,4,3] [] [] t125120 = true := by
  dsimp only [t125120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163004_ok,t163005_ok,t163006_ok]
  decide +kernel
def t125119 : CertTree := (.conflictDup 2 4 4 6)
theorem t125119_ok : checkTreeNode 12 85 12 [1,5,9,10,8,11,2,0,0,4,3] [] [] t125119 = true := by
  decide +kernel
def t125118 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t125118_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,2,0,0,4,3] [11] [] t125118 = true := by
  decide +kernel
def t125117 : CertTree := (.conflictDup 6 8 8 10)
theorem t125117_ok : checkTreeNode 12 85 12 [1,5,0,8,0,10,2,11,9,4,3] [] [] t125117 = true := by
  decide +kernel
def t125116 : CertTree := (.advance 5 7 t163003)
theorem t125116_ok : checkTreeNode 12 85 12 [1,5,0,8,11,10,2,0,9,4,3] [] [] t125116 = true := by
  dsimp only [t125116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163003_ok]
  decide +kernel
def t125115 : CertTree := (.conflictDup 1 3 8 11)
theorem t125115_ok : checkTreeNode 12 85 12 [1,5,11,8,0,10,2,0,9,4,3] [] [] t125115 = true := by
  decide +kernel
def t125114 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t125114_ok : checkTreeNode 12 85 12 [1,5,0,8,0,10,2,0,9,4,3] [11] [] t125114 = true := by
  decide +kernel
def t125113 : CertTree := (.conflictDup 6 8 8 10)
theorem t125113_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,2,11,9,4,3] [] [] t125113 = true := by
  decide +kernel
def t125112 : CertTree := (.conflictDup 5 7 8 10)
theorem t125112_ok : checkTreeNode 12 85 12 [1,5,0,8,10,11,2,0,9,4,3] [] [] t125112 = true := by
  decide +kernel
def t125111 : CertTree := (.conflictDup 1 3 8 11)
theorem t125111_ok : checkTreeNode 12 85 12 [1,5,11,8,10,0,2,0,9,4,3] [] [] t125111 = true := by
  decide +kernel
def t125110 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t125110_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,2,0,9,4,3] [11] [] t125110 = true := by
  decide +kernel
def t125109 : CertTree := (.advance 5 7 t163002)
theorem t125109_ok : checkTreeNode 12 85 12 [1,5,0,8,0,10,2,9,0,4,3] [] [] t125109 = true := by
  dsimp only [t125109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163002_ok]
  decide +kernel
def t125108 : CertTree := (.branch false t162998 [(2,t162999),(5,t163000),(8,t163001)])
theorem t125108_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,2,9,0,4,3] [] [] t125108 = true := by
  dsimp only [t125108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162998_ok,t162999_ok,t163000_ok,t163001_ok]
  decide +kernel
def t125107 : CertTree := (.branch false t162994 [(4,t162995),(5,t162996),(8,t162997)])
theorem t125107_ok : checkTreeNode 12 85 12 [1,5,10,8,0,0,2,9,0,4,3] [] [] t125107 = true := by
  dsimp only [t125107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162994_ok,t162995_ok,t162996_ok,t162997_ok]
  decide +kernel
def t125106 : CertTree := (.branch false t162990 [(2,t162991),(4,t162992),(7,t162993)])
theorem t125106_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,2,0,10,4,3] [] [] t125106 = true := by
  dsimp only [t125106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162990_ok,t162991_ok,t162992_ok,t162993_ok]
  decide +kernel
def t125105 : CertTree := (.advance 6 8 t162989)
theorem t125105_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,2,10,0,4,3] [] [] t125105 = true := by
  dsimp only [t125105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162989_ok]
  decide +kernel
def t125104 : CertTree := (.branch false t162985 [(2,t162986),(7,t162987),(8,t162988)])
theorem t125104_ok : checkTreeNode 12 85 12 [1,5,0,8,10,9,2,0,0,4,3] [] [] t125104 = true := by
  dsimp only [t125104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162985_ok,t162986_ok,t162987_ok,t162988_ok]
  decide +kernel
def t125103 : CertTree := (.branch false t162981 [(4,t162982),(7,t162983),(8,t162984)])
theorem t125103_ok : checkTreeNode 12 85 12 [1,5,10,8,0,9,2,0,0,4,3] [] [] t125103 = true := by
  dsimp only [t125103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162981_ok,t162982_ok,t162983_ok,t162984_ok]
  decide +kernel
def t125102 : CertTree := (.advance 6 8 t162980)
theorem t125102_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,2,10,11,4,3] [] [] t125102 = true := by
  dsimp only [t125102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162980_ok]
  decide +kernel
def t125101 : CertTree := (.advance 6 8 t162979)
theorem t125101_ok : checkTreeNode 12 85 12 [1,5,0,8,9,11,2,10,0,4,3] [] [] t125101 = true := by
  dsimp only [t125101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162979_ok]
  decide +kernel
def t125100 : CertTree := (.conflictDup 0 3 3 5)
theorem t125100_ok : checkTreeNode 12 85 12 [1,5,11,8,9,0,2,10,0,4,3] [] [] t125100 = true := by
  decide +kernel
def t125099 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t125099_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,2,10,0,4,3] [11] [] t125099 = true := by
  decide +kernel
def t125098 : CertTree := (.advance 5 7 t162978)
theorem t125098_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,2,0,11,4,3] [] [] t125098 = true := by
  dsimp only [t125098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162978_ok]
  decide +kernel
def t125097 : CertTree := (.advance 5 7 t162977)
theorem t125097_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,2,11,0,4,3] [] [] t125097 = true := by
  dsimp only [t125097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162977_ok]
  decide +kernel
def t125096 : CertTree := (.conflictDup 2 4 4 6)
theorem t125096_ok : checkTreeNode 12 85 12 [1,5,11,8,9,10,2,0,0,4,3] [] [] t125096 = true := by
  decide +kernel
def t125095 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t125095_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,2,0,0,4,3] [11] [] t125095 = true := by
  decide +kernel
def t125094 : CertTree := (.conflictDup 2 4 8 11)
theorem t125094_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,2,0,11,4,3] [] [] t125094 = true := by
  decide +kernel
def t125093 : CertTree := (.branch false t162974 [(5,t162975),(8,t162976)])
theorem t125093_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,2,11,0,4,3] [] [] t125093 = true := by
  dsimp only [t125093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162974_ok,t162975_ok,t162976_ok]
  decide +kernel
def t125092 : CertTree := (.branch false t162971 [(7,t162972),(8,t162973)])
theorem t125092_ok : checkTreeNode 12 85 12 [1,5,10,8,9,11,2,0,0,4,3] [] [] t125092 = true := by
  dsimp only [t125092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162971_ok,t162972_ok,t162973_ok]
  decide +kernel
def t125091 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t125091_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,2,0,0,4,3] [11] [] t125091 = true := by
  decide +kernel
def t125090 : CertTree := (.conflictDup 0 3 8 10)
theorem t125090_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,2,10,11,4,3] [] [] t125090 = true := by
  decide +kernel
def t125089 : CertTree := (.conflictDup 0 4 5 8)
theorem t125089_ok : checkTreeNode 12 85 12 [1,5,9,8,0,11,2,10,0,4,3] [] [] t125089 = true := by
  decide +kernel
def t125088 : CertTree := (.advance 6 8 t162970)
theorem t125088_ok : checkTreeNode 12 85 12 [1,5,9,8,11,0,2,10,0,4,3] [] [] t125088 = true := by
  dsimp only [t125088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162970_ok]
  decide +kernel
def t125087 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t125087_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,2,10,0,4,3] [11] [] t125087 = true := by
  decide +kernel
def t125086 : CertTree := (.conflictDup 0 3 8 10)
theorem t125086_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,2,0,11,4,3] [] [] t125086 = true := by
  decide +kernel
def t125085 : CertTree := (.conflictDup 0 4 5 8)
theorem t125085_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,2,11,0,4,3] [] [] t125085 = true := by
  decide +kernel
def t125084 : CertTree := (.conflictDup 0 4 4 7)
theorem t125084_ok : checkTreeNode 12 85 12 [1,5,9,8,11,10,2,0,0,4,3] [] [] t125084 = true := by
  decide +kernel
def t125083 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t125083_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,2,0,0,4,3] [11] [] t125083 = true := by
  decide +kernel
def t125082 : CertTree := (.conflictDup 3 5 8 11)
theorem t125082_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,2,0,11,4,3] [] [] t125082 = true := by
  decide +kernel
def t125081 : CertTree := (.branch false t162967 [(5,t162968),(8,t162969)])
theorem t125081_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,2,11,0,4,3] [] [] t125081 = true := by
  dsimp only [t125081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162967_ok,t162968_ok,t162969_ok]
  decide +kernel
def t125080 : CertTree := (.conflictDup 0 4 4 7)
theorem t125080_ok : checkTreeNode 12 85 12 [1,5,9,8,10,11,2,0,0,4,3] [] [] t125080 = true := by
  decide +kernel
def t125079 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t125079_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,2,0,0,4,3] [11] [] t125079 = true := by
  decide +kernel
def t88248 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t88248_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,2,10,9,4,3] [] [] t88248 = true := by
  decide +kernel
def t88247 : CertTree := (.branch false t125152 [(2,t125153),(3,t125154),(7,t125155)])
theorem t88247_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,2,0,9,4,3] [] [] t88247 = true := by
  dsimp only [t88247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125152_ok,t125153_ok,t125154_ok,t125155_ok]
  decide +kernel
def t88246 : CertTree := (.branch false t125148 [(2,t125149),(5,t125150),(7,t125151)])
theorem t88246_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,2,0,9,4,3] [] [] t88246 = true := by
  dsimp only [t88246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125148_ok,t125149_ok,t125150_ok,t125151_ok]
  decide +kernel
def t88245 : CertTree := (.conflictDup 0 3 8 11)
theorem t88245_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,2,0,9,4,3] [] [] t88245 = true := by
  decide +kernel
def t88244 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t88244_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,2,0,9,4,3] [10] [] t88244 = true := by
  decide +kernel
def t88243 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t88243_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,2,9,10,4,3] [] [] t88243 = true := by
  decide +kernel
def t88242 : CertTree := (.advance 6 8 t125147)
theorem t88242_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,2,9,0,4,3] [] [] t88242 = true := by
  dsimp only [t88242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125147_ok]
  decide +kernel
def t88241 : CertTree := (.advance 6 8 t125146)
theorem t88241_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,2,9,0,4,3] [] [] t88241 = true := by
  dsimp only [t88241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125146_ok]
  decide +kernel
def t88240 : CertTree := (.advance 6 8 t125145)
theorem t88240_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,2,9,0,4,3] [] [] t88240 = true := by
  dsimp only [t88240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125145_ok]
  decide +kernel
def t88239 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88239_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,2,9,0,4,3] [10] [] t88239 = true := by
  decide +kernel
def t88238 : CertTree := (.conflictDup 4 6 8 11)
theorem t88238_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,2,0,10,4,3] [] [] t88238 = true := by
  decide +kernel
def t88237 : CertTree := (.advance 5 7 t125144)
theorem t88237_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,2,10,0,4,3] [] [] t88237 = true := by
  dsimp only [t88237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125144_ok]
  decide +kernel
def t88236 : CertTree := (.advance 5 7 t125143)
theorem t88236_ok : checkTreeNode 12 85 11 [1,5,0,10,8,9,2,0,0,4,3] [] [] t88236 = true := by
  dsimp only [t88236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125143_ok]
  decide +kernel
def t88235 : CertTree := (.advance 5 7 t125142)
theorem t88235_ok : checkTreeNode 12 85 11 [1,5,10,0,8,9,2,0,0,4,3] [] [] t88235 = true := by
  dsimp only [t88235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125142_ok]
  decide +kernel
def t88234 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t88234_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,2,0,0,4,3] [10] [] t88234 = true := by
  decide +kernel
def t88233 : CertTree := (.conflictDup 3 5 8 11)
theorem t88233_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,2,0,10,4,3] [] [] t88233 = true := by
  decide +kernel
def t88232 : CertTree := (.branch false t125138 [(2,t125139),(5,t125140),(8,t125141)])
theorem t88232_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,2,10,0,4,3] [] [] t88232 = true := by
  dsimp only [t88232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125138_ok,t125139_ok,t125140_ok,t125141_ok]
  decide +kernel
def t88231 : CertTree := (.branch false t125134 [(2,t125135),(7,t125136),(8,t125137)])
theorem t88231_ok : checkTreeNode 12 85 11 [1,5,0,9,8,10,2,0,0,4,3] [] [] t88231 = true := by
  dsimp only [t88231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125134_ok,t125135_ok,t125136_ok,t125137_ok]
  decide +kernel
def t88230 : CertTree := (.branch false t125130 [(5,t125131),(7,t125132),(8,t125133)])
theorem t88230_ok : checkTreeNode 12 85 11 [1,5,10,9,8,0,2,0,0,4,3] [] [] t88230 = true := by
  dsimp only [t88230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125130_ok,t125131_ok,t125132_ok,t125133_ok]
  decide +kernel
def t88229 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88229_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,2,0,0,4,3] [10] [] t88229 = true := by
  decide +kernel
def t88228 : CertTree := (.conflictDup 1 3 8 10)
theorem t88228_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,2,0,10,4,3] [] [] t88228 = true := by
  decide +kernel
def t88227 : CertTree := (.branch false t125126 [(3,t125127),(5,t125128),(8,t125129)])
theorem t88227_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,2,10,0,4,3] [] [] t88227 = true := by
  dsimp only [t88227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125126_ok,t125127_ok,t125128_ok,t125129_ok]
  decide +kernel
def t88226 : CertTree := (.branch false t125122 [(3,t125123),(7,t125124),(8,t125125)])
theorem t88226_ok : checkTreeNode 12 85 11 [1,5,9,0,8,10,2,0,0,4,3] [] [] t88226 = true := by
  dsimp only [t88226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125122_ok,t125123_ok,t125124_ok,t125125_ok]
  decide +kernel
def t88225 : CertTree := (.branch false t125118 [(5,t125119),(7,t125120),(8,t125121)])
theorem t88225_ok : checkTreeNode 12 85 11 [1,5,9,10,8,0,2,0,0,4,3] [] [] t88225 = true := by
  dsimp only [t88225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125118_ok,t125119_ok,t125120_ok,t125121_ok]
  decide +kernel
def t88224 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88224_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,2,0,0,4,3] [10] [] t88224 = true := by
  decide +kernel
def t88223 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t88223_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,2,10,9,4,3] [] [] t88223 = true := by
  decide +kernel
def t88222 : CertTree := (.branch false t125114 [(2,t125115),(4,t125116),(7,t125117)])
theorem t88222_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,2,0,9,4,3] [] [] t88222 = true := by
  dsimp only [t88222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125114_ok,t125115_ok,t125116_ok,t125117_ok]
  decide +kernel
def t88221 : CertTree := (.branch false t125110 [(2,t125111),(5,t125112),(7,t125113)])
theorem t88221_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,2,0,9,4,3] [] [] t88221 = true := by
  dsimp only [t88221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125110_ok,t125111_ok,t125112_ok,t125113_ok]
  decide +kernel
def t88220 : CertTree := (.conflictDup 0 3 8 11)
theorem t88220_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,2,0,9,4,3] [] [] t88220 = true := by
  decide +kernel
def t88219 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t88219_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,2,0,9,4,3] [10] [] t88219 = true := by
  decide +kernel
def t88218 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t88218_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,2,9,10,4,3] [] [] t88218 = true := by
  decide +kernel
def t88217 : CertTree := (.advance 6 8 t125109)
theorem t88217_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,2,9,0,4,3] [] [] t88217 = true := by
  dsimp only [t88217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125109_ok]
  decide +kernel
def t88216 : CertTree := (.advance 6 8 t125108)
theorem t88216_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,2,9,0,4,3] [] [] t88216 = true := by
  dsimp only [t88216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125108_ok]
  decide +kernel
def t88215 : CertTree := (.advance 6 8 t125107)
theorem t88215_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,2,9,0,4,3] [] [] t88215 = true := by
  dsimp only [t88215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125107_ok]
  decide +kernel
def t88214 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88214_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,2,9,0,4,3] [10] [] t88214 = true := by
  decide +kernel
def t88213 : CertTree := (.advance 5 7 t125106)
theorem t88213_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,2,0,10,4,3] [] [] t88213 = true := by
  dsimp only [t88213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125106_ok]
  decide +kernel
def t88212 : CertTree := (.advance 5 7 t125105)
theorem t88212_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,2,10,0,4,3] [] [] t88212 = true := by
  dsimp only [t88212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125105_ok]
  decide +kernel
def t88211 : CertTree := (.advance 5 7 t125104)
theorem t88211_ok : checkTreeNode 12 85 11 [1,5,0,8,10,9,2,0,0,4,3] [] [] t88211 = true := by
  dsimp only [t88211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125104_ok]
  decide +kernel
def t88210 : CertTree := (.advance 5 7 t125103)
theorem t88210_ok : checkTreeNode 12 85 11 [1,5,10,8,0,9,2,0,0,4,3] [] [] t88210 = true := by
  dsimp only [t88210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125103_ok]
  decide +kernel
def t88209 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t88209_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,2,0,0,4,3] [10] [] t88209 = true := by
  decide +kernel
def t88208 : CertTree := (.conflictDup 3 5 8 11)
theorem t88208_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,2,0,10,4,3] [] [] t88208 = true := by
  decide +kernel
def t88207 : CertTree := (.branch false t125099 [(2,t125100),(5,t125101),(8,t125102)])
theorem t88207_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,2,10,0,4,3] [] [] t88207 = true := by
  dsimp only [t88207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125099_ok,t125100_ok,t125101_ok,t125102_ok]
  decide +kernel
def t88206 : CertTree := (.branch false t125095 [(2,t125096),(7,t125097),(8,t125098)])
theorem t88206_ok : checkTreeNode 12 85 11 [1,5,0,8,9,10,2,0,0,4,3] [] [] t88206 = true := by
  dsimp only [t88206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125095_ok,t125096_ok,t125097_ok,t125098_ok]
  decide +kernel
def t88205 : CertTree := (.branch false t125091 [(5,t125092),(7,t125093),(8,t125094)])
theorem t88205_ok : checkTreeNode 12 85 11 [1,5,10,8,9,0,2,0,0,4,3] [] [] t88205 = true := by
  dsimp only [t88205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125091_ok,t125092_ok,t125093_ok,t125094_ok]
  decide +kernel
def t88204 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88204_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,2,0,0,4,3] [10] [] t88204 = true := by
  decide +kernel
def t88203 : CertTree := (.conflictDup 2 4 8 11)
theorem t88203_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,2,0,10,4,3] [] [] t88203 = true := by
  decide +kernel
def t88202 : CertTree := (.branch false t125087 [(4,t125088),(5,t125089),(8,t125090)])
theorem t88202_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,2,10,0,4,3] [] [] t88202 = true := by
  dsimp only [t88202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125087_ok,t125088_ok,t125089_ok,t125090_ok]
  decide +kernel
def t88201 : CertTree := (.branch false t125083 [(4,t125084),(7,t125085),(8,t125086)])
theorem t88201_ok : checkTreeNode 12 85 11 [1,5,9,8,0,10,2,0,0,4,3] [] [] t88201 = true := by
  dsimp only [t88201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125083_ok,t125084_ok,t125085_ok,t125086_ok]
  decide +kernel
def t88200 : CertTree := (.branch false t125079 [(5,t125080),(7,t125081),(8,t125082)])
theorem t88200_ok : checkTreeNode 12 85 11 [1,5,9,8,10,0,2,0,0,4,3] [] [] t88200 = true := by
  dsimp only [t88200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125079_ok,t125080_ok,t125081_ok,t125082_ok]
  decide +kernel
def t88199 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t88199_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,2,0,0,4,3] [10] [] t88199 = true := by
  decide +kernel
def t52311 : CertTree := (.branch false t88244 [(2,t88245),(3,t88246),(5,t88247),(7,t88248)])
theorem t52311_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,0,9,4,3] [] [] t52311 = true := by
  dsimp only [t52311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88244_ok,t88245_ok,t88246_ok,t88247_ok,t88248_ok]
  decide +kernel
def t52310 : CertTree := (.branch false t88239 [(2,t88240),(3,t88241),(5,t88242),(8,t88243)])
theorem t52310_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,9,0,4,3] [] [] t52310 = true := by
  dsimp only [t52310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88239_ok,t88240_ok,t88241_ok,t88242_ok,t88243_ok]
  decide +kernel
def t52309 : CertTree := (.branch false t88234 [(2,t88235),(3,t88236),(7,t88237),(8,t88238)])
theorem t52309_ok : checkTreeNode 12 85 10 [1,5,0,0,8,9,2,0,0,4,3] [] [] t52309 = true := by
  dsimp only [t52309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88234_ok,t88235_ok,t88236_ok,t88237_ok,t88238_ok]
  decide +kernel
def t52308 : CertTree := (.branch false t88229 [(2,t88230),(5,t88231),(7,t88232),(8,t88233)])
theorem t52308_ok : checkTreeNode 12 85 10 [1,5,0,9,8,0,2,0,0,4,3] [] [] t52308 = true := by
  dsimp only [t52308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88229_ok,t88230_ok,t88231_ok,t88232_ok,t88233_ok]
  decide +kernel
def t52307 : CertTree := (.branch false t88224 [(3,t88225),(5,t88226),(7,t88227),(8,t88228)])
theorem t52307_ok : checkTreeNode 12 85 10 [1,5,9,0,8,0,2,0,0,4,3] [] [] t52307 = true := by
  dsimp only [t52307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88224_ok,t88225_ok,t88226_ok,t88227_ok,t88228_ok]
  decide +kernel
def t52306 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t52306_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,0,0,4,3] [9] [] t52306 = true := by
  decide +kernel
def t52305 : CertTree := (.branch false t88219 [(2,t88220),(4,t88221),(5,t88222),(7,t88223)])
theorem t52305_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,0,9,4,3] [] [] t52305 = true := by
  dsimp only [t52305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88219_ok,t88220_ok,t88221_ok,t88222_ok,t88223_ok]
  decide +kernel
def t52304 : CertTree := (.branch false t88214 [(2,t88215),(4,t88216),(5,t88217),(8,t88218)])
theorem t52304_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,9,0,4,3] [] [] t52304 = true := by
  dsimp only [t52304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88214_ok,t88215_ok,t88216_ok,t88217_ok,t88218_ok]
  decide +kernel
def t52303 : CertTree := (.branch false t88209 [(2,t88210),(4,t88211),(7,t88212),(8,t88213)])
theorem t52303_ok : checkTreeNode 12 85 10 [1,5,0,8,0,9,2,0,0,4,3] [] [] t52303 = true := by
  dsimp only [t52303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88209_ok,t88210_ok,t88211_ok,t88212_ok,t88213_ok]
  decide +kernel
def t52302 : CertTree := (.branch false t88204 [(2,t88205),(5,t88206),(7,t88207),(8,t88208)])
theorem t52302_ok : checkTreeNode 12 85 10 [1,5,0,8,9,0,2,0,0,4,3] [] [] t52302 = true := by
  dsimp only [t52302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88204_ok,t88205_ok,t88206_ok,t88207_ok,t88208_ok]
  decide +kernel
def t52301 : CertTree := (.branch false t88199 [(4,t88200),(5,t88201),(7,t88202),(8,t88203)])
theorem t52301_ok : checkTreeNode 12 85 10 [1,5,9,8,0,0,2,0,0,4,3] [] [] t52301 = true := by
  dsimp only [t52301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88199_ok,t88200_ok,t88201_ok,t88202_ok,t88203_ok]
  decide +kernel
def t52300 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t52300_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,0,0,4,3] [9] [] t52300 = true := by
  decide +kernel
def t27539 : CertTree := (.branch false t52306 [(2,t52307),(3,t52308),(5,t52309),(7,t52310),(8,t52311)])
theorem t27539_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,2,0,0,4,3] [] [] t27539 = true := by
  dsimp only [t27539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52306_ok,t52307_ok,t52308_ok,t52309_ok,t52310_ok,t52311_ok]
  decide +kernel
def t27538 : CertTree := (.branch false t52300 [(2,t52301),(4,t52302),(5,t52303),(7,t52304),(8,t52305)])
theorem t27538_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,2,0,0,4,3] [] [] t27538 = true := by
  dsimp only [t27538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52300_ok,t52301_ok,t52302_ok,t52303_ok,t52304_ok,t52305_ok]
  decide +kernel
end Pure12L85
