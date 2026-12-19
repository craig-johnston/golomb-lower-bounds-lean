import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228687 : CertTree := (.conflictDup 0 5 6 9)
theorem t228687_ok : checkTreeNode 11 72 17 [1,4,9,11,6,2,16,12,3,7] [] [] t228687 = true := by
  decide +kernel
def t228686 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228686_ok : checkTreeNode 11 72 17 [1,4,9,11,6,2,0,12,3,7] [16] [] t228686 = true := by
  decide +kernel
def t226205 : CertTree := (.branch false t228686 [(6,t228687)])
theorem t226205_ok : checkTreeNode 11 72 16 [1,4,9,11,6,2,0,12,3,7] [] [] t226205 = true := by
  dsimp only [t226205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228686_ok,t228687_ok]
  decide +kernel
def t221206 : CertTree := (.conflictDup 1 4 7 10)
theorem t221206_ok : checkTreeNode 11 72 15 [1,4,12,7,11,2,8,14,3,6] [] [] t221206 = true := by
  decide +kernel
def t221205 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t221205_ok : checkTreeNode 11 72 15 [1,4,12,7,11,2,8,0,3,6] [14] [] t221205 = true := by
  decide +kernel
def t221204 : CertTree := (.conflictDup 0 3 7 9)
theorem t221204_ok : checkTreeNode 11 72 15 [1,4,12,9,11,2,6,14,3,7] [] [] t221204 = true := by
  decide +kernel
def t221203 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a)] [])
theorem t221203_ok : checkTreeNode 11 72 15 [1,4,12,9,11,2,6,0,3,7] [14] [] t221203 = true := by
  decide +kernel
def t221202 : CertTree := (.conflictDup 2 5 6 10)
theorem t221202_ok : checkTreeNode 11 72 15 [1,4,14,12,6,2,9,13,3,7] [] [] t221202 = true := by
  decide +kernel
def t221201 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221201_ok : checkTreeNode 11 72 15 [1,4,0,12,6,2,9,13,3,7] [14] [] t221201 = true := by
  decide +kernel
def t221200 : CertTree := (.advance 7 9 t226205)
theorem t221200_ok : checkTreeNode 11 72 15 [1,4,9,11,6,2,0,12,3,7] [] [] t221200 = true := by
  dsimp only [t221200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226205_ok]
  decide +kernel
def t209826 : CertTree := (.conflictDup 5 7 8 10)
theorem t209826_ok : checkTreeNode 11 72 14 [1,4,6,0,7,2,13,8,12,3] [] [] t209826 = true := by
  decide +kernel
def t209825 : CertTree := (.conflictDup 1 4 7 10)
theorem t209825_ok : checkTreeNode 11 72 14 [1,4,6,13,7,2,0,8,12,3] [] [] t209825 = true := by
  decide +kernel
def t209824 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t209824_ok : checkTreeNode 11 72 14 [1,4,6,0,7,2,0,8,12,3] [13] [] t209824 = true := by
  decide +kernel
def t209823 : CertTree := (.conflictDup 4 7 7 9)
theorem t209823_ok : checkTreeNode 11 72 14 [1,4,6,0,7,2,12,8,13,3] [] [] t209823 = true := by
  decide +kernel
def t209822 : CertTree := (.conflictDup 3 5 6 8)
theorem t209822_ok : checkTreeNode 11 72 14 [1,4,6,13,7,2,12,8,0,3] [] [] t209822 = true := by
  decide +kernel
def t209821 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t209821_ok : checkTreeNode 11 72 14 [1,4,6,0,7,2,12,8,0,3] [13] [] t209821 = true := by
  decide +kernel
def t209820 : CertTree := (.conflictDup 3 6 7 9)
theorem t209820_ok : checkTreeNode 11 72 14 [1,4,6,12,7,2,0,8,13,3] [] [] t209820 = true := by
  decide +kernel
def t209819 : CertTree := (.conflictDup 3 6 6 8)
theorem t209819_ok : checkTreeNode 11 72 14 [1,4,6,12,7,2,13,8,0,3] [] [] t209819 = true := by
  decide +kernel
def t209818 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t209818_ok : checkTreeNode 11 72 14 [1,4,6,12,7,2,0,8,0,3] [13] [] t209818 = true := by
  decide +kernel
def t209695 : CertTree := (.conflictDup 3 5 5 8)
theorem t209695_ok : checkTreeNode 11 72 14 [1,4,0,7,13,2,10,8,3,6] [] [] t209695 = true := by
  decide +kernel
def t209694 : CertTree := (.conflictDup 1 3 7 10)
theorem t209694_ok : checkTreeNode 11 72 14 [1,4,13,7,0,2,10,8,3,6] [] [] t209694 = true := by
  decide +kernel
def t209693 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t209693_ok : checkTreeNode 11 72 14 [1,4,0,7,0,2,10,8,3,6] [13] [] t209693 = true := by
  decide +kernel
def t209692 : CertTree := (.branch false t221205 [(7,t221206)])
theorem t209692_ok : checkTreeNode 11 72 14 [1,4,12,7,11,2,8,0,3,6] [] [] t209692 = true := by
  dsimp only [t209692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221205_ok,t221206_ok]
  decide +kernel
def t209691 : CertTree := (.conflictDup 3 6 7 10)
theorem t209691_ok : checkTreeNode 11 72 14 [1,4,0,12,9,2,6,13,3,7] [] [] t209691 = true := by
  decide +kernel
def t209690 : CertTree := (.conflictDup 1 3 4 7)
theorem t209690_ok : checkTreeNode 11 72 14 [1,4,13,12,9,2,6,0,3,7] [] [] t209690 = true := by
  decide +kernel
def t209689 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209689_ok : checkTreeNode 11 72 14 [1,4,0,12,9,2,6,0,3,7] [13] [] t209689 = true := by
  decide +kernel
def t209688 : CertTree := (.branch false t221203 [(7,t221204)])
theorem t209688_ok : checkTreeNode 11 72 14 [1,4,12,9,11,2,6,0,3,7] [] [] t209688 = true := by
  dsimp only [t209688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221203_ok,t221204_ok]
  decide +kernel
def t209687 : CertTree := (.conflictDup 1 3 5 7)
theorem t209687_ok : checkTreeNode 11 72 14 [1,4,11,0,6,2,13,9,3,7] [] [] t209687 = true := by
  decide +kernel
def t209686 : CertTree := (.conflictDup 3 5 7 10)
theorem t209686_ok : checkTreeNode 11 72 14 [1,4,11,13,6,2,0,9,3,7] [] [] t209686 = true := by
  decide +kernel
def t209685 : CertTree := (.dual 4 [(2,p 0x1e39cc)] [])
theorem t209685_ok : checkTreeNode 11 72 14 [1,4,11,0,6,2,0,9,3,7] [13] [] t209685 = true := by
  decide +kernel
def t209684 : CertTree := (.conflictDup 3 6 6 8)
theorem t209684_ok : checkTreeNode 11 72 14 [1,4,0,13,6,2,9,12,3,7] [] [] t209684 = true := by
  decide +kernel
def t209683 : CertTree := (.conflictDup 1 3 4 7)
theorem t209683_ok : checkTreeNode 11 72 14 [1,4,13,0,6,2,9,12,3,7] [] [] t209683 = true := by
  decide +kernel
def t209682 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t209682_ok : checkTreeNode 11 72 14 [1,4,0,0,6,2,9,12,3,7] [13] [] t209682 = true := by
  decide +kernel
def t209681 : CertTree := (.branch false t221201 [(2,t221202)])
theorem t209681_ok : checkTreeNode 11 72 14 [1,4,0,12,6,2,9,13,3,7] [] [] t209681 = true := by
  dsimp only [t209681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221201_ok,t221202_ok]
  decide +kernel
def t209680 : CertTree := (.conflictDup 1 3 4 7)
theorem t209680_ok : checkTreeNode 11 72 14 [1,4,13,12,6,2,9,0,3,7] [] [] t209680 = true := by
  decide +kernel
def t209679 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209679_ok : checkTreeNode 11 72 14 [1,4,0,12,6,2,9,0,3,7] [13] [] t209679 = true := by
  decide +kernel
def t209678 : CertTree := (.advance 0 3 t221200)
theorem t209678_ok : checkTreeNode 11 72 14 [1,4,9,11,6,2,0,12,3,7] [] [] t209678 = true := by
  dsimp only [t209678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221200_ok]
  decide +kernel
def t209677 : CertTree := (.conflictDup 1 3 5 7)
theorem t209677_ok : checkTreeNode 11 72 14 [1,4,11,0,6,2,13,7,3,9] [] [] t209677 = true := by
  decide +kernel
def t209676 : CertTree := (.conflictDup 3 5 7 10)
theorem t209676_ok : checkTreeNode 11 72 14 [1,4,11,13,6,2,0,7,3,9] [] [] t209676 = true := by
  decide +kernel
def t209675 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209675_ok : checkTreeNode 11 72 14 [1,4,11,0,6,2,0,7,3,9] [13] [] t209675 = true := by
  decide +kernel
def t187611 : CertTree := (.branch false t209824 [(3,t209825),(6,t209826)])
theorem t187611_ok : checkTreeNode 11 72 13 [1,4,6,0,7,2,0,8,12,3] [] [] t187611 = true := by
  dsimp only [t187611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209824_ok,t209825_ok,t209826_ok]
  decide +kernel
def t187610 : CertTree := (.branch false t209821 [(3,t209822),(8,t209823)])
theorem t187610_ok : checkTreeNode 11 72 13 [1,4,6,0,7,2,12,8,0,3] [] [] t187610 = true := by
  dsimp only [t187610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209821_ok,t209822_ok,t209823_ok]
  decide +kernel
def t187609 : CertTree := (.branch false t209818 [(6,t209819),(8,t209820)])
theorem t187609_ok : checkTreeNode 11 72 13 [1,4,6,12,7,2,0,8,0,3] [] [] t187609 = true := by
  dsimp only [t187609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209818_ok,t209819_ok,t209820_ok]
  decide +kernel
def t187608 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t187608_ok : checkTreeNode 11 72 13 [1,4,6,0,7,2,0,8,0,3] [12] [] t187608 = true := by
  decide +kernel
def t187438 : CertTree := (.conflictDup 3 5 5 8)
theorem t187438_ok : checkTreeNode 11 72 13 [1,4,0,8,12,2,11,7,3,6] [] [] t187438 = true := by
  decide +kernel
def t187437 : CertTree := (.conflictDup 1 3 7 10)
theorem t187437_ok : checkTreeNode 11 72 13 [1,4,12,8,0,2,11,7,3,6] [] [] t187437 = true := by
  decide +kernel
def t187436 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187436_ok : checkTreeNode 11 72 13 [1,4,0,8,0,2,11,7,3,6] [12] [] t187436 = true := by
  decide +kernel
def t187435 : CertTree := (.conflictDup 3 5 6 8)
theorem t187435_ok : checkTreeNode 11 72 13 [1,4,0,8,11,2,12,7,3,6] [] [] t187435 = true := by
  decide +kernel
def t187434 : CertTree := (.conflictDup 1 3 7 10)
theorem t187434_ok : checkTreeNode 11 72 13 [1,4,12,8,11,2,0,7,3,6] [] [] t187434 = true := by
  decide +kernel
def t187433 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t187433_ok : checkTreeNode 11 72 13 [1,4,0,8,11,2,0,7,3,6] [12] [] t187433 = true := by
  decide +kernel
def t187432 : CertTree := (.branch false t209693 [(2,t209694),(4,t209695)])
theorem t187432_ok : checkTreeNode 11 72 13 [1,4,0,7,0,2,10,8,3,6] [] [] t187432 = true := by
  dsimp only [t187432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209693_ok,t209694_ok,t209695_ok]
  decide +kernel
def t187431 : CertTree := (.conflictDup 4 6 7 9)
theorem t187431_ok : checkTreeNode 11 72 13 [1,4,0,7,12,2,8,11,3,6] [] [] t187431 = true := by
  decide +kernel
def t187430 : CertTree := (.conflictDup 2 4 6 8)
theorem t187430_ok : checkTreeNode 11 72 13 [1,4,12,7,0,2,8,11,3,6] [] [] t187430 = true := by
  decide +kernel
def t187429 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187429_ok : checkTreeNode 11 72 13 [1,4,0,7,0,2,8,11,3,6] [12] [] t187429 = true := by
  decide +kernel
def t187428 : CertTree := (.conflictDup 4 7 7 10)
theorem t187428_ok : checkTreeNode 11 72 13 [1,4,0,7,11,2,8,12,3,6] [] [] t187428 = true := by
  decide +kernel
def t187427 : CertTree := (.advance 4 6 t209692)
theorem t187427_ok : checkTreeNode 11 72 13 [1,4,12,7,11,2,8,0,3,6] [] [] t187427 = true := by
  dsimp only [t187427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209692_ok]
  decide +kernel
def t187426 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34618820c2)] [])
theorem t187426_ok : checkTreeNode 11 72 13 [1,4,0,7,11,2,8,0,3,6] [12] [] t187426 = true := by
  decide +kernel
def t187425 : CertTree := (.conflictDup 1 3 7 9)
theorem t187425_ok : checkTreeNode 11 72 13 [1,4,11,7,0,2,8,12,3,6] [] [] t187425 = true := by
  decide +kernel
def t187424 : CertTree := (.conflictDup 1 4 4 7)
theorem t187424_ok : checkTreeNode 11 72 13 [1,4,11,7,12,2,8,0,3,6] [] [] t187424 = true := by
  decide +kernel
def t187423 : CertTree := (.dual 10 [(1,p 0x2a520e25061e3948),(2,p 0x8420314a)] [])
theorem t187423_ok : checkTreeNode 11 72 13 [1,4,11,7,0,2,8,0,3,6] [12] [] t187423 = true := by
  decide +kernel
def t187422 : CertTree := (.conflictDup 5 7 7 9)
theorem t187422_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,12,11,3,6] [] [] t187422 = true := by
  decide +kernel
def t187421 : CertTree := (.conflictDup 0 3 3 6)
theorem t187421_ok : checkTreeNode 11 72 13 [1,4,12,7,8,2,0,11,3,6] [] [] t187421 = true := by
  decide +kernel
def t187420 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187420_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,0,11,3,6] [12] [] t187420 = true := by
  decide +kernel
def t187419 : CertTree := (.conflictDup 4 7 7 10)
theorem t187419_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,11,12,3,6] [] [] t187419 = true := by
  decide +kernel
def t187418 : CertTree := (.conflictDup 0 3 3 6)
theorem t187418_ok : checkTreeNode 11 72 13 [1,4,12,7,8,2,11,0,3,6] [] [] t187418 = true := by
  decide +kernel
def t187417 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187417_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,11,0,3,6] [12] [] t187417 = true := by
  decide +kernel
def t187416 : CertTree := (.conflictDup 3 5 6 9)
theorem t187416_ok : checkTreeNode 11 72 13 [1,4,0,8,12,2,11,6,3,7] [] [] t187416 = true := by
  decide +kernel
def t187415 : CertTree := (.conflictDup 1 3 7 10)
theorem t187415_ok : checkTreeNode 11 72 13 [1,4,12,8,0,2,11,6,3,7] [] [] t187415 = true := by
  decide +kernel
def t187414 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187414_ok : checkTreeNode 11 72 13 [1,4,0,8,0,2,11,6,3,7] [12] [] t187414 = true := by
  decide +kernel
def t187413 : CertTree := (.conflictDup 3 6 6 9)
theorem t187413_ok : checkTreeNode 11 72 13 [1,4,0,8,11,2,12,6,3,7] [] [] t187413 = true := by
  decide +kernel
def t187412 : CertTree := (.conflictDup 1 3 7 10)
theorem t187412_ok : checkTreeNode 11 72 13 [1,4,12,8,11,2,0,6,3,7] [] [] t187412 = true := by
  decide +kernel
def t187411 : CertTree := (.dual 5 [(1,p 0x44839839ca24418818c2)] [])
theorem t187411_ok : checkTreeNode 11 72 13 [1,4,0,8,11,2,0,6,3,7] [12] [] t187411 = true := by
  decide +kernel
def t187410 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t187410_ok : checkTreeNode 11 72 13 [1,4,0,0,9,2,6,12,3,7] [] [] t187410 = true := by
  decide +kernel
def t187409 : CertTree := (.branch false t209689 [(2,t209690),(7,t209691)])
theorem t187409_ok : checkTreeNode 11 72 13 [1,4,0,12,9,2,6,0,3,7] [] [] t187409 = true := by
  dsimp only [t187409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209689_ok,t209690_ok,t209691_ok]
  decide +kernel
def t187408 : CertTree := (.conflictDup 0 3 4 7)
theorem t187408_ok : checkTreeNode 11 72 13 [1,4,12,0,9,2,6,0,3,7] [] [] t187408 = true := by
  decide +kernel
def t187407 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t187407_ok : checkTreeNode 11 72 13 [1,4,0,0,9,2,6,0,3,7] [12] [] t187407 = true := by
  decide +kernel
def t187406 : CertTree := (.conflictDup 3 6 7 10)
theorem t187406_ok : checkTreeNode 11 72 13 [1,4,0,9,11,2,6,12,3,7] [] [] t187406 = true := by
  decide +kernel
def t187405 : CertTree := (.advance 4 6 t209688)
theorem t187405_ok : checkTreeNode 11 72 13 [1,4,12,9,11,2,6,0,3,7] [] [] t187405 = true := by
  dsimp only [t187405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209688_ok]
  decide +kernel
def t187404 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187404_ok : checkTreeNode 11 72 13 [1,4,0,9,11,2,6,0,3,7] [12] [] t187404 = true := by
  decide +kernel
def t187403 : CertTree := (.conflictDup 1 3 7 9)
theorem t187403_ok : checkTreeNode 11 72 13 [1,4,11,9,0,2,6,12,3,7] [] [] t187403 = true := by
  decide +kernel
def t187402 : CertTree := (.conflictDup 2 4 4 7)
theorem t187402_ok : checkTreeNode 11 72 13 [1,4,11,9,12,2,6,0,3,7] [] [] t187402 = true := by
  decide +kernel
def t187401 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187401_ok : checkTreeNode 11 72 13 [1,4,11,9,0,2,6,0,3,7] [12] [] t187401 = true := by
  decide +kernel
def t187400 : CertTree := (.conflictDup 2 4 5 8)
theorem t187400_ok : checkTreeNode 11 72 13 [1,4,9,11,0,2,6,12,3,7] [] [] t187400 = true := by
  decide +kernel
def t187399 : CertTree := (.conflictDup 2 4 4 7)
theorem t187399_ok : checkTreeNode 11 72 13 [1,4,9,11,12,2,6,0,3,7] [] [] t187399 = true := by
  decide +kernel
def t187398 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t187398_ok : checkTreeNode 11 72 13 [1,4,9,11,0,2,6,0,3,7] [12] [] t187398 = true := by
  decide +kernel
def t187397 : CertTree := (.branch false t209685 [(3,t209686),(6,t209687)])
theorem t187397_ok : checkTreeNode 11 72 13 [1,4,11,0,6,2,0,9,3,7] [] [] t187397 = true := by
  dsimp only [t187397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209685_ok,t209686_ok,t209687_ok]
  decide +kernel
def t187396 : CertTree := (.branch false t209682 [(2,t209683),(3,t209684)])
theorem t187396_ok : checkTreeNode 11 72 13 [1,4,0,0,6,2,9,12,3,7] [] [] t187396 = true := by
  dsimp only [t187396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209682_ok,t209683_ok,t209684_ok]
  decide +kernel
def t187395 : CertTree := (.branch false t209679 [(2,t209680),(7,t209681)])
theorem t187395_ok : checkTreeNode 11 72 13 [1,4,0,12,6,2,9,0,3,7] [] [] t187395 = true := by
  dsimp only [t187395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209679_ok,t209680_ok,t209681_ok]
  decide +kernel
def t187394 : CertTree := (.conflictDup 0 3 4 7)
theorem t187394_ok : checkTreeNode 11 72 13 [1,4,12,0,6,2,9,0,3,7] [] [] t187394 = true := by
  decide +kernel
def t187393 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t187393_ok : checkTreeNode 11 72 13 [1,4,0,0,6,2,9,0,3,7] [12] [] t187393 = true := by
  decide +kernel
def t187392 : CertTree := (.conflictDup 5 7 7 9)
theorem t187392_ok : checkTreeNode 11 72 13 [1,4,0,9,6,2,12,11,3,7] [] [] t187392 = true := by
  decide +kernel
def t187391 : CertTree := (.conflictDup 2 4 7 10)
theorem t187391_ok : checkTreeNode 11 72 13 [1,4,12,9,6,2,0,11,3,7] [] [] t187391 = true := by
  decide +kernel
def t187390 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187390_ok : checkTreeNode 11 72 13 [1,4,0,9,6,2,0,11,3,7] [12] [] t187390 = true := by
  decide +kernel
def t187389 : CertTree := (.conflictDup 3 5 7 9)
theorem t187389_ok : checkTreeNode 11 72 13 [1,4,0,9,6,2,11,12,3,7] [] [] t187389 = true := by
  decide +kernel
def t187388 : CertTree := (.conflictDup 0 3 3 6)
theorem t187388_ok : checkTreeNode 11 72 13 [1,4,12,9,6,2,11,0,3,7] [] [] t187388 = true := by
  decide +kernel
def t187387 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187387_ok : checkTreeNode 11 72 13 [1,4,0,9,6,2,11,0,3,7] [12] [] t187387 = true := by
  decide +kernel
def t187386 : CertTree := (.advance 1 3 t209678)
theorem t187386_ok : checkTreeNode 11 72 13 [1,4,9,11,6,2,0,12,3,7] [] [] t187386 = true := by
  dsimp only [t187386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209678_ok]
  decide +kernel
def t187385 : CertTree := (.conflictDup 0 3 5 7)
theorem t187385_ok : checkTreeNode 11 72 13 [1,4,9,11,6,2,12,0,3,7] [] [] t187385 = true := by
  decide +kernel
def t187384 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t187384_ok : checkTreeNode 11 72 13 [1,4,9,11,6,2,0,0,3,7] [12] [] t187384 = true := by
  decide +kernel
def t187383 : CertTree := (.branch false t209675 [(3,t209676),(6,t209677)])
theorem t187383_ok : checkTreeNode 11 72 13 [1,4,11,0,6,2,0,7,3,9] [] [] t187383 = true := by
  dsimp only [t187383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209675_ok,t209676_ok,t209677_ok]
  decide +kernel
def t156686 : CertTree := (.branch false t187608 [(3,t187609),(6,t187610),(8,t187611)])
theorem t156686_ok : checkTreeNode 11 72 12 [1,4,6,0,7,2,0,8,0,3] [] [] t156686 = true := by
  dsimp only [t156686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187608_ok,t187609_ok,t187610_ok,t187611_ok]
  decide +kernel
def t156504 : CertTree := (.branch false t187436 [(2,t187437),(4,t187438)])
theorem t156504_ok : checkTreeNode 11 72 12 [1,4,0,8,0,2,11,7,3,6] [] [] t156504 = true := by
  dsimp only [t156504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187436_ok,t187437_ok,t187438_ok]
  decide +kernel
def t156503 : CertTree := (.branch false t187433 [(2,t187434),(6,t187435)])
theorem t156503_ok : checkTreeNode 11 72 12 [1,4,0,8,11,2,0,7,3,6] [] [] t156503 = true := by
  dsimp only [t156503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187433_ok,t187434_ok,t187435_ok]
  decide +kernel
def t156502 : CertTree := (.conflictDup 0 3 7 10)
theorem t156502_ok : checkTreeNode 11 72 12 [1,4,11,8,0,2,0,7,3,6] [] [] t156502 = true := by
  decide +kernel
def t156501 : CertTree := (.dual 10003 [(667,p 0x1528e61e314824418820c2),(2000,p 0xf1ce61a29481c318818c2)] [])
theorem t156501_ok : checkTreeNode 11 72 12 [1,4,0,8,0,2,0,7,3,6] [11] [] t156501 = true := by
  decide +kernel
def t156500 : CertTree := (.advance 5 7 t187432)
theorem t156500_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,10,8,3,6] [] [] t156500 = true := by
  dsimp only [t156500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187432_ok]
  decide +kernel
def t156499 : CertTree := (.branch false t187429 [(2,t187430),(4,t187431)])
theorem t156499_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,8,11,3,6] [] [] t156499 = true := by
  dsimp only [t156499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187429_ok,t187430_ok,t187431_ok]
  decide +kernel
def t156498 : CertTree := (.branch false t187426 [(2,t187427),(7,t187428)])
theorem t156498_ok : checkTreeNode 11 72 12 [1,4,0,7,11,2,8,0,3,6] [] [] t156498 = true := by
  dsimp only [t156498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187426_ok,t187427_ok,t187428_ok]
  decide +kernel
def t156497 : CertTree := (.branch false t187423 [(4,t187424),(7,t187425)])
theorem t156497_ok : checkTreeNode 11 72 12 [1,4,11,7,0,2,8,0,3,6] [] [] t156497 = true := by
  dsimp only [t156497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187423_ok,t187424_ok,t187425_ok]
  decide +kernel
def t156496 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156496_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,8,0,3,6] [11] [] t156496 = true := by
  decide +kernel
def t156495 : CertTree := (.branch false t187420 [(2,t187421),(6,t187422)])
theorem t156495_ok : checkTreeNode 11 72 12 [1,4,0,7,8,2,0,11,3,6] [] [] t156495 = true := by
  dsimp only [t156495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187420_ok,t187421_ok,t187422_ok]
  decide +kernel
def t156494 : CertTree := (.branch false t187417 [(2,t187418),(7,t187419)])
theorem t156494_ok : checkTreeNode 11 72 12 [1,4,0,7,8,2,11,0,3,6] [] [] t156494 = true := by
  dsimp only [t156494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187417_ok,t187418_ok,t187419_ok]
  decide +kernel
def t156493 : CertTree := (.conflictDup 1 3 3 5)
theorem t156493_ok : checkTreeNode 11 72 12 [1,4,11,7,8,2,0,0,3,6] [] [] t156493 = true := by
  decide +kernel
def t156492 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t156492_ok : checkTreeNode 11 72 12 [1,4,0,7,8,2,0,0,3,6] [11] [] t156492 = true := by
  decide +kernel
def t156491 : CertTree := (.branch false t187414 [(2,t187415),(4,t187416)])
theorem t156491_ok : checkTreeNode 11 72 12 [1,4,0,8,0,2,11,6,3,7] [] [] t156491 = true := by
  dsimp only [t156491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187414_ok,t187415_ok,t187416_ok]
  decide +kernel
def t156490 : CertTree := (.branch false t187411 [(2,t187412),(6,t187413)])
theorem t156490_ok : checkTreeNode 11 72 12 [1,4,0,8,11,2,0,6,3,7] [] [] t156490 = true := by
  dsimp only [t156490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187411_ok,t187412_ok,t187413_ok]
  decide +kernel
def t156489 : CertTree := (.conflictDup 0 3 7 10)
theorem t156489_ok : checkTreeNode 11 72 12 [1,4,11,8,0,2,0,6,3,7] [] [] t156489 = true := by
  decide +kernel
def t156488 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156488_ok : checkTreeNode 11 72 12 [1,4,0,8,0,2,0,6,3,7] [11] [] t156488 = true := by
  decide +kernel
def t156487 : CertTree := (.branch false t187407 [(2,t187408),(3,t187409),(7,t187410)])
theorem t156487_ok : checkTreeNode 11 72 12 [1,4,0,0,9,2,6,0,3,7] [] [] t156487 = true := by
  dsimp only [t156487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187407_ok,t187408_ok,t187409_ok,t187410_ok]
  decide +kernel
def t156486 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t156486_ok : checkTreeNode 11 72 12 [1,4,0,9,0,2,6,11,3,7] [] [] t156486 = true := by
  decide +kernel
def t156485 : CertTree := (.branch false t187404 [(2,t187405),(7,t187406)])
theorem t156485_ok : checkTreeNode 11 72 12 [1,4,0,9,11,2,6,0,3,7] [] [] t156485 = true := by
  dsimp only [t156485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187404_ok,t187405_ok,t187406_ok]
  decide +kernel
def t156484 : CertTree := (.branch false t187401 [(4,t187402),(7,t187403)])
theorem t156484_ok : checkTreeNode 11 72 12 [1,4,11,9,0,2,6,0,3,7] [] [] t156484 = true := by
  dsimp only [t156484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187401_ok,t187402_ok,t187403_ok]
  decide +kernel
def t156483 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156483_ok : checkTreeNode 11 72 12 [1,4,0,9,0,2,6,0,3,7] [11] [] t156483 = true := by
  decide +kernel
def t156482 : CertTree := (.conflictDup 0 3 7 9)
theorem t156482_ok : checkTreeNode 11 72 12 [1,4,9,0,0,2,6,11,3,7] [] [] t156482 = true := by
  decide +kernel
def t156481 : CertTree := (.conflictDup 1 3 4 6)
theorem t156481_ok : checkTreeNode 11 72 12 [1,4,9,0,11,2,6,0,3,7] [] [] t156481 = true := by
  decide +kernel
def t156480 : CertTree := (.branch false t187398 [(4,t187399),(7,t187400)])
theorem t156480_ok : checkTreeNode 11 72 12 [1,4,9,11,0,2,6,0,3,7] [] [] t156480 = true := by
  dsimp only [t156480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187398_ok,t187399_ok,t187400_ok]
  decide +kernel
def t156479 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t156479_ok : checkTreeNode 11 72 12 [1,4,9,0,0,2,6,0,3,7] [11] [] t156479 = true := by
  decide +kernel
def t156478 : CertTree := (.conflictDup 1 3 7 9)
theorem t156478_ok : checkTreeNode 11 72 12 [1,4,10,7,0,2,6,11,3,9] [] [] t156478 = true := by
  decide +kernel
def t156477 : CertTree := (.dual 9997 [(833,p 0xa94838a4184a0a),(834,p 0x4210)] [])
theorem t156477_ok : checkTreeNode 11 72 12 [1,4,10,7,11,2,6,0,3,9] [] [] t156477 = true := by
  decide +kernel
def t156476 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156476_ok : checkTreeNode 11 72 12 [1,4,10,7,0,2,6,0,3,9] [11] [] t156476 = true := by
  decide +kernel
def t156475 : CertTree := (.conflictDup 4 7 7 10)
theorem t156475_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,11,9,3,7] [] [] t156475 = true := by
  decide +kernel
def t156474 : CertTree := (.conflictDup 3 6 7 10)
theorem t156474_ok : checkTreeNode 11 72 12 [1,4,0,11,6,2,0,9,3,7] [] [] t156474 = true := by
  decide +kernel
def t156473 : CertTree := (.advance 7 9 t187397)
theorem t156473_ok : checkTreeNode 11 72 12 [1,4,11,0,6,2,0,9,3,7] [] [] t156473 = true := by
  dsimp only [t156473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187397_ok]
  decide +kernel
def t156472 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156472_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,0,9,3,7] [11] [] t156472 = true := by
  decide +kernel
def t156471 : CertTree := (.branch false t187393 [(2,t187394),(3,t187395),(7,t187396)])
theorem t156471_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,9,0,3,7] [] [] t156471 = true := by
  dsimp only [t156471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187393_ok,t187394_ok,t187395_ok,t187396_ok]
  decide +kernel
def t156470 : CertTree := (.branch false t187390 [(2,t187391),(6,t187392)])
theorem t156470_ok : checkTreeNode 11 72 12 [1,4,0,9,6,2,0,11,3,7] [] [] t156470 = true := by
  dsimp only [t156470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187390_ok,t187391_ok,t187392_ok]
  decide +kernel
def t156469 : CertTree := (.branch false t187387 [(2,t187388),(7,t187389)])
theorem t156469_ok : checkTreeNode 11 72 12 [1,4,0,9,6,2,11,0,3,7] [] [] t156469 = true := by
  dsimp only [t156469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187387_ok,t187388_ok,t187389_ok]
  decide +kernel
def t156468 : CertTree := (.conflictDup 1 3 3 5)
theorem t156468_ok : checkTreeNode 11 72 12 [1,4,11,9,6,2,0,0,3,7] [] [] t156468 = true := by
  decide +kernel
def t156467 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t156467_ok : checkTreeNode 11 72 12 [1,4,0,9,6,2,0,0,3,7] [11] [] t156467 = true := by
  decide +kernel
def t156466 : CertTree := (.conflictDup 0 3 7 9)
theorem t156466_ok : checkTreeNode 11 72 12 [1,4,9,0,6,2,0,11,3,7] [] [] t156466 = true := by
  decide +kernel
def t156465 : CertTree := (.conflictDup 1 3 5 7)
theorem t156465_ok : checkTreeNode 11 72 12 [1,4,9,0,6,2,11,0,3,7] [] [] t156465 = true := by
  decide +kernel
def t156464 : CertTree := (.branch false t187384 [(6,t187385),(7,t187386)])
theorem t156464_ok : checkTreeNode 11 72 12 [1,4,9,11,6,2,0,0,3,7] [] [] t156464 = true := by
  dsimp only [t156464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187384_ok,t187385_ok,t187386_ok]
  decide +kernel
def t156463 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t156463_ok : checkTreeNode 11 72 12 [1,4,9,0,6,2,0,0,3,7] [11] [] t156463 = true := by
  decide +kernel
def t156462 : CertTree := (.conflictDup 4 7 7 10)
theorem t156462_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,11,7,3,9] [] [] t156462 = true := by
  decide +kernel
def t156461 : CertTree := (.conflictDup 3 6 7 10)
theorem t156461_ok : checkTreeNode 11 72 12 [1,4,0,11,6,2,0,7,3,9] [] [] t156461 = true := by
  decide +kernel
def t156460 : CertTree := (.advance 8 10 t187383)
theorem t156460_ok : checkTreeNode 11 72 12 [1,4,11,0,6,2,0,7,3,9] [] [] t156460 = true := by
  dsimp only [t156460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187383_ok]
  decide +kernel
def t156459 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156459_ok : checkTreeNode 11 72 12 [1,4,0,0,6,2,0,7,3,9] [11] [] t156459 = true := by
  decide +kernel
def t119588 : CertTree := (.advance 0 3 t156686)
theorem t119588_ok : checkTreeNode 11 72 11 [1,4,6,0,7,2,0,8,0,3] [] [] t119588 = true := by
  dsimp only [t119588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156686_ok]
  decide +kernel
def t119350 : CertTree := (.branch false t156501 [(2,t156502),(4,t156503),(6,t156504)])
theorem t119350_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,0,7,3,6] [] [] t119350 = true := by
  dsimp only [t119350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156501_ok,t156502_ok,t156503_ok,t156504_ok]
  decide +kernel
def t119349 : CertTree := (.advance 7 9 t156500)
theorem t119349_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,10,8,3,6] [] [] t119349 = true := by
  dsimp only [t119349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156500_ok]
  decide +kernel
def t119348 : CertTree := (.conflictDup 3 5 7 10)
theorem t119348_ok : checkTreeNode 11 72 11 [1,4,0,7,10,2,0,8,3,6] [] [] t119348 = true := by
  decide +kernel
def t119347 : CertTree := (.conflictDup 2 4 7 10)
theorem t119347_ok : checkTreeNode 11 72 11 [1,4,10,7,0,2,0,8,3,6] [] [] t119347 = true := by
  decide +kernel
def t119346 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t119346_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,0,8,3,6] [10] [] t119346 = true := by
  decide +kernel
def t119345 : CertTree := (.branch false t156496 [(2,t156497),(4,t156498),(7,t156499)])
theorem t119345_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,8,0,3,6] [] [] t119345 = true := by
  dsimp only [t119345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156496_ok,t156497_ok,t156498_ok,t156499_ok]
  decide +kernel
def t119344 : CertTree := (.branch false t156492 [(2,t156493),(6,t156494),(7,t156495)])
theorem t119344_ok : checkTreeNode 11 72 11 [1,4,0,7,8,2,0,0,3,6] [] [] t119344 = true := by
  dsimp only [t119344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156492_ok,t156493_ok,t156494_ok,t156495_ok]
  decide +kernel
def t119343 : CertTree := (.conflictDup 1 4 7 10)
theorem t119343_ok : checkTreeNode 11 72 11 [1,4,8,7,0,2,0,10,3,6] [] [] t119343 = true := by
  decide +kernel
def t119342 : CertTree := (.conflictDup 1 3 5 7)
theorem t119342_ok : checkTreeNode 11 72 11 [1,4,8,7,0,2,10,0,3,6] [] [] t119342 = true := by
  decide +kernel
def t119341 : CertTree := (.conflictDup 1 3 4 6)
theorem t119341_ok : checkTreeNode 11 72 11 [1,4,8,7,10,2,0,0,3,6] [] [] t119341 = true := by
  decide +kernel
def t119340 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t119340_ok : checkTreeNode 11 72 11 [1,4,8,7,0,2,0,0,3,6] [10] [] t119340 = true := by
  decide +kernel
def t119339 : CertTree := (.branch false t156488 [(2,t156489),(4,t156490),(6,t156491)])
theorem t119339_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,0,6,3,7] [] [] t119339 = true := by
  dsimp only [t119339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156488_ok,t156489_ok,t156490_ok,t156491_ok]
  decide +kernel
def t119338 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t119338_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,10,6,3,8] [] [] t119338 = true := by
  decide +kernel
def t119337 : CertTree := (.conflictDup 3 5 7 10)
theorem t119337_ok : checkTreeNode 11 72 11 [1,4,0,7,10,2,0,6,3,8] [] [] t119337 = true := by
  decide +kernel
def t119336 : CertTree := (.conflictDup 2 4 7 10)
theorem t119336_ok : checkTreeNode 11 72 11 [1,4,10,7,0,2,0,6,3,8] [] [] t119336 = true := by
  decide +kernel
def t119335 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119335_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,0,6,3,8] [10] [] t119335 = true := by
  decide +kernel
def t119334 : CertTree := (.advance 4 6 t156487)
theorem t119334_ok : checkTreeNode 11 72 11 [1,4,0,0,9,2,6,0,3,7] [] [] t119334 = true := by
  dsimp only [t119334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156487_ok]
  decide +kernel
def t119333 : CertTree := (.branch false t156483 [(2,t156484),(4,t156485),(7,t156486)])
theorem t119333_ok : checkTreeNode 11 72 11 [1,4,0,9,0,2,6,0,3,7] [] [] t119333 = true := by
  dsimp only [t119333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156483_ok,t156484_ok,t156485_ok,t156486_ok]
  decide +kernel
def t119332 : CertTree := (.branch false t156479 [(3,t156480),(4,t156481),(7,t156482)])
theorem t119332_ok : checkTreeNode 11 72 11 [1,4,9,0,0,2,6,0,3,7] [] [] t119332 = true := by
  dsimp only [t119332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156479_ok,t156480_ok,t156481_ok,t156482_ok]
  decide +kernel
def t119331 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t119331_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,6,10,3,9] [] [] t119331 = true := by
  decide +kernel
def t119330 : CertTree := (.conflictDup 4 6 8 10)
theorem t119330_ok : checkTreeNode 11 72 11 [1,4,0,7,10,2,6,0,3,9] [] [] t119330 = true := by
  decide +kernel
def t119329 : CertTree := (.branch false t156476 [(4,t156477),(7,t156478)])
theorem t119329_ok : checkTreeNode 11 72 11 [1,4,10,7,0,2,6,0,3,9] [] [] t119329 = true := by
  dsimp only [t119329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156476_ok,t156477_ok,t156478_ok]
  decide +kernel
def t119328 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t119328_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,6,0,3,9] [10] [] t119328 = true := by
  decide +kernel
def t119327 : CertTree := (.branch false t156472 [(2,t156473),(3,t156474),(6,t156475)])
theorem t119327_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,0,9,3,7] [] [] t119327 = true := by
  dsimp only [t119327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156472_ok,t156473_ok,t156474_ok,t156475_ok]
  decide +kernel
def t119326 : CertTree := (.advance 5 7 t156471)
theorem t119326_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,9,0,3,7] [] [] t119326 = true := by
  dsimp only [t119326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156471_ok]
  decide +kernel
def t119325 : CertTree := (.branch false t156467 [(2,t156468),(6,t156469),(7,t156470)])
theorem t119325_ok : checkTreeNode 11 72 11 [1,4,0,9,6,2,0,0,3,7] [] [] t119325 = true := by
  dsimp only [t119325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156467_ok,t156468_ok,t156469_ok,t156470_ok]
  decide +kernel
def t119324 : CertTree := (.branch false t156463 [(3,t156464),(6,t156465),(7,t156466)])
theorem t119324_ok : checkTreeNode 11 72 11 [1,4,9,0,6,2,0,0,3,7] [] [] t119324 = true := by
  dsimp only [t119324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156463_ok,t156464_ok,t156465_ok,t156466_ok]
  decide +kernel
def t119323 : CertTree := (.branch false t156459 [(2,t156460),(3,t156461),(6,t156462)])
theorem t119323_ok : checkTreeNode 11 72 11 [1,4,0,0,6,2,0,7,3,9] [] [] t119323 = true := by
  dsimp only [t119323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156459_ok,t156460_ok,t156461_ok,t156462_ok]
  decide +kernel
def t81119 : CertTree := (.conflictDup 0 4 7 10)
theorem t81119_ok : checkTreeNode 11 72 10 [1,4,6,8,0,2,0,7,9,3] [] [] t81119 = true := by
  decide +kernel
def t81118 : CertTree := (.conflictDup 1 4 5 8)
theorem t81118_ok : checkTreeNode 11 72 10 [1,4,6,8,0,2,9,7,0,3] [] [] t81118 = true := by
  decide +kernel
def t81117 : CertTree := (.conflictDup 0 3 4 6)
theorem t81117_ok : checkTreeNode 11 72 10 [1,4,6,8,9,2,0,7,0,3] [] [] t81117 = true := by
  decide +kernel
def t81116 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81116_ok : checkTreeNode 11 72 10 [1,4,6,8,0,2,0,7,0,3] [9] [] t81116 = true := by
  decide +kernel
def t81115 : CertTree := (.advance 1 3 t119588)
theorem t81115_ok : checkTreeNode 11 72 10 [1,4,6,0,7,2,0,8,0,3] [] [] t81115 = true := by
  dsimp only [t81115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119588_ok]
  decide +kernel
def t81114 : CertTree := (.conflictDup 1 4 7 9)
theorem t81114_ok : checkTreeNode 11 72 10 [1,4,6,7,0,2,0,8,9,3] [] [] t81114 = true := by
  decide +kernel
def t81113 : CertTree := (.conflictDup 1 4 6 8)
theorem t81113_ok : checkTreeNode 11 72 10 [1,4,6,7,0,2,9,8,0,3] [] [] t81113 = true := by
  decide +kernel
def t81112 : CertTree := (.conflictDup 0 3 4 6)
theorem t81112_ok : checkTreeNode 11 72 10 [1,4,6,7,9,2,0,8,0,3] [] [] t81112 = true := by
  decide +kernel
def t81111 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81111_ok : checkTreeNode 11 72 10 [1,4,6,7,0,2,0,8,0,3] [9] [] t81111 = true := by
  decide +kernel
def t80928 : CertTree := (.advance 7 9 t119350)
theorem t80928_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,0,7,3,6] [] [] t80928 = true := by
  dsimp only [t80928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119350_ok]
  decide +kernel
def t80927 : CertTree := (.branch false t119346 [(2,t119347),(4,t119348),(6,t119349)])
theorem t80927_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,0,8,3,6] [] [] t80927 = true := by
  dsimp only [t80927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119346_ok,t119347_ok,t119348_ok,t119349_ok]
  decide +kernel
def t80926 : CertTree := (.advance 5 7 t119345)
theorem t80926_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,8,0,3,6] [] [] t80926 = true := by
  dsimp only [t80926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119345_ok]
  decide +kernel
def t80925 : CertTree := (.advance 4 6 t119344)
theorem t80925_ok : checkTreeNode 11 72 10 [1,4,0,7,8,2,0,0,3,6] [] [] t80925 = true := by
  dsimp only [t80925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119344_ok]
  decide +kernel
def t80924 : CertTree := (.branch false t119340 [(4,t119341),(6,t119342),(7,t119343)])
theorem t80924_ok : checkTreeNode 11 72 10 [1,4,8,7,0,2,0,0,3,6] [] [] t80924 = true := by
  dsimp only [t80924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119340_ok,t119341_ok,t119342_ok,t119343_ok]
  decide +kernel
def t80923 : CertTree := (.advance 8 10 t119339)
theorem t80923_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,0,6,3,7] [] [] t80923 = true := by
  dsimp only [t80923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119339_ok]
  decide +kernel
def t80922 : CertTree := (.branch false t119335 [(2,t119336),(4,t119337),(6,t119338)])
theorem t80922_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,0,6,3,8] [] [] t80922 = true := by
  dsimp only [t80922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119335_ok,t119336_ok,t119337_ok,t119338_ok]
  decide +kernel
def t80921 : CertTree := (.dual 10001 [(909,p 0x44f24418820c2),(455,p 0x3cd24418820c2),(454,p 0x3c924318818c2)] [])
theorem t80921_ok : checkTreeNode 11 72 10 [1,4,0,0,0,2,6,9,3,7] [] [] t80921 = true := by
  decide +kernel
def t80920 : CertTree := (.advance 8 10 t119334)
theorem t80920_ok : checkTreeNode 11 72 10 [1,4,0,0,9,2,6,0,3,7] [] [] t80920 = true := by
  dsimp only [t80920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119334_ok]
  decide +kernel
def t80919 : CertTree := (.advance 8 10 t119333)
theorem t80919_ok : checkTreeNode 11 72 10 [1,4,0,9,0,2,6,0,3,7] [] [] t80919 = true := by
  dsimp only [t80919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119333_ok]
  decide +kernel
def t80918 : CertTree := (.advance 8 10 t119332)
theorem t80918_ok : checkTreeNode 11 72 10 [1,4,9,0,0,2,6,0,3,7] [] [] t80918 = true := by
  dsimp only [t80918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119332_ok]
  decide +kernel
def t80917 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t80917_ok : checkTreeNode 11 72 10 [1,4,0,0,0,2,6,0,3,7] [9] [] t80917 = true := by
  decide +kernel
def t80916 : CertTree := (.branch false t119328 [(2,t119329),(4,t119330),(7,t119331)])
theorem t80916_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,6,0,3,9] [] [] t80916 = true := by
  dsimp only [t80916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119328_ok,t119329_ok,t119330_ok,t119331_ok]
  decide +kernel
def t80915 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t80915_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,6,9,3,0] [] [] t80915 = true := by
  decide +kernel
def t80914 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t80914_ok : checkTreeNode 11 72 10 [1,4,0,7,9,2,6,0,3,0] [] [] t80914 = true := by
  decide +kernel
def t80913 : CertTree := (.dual 4999 [(156,p 0xa94a49529071483131ca40e51872883942),(469,p 0x1529492a4a0e25061e3148)] [])
theorem t80913_ok : checkTreeNode 11 72 10 [1,4,9,7,0,2,6,0,3,0] [] [] t80913 = true := by
  decide +kernel
def t80912 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t80912_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,6,0,3,0] [9] [] t80912 = true := by
  decide +kernel
def t80911 : CertTree := (.advance 8 10 t119327)
theorem t80911_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,9,3,7] [] [] t80911 = true := by
  dsimp only [t80911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119327_ok]
  decide +kernel
def t80910 : CertTree := (.advance 8 10 t119326)
theorem t80910_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,9,0,3,7] [] [] t80910 = true := by
  dsimp only [t80910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119326_ok]
  decide +kernel
def t80909 : CertTree := (.advance 8 10 t119325)
theorem t80909_ok : checkTreeNode 11 72 10 [1,4,0,9,6,2,0,0,3,7] [] [] t80909 = true := by
  dsimp only [t80909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119325_ok]
  decide +kernel
def t80908 : CertTree := (.advance 8 10 t119324)
theorem t80908_ok : checkTreeNode 11 72 10 [1,4,9,0,6,2,0,0,3,7] [] [] t80908 = true := by
  dsimp only [t80908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119324_ok]
  decide +kernel
def t80907 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80907_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,0,3,7] [9] [] t80907 = true := by
  decide +kernel
def t80906 : CertTree := (.advance 7 9 t119323)
theorem t80906_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,7,3,9] [] [] t80906 = true := by
  dsimp only [t80906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119323_ok]
  decide +kernel
def t80905 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t80905_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,9,7,3,0] [] [] t80905 = true := by
  decide +kernel
def t80904 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t80904_ok : checkTreeNode 11 72 10 [1,4,0,9,6,2,0,7,3,0] [] [] t80904 = true := by
  decide +kernel
def t80903 : CertTree := (.dual 10000 [(449,p 0xa94a48a520a94730939478c41862083102),(113,p 0x2a529229482649cc20e51a2106),(3708,p 0xa94a48739c2108)] [])
theorem t80903_ok : checkTreeNode 11 72 10 [1,4,9,0,6,2,0,7,3,0] [] [] t80903 = true := by
  decide +kernel
def t80902 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t80902_ok : checkTreeNode 11 72 10 [1,4,0,0,6,2,0,7,3,0] [9] [] t80902 = true := by
  decide +kernel
def t47381 : CertTree := (.conflictDup 0 3 8 10)
theorem t47381_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,0,7,8,3] [] [] t47381 = true := by
  decide +kernel
def t47380 : CertTree := (.conflictDup 1 3 5 7)
theorem t47380_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,8,7,0,3] [] [] t47380 = true := by
  decide +kernel
def t47379 : CertTree := (.conflictDup 1 3 4 6)
theorem t47379_ok : checkTreeNode 11 72 9 [1,4,6,0,8,2,0,7,0,3] [] [] t47379 = true := by
  decide +kernel
def t47378 : CertTree := (.branch false t81116 [(4,t81117),(6,t81118),(8,t81119)])
theorem t47378_ok : checkTreeNode 11 72 9 [1,4,6,8,0,2,0,7,0,3] [] [] t47378 = true := by
  dsimp only [t47378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81116_ok,t81117_ok,t81118_ok,t81119_ok]
  decide +kernel
def t47377 : CertTree := (.dual 16 [(1,p 0xa94941324e61e68c41862082102),(1,p 0x54a4a0890730f24420c2104),(1,p 0x54a4a078e730d24420c2104),(1,p 0x52523c7398314a)] [])
theorem t47377_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,0,7,0,3] [8] [] t47377 = true := by
  decide +kernel
def t47376 : CertTree := (.conflictDup 0 3 8 10)
theorem t47376_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,7,0,8,3] [] [] t47376 = true := by
  decide +kernel
def t47375 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t47375_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,7,8,0,3] [] [] t47375 = true := by
  decide +kernel
def t47374 : CertTree := (.conflictDup 1 3 4 6)
theorem t47374_ok : checkTreeNode 11 72 9 [1,4,6,0,8,2,7,0,0,3] [] [] t47374 = true := by
  decide +kernel
def t47373 : CertTree := (.dual 4 [(1,p 0x2a8908388418314a),(1,p 0x548420314a)] [])
theorem t47373_ok : checkTreeNode 11 72 9 [1,4,6,8,0,2,7,0,0,3] [] [] t47373 = true := by
  decide +kernel
def t47372 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t47372_ok : checkTreeNode 11 72 9 [1,4,6,0,0,2,7,0,0,3] [8] [] t47372 = true := by
  decide +kernel
def t47371 : CertTree := (.conflictDup 0 3 8 10)
theorem t47371_ok : checkTreeNode 11 72 9 [1,4,6,0,7,2,0,0,8,3] [] [] t47371 = true := by
  decide +kernel
def t47370 : CertTree := (.advance 4 6 t81115)
theorem t47370_ok : checkTreeNode 11 72 9 [1,4,6,0,7,2,0,8,0,3] [] [] t47370 = true := by
  dsimp only [t47370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81115_ok]
  decide +kernel
def t47369 : CertTree := (.conflictDup 1 3 5 7)
theorem t47369_ok : checkTreeNode 11 72 9 [1,4,6,0,7,2,8,0,0,3] [] [] t47369 = true := by
  decide +kernel
def t47368 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t47368_ok : checkTreeNode 11 72 9 [1,4,6,8,7,2,0,0,0,3] [] [] t47368 = true := by
  decide +kernel
def t47367 : CertTree := (.dual 16 [(1,p 0xaaa992730739468c41862082102),(1,p 0x55544839839ca24420c2104),(1,p 0x2aa9e39cc24420c2104),(1,p 0x2a89e39cc)] [])
theorem t47367_ok : checkTreeNode 11 72 9 [1,4,6,0,7,2,0,0,0,3] [8] [] t47367 = true := by
  decide +kernel
def t47366 : CertTree := (.conflictDup 0 3 8 10)
theorem t47366_ok : checkTreeNode 11 72 9 [1,4,6,7,0,2,0,0,8,3] [] [] t47366 = true := by
  decide +kernel
def t47365 : CertTree := (.branch false t81111 [(4,t81112),(6,t81113),(8,t81114)])
theorem t47365_ok : checkTreeNode 11 72 9 [1,4,6,7,0,2,0,8,0,3] [] [] t47365 = true := by
  dsimp only [t47365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81111_ok,t81112_ok,t81113_ok,t81114_ok]
  decide +kernel
def t47364 : CertTree := (.conflictDup 1 3 5 7)
theorem t47364_ok : checkTreeNode 11 72 9 [1,4,6,7,0,2,8,0,0,3] [] [] t47364 = true := by
  decide +kernel
def t47363 : CertTree := (.conflictDup 1 3 4 6)
theorem t47363_ok : checkTreeNode 11 72 9 [1,4,6,7,8,2,0,0,0,3] [] [] t47363 = true := by
  decide +kernel
def t47362 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t47362_ok : checkTreeNode 11 72 9 [1,4,6,7,0,2,0,0,0,3] [8] [] t47362 = true := by
  decide +kernel
def t47241 : CertTree := (.conflictDup 5 7 7 9)
theorem t47241_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,8,7,3,6] [] [] t47241 = true := by
  decide +kernel
def t47240 : CertTree := (.conflictDup 4 6 7 9)
theorem t47240_ok : checkTreeNode 11 72 9 [1,4,0,0,8,2,0,7,3,6] [] [] t47240 = true := by
  decide +kernel
def t47239 : CertTree := (.advance 8 10 t80928)
theorem t47239_ok : checkTreeNode 11 72 9 [1,4,0,8,0,2,0,7,3,6] [] [] t47239 = true := by
  dsimp only [t47239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80928_ok]
  decide +kernel
def t47238 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t47238_ok : checkTreeNode 11 72 9 [1,4,8,0,0,2,0,7,3,6] [] [] t47238 = true := by
  decide +kernel
def t47237 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t47237_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,0,7,3,6] [8] [] t47237 = true := by
  decide +kernel
def t47236 : CertTree := (.advance 8 10 t80927)
theorem t47236_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,8,3,6] [] [] t47236 = true := by
  dsimp only [t47236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80927_ok]
  decide +kernel
def t47235 : CertTree := (.advance 8 10 t80926)
theorem t47235_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,8,0,3,6] [] [] t47235 = true := by
  dsimp only [t47235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80926_ok]
  decide +kernel
def t47234 : CertTree := (.advance 8 10 t80925)
theorem t47234_ok : checkTreeNode 11 72 9 [1,4,0,7,8,2,0,0,3,6] [] [] t47234 = true := by
  dsimp only [t47234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80925_ok]
  decide +kernel
def t47233 : CertTree := (.advance 8 10 t80924)
theorem t47233_ok : checkTreeNode 11 72 9 [1,4,8,7,0,2,0,0,3,6] [] [] t47233 = true := by
  dsimp only [t47233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80924_ok]
  decide +kernel
def t47232 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t47232_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,0,3,6] [8] [] t47232 = true := by
  decide +kernel
def t47231 : CertTree := (.conflictDup 5 7 8 10)
theorem t47231_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,8,6,3,7] [] [] t47231 = true := by
  decide +kernel
def t47230 : CertTree := (.conflictDup 4 6 8 10)
theorem t47230_ok : checkTreeNode 11 72 9 [1,4,0,0,8,2,0,6,3,7] [] [] t47230 = true := by
  decide +kernel
def t47229 : CertTree := (.advance 7 9 t80923)
theorem t47229_ok : checkTreeNode 11 72 9 [1,4,0,8,0,2,0,6,3,7] [] [] t47229 = true := by
  dsimp only [t47229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80923_ok]
  decide +kernel
def t47228 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t47228_ok : checkTreeNode 11 72 9 [1,4,8,0,0,2,0,6,3,7] [] [] t47228 = true := by
  decide +kernel
def t47227 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t47227_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,0,6,3,7] [8] [] t47227 = true := by
  decide +kernel
def t47226 : CertTree := (.advance 7 9 t80922)
theorem t47226_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,6,3,8] [] [] t47226 = true := by
  dsimp only [t47226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80922_ok]
  decide +kernel
def t47225 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47225_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,8,6,3,0] [] [] t47225 = true := by
  decide +kernel
def t47224 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t47224_ok : checkTreeNode 11 72 9 [1,4,0,7,8,2,0,6,3,0] [] [] t47224 = true := by
  decide +kernel
def t47223 : CertTree := (.dual 9999 [(833,p 0x15294914a41324e61a2948),(2500,p 0x15294914a40f1ce61a2948)] [])
theorem t47223_ok : checkTreeNode 11 72 9 [1,4,8,7,0,2,0,6,3,0] [] [] t47223 = true := by
  decide +kernel
def t47222 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t47222_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,6,3,0] [8] [] t47222 = true := by
  decide +kernel
def t47221 : CertTree := (.branch false t80917 [(2,t80918),(3,t80919),(4,t80920),(7,t80921)])
theorem t47221_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,6,0,3,7] [] [] t47221 = true := by
  dsimp only [t47221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80917_ok,t80918_ok,t80919_ok,t80920_ok,t80921_ok]
  decide +kernel
def t47220 : CertTree := (.branch false t80912 [(2,t80913),(4,t80914),(7,t80915),(9,t80916)])
theorem t47220_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,6,0,3,0] [] [] t47220 = true := by
  dsimp only [t47220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80912_ok,t80913_ok,t80914_ok,t80915_ok,t80916_ok]
  decide +kernel
def t47219 : CertTree := (.branch false t80907 [(2,t80908),(3,t80909),(6,t80910),(7,t80911)])
theorem t47219_ok : checkTreeNode 11 72 9 [1,4,0,0,6,2,0,0,3,7] [] [] t47219 = true := by
  dsimp only [t47219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80907_ok,t80908_ok,t80909_ok,t80910_ok,t80911_ok]
  decide +kernel
def t47218 : CertTree := (.branch false t80902 [(2,t80903),(3,t80904),(6,t80905),(9,t80906)])
theorem t47218_ok : checkTreeNode 11 72 9 [1,4,0,0,6,2,0,7,3,0] [] [] t47218 = true := by
  dsimp only [t47218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80902_ok,t80903_ok,t80904_ok,t80905_ok,t80906_ok]
  decide +kernel
def t23768 : CertTree := (.conflictDup 1 3 8 10)
theorem t23768_ok : checkTreeNode 11 72 8 [1,4,6,0,0,2,0,0,7,3] [] [] t23768 = true := by
  decide +kernel
def t23767 : CertTree := (.branch false t47377 [(3,t47378),(4,t47379),(6,t47380),(8,t47381)])
theorem t23767_ok : checkTreeNode 11 72 8 [1,4,6,0,0,2,0,7,0,3] [] [] t23767 = true := by
  dsimp only [t23767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47377_ok,t47378_ok,t47379_ok,t47380_ok,t47381_ok]
  decide +kernel
def t23766 : CertTree := (.branch false t47372 [(3,t47373),(4,t47374),(7,t47375),(8,t47376)])
theorem t23766_ok : checkTreeNode 11 72 8 [1,4,6,0,0,2,7,0,0,3] [] [] t23766 = true := by
  dsimp only [t23766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47372_ok,t47373_ok,t47374_ok,t47375_ok,t47376_ok]
  decide +kernel
def t23765 : CertTree := (.branch false t47367 [(3,t47368),(6,t47369),(7,t47370),(8,t47371)])
theorem t23765_ok : checkTreeNode 11 72 8 [1,4,6,0,7,2,0,0,0,3] [] [] t23765 = true := by
  dsimp only [t23765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47367_ok,t47368_ok,t47369_ok,t47370_ok,t47371_ok]
  decide +kernel
def t23764 : CertTree := (.branch false t47362 [(4,t47363),(6,t47364),(7,t47365),(8,t47366)])
theorem t23764_ok : checkTreeNode 11 72 8 [1,4,6,7,0,2,0,0,0,3] [] [] t23764 = true := by
  dsimp only [t23764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47362_ok,t47363_ok,t47364_ok,t47365_ok,t47366_ok]
  decide +kernel
def t23763 : CertTree := (.dual 16 [(1,p 0x1555324e61e68c41862082102),(1,p 0xaaa890730f24420c2104),(1,p 0xaaa78e730d24420c2104),(1,p 0x5513c7398314a)] [])
theorem t23763_ok : checkTreeNode 11 72 8 [1,4,6,0,0,2,0,0,0,3] [7] [] t23763 = true := by
  decide +kernel
def t23668 : CertTree := (.branch false t47237 [(2,t47238),(3,t47239),(4,t47240),(6,t47241)])
theorem t23668_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,7,3,6] [] [] t23668 = true := by
  dsimp only [t23668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47237_ok,t47238_ok,t47239_ok,t47240_ok,t47241_ok]
  decide +kernel
def t23667 : CertTree := (.conflictDup 5 7 8 10)
theorem t23667_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,7,0,3,6] [] [] t23667 = true := by
  decide +kernel
def t23666 : CertTree := (.conflictDup 4 6 8 10)
theorem t23666_ok : checkTreeNode 11 72 8 [1,4,0,0,7,2,0,0,3,6] [] [] t23666 = true := by
  decide +kernel
def t23665 : CertTree := (.branch false t47232 [(2,t47233),(4,t47234),(6,t47235),(7,t47236)])
theorem t23665_ok : checkTreeNode 11 72 8 [1,4,0,7,0,2,0,0,3,6] [] [] t23665 = true := by
  dsimp only [t23665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47232_ok,t47233_ok,t47234_ok,t47235_ok,t47236_ok]
  decide +kernel
def t23664 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t23664_ok : checkTreeNode 11 72 8 [1,4,7,0,0,2,0,0,3,6] [] [] t23664 = true := by
  decide +kernel
def t23663 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23663_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,0,3,6] [7] [] t23663 = true := by
  decide +kernel
def t23662 : CertTree := (.branch false t47227 [(2,t47228),(3,t47229),(4,t47230),(6,t47231)])
theorem t23662_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,6,3,7] [] [] t23662 = true := by
  dsimp only [t23662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47227_ok,t47228_ok,t47229_ok,t47230_ok,t47231_ok]
  decide +kernel
def t23661 : CertTree := (.conflictDup 5 7 7 9)
theorem t23661_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,7,6,3,0] [] [] t23661 = true := by
  decide +kernel
def t23660 : CertTree := (.conflictDup 4 6 7 9)
theorem t23660_ok : checkTreeNode 11 72 8 [1,4,0,0,7,2,0,6,3,0] [] [] t23660 = true := by
  decide +kernel
def t23659 : CertTree := (.branch false t47222 [(2,t47223),(4,t47224),(6,t47225),(9,t47226)])
theorem t23659_ok : checkTreeNode 11 72 8 [1,4,0,7,0,2,0,6,3,0] [] [] t23659 = true := by
  dsimp only [t23659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47222_ok,t47223_ok,t47224_ok,t47225_ok,t47226_ok]
  decide +kernel
def t23658 : CertTree := (.dual 2 [(1,p 0x2a52923c73986922106)] [])
theorem t23658_ok : checkTreeNode 11 72 8 [1,4,7,0,0,2,0,6,3,0] [] [] t23658 = true := by
  decide +kernel
def t23657 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t23657_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,6,3,0] [7] [] t23657 = true := by
  decide +kernel
def t23656 : CertTree := (.advance 5 7 t47221)
theorem t23656_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,6,0,3,7] [] [] t23656 = true := by
  dsimp only [t23656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47221_ok]
  decide +kernel
def t23655 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t23655_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,6,7,3,0] [] [] t23655 = true := by
  decide +kernel
def t23654 : CertTree := (.dual 10006 [(278,p 0x1529492a520e290614829334618830c2),(278,p 0x1529492a520e250612828f34618830c2),(1111,p 0x54a524990838b1c318818c2),(5000,p 0x5294)] [])
theorem t23654_ok : checkTreeNode 11 72 8 [1,4,0,0,7,2,6,0,3,0] [] [] t23654 = true := by
  decide +kernel
def t23653 : CertTree := (.advance 5 7 t47220)
theorem t23653_ok : checkTreeNode 11 72 8 [1,4,0,7,0,2,6,0,3,0] [] [] t23653 = true := by
  dsimp only [t23653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47220_ok]
  decide +kernel
def t23652 : CertTree := (.dual 9 [(1,p 0x1529492a4a0e25061e68841842082102),(1,p 0x2a529225081a2108),(2,p 0x152949162108)] [])
theorem t23652_ok : checkTreeNode 11 72 8 [1,4,7,0,0,2,6,0,3,0] [] [] t23652 = true := by
  decide +kernel
def t23651 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t23651_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,6,0,3,0] [7] [] t23651 = true := by
  decide +kernel
def t23650 : CertTree := (.advance 4 6 t47219)
theorem t23650_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,0,3,7] [] [] t23650 = true := by
  dsimp only [t23650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47219_ok]
  decide +kernel
def t23649 : CertTree := (.advance 4 6 t47218)
theorem t23649_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,7,3,0] [] [] t23649 = true := by
  dsimp only [t23649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47218_ok]
  decide +kernel
def t23648 : CertTree := (.dual 10006 [(278,p 0x1529492a520e290614829334618830c2),(278,p 0x1529492a520e250612828f34618830c2),(1111,p 0x54a524990838b1c318818c2),(5000,p 0x5294)] [])
theorem t23648_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,7,0,3,0] [] [] t23648 = true := by
  decide +kernel
def t23647 : CertTree := (.dual 9999 [(417,p 0x1529492aa94730939441c834618830c2),(416,p 0x1529492aa92730939439c834618830c2),(834,p 0xa5284210),(5416,p 0x5294)] [])
theorem t23647_ok : checkTreeNode 11 72 8 [1,4,0,7,6,2,0,0,3,0] [] [] t23647 = true := by
  decide +kernel
def t23646 : CertTree := (.dual 20 [(1,p 0x1529492a992730739478c41862083102),(1,p 0xa94a4953c73982908),(5,p 0xa94a4933c73982108),(4,p 0x5294)] [])
theorem t23646_ok : checkTreeNode 11 72 8 [1,4,7,0,6,2,0,0,3,0] [] [] t23646 = true := by
  decide +kernel
def t23645 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t23645_ok : checkTreeNode 11 72 8 [1,4,0,0,6,2,0,0,3,0] [7] [] t23645 = true := by
  decide +kernel
def t9350 : CertTree := (.branch false t23763 [(3,t23764),(4,t23765),(6,t23766),(7,t23767),(8,t23768)])
theorem t9350_ok : checkTreeNode 11 72 7 [1,4,6,0,0,2,0,0,0,3] [] [] t9350 = true := by
  dsimp only [t9350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23763_ok,t23764_ok,t23765_ok,t23766_ok,t23767_ok,t23768_ok]
  decide +kernel
def t9349 : CertTree := (.dual 10002 [(1429,p 0x2aaa241cc3cd24418820c2),(1428,p 0x5513c739869218c6),(1429,p 0x264210)] [])
theorem t9349_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,0,0,3] [6] [] t9349 = true := by
  decide +kernel
def t9249 : CertTree := (.branch false t23663 [(2,t23664),(3,t23665),(4,t23666),(6,t23667),(7,t23668)])
theorem t9249_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,0,3,6] [] [] t9249 = true := by
  dsimp only [t9249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23663_ok,t23664_ok,t23665_ok,t23666_ok,t23667_ok,t23668_ok]
  decide +kernel
def t9248 : CertTree := (.branch false t23657 [(2,t23658),(3,t23659),(4,t23660),(6,t23661),(9,t23662)])
theorem t9248_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,6,3,0] [] [] t9248 = true := by
  dsimp only [t9248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23657_ok,t23658_ok,t23659_ok,t23660_ok,t23661_ok,t23662_ok]
  decide +kernel
def t9247 : CertTree := (.branch false t23651 [(2,t23652),(3,t23653),(4,t23654),(7,t23655),(9,t23656)])
theorem t9247_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,6,0,3,0] [] [] t9247 = true := by
  dsimp only [t9247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23651_ok,t23652_ok,t23653_ok,t23654_ok,t23655_ok,t23656_ok]
  decide +kernel
def t9246 : CertTree := (.branch false t23645 [(2,t23646),(3,t23647),(6,t23648),(7,t23649),(9,t23650)])
theorem t9246_ok : checkTreeNode 11 72 7 [1,4,0,0,6,2,0,0,3,0] [] [] t9246 = true := by
  dsimp only [t9246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23645_ok,t23646_ok,t23647_ok,t23648_ok,t23649_ok,t23650_ok]
  decide +kernel
end Pure11L72
