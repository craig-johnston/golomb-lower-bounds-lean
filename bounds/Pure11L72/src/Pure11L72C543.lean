import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t133800 : CertTree := (.conflictDup 4 6 6 9)
theorem t133800_ok : checkTreeNode 11 72 11 [2,1,0,5,9,10,4,8,7,6] [] [] t133800 = true := by
  decide +kernel
def t133799 : CertTree := (.conflictDup 0 3 8 10)
theorem t133799_ok : checkTreeNode 11 72 11 [2,1,10,5,9,0,4,8,7,6] [] [] t133799 = true := by
  decide +kernel
def t133798 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133798_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,4,8,7,6] [10] [] t133798 = true := by
  decide +kernel
def t133797 : CertTree := (.conflictDup 4 6 7 9)
theorem t133797_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,4,10,7,6] [] [] t133797 = true := by
  decide +kernel
def t133796 : CertTree := (.conflictDup 0 3 8 10)
theorem t133796_ok : checkTreeNode 11 72 11 [2,1,10,5,9,8,4,0,7,6] [] [] t133796 = true := by
  decide +kernel
def t133795 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133795_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,4,0,7,6] [10] [] t133795 = true := by
  decide +kernel
def t133794 : CertTree := (.conflictDup 3 5 7 9)
theorem t133794_ok : checkTreeNode 11 72 11 [2,1,0,5,10,9,4,7,8,6] [] [] t133794 = true := by
  decide +kernel
def t133793 : CertTree := (.conflictDup 2 4 7 9)
theorem t133793_ok : checkTreeNode 11 72 11 [2,1,10,5,0,9,4,7,8,6] [] [] t133793 = true := by
  decide +kernel
def t133792 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133792_ok : checkTreeNode 11 72 11 [2,1,0,5,0,9,4,7,8,6] [10] [] t133792 = true := by
  decide +kernel
def t133791 : CertTree := (.conflictDup 3 5 8 10)
theorem t133791_ok : checkTreeNode 11 72 11 [2,1,0,5,10,8,4,7,9,6] [] [] t133791 = true := by
  decide +kernel
def t133790 : CertTree := (.conflictDup 2 4 8 10)
theorem t133790_ok : checkTreeNode 11 72 11 [2,1,10,5,0,8,4,7,9,6] [] [] t133790 = true := by
  decide +kernel
def t133789 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133789_ok : checkTreeNode 11 72 11 [2,1,0,5,0,8,4,7,9,6] [10] [] t133789 = true := by
  decide +kernel
def t133788 : CertTree := (.conflictDup 4 7 7 10)
theorem t133788_ok : checkTreeNode 11 72 11 [2,1,0,5,8,10,4,7,9,6] [] [] t133788 = true := by
  decide +kernel
def t133787 : CertTree := (.conflictDup 2 4 8 10)
theorem t133787_ok : checkTreeNode 11 72 11 [2,1,10,5,8,0,4,7,9,6] [] [] t133787 = true := by
  decide +kernel
def t133786 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133786_ok : checkTreeNode 11 72 11 [2,1,0,5,8,0,4,7,9,6] [10] [] t133786 = true := by
  decide +kernel
def t133785 : CertTree := (.conflictDup 4 6 7 9)
theorem t133785_ok : checkTreeNode 11 72 11 [2,1,0,5,10,7,4,9,8,6] [] [] t133785 = true := by
  decide +kernel
def t133784 : CertTree := (.conflictDup 0 3 6 8)
theorem t133784_ok : checkTreeNode 11 72 11 [2,1,10,5,0,7,4,9,8,6] [] [] t133784 = true := by
  decide +kernel
def t133783 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133783_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,4,9,8,6] [10] [] t133783 = true := by
  decide +kernel
def t133782 : CertTree := (.conflictDup 3 5 8 10)
theorem t133782_ok : checkTreeNode 11 72 11 [2,1,0,5,10,7,4,8,9,6] [] [] t133782 = true := by
  decide +kernel
def t133781 : CertTree := (.conflictDup 2 4 8 10)
theorem t133781_ok : checkTreeNode 11 72 11 [2,1,10,5,0,7,4,8,9,6] [] [] t133781 = true := by
  decide +kernel
def t133780 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133780_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,4,8,9,6] [10] [] t133780 = true := by
  decide +kernel
def t133779 : CertTree := (.conflictDup 5 7 8 10)
theorem t133779_ok : checkTreeNode 11 72 11 [2,1,0,5,7,10,4,9,8,6] [] [] t133779 = true := by
  decide +kernel
def t133778 : CertTree := (.conflictDup 1 5 7 10)
theorem t133778_ok : checkTreeNode 11 72 11 [2,1,10,5,7,0,4,9,8,6] [] [] t133778 = true := by
  decide +kernel
def t133777 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133777_ok : checkTreeNode 11 72 11 [2,1,0,5,7,0,4,9,8,6] [10] [] t133777 = true := by
  decide +kernel
def t133776 : CertTree := (.conflictDup 6 8 8 10)
theorem t133776_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,4,10,8,6] [] [] t133776 = true := by
  decide +kernel
def t133775 : CertTree := (.conflictDup 0 3 5 7)
theorem t133775_ok : checkTreeNode 11 72 11 [2,1,10,5,7,9,4,0,8,6] [] [] t133775 = true := by
  decide +kernel
def t133774 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133774_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,4,0,8,6] [10] [] t133774 = true := by
  decide +kernel
def t133773 : CertTree := (.conflictDup 3 5 6 8)
theorem t133773_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,4,10,6,7] [] [] t133773 = true := by
  decide +kernel
def t133772 : CertTree := (.conflictDup 0 3 8 10)
theorem t133772_ok : checkTreeNode 11 72 11 [2,1,10,5,9,8,4,0,6,7] [] [] t133772 = true := by
  decide +kernel
def t133771 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133771_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,4,0,6,7] [10] [] t133771 = true := by
  decide +kernel
def t94459 : CertTree := (.conflictDup 5 7 8 10)
theorem t94459_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,4,8,7,6] [] [] t94459 = true := by
  decide +kernel
def t94458 : CertTree := (.branch false t133798 [(2,t133799),(5,t133800)])
theorem t94458_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,4,8,7,6] [] [] t94458 = true := by
  dsimp only [t94458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133798_ok,t133799_ok,t133800_ok]
  decide +kernel
def t94457 : CertTree := (.conflictDup 1 4 7 9)
theorem t94457_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,4,8,7,6] [] [] t94457 = true := by
  decide +kernel
def t94456 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94456_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,4,8,7,6] [9] [] t94456 = true := by
  decide +kernel
def t94455 : CertTree := (.conflictDup 6 8 8 10)
theorem t94455_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,4,9,7,6] [] [] t94455 = true := by
  decide +kernel
def t94454 : CertTree := (.branch false t133795 [(2,t133796),(7,t133797)])
theorem t94454_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,4,0,7,6] [] [] t94454 = true := by
  dsimp only [t94454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133795_ok,t133796_ok,t133797_ok]
  decide +kernel
def t94453 : CertTree := (.conflictDup 0 3 5 7)
theorem t94453_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,4,0,7,6] [] [] t94453 = true := by
  decide +kernel
def t94452 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94452_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,4,0,7,6] [9] [] t94452 = true := by
  decide +kernel
def t94451 : CertTree := (.branch false t133792 [(2,t133793),(4,t133794)])
theorem t94451_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,4,7,8,6] [] [] t94451 = true := by
  dsimp only [t94451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133792_ok,t133793_ok,t133794_ok]
  decide +kernel
def t94450 : CertTree := (.conflictDup 3 5 8 10)
theorem t94450_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,4,7,8,6] [] [] t94450 = true := by
  decide +kernel
def t94449 : CertTree := (.conflictDup 2 4 8 10)
theorem t94449_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,4,7,8,6] [] [] t94449 = true := by
  decide +kernel
def t94448 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94448_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,4,7,8,6] [9] [] t94448 = true := by
  decide +kernel
def t94447 : CertTree := (.branch false t133789 [(2,t133790),(4,t133791)])
theorem t94447_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,4,7,9,6] [] [] t94447 = true := by
  dsimp only [t94447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133789_ok,t133790_ok,t133791_ok]
  decide +kernel
def t94446 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t94446_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,4,7,0,6] [] [] t94446 = true := by
  decide +kernel
def t94445 : CertTree := (.conflictDup 0 3 5 7)
theorem t94445_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,4,7,0,6] [] [] t94445 = true := by
  decide +kernel
def t94444 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94444_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,4,7,0,6] [9] [] t94444 = true := by
  decide +kernel
def t94443 : CertTree := (.branch false t133786 [(2,t133787),(5,t133788)])
theorem t94443_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,4,7,9,6] [] [] t94443 = true := by
  dsimp only [t94443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133786_ok,t133787_ok,t133788_ok]
  decide +kernel
def t94442 : CertTree := (.conflictDup 3 5 5 7)
theorem t94442_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,4,7,0,6] [] [] t94442 = true := by
  decide +kernel
def t94441 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t94441_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,4,7,0,6] [] [] t94441 = true := by
  decide +kernel
def t94440 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94440_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,4,7,0,6] [9] [] t94440 = true := by
  decide +kernel
def t94439 : CertTree := (.branch false t133783 [(2,t133784),(4,t133785)])
theorem t94439_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,4,9,8,6] [] [] t94439 = true := by
  dsimp only [t94439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133783_ok,t133784_ok,t133785_ok]
  decide +kernel
def t94438 : CertTree := (.conflictDup 3 5 8 10)
theorem t94438_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,4,0,8,6] [] [] t94438 = true := by
  decide +kernel
def t94437 : CertTree := (.conflictDup 2 4 8 10)
theorem t94437_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,4,0,8,6] [] [] t94437 = true := by
  decide +kernel
def t94436 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94436_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,4,0,8,6] [9] [] t94436 = true := by
  decide +kernel
def t94435 : CertTree := (.branch false t133780 [(2,t133781),(4,t133782)])
theorem t94435_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,4,8,9,6] [] [] t94435 = true := by
  dsimp only [t94435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133780_ok,t133781_ok,t133782_ok]
  decide +kernel
def t94434 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t94434_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,4,8,0,6] [] [] t94434 = true := by
  decide +kernel
def t94433 : CertTree := (.conflictDup 0 3 6 8)
theorem t94433_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,4,8,0,6] [] [] t94433 = true := by
  decide +kernel
def t94432 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94432_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,4,8,0,6] [9] [] t94432 = true := by
  decide +kernel
def t94431 : CertTree := (.conflictDup 4 6 8 10)
theorem t94431_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,4,0,9,6] [] [] t94431 = true := by
  decide +kernel
def t94430 : CertTree := (.conflictDup 3 5 6 8)
theorem t94430_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,4,9,0,6] [] [] t94430 = true := by
  decide +kernel
def t94429 : CertTree := (.conflictDup 1 4 4 6)
theorem t94429_ok : checkTreeNode 11 72 10 [2,1,9,5,8,7,4,0,0,6] [] [] t94429 = true := by
  decide +kernel
def t94428 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94428_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,4,0,0,6] [9] [] t94428 = true := by
  decide +kernel
def t94427 : CertTree := (.branch false t133777 [(2,t133778),(5,t133779)])
theorem t94427_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,4,9,8,6] [] [] t94427 = true := by
  dsimp only [t94427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133777_ok,t133778_ok,t133779_ok]
  decide +kernel
def t94426 : CertTree := (.branch false t133774 [(2,t133775),(7,t133776)])
theorem t94426_ok : checkTreeNode 11 72 10 [2,1,0,5,7,9,4,0,8,6] [] [] t94426 = true := by
  dsimp only [t94426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133774_ok,t133775_ok,t133776_ok]
  decide +kernel
def t94425 : CertTree := (.conflictDup 2 4 8 10)
theorem t94425_ok : checkTreeNode 11 72 10 [2,1,9,5,7,0,4,0,8,6] [] [] t94425 = true := by
  decide +kernel
def t94424 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t94424_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,4,0,8,6] [9] [] t94424 = true := by
  decide +kernel
def t94423 : CertTree := (.conflictDup 5 7 8 10)
theorem t94423_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,4,8,6,7] [] [] t94423 = true := by
  decide +kernel
def t94422 : CertTree := (.conflictDup 3 5 7 9)
theorem t94422_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,4,8,6,7] [] [] t94422 = true := by
  decide +kernel
def t94421 : CertTree := (.conflictDup 2 4 7 9)
theorem t94421_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,4,8,6,7] [] [] t94421 = true := by
  decide +kernel
def t94420 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94420_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,4,8,6,7] [9] [] t94420 = true := by
  decide +kernel
def t94419 : CertTree := (.conflictDup 6 8 8 10)
theorem t94419_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,4,9,6,7] [] [] t94419 = true := by
  decide +kernel
def t94418 : CertTree := (.branch false t133771 [(2,t133772),(7,t133773)])
theorem t94418_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,4,0,6,7] [] [] t94418 = true := by
  dsimp only [t94418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133771_ok,t133772_ok,t133773_ok]
  decide +kernel
def t94417 : CertTree := (.conflictDup 0 3 5 7)
theorem t94417_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,4,0,6,7] [] [] t94417 = true := by
  decide +kernel
def t94416 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94416_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,4,0,6,7] [9] [] t94416 = true := by
  decide +kernel
def t94415 : CertTree := (.conflictDup 5 7 7 9)
theorem t94415_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,4,7,6,8] [] [] t94415 = true := by
  decide +kernel
def t94414 : CertTree := (.conflictDup 3 5 8 10)
theorem t94414_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,4,7,6,8] [] [] t94414 = true := by
  decide +kernel
def t94413 : CertTree := (.conflictDup 2 4 8 10)
theorem t94413_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,4,7,6,8] [] [] t94413 = true := by
  decide +kernel
def t94412 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94412_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,4,7,6,8] [9] [] t94412 = true := by
  decide +kernel
def t94411 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94411_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,4,9,6,8] [] [] t94411 = true := by
  decide +kernel
def t94410 : CertTree := (.conflictDup 3 5 8 10)
theorem t94410_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,4,0,6,8] [] [] t94410 = true := by
  decide +kernel
def t94409 : CertTree := (.conflictDup 2 4 8 10)
theorem t94409_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,4,0,6,8] [] [] t94409 = true := by
  decide +kernel
def t94408 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94408_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,4,0,6,8] [9] [] t94408 = true := by
  decide +kernel
def t94407 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94407_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,4,6,8,7] [] [] t94407 = true := by
  decide +kernel
def t94406 : CertTree := (.conflictDup 3 5 7 9)
theorem t94406_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,4,6,8,7] [] [] t94406 = true := by
  decide +kernel
def t94405 : CertTree := (.conflictDup 1 4 8 10)
theorem t94405_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,4,6,8,7] [] [] t94405 = true := by
  decide +kernel
def t94404 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94404_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,4,6,8,7] [9] [] t94404 = true := by
  decide +kernel
def t94403 : CertTree := (.conflictDup 5 7 7 9)
theorem t94403_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,4,6,7,8] [] [] t94403 = true := by
  decide +kernel
def t94402 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t94402_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,4,6,7,8] [] [] t94402 = true := by
  decide +kernel
def t94401 : CertTree := (.conflictDup 1 4 8 10)
theorem t94401_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,4,6,7,8] [] [] t94401 = true := by
  decide +kernel
def t94400 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94400_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,4,6,7,8] [9] [] t94400 = true := by
  decide +kernel
def t94399 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t94399_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,4,9,8,7] [] [] t94399 = true := by
  decide +kernel
def t94398 : CertTree := (.conflictDup 4 6 8 10)
theorem t94398_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,4,0,8,7] [] [] t94398 = true := by
  decide +kernel
def t94397 : CertTree := (.conflictDup 1 4 8 10)
theorem t94397_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,4,0,8,7] [] [] t94397 = true := by
  decide +kernel
def t94396 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94396_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,4,0,8,7] [9] [] t94396 = true := by
  decide +kernel
def t94395 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t94395_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,4,9,7,8] [] [] t94395 = true := by
  decide +kernel
def t94394 : CertTree := (.conflictDup 4 6 8 10)
theorem t94394_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,4,0,7,8] [] [] t94394 = true := by
  decide +kernel
def t94393 : CertTree := (.conflictDup 1 4 8 10)
theorem t94393_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,4,0,7,8] [] [] t94393 = true := by
  decide +kernel
def t94392 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94392_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,4,0,7,8] [9] [] t94392 = true := by
  decide +kernel
def t57416 : CertTree := (.branch false t94456 [(2,t94457),(4,t94458),(5,t94459)])
theorem t57416_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,8,7,6] [] [] t57416 = true := by
  dsimp only [t57416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94456_ok,t94457_ok,t94458_ok,t94459_ok]
  decide +kernel
def t57415 : CertTree := (.branch false t94452 [(2,t94453),(4,t94454),(7,t94455)])
theorem t57415_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,4,0,7,6] [] [] t57415 = true := by
  dsimp only [t57415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94452_ok,t94453_ok,t94454_ok,t94455_ok]
  decide +kernel
def t57414 : CertTree := (.conflictDup 3 5 8 10)
theorem t57414_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,4,0,7,6] [] [] t57414 = true := by
  decide +kernel
def t57413 : CertTree := (.conflictDup 2 4 8 10)
theorem t57413_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,4,0,7,6] [] [] t57413 = true := by
  decide +kernel
def t57412 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t57412_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,0,7,6] [8] [] t57412 = true := by
  decide +kernel
def t57411 : CertTree := (.branch false t94448 [(2,t94449),(4,t94450),(5,t94451)])
theorem t57411_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,7,8,6] [] [] t57411 = true := by
  dsimp only [t57411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94448_ok,t94449_ok,t94450_ok,t94451_ok]
  decide +kernel
def t57410 : CertTree := (.branch false t94444 [(2,t94445),(4,t94446),(8,t94447)])
theorem t57410_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,4,7,0,6] [] [] t57410 = true := by
  dsimp only [t57410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94444_ok,t94445_ok,t94446_ok,t94447_ok]
  decide +kernel
def t57409 : CertTree := (.branch false t94440 [(2,t94441),(5,t94442),(8,t94443)])
theorem t57409_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,4,7,0,6] [] [] t57409 = true := by
  dsimp only [t57409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94440_ok,t94441_ok,t94442_ok,t94443_ok]
  decide +kernel
def t57408 : CertTree := (.conflictDup 0 3 6 8)
theorem t57408_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,4,7,0,6] [] [] t57408 = true := by
  decide +kernel
def t57407 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57407_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,7,0,6] [8] [] t57407 = true := by
  decide +kernel
def t57406 : CertTree := (.branch false t94436 [(2,t94437),(4,t94438),(7,t94439)])
theorem t57406_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,4,0,8,6] [] [] t57406 = true := by
  dsimp only [t57406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94436_ok,t94437_ok,t94438_ok,t94439_ok]
  decide +kernel
def t57405 : CertTree := (.branch false t94432 [(2,t94433),(4,t94434),(8,t94435)])
theorem t57405_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,4,8,0,6] [] [] t57405 = true := by
  dsimp only [t57405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94432_ok,t94433_ok,t94434_ok,t94435_ok]
  decide +kernel
def t57404 : CertTree := (.branch false t94428 [(2,t94429),(7,t94430),(8,t94431)])
theorem t57404_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,4,0,0,6] [] [] t57404 = true := by
  dsimp only [t57404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94428_ok,t94429_ok,t94430_ok,t94431_ok]
  decide +kernel
def t57403 : CertTree := (.conflictDup 0 3 5 7)
theorem t57403_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,4,0,0,6] [] [] t57403 = true := by
  decide +kernel
def t57402 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57402_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,4,0,0,6] [8] [] t57402 = true := by
  decide +kernel
def t57401 : CertTree := (.branch false t94424 [(2,t94425),(5,t94426),(7,t94427)])
theorem t57401_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,4,0,8,6] [] [] t57401 = true := by
  dsimp only [t57401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94424_ok,t94425_ok,t94426_ok,t94427_ok]
  decide +kernel
def t57400 : CertTree := (.conflictDup 3 5 6 8)
theorem t57400_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,4,8,0,6] [] [] t57400 = true := by
  decide +kernel
def t57399 : CertTree := (.conflictDup 3 5 5 7)
theorem t57399_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,4,0,0,6] [] [] t57399 = true := by
  decide +kernel
def t57398 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t57398_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,4,0,0,6] [] [] t57398 = true := by
  decide +kernel
def t57397 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t57397_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,4,0,0,6] [8] [] t57397 = true := by
  decide +kernel
def t57396 : CertTree := (.branch false t94420 [(2,t94421),(4,t94422),(5,t94423)])
theorem t57396_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,8,6,7] [] [] t57396 = true := by
  dsimp only [t57396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94420_ok,t94421_ok,t94422_ok,t94423_ok]
  decide +kernel
def t57395 : CertTree := (.branch false t94416 [(2,t94417),(4,t94418),(7,t94419)])
theorem t57395_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,4,0,6,7] [] [] t57395 = true := by
  dsimp only [t57395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94416_ok,t94417_ok,t94418_ok,t94419_ok]
  decide +kernel
def t57394 : CertTree := (.conflictDup 3 5 8 10)
theorem t57394_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,4,0,6,7] [] [] t57394 = true := by
  decide +kernel
def t57393 : CertTree := (.conflictDup 2 4 8 10)
theorem t57393_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,4,0,6,7] [] [] t57393 = true := by
  decide +kernel
def t57392 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t57392_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,0,6,7] [8] [] t57392 = true := by
  decide +kernel
def t57391 : CertTree := (.branch false t94412 [(2,t94413),(4,t94414),(5,t94415)])
theorem t57391_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,7,6,8] [] [] t57391 = true := by
  dsimp only [t57391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94412_ok,t94413_ok,t94414_ok,t94415_ok]
  decide +kernel
def t57390 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57390_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,4,7,6,0] [] [] t57390 = true := by
  decide +kernel
def t57389 : CertTree := (.conflictDup 3 5 7 9)
theorem t57389_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,4,7,6,0] [] [] t57389 = true := by
  decide +kernel
def t57388 : CertTree := (.conflictDup 2 4 7 9)
theorem t57388_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,4,7,6,0] [] [] t57388 = true := by
  decide +kernel
def t57387 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t57387_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,7,6,0] [8] [] t57387 = true := by
  decide +kernel
def t57386 : CertTree := (.branch false t94408 [(2,t94409),(4,t94410),(7,t94411)])
theorem t57386_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,4,0,6,8] [] [] t57386 = true := by
  dsimp only [t57386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94408_ok,t94409_ok,t94410_ok,t94411_ok]
  decide +kernel
def t57385 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57385_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,4,8,6,0] [] [] t57385 = true := by
  decide +kernel
def t57384 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57384_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,4,0,6,0] [] [] t57384 = true := by
  decide +kernel
def t57383 : CertTree := (.conflictDup 0 3 5 7)
theorem t57383_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,4,0,6,0] [] [] t57383 = true := by
  decide +kernel
def t57382 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57382_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,4,0,6,0] [8] [] t57382 = true := by
  decide +kernel
def t57381 : CertTree := (.branch false t94404 [(2,t94405),(4,t94406),(5,t94407)])
theorem t57381_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,6,8,7] [] [] t57381 = true := by
  dsimp only [t57381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94404_ok,t94405_ok,t94406_ok,t94407_ok]
  decide +kernel
def t57380 : CertTree := (.dual 4999 [(128,p 0x54a4a0524e25262239482c518828c2),(513,p 0x54a4a0524e25261e394824418820c2),(128,p 0x2a4a5025271e314824418820c2)] [])
theorem t57380_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,4,6,0,7] [] [] t57380 = true := by
  decide +kernel
def t57379 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2)] [])
theorem t57379_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,4,6,0,7] [] [] t57379 = true := by
  decide +kernel
def t57378 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t57378_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,4,6,0,7] [] [] t57378 = true := by
  decide +kernel
def t57377 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57377_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,6,0,7] [8] [] t57377 = true := by
  decide +kernel
def t57376 : CertTree := (.branch false t94400 [(2,t94401),(4,t94402),(5,t94403)])
theorem t57376_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,6,7,8] [] [] t57376 = true := by
  dsimp only [t57376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94400_ok,t94401_ok,t94402_ok,t94403_ok]
  decide +kernel
def t57375 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57375_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,4,6,7,0] [] [] t57375 = true := by
  decide +kernel
def t57374 : CertTree := (.conflictDup 3 5 7 9)
theorem t57374_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,4,6,7,0] [] [] t57374 = true := by
  decide +kernel
def t57373 : CertTree := (.conflictDup 2 4 7 9)
theorem t57373_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,4,6,7,0] [] [] t57373 = true := by
  decide +kernel
def t57372 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t57372_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,4,6,7,0] [8] [] t57372 = true := by
  decide +kernel
def t57371 : CertTree := (.branch false t94396 [(2,t94397),(4,t94398),(7,t94399)])
theorem t57371_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,4,0,8,7] [] [] t57371 = true := by
  dsimp only [t57371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94396_ok,t94397_ok,t94398_ok,t94399_ok]
  decide +kernel
def t57370 : CertTree := (.dual 4999 [(128,p 0x54a4a0524e25262239482c518828c2),(513,p 0x54a4a0524e25261e394824418820c2),(128,p 0x2a4a5025271e314824418820c2)] [])
theorem t57370_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,4,8,0,7] [] [] t57370 = true := by
  decide +kernel
def t57369 : CertTree := (.dual 5000 [(185,p 0x555290714830941442083c718838c2),(278,p 0x555290712830841442082c518820c2)] [])
theorem t57369_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,4,0,0,7] [] [] t57369 = true := by
  decide +kernel
def t57368 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t57368_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,4,0,0,7] [] [] t57368 = true := by
  decide +kernel
def t57367 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57367_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,4,0,0,7] [8] [] t57367 = true := by
  decide +kernel
def t57366 : CertTree := (.branch false t94392 [(2,t94393),(4,t94394),(7,t94395)])
theorem t57366_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,4,0,7,8] [] [] t57366 = true := by
  dsimp only [t57366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94392_ok,t94393_ok,t94394_ok,t94395_ok]
  decide +kernel
def t57365 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57365_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,4,8,7,0] [] [] t57365 = true := by
  decide +kernel
def t57364 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t57364_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,4,0,7,0] [] [] t57364 = true := by
  decide +kernel
def t57363 : CertTree := (.dual 30 [(1,p 0xa94a49529071483111ca40c51852882942),(2,p 0x2a529254a41c420c3c62902946),(2,p 0x2a529229081a2948),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57363_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,4,0,7,0] [] [] t57363 = true := by
  decide +kernel
def t57362 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t57362_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,4,0,7,0] [8] [] t57362 = true := by
  decide +kernel
def t29459 : CertTree := (.branch false t57412 [(2,t57413),(4,t57414),(5,t57415),(7,t57416)])
theorem t29459_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,0,7,6] [] [] t29459 = true := by
  dsimp only [t29459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57412_ok,t57413_ok,t57414_ok,t57415_ok,t57416_ok]
  decide +kernel
def t29458 : CertTree := (.branch false t57407 [(2,t57408),(4,t57409),(5,t57410),(8,t57411)])
theorem t29458_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,7,0,6] [] [] t29458 = true := by
  dsimp only [t29458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57407_ok,t57408_ok,t57409_ok,t57410_ok,t57411_ok]
  decide +kernel
def t29457 : CertTree := (.branch false t57402 [(2,t57403),(4,t57404),(7,t57405),(8,t57406)])
theorem t29457_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,4,0,0,6] [] [] t29457 = true := by
  dsimp only [t29457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57402_ok,t57403_ok,t57404_ok,t57405_ok,t57406_ok]
  decide +kernel
def t29456 : CertTree := (.branch false t57397 [(2,t57398),(5,t57399),(7,t57400),(8,t57401)])
theorem t29456_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,4,0,0,6] [] [] t29456 = true := by
  dsimp only [t29456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57397_ok,t57398_ok,t57399_ok,t57400_ok,t57401_ok]
  decide +kernel
def t29455 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t29455_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,4,0,0,6] [] [] t29455 = true := by
  decide +kernel
def t29454 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t29454_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,0,0,6] [7] [] t29454 = true := by
  decide +kernel
def t29453 : CertTree := (.branch false t57392 [(2,t57393),(4,t57394),(5,t57395),(7,t57396)])
theorem t29453_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,0,6,7] [] [] t29453 = true := by
  dsimp only [t29453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57392_ok,t57393_ok,t57394_ok,t57395_ok,t57396_ok]
  decide +kernel
def t29452 : CertTree := (.branch false t57387 [(2,t57388),(4,t57389),(5,t57390),(9,t57391)])
theorem t29452_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,7,6,0] [] [] t29452 = true := by
  dsimp only [t29452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57387_ok,t57388_ok,t57389_ok,t57390_ok,t57391_ok]
  decide +kernel
def t29451 : CertTree := (.branch false t57382 [(2,t57383),(4,t57384),(7,t57385),(9,t57386)])
theorem t29451_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,4,0,6,0] [] [] t29451 = true := by
  dsimp only [t29451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57382_ok,t57383_ok,t57384_ok,t57385_ok,t57386_ok]
  decide +kernel
def t29450 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t29450_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,4,0,6,0] [] [] t29450 = true := by
  decide +kernel
def t29449 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29449_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,4,0,6,0] [] [] t29449 = true := by
  decide +kernel
def t29448 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29448_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,0,6,0] [7] [] t29448 = true := by
  decide +kernel
def t29447 : CertTree := (.branch false t57377 [(2,t57378),(4,t57379),(5,t57380),(8,t57381)])
theorem t29447_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,6,0,7] [] [] t29447 = true := by
  dsimp only [t29447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57377_ok,t57378_ok,t57379_ok,t57380_ok,t57381_ok]
  decide +kernel
def t29446 : CertTree := (.branch false t57372 [(2,t57373),(4,t57374),(5,t57375),(9,t57376)])
theorem t29446_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,6,7,0] [] [] t29446 = true := by
  dsimp only [t29446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57372_ok,t57373_ok,t57374_ok,t57375_ok,t57376_ok]
  decide +kernel
def t29445 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29445_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,4,6,0,0] [] [] t29445 = true := by
  decide +kernel
def t29444 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29444_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,4,6,0,0] [] [] t29444 = true := by
  decide +kernel
def t29443 : CertTree := (.conflictDup 0 3 6 8)
theorem t29443_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,4,6,0,0] [] [] t29443 = true := by
  decide +kernel
def t29442 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t29442_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,4,6,0,0] [7] [] t29442 = true := by
  decide +kernel
def t29441 : CertTree := (.branch false t57367 [(2,t57368),(4,t57369),(7,t57370),(8,t57371)])
theorem t29441_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,4,0,0,7] [] [] t29441 = true := by
  dsimp only [t29441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57367_ok,t57368_ok,t57369_ok,t57370_ok,t57371_ok]
  decide +kernel
def t29440 : CertTree := (.branch false t57362 [(2,t57363),(4,t57364),(7,t57365),(9,t57366)])
theorem t29440_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,4,0,7,0] [] [] t29440 = true := by
  dsimp only [t29440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57362_ok,t57363_ok,t57364_ok,t57365_ok,t57366_ok]
  decide +kernel
def t29439 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29439_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,4,7,0,0] [] [] t29439 = true := by
  decide +kernel
def t29438 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2)] [])
theorem t29438_ok : checkTreeNode 11 72 8 [2,1,0,5,7,6,4,0,0,0] [] [] t29438 = true := by
  decide +kernel
def t29437 : CertTree := (.conflictDup 0 3 5 7)
theorem t29437_ok : checkTreeNode 11 72 8 [2,1,7,5,0,6,4,0,0,0] [] [] t29437 = true := by
  decide +kernel
def t29436 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t29436_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,4,0,0,0] [7] [] t29436 = true := by
  decide +kernel
def t12220 : CertTree := (.branch false t29454 [(2,t29455),(4,t29456),(5,t29457),(7,t29458),(8,t29459)])
theorem t12220_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,4,0,0,6] [] [] t12220 = true := by
  dsimp only [t12220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29454_ok,t29455_ok,t29456_ok,t29457_ok,t29458_ok,t29459_ok]
  decide +kernel
def t12219 : CertTree := (.branch false t29448 [(2,t29449),(4,t29450),(5,t29451),(7,t29452),(9,t29453)])
theorem t12219_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,4,0,6,0] [] [] t12219 = true := by
  dsimp only [t12219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29448_ok,t29449_ok,t29450_ok,t29451_ok,t29452_ok,t29453_ok]
  decide +kernel
def t12218 : CertTree := (.branch false t29442 [(2,t29443),(4,t29444),(5,t29445),(8,t29446),(9,t29447)])
theorem t12218_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,4,6,0,0] [] [] t12218 = true := by
  dsimp only [t12218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29442_ok,t29443_ok,t29444_ok,t29445_ok,t29446_ok,t29447_ok]
  decide +kernel
def t12217 : CertTree := (.branch false t29436 [(2,t29437),(4,t29438),(7,t29439),(8,t29440),(9,t29441)])
theorem t12217_ok : checkTreeNode 11 72 7 [2,1,0,5,0,6,4,0,0,0] [] [] t12217 = true := by
  dsimp only [t12217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29436_ok,t29437_ok,t29438_ok,t29439_ok,t29440_ok,t29441_ok]
  decide +kernel
def t12216 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12216_ok : checkTreeNode 11 72 7 [2,1,0,5,6,0,4,0,0,0] [] [] t12216 = true := by
  decide +kernel
def t12215 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t12215_ok : checkTreeNode 11 72 7 [2,1,6,5,0,0,4,0,0,0] [] [] t12215 = true := by
  decide +kernel
def t12214 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t12214_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,4,0,0,0] [6] [] t12214 = true := by
  decide +kernel
def t3828 : CertTree := (.branch false t12214 [(2,t12215),(4,t12216),(5,t12217),(7,t12218),(8,t12219),(9,t12220)])
theorem t3828_ok : checkTreeNode 11 72 6 [2,1,0,5,0,0,4,0,0,0] [] [] t3828 = true := by
  dsimp only [t3828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12214_ok,t12215_ok,t12216_ok,t12217_ok,t12218_ok,t12219_ok,t12220_ok]
  decide +kernel
end Pure11L72
