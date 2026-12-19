import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229639 : CertTree := (.conflictDup 2 5 6 10)
theorem t229639_ok : checkTreeNode 11 72 17 [2,4,16,1,9,13,11,3,5,7] [] [] t229639 = true := by
  decide +kernel
def t229638 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229638_ok : checkTreeNode 11 72 17 [2,4,0,1,9,13,11,3,5,7] [16] [] t229638 = true := by
  decide +kernel
def t228092 : CertTree := (.conflictDup 1 5 6 10)
theorem t228092_ok : checkTreeNode 11 72 16 [2,4,15,1,7,11,10,3,9,5] [] [] t228092 = true := by
  decide +kernel
def t228091 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228091_ok : checkTreeNode 11 72 16 [2,4,0,1,7,11,10,3,9,5] [15] [] t228091 = true := by
  decide +kernel
def t228090 : CertTree := (.branch false t229638 [(2,t229639)])
theorem t228090_ok : checkTreeNode 11 72 16 [2,4,0,1,9,13,11,3,5,7] [] [] t228090 = true := by
  dsimp only [t228090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229638_ok,t229639_ok]
  decide +kernel
def t225044 : CertTree := (.conflictDup 2 4 7 10)
theorem t225044_ok : checkTreeNode 11 72 15 [2,4,14,1,8,11,13,3,7,5] [] [] t225044 = true := by
  decide +kernel
def t225043 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225043_ok : checkTreeNode 11 72 15 [2,4,0,1,8,11,13,3,7,5] [14] [] t225043 = true := by
  decide +kernel
def t225042 : CertTree := (.branch false t228091 [(2,t228092)])
theorem t225042_ok : checkTreeNode 11 72 15 [2,4,0,1,7,11,10,3,9,5] [] [] t225042 = true := by
  dsimp only [t225042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228091_ok,t228092_ok]
  decide +kernel
def t225041 : CertTree := (.conflictDup 2 4 7 10)
theorem t225041_ok : checkTreeNode 11 72 15 [2,4,14,1,10,9,13,3,5,7] [] [] t225041 = true := by
  decide +kernel
def t225040 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225040_ok : checkTreeNode 11 72 15 [2,4,0,1,10,9,13,3,5,7] [14] [] t225040 = true := by
  decide +kernel
def t225039 : CertTree := (.advance 7 10 t228090)
theorem t225039_ok : checkTreeNode 11 72 15 [2,4,0,1,9,13,11,3,5,7] [] [] t225039 = true := by
  dsimp only [t225039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228090_ok]
  decide +kernel
def t218342 : CertTree := (.conflictDup 3 6 6 10)
theorem t218342_ok : checkTreeNode 11 72 14 [2,4,0,1,13,9,8,3,7,5] [] [] t218342 = true := by
  decide +kernel
def t218341 : CertTree := (.conflictDup 1 4 6 9)
theorem t218341_ok : checkTreeNode 11 72 14 [2,4,13,1,0,9,8,3,7,5] [] [] t218341 = true := by
  decide +kernel
def t218340 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t218340_ok : checkTreeNode 11 72 14 [2,4,0,1,0,9,8,3,7,5] [13] [] t218340 = true := by
  decide +kernel
def t218339 : CertTree := (.conflictDup 4 6 6 9)
theorem t218339_ok : checkTreeNode 11 72 14 [2,4,0,1,8,13,11,3,7,5] [] [] t218339 = true := by
  decide +kernel
def t218338 : CertTree := (.conflictDup 1 5 6 10)
theorem t218338_ok : checkTreeNode 11 72 14 [2,4,13,1,8,0,11,3,7,5] [] [] t218338 = true := by
  decide +kernel
def t218337 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218337_ok : checkTreeNode 11 72 14 [2,4,0,1,8,0,11,3,7,5] [13] [] t218337 = true := by
  decide +kernel
def t218336 : CertTree := (.branch false t225043 [(2,t225044)])
theorem t218336_ok : checkTreeNode 11 72 14 [2,4,0,1,8,11,13,3,7,5] [] [] t218336 = true := by
  dsimp only [t218336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225043_ok,t225044_ok]
  decide +kernel
def t218335 : CertTree := (.conflictDup 0 3 4 6)
theorem t218335_ok : checkTreeNode 11 72 14 [2,4,13,1,8,11,0,3,7,5] [] [] t218335 = true := by
  decide +kernel
def t218334 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t218334_ok : checkTreeNode 11 72 14 [2,4,0,1,8,11,0,3,7,5] [13] [] t218334 = true := by
  decide +kernel
def t218333 : CertTree := (.advance 8 10 t225042)
theorem t218333_ok : checkTreeNode 11 72 14 [2,4,0,1,7,11,10,3,9,5] [] [] t218333 = true := by
  dsimp only [t218333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225042_ok]
  decide +kernel
def t218332 : CertTree := (.branch false t225040 [(2,t225041)])
theorem t218332_ok : checkTreeNode 11 72 14 [2,4,0,1,10,9,13,3,5,7] [] [] t218332 = true := by
  dsimp only [t218332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225040_ok,t225041_ok]
  decide +kernel
def t218331 : CertTree := (.conflictDup 0 3 4 6)
theorem t218331_ok : checkTreeNode 11 72 14 [2,4,13,1,10,9,0,3,5,7] [] [] t218331 = true := by
  decide +kernel
def t218330 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218330_ok : checkTreeNode 11 72 14 [2,4,0,1,10,9,0,3,5,7] [13] [] t218330 = true := by
  decide +kernel
def t218329 : CertTree := (.advance 6 8 t225039)
theorem t218329_ok : checkTreeNode 11 72 14 [2,4,0,1,9,13,11,3,5,7] [] [] t218329 = true := by
  dsimp only [t218329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225039_ok]
  decide +kernel
def t218328 : CertTree := (.conflictDup 0 3 6 9)
theorem t218328_ok : checkTreeNode 11 72 14 [2,4,13,1,9,0,11,3,5,7] [] [] t218328 = true := by
  decide +kernel
def t218327 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218327_ok : checkTreeNode 11 72 14 [2,4,0,1,9,0,11,3,5,7] [13] [] t218327 = true := by
  decide +kernel
def t218326 : CertTree := (.conflictDup 3 6 6 9)
theorem t218326_ok : checkTreeNode 11 72 14 [2,4,0,1,9,11,13,3,5,7] [] [] t218326 = true := by
  decide +kernel
def t218325 : CertTree := (.conflictDup 0 4 4 6)
theorem t218325_ok : checkTreeNode 11 72 14 [2,4,13,1,9,11,0,3,5,7] [] [] t218325 = true := by
  decide +kernel
def t218324 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218324_ok : checkTreeNode 11 72 14 [2,4,0,1,9,11,0,3,5,7] [13] [] t218324 = true := by
  decide +kernel
def t204120 : CertTree := (.branch false t218340 [(2,t218341),(4,t218342)])
theorem t204120_ok : checkTreeNode 11 72 13 [2,4,0,1,0,9,8,3,7,5] [] [] t204120 = true := by
  dsimp only [t204120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218340_ok,t218341_ok,t218342_ok]
  decide +kernel
def t204119 : CertTree := (.branch false t218337 [(2,t218338),(5,t218339)])
theorem t204119_ok : checkTreeNode 11 72 13 [2,4,0,1,8,0,11,3,7,5] [] [] t204119 = true := by
  dsimp only [t204119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218337_ok,t218338_ok,t218339_ok]
  decide +kernel
def t204118 : CertTree := (.branch false t218334 [(2,t218335),(6,t218336)])
theorem t204118_ok : checkTreeNode 11 72 13 [2,4,0,1,8,11,0,3,7,5] [] [] t204118 = true := by
  dsimp only [t204118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218334_ok,t218335_ok,t218336_ok]
  decide +kernel
def t204117 : CertTree := (.advance 6 8 t218333)
theorem t204117_ok : checkTreeNode 11 72 13 [2,4,0,1,7,11,10,3,9,5] [] [] t204117 = true := by
  dsimp only [t204117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218333_ok]
  decide +kernel
def t204116 : CertTree := (.conflictDup 0 3 7 10)
theorem t204116_ok : checkTreeNode 11 72 13 [2,4,12,1,7,9,11,3,10,5] [] [] t204116 = true := by
  decide +kernel
def t204115 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t204115_ok : checkTreeNode 11 72 13 [2,4,0,1,7,9,11,3,10,5] [12] [] t204115 = true := by
  decide +kernel
def t204114 : CertTree := (.branch false t218330 [(2,t218331),(6,t218332)])
theorem t204114_ok : checkTreeNode 11 72 13 [2,4,0,1,10,9,0,3,5,7] [] [] t204114 = true := by
  dsimp only [t204114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218330_ok,t218331_ok,t218332_ok]
  decide +kernel
def t204113 : CertTree := (.branch false t218327 [(2,t218328),(5,t218329)])
theorem t204113_ok : checkTreeNode 11 72 13 [2,4,0,1,9,0,11,3,5,7] [] [] t204113 = true := by
  dsimp only [t204113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218327_ok,t218328_ok,t218329_ok]
  decide +kernel
def t204112 : CertTree := (.branch false t218324 [(2,t218325),(6,t218326)])
theorem t204112_ok : checkTreeNode 11 72 13 [2,4,0,1,9,11,0,3,5,7] [] [] t204112 = true := by
  dsimp only [t204112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218324_ok,t218325_ok,t218326_ok]
  decide +kernel
def t178510 : CertTree := (.advance 8 10 t204120)
theorem t178510_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,8,3,7,5] [] [] t178510 = true := by
  dsimp only [t178510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204120_ok]
  decide +kernel
def t178509 : CertTree := (.advance 8 10 t204119)
theorem t178509_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,11,3,7,5] [] [] t178509 = true := by
  dsimp only [t178509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204119_ok]
  decide +kernel
def t178508 : CertTree := (.advance 8 10 t204118)
theorem t178508_ok : checkTreeNode 11 72 12 [2,4,0,1,8,11,0,3,7,5] [] [] t178508 = true := by
  dsimp only [t178508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204118_ok]
  decide +kernel
def t178507 : CertTree := (.conflictDup 2 4 8 10)
theorem t178507_ok : checkTreeNode 11 72 12 [2,4,11,1,8,0,0,3,7,5] [] [] t178507 = true := by
  decide +kernel
def t178506 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t178506_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,0,3,7,5] [11] [] t178506 = true := by
  decide +kernel
def t178505 : CertTree := (.conflictDup 3 5 7 9)
theorem t178505_ok : checkTreeNode 11 72 12 [2,4,0,1,11,8,7,3,9,5] [] [] t178505 = true := by
  decide +kernel
def t178504 : CertTree := (.conflictDup 0 3 7 10)
theorem t178504_ok : checkTreeNode 11 72 12 [2,4,11,1,0,8,7,3,9,5] [] [] t178504 = true := by
  decide +kernel
def t178503 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178503_ok : checkTreeNode 11 72 12 [2,4,0,1,0,8,7,3,9,5] [11] [] t178503 = true := by
  decide +kernel
def t178502 : CertTree := (.advance 7 9 t204117)
theorem t178502_ok : checkTreeNode 11 72 12 [2,4,0,1,7,11,10,3,9,5] [] [] t178502 = true := by
  dsimp only [t178502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204117_ok]
  decide +kernel
def t178501 : CertTree := (.conflictDup 0 3 7 10)
theorem t178501_ok : checkTreeNode 11 72 12 [2,4,11,1,7,0,10,3,9,5] [] [] t178501 = true := by
  decide +kernel
def t178500 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178500_ok : checkTreeNode 11 72 12 [2,4,0,1,7,0,10,3,9,5] [11] [] t178500 = true := by
  decide +kernel
def t178499 : CertTree := (.conflictDup 4 6 7 10)
theorem t178499_ok : checkTreeNode 11 72 12 [2,4,0,1,7,11,9,3,10,5] [] [] t178499 = true := by
  decide +kernel
def t178498 : CertTree := (.conflictDup 1 3 8 10)
theorem t178498_ok : checkTreeNode 11 72 12 [2,4,11,1,7,0,9,3,10,5] [] [] t178498 = true := by
  decide +kernel
def t178497 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178497_ok : checkTreeNode 11 72 12 [2,4,0,1,7,0,9,3,10,5] [11] [] t178497 = true := by
  decide +kernel
def t178496 : CertTree := (.branch false t204115 [(2,t204116)])
theorem t178496_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,11,3,10,5] [] [] t178496 = true := by
  dsimp only [t178496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204115_ok,t204116_ok]
  decide +kernel
def t178495 : CertTree := (.conflictDup 1 3 8 10)
theorem t178495_ok : checkTreeNode 11 72 12 [2,4,11,1,7,9,0,3,10,5] [] [] t178495 = true := by
  decide +kernel
def t178494 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t178494_ok : checkTreeNode 11 72 12 [2,4,0,1,7,9,0,3,10,5] [11] [] t178494 = true := by
  decide +kernel
def t178493 : CertTree := (.advance 8 10 t204114)
theorem t178493_ok : checkTreeNode 11 72 12 [2,4,0,1,10,9,0,3,5,7] [] [] t178493 = true := by
  dsimp only [t178493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204114_ok]
  decide +kernel
def t178492 : CertTree := (.advance 8 10 t204113)
theorem t178492_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,11,3,5,7] [] [] t178492 = true := by
  dsimp only [t178492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204113_ok]
  decide +kernel
def t178491 : CertTree := (.advance 8 10 t204112)
theorem t178491_ok : checkTreeNode 11 72 12 [2,4,0,1,9,11,0,3,5,7] [] [] t178491 = true := by
  dsimp only [t178491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204112_ok]
  decide +kernel
def t178490 : CertTree := (.conflictDup 2 4 8 10)
theorem t178490_ok : checkTreeNode 11 72 12 [2,4,11,1,9,0,0,3,5,7] [] [] t178490 = true := by
  decide +kernel
def t178489 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t178489_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,0,3,5,7] [11] [] t178489 = true := by
  decide +kernel
def t144640 : CertTree := (.conflictDup 5 7 7 10)
theorem t144640_ok : checkTreeNode 11 72 11 [2,7,0,1,0,4,10,3,5,6] [] [] t144640 = true := by
  decide +kernel
def t144639 : CertTree := (.conflictDup 3 5 8 10)
theorem t144639_ok : checkTreeNode 11 72 11 [2,7,0,1,10,4,0,3,5,6] [] [] t144639 = true := by
  decide +kernel
def t144638 : CertTree := (.conflictDup 2 4 8 10)
theorem t144638_ok : checkTreeNode 11 72 11 [2,7,10,1,0,4,0,3,5,6] [] [] t144638 = true := by
  decide +kernel
def t144637 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144637_ok : checkTreeNode 11 72 11 [2,7,0,1,0,4,0,3,5,6] [10] [] t144637 = true := by
  decide +kernel
def t144636 : CertTree := (.advance 6 8 t178510)
theorem t144636_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,8,3,7,5] [] [] t144636 = true := by
  dsimp only [t144636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178510_ok]
  decide +kernel
def t144635 : CertTree := (.branch false t178506 [(2,t178507),(5,t178508),(6,t178509)])
theorem t144635_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,0,3,7,5] [] [] t144635 = true := by
  dsimp only [t144635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178506_ok,t178507_ok,t178508_ok,t178509_ok]
  decide +kernel
def t144634 : CertTree := (.branch false t178503 [(2,t178504),(4,t178505)])
theorem t144634_ok : checkTreeNode 11 72 11 [2,4,0,1,0,8,7,3,9,5] [] [] t144634 = true := by
  dsimp only [t144634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178503_ok,t178504_ok,t178505_ok]
  decide +kernel
def t144633 : CertTree := (.conflictDup 4 6 7 10)
theorem t144633_ok : checkTreeNode 11 72 11 [2,4,0,1,10,7,8,3,9,5] [] [] t144633 = true := by
  decide +kernel
def t144632 : CertTree := (.conflictDup 1 3 8 10)
theorem t144632_ok : checkTreeNode 11 72 11 [2,4,10,1,0,7,8,3,9,5] [] [] t144632 = true := by
  decide +kernel
def t144631 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144631_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,8,3,9,5] [10] [] t144631 = true := by
  decide +kernel
def t144630 : CertTree := (.conflictDup 4 6 8 10)
theorem t144630_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,0,3,10,5] [] [] t144630 = true := by
  decide +kernel
def t144629 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t144629_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,10,3,0,5] [] [] t144629 = true := by
  decide +kernel
def t144628 : CertTree := (.conflictDup 1 4 4 6)
theorem t144628_ok : checkTreeNode 11 72 11 [2,4,10,1,8,7,0,3,0,5] [] [] t144628 = true := by
  decide +kernel
def t144627 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144627_ok : checkTreeNode 11 72 11 [2,4,0,1,8,7,0,3,0,5] [10] [] t144627 = true := by
  decide +kernel
def t144626 : CertTree := (.branch false t178500 [(2,t178501),(5,t178502)])
theorem t144626_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,10,3,9,5] [] [] t144626 = true := by
  dsimp only [t144626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178500_ok,t178501_ok,t178502_ok]
  decide +kernel
def t144625 : CertTree := (.conflictDup 4 6 7 10)
theorem t144625_ok : checkTreeNode 11 72 11 [2,4,0,1,7,10,0,3,9,5] [] [] t144625 = true := by
  decide +kernel
def t144624 : CertTree := (.conflictDup 1 3 8 10)
theorem t144624_ok : checkTreeNode 11 72 11 [2,4,10,1,7,0,0,3,9,5] [] [] t144624 = true := by
  decide +kernel
def t144623 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144623_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,0,3,9,5] [10] [] t144623 = true := by
  decide +kernel
def t144622 : CertTree := (.branch false t178497 [(2,t178498),(5,t178499)])
theorem t144622_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,9,3,10,5] [] [] t144622 = true := by
  dsimp only [t144622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178497_ok,t178498_ok,t178499_ok]
  decide +kernel
def t144621 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t144621_ok : checkTreeNode 11 72 11 [2,4,0,1,7,10,9,3,0,5] [] [] t144621 = true := by
  decide +kernel
def t144620 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t144620_ok : checkTreeNode 11 72 11 [2,4,10,1,7,0,9,3,0,5] [] [] t144620 = true := by
  decide +kernel
def t144619 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t144619_ok : checkTreeNode 11 72 11 [2,4,0,1,7,0,9,3,0,5] [10] [] t144619 = true := by
  decide +kernel
def t144618 : CertTree := (.branch false t178494 [(2,t178495),(6,t178496)])
theorem t144618_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,0,3,10,5] [] [] t144618 = true := by
  dsimp only [t144618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178494_ok,t178495_ok,t178496_ok]
  decide +kernel
def t144617 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t144617_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,10,3,0,5] [] [] t144617 = true := by
  decide +kernel
def t144616 : CertTree := (.conflictDup 0 3 4 6)
theorem t144616_ok : checkTreeNode 11 72 11 [2,4,10,1,7,9,0,3,0,5] [] [] t144616 = true := by
  decide +kernel
def t144615 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144615_ok : checkTreeNode 11 72 11 [2,4,0,1,7,9,0,3,0,5] [10] [] t144615 = true := by
  decide +kernel
def t144614 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x162948)] [])
theorem t144614_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,10,3,5,7] [] [] t144614 = true := by
  decide +kernel
def t144613 : CertTree := (.advance 3 5 t178493)
theorem t144613_ok : checkTreeNode 11 72 11 [2,4,0,1,10,9,0,3,5,7] [] [] t144613 = true := by
  dsimp only [t144613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178493_ok]
  decide +kernel
def t144612 : CertTree := (.conflictDup 1 4 7 10)
theorem t144612_ok : checkTreeNode 11 72 11 [2,4,10,1,0,9,0,3,5,7] [] [] t144612 = true := by
  decide +kernel
def t144611 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144611_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,0,3,5,7] [10] [] t144611 = true := by
  decide +kernel
def t144610 : CertTree := (.branch false t178489 [(2,t178490),(5,t178491),(6,t178492)])
theorem t144610_ok : checkTreeNode 11 72 11 [2,4,0,1,9,0,0,3,5,7] [] [] t144610 = true := by
  dsimp only [t144610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178489_ok,t178490_ok,t178491_ok,t178492_ok]
  decide +kernel
def t105414 : CertTree := (.conflictDup 6 8 8 10)
theorem t105414_ok : checkTreeNode 11 72 10 [2,6,0,1,0,4,9,3,7,5] [] [] t105414 = true := by
  decide +kernel
def t105413 : CertTree := (.conflictDup 3 5 7 9)
theorem t105413_ok : checkTreeNode 11 72 10 [2,6,0,1,9,4,0,3,7,5] [] [] t105413 = true := by
  decide +kernel
def t105412 : CertTree := (.conflictDup 1 3 7 10)
theorem t105412_ok : checkTreeNode 11 72 10 [2,6,9,1,0,4,0,3,7,5] [] [] t105412 = true := by
  decide +kernel
def t105411 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105411_ok : checkTreeNode 11 72 10 [2,6,0,1,0,4,0,3,7,5] [9] [] t105411 = true := by
  decide +kernel
def t105410 : CertTree := (.branch false t144637 [(2,t144638),(4,t144639),(6,t144640)])
theorem t105410_ok : checkTreeNode 11 72 10 [2,7,0,1,0,4,0,3,5,6] [] [] t105410 = true := by
  dsimp only [t105410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144637_ok,t144638_ok,t144639_ok,t144640_ok]
  decide +kernel
def t105409 : CertTree := (.dual 10000 [(833,p 0x2241482c518820c2),(556,p 0x1a294824418820c2)] [])
theorem t105409_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,9,3,8,6] [] [] t105409 = true := by
  decide +kernel
def t105408 : CertTree := (.conflictDup 3 6 8 10)
theorem t105408_ok : checkTreeNode 11 72 10 [2,5,0,1,9,4,0,3,8,6] [] [] t105408 = true := by
  decide +kernel
def t105407 : CertTree := (.conflictDup 1 3 8 10)
theorem t105407_ok : checkTreeNode 11 72 10 [2,5,9,1,0,4,0,3,8,6] [] [] t105407 = true := by
  decide +kernel
def t105406 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105406_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,0,3,8,6] [9] [] t105406 = true := by
  decide +kernel
def t105405 : CertTree := (.advance 7 9 t144636)
theorem t105405_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,8,3,7,5] [] [] t105405 = true := by
  dsimp only [t105405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144636_ok]
  decide +kernel
def t105404 : CertTree := (.conflictDup 3 5 7 9)
theorem t105404_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,8,3,7,5] [] [] t105404 = true := by
  decide +kernel
def t105403 : CertTree := (.conflictDup 0 3 7 10)
theorem t105403_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,8,3,7,5] [] [] t105403 = true := by
  decide +kernel
def t105402 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105402_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,8,3,7,5] [9] [] t105402 = true := by
  decide +kernel
def t105401 : CertTree := (.conflictDup 6 8 8 10)
theorem t105401_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,9,3,7,5] [] [] t105401 = true := by
  decide +kernel
def t105400 : CertTree := (.conflictDup 3 5 7 9)
theorem t105400_ok : checkTreeNode 11 72 10 [2,4,0,1,9,8,0,3,7,5] [] [] t105400 = true := by
  decide +kernel
def t105399 : CertTree := (.conflictDup 0 3 7 10)
theorem t105399_ok : checkTreeNode 11 72 10 [2,4,9,1,0,8,0,3,7,5] [] [] t105399 = true := by
  decide +kernel
def t105398 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105398_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,0,3,7,5] [9] [] t105398 = true := by
  decide +kernel
def t105397 : CertTree := (.advance 7 9 t144635)
theorem t105397_ok : checkTreeNode 11 72 10 [2,4,0,1,8,0,0,3,7,5] [] [] t105397 = true := by
  dsimp only [t105397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144635_ok]
  decide +kernel
def t105396 : CertTree := (.conflictDup 5 7 7 10)
theorem t105396_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,7,3,8,5] [] [] t105396 = true := by
  decide +kernel
def t105395 : CertTree := (.conflictDup 3 5 6 8)
theorem t105395_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,7,3,8,5] [] [] t105395 = true := by
  decide +kernel
def t105394 : CertTree := (.conflictDup 1 3 8 10)
theorem t105394_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,7,3,8,5] [] [] t105394 = true := by
  decide +kernel
def t105393 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105393_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,7,3,8,5] [9] [] t105393 = true := by
  decide +kernel
def t105392 : CertTree := (.advance 6 8 t144634)
theorem t105392_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,7,3,9,5] [] [] t105392 = true := by
  dsimp only [t105392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144634_ok]
  decide +kernel
def t105391 : CertTree := (.conflictDup 3 5 6 8)
theorem t105391_ok : checkTreeNode 11 72 10 [2,4,0,1,9,8,7,3,0,5] [] [] t105391 = true := by
  decide +kernel
def t105390 : CertTree := (.conflictDup 2 4 6 8)
theorem t105390_ok : checkTreeNode 11 72 10 [2,4,9,1,0,8,7,3,0,5] [] [] t105390 = true := by
  decide +kernel
def t105389 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105389_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,7,3,0,5] [9] [] t105389 = true := by
  decide +kernel
def t105388 : CertTree := (.conflictDup 5 7 7 10)
theorem t105388_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,9,3,8,5] [] [] t105388 = true := by
  decide +kernel
def t105387 : CertTree := (.conflictDup 4 6 7 10)
theorem t105387_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,0,3,8,5] [] [] t105387 = true := by
  decide +kernel
def t105386 : CertTree := (.conflictDup 1 3 8 10)
theorem t105386_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,0,3,8,5] [] [] t105386 = true := by
  decide +kernel
def t105385 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105385_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,0,3,8,5] [9] [] t105385 = true := by
  decide +kernel
def t105384 : CertTree := (.branch false t144631 [(2,t144632),(4,t144633)])
theorem t105384_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,8,3,9,5] [] [] t105384 = true := by
  dsimp only [t105384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144631_ok,t144632_ok,t144633_ok]
  decide +kernel
def t105383 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t105383_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,8,3,0,5] [] [] t105383 = true := by
  decide +kernel
def t105382 : CertTree := (.conflictDup 0 3 5 7)
theorem t105382_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,8,3,0,5] [] [] t105382 = true := by
  decide +kernel
def t105381 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105381_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,8,3,0,5] [9] [] t105381 = true := by
  decide +kernel
def t105380 : CertTree := (.branch false t144627 [(2,t144628),(6,t144629),(8,t144630)])
theorem t105380_ok : checkTreeNode 11 72 10 [2,4,0,1,8,7,0,3,0,5] [] [] t105380 = true := by
  dsimp only [t105380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144627_ok,t144628_ok,t144629_ok,t144630_ok]
  decide +kernel
def t105379 : CertTree := (.branch false t144623 [(2,t144624),(5,t144625),(6,t144626)])
theorem t105379_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,0,3,9,5] [] [] t105379 = true := by
  dsimp only [t105379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144623_ok,t144624_ok,t144625_ok,t144626_ok]
  decide +kernel
def t105378 : CertTree := (.branch false t144619 [(2,t144620),(5,t144621),(8,t144622)])
theorem t105378_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,9,3,0,5] [] [] t105378 = true := by
  dsimp only [t105378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144619_ok,t144620_ok,t144621_ok,t144622_ok]
  decide +kernel
def t105377 : CertTree := (.branch false t144615 [(2,t144616),(6,t144617),(8,t144618)])
theorem t105377_ok : checkTreeNode 11 72 10 [2,4,0,1,7,9,0,3,0,5] [] [] t105377 = true := by
  dsimp only [t105377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144615_ok,t144616_ok,t144617_ok,t144618_ok]
  decide +kernel
def t105376 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t105376_ok : checkTreeNode 11 72 10 [2,4,9,1,7,0,0,3,0,5] [] [] t105376 = true := by
  decide +kernel
def t105375 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t105375_ok : checkTreeNode 11 72 10 [2,4,0,1,7,0,0,3,0,5] [9] [] t105375 = true := by
  decide +kernel
def t105374 : CertTree := (.conflictDup 6 8 8 10)
theorem t105374_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,9,3,5,7] [] [] t105374 = true := by
  decide +kernel
def t105373 : CertTree := (.branch false t144611 [(2,t144612),(4,t144613),(6,t144614)])
theorem t105373_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,0,3,5,7] [] [] t105373 = true := by
  dsimp only [t105373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144611_ok,t144612_ok,t144613_ok,t144614_ok]
  decide +kernel
def t105372 : CertTree := (.advance 3 5 t144610)
theorem t105372_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,0,3,5,7] [] [] t105372 = true := by
  dsimp only [t105372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144610_ok]
  decide +kernel
def t105371 : CertTree := (.conflictDup 0 3 7 10)
theorem t105371_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,0,3,5,7] [] [] t105371 = true := by
  decide +kernel
def t105370 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t105370_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,0,3,5,7] [9] [] t105370 = true := by
  decide +kernel
def t105369 : CertTree := (.dual 10000 [(833,p 0x2241482c518820c2),(556,p 0x1a294824418820c2)] [])
theorem t105369_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,9,3,8,7] [] [] t105369 = true := by
  decide +kernel
def t105368 : CertTree := (.conflictDup 3 6 8 10)
theorem t105368_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,0,3,8,7] [] [] t105368 = true := by
  decide +kernel
def t105367 : CertTree := (.conflictDup 0 3 8 10)
theorem t105367_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,0,3,8,7] [] [] t105367 = true := by
  decide +kernel
def t105366 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105366_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,0,3,8,7] [9] [] t105366 = true := by
  decide +kernel
def t66359 : CertTree := (.branch false t105411 [(2,t105412),(4,t105413),(6,t105414)])
theorem t66359_ok : checkTreeNode 11 72 9 [2,6,0,1,0,4,0,3,7,5] [] [] t66359 = true := by
  dsimp only [t66359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105411_ok,t105412_ok,t105413_ok,t105414_ok]
  decide +kernel
def t66358 : CertTree := (.advance 0 2 t105410)
theorem t66358_ok : checkTreeNode 11 72 9 [2,7,0,1,0,4,0,3,5,6] [] [] t66358 = true := by
  dsimp only [t66358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105410_ok]
  decide +kernel
def t66357 : CertTree := (.branch false t105406 [(2,t105407),(4,t105408),(6,t105409)])
theorem t66357_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,3,8,6] [] [] t66357 = true := by
  dsimp only [t66357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105406_ok,t105407_ok,t105408_ok,t105409_ok]
  decide +kernel
def t66356 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t66356_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,8,3,0,6] [] [] t66356 = true := by
  decide +kernel
def t66355 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t66355_ok : checkTreeNode 11 72 9 [2,5,0,1,8,4,0,3,0,6] [] [] t66355 = true := by
  decide +kernel
def t66354 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66354_ok : checkTreeNode 11 72 9 [2,5,8,1,0,4,0,3,0,6] [] [] t66354 = true := by
  decide +kernel
def t66353 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66353_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,3,0,6] [8] [] t66353 = true := by
  decide +kernel
def t66352 : CertTree := (.branch false t105402 [(2,t105403),(4,t105404),(5,t105405)])
theorem t66352_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,8,3,7,5] [] [] t66352 = true := by
  dsimp only [t66352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105402_ok,t105403_ok,t105404_ok,t105405_ok]
  decide +kernel
def t66351 : CertTree := (.branch false t105398 [(2,t105399),(4,t105400),(6,t105401)])
theorem t66351_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,0,3,7,5] [] [] t66351 = true := by
  dsimp only [t66351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105398_ok,t105399_ok,t105400_ok,t105401_ok]
  decide +kernel
def t66350 : CertTree := (.advance 3 5 t105397)
theorem t66350_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,0,3,7,5] [] [] t66350 = true := by
  dsimp only [t66350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105397_ok]
  decide +kernel
def t66349 : CertTree := (.conflictDup 1 3 8 10)
theorem t66349_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,0,3,7,5] [] [] t66349 = true := by
  decide +kernel
def t66348 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66348_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,0,3,7,5] [8] [] t66348 = true := by
  decide +kernel
def t66347 : CertTree := (.branch false t105393 [(2,t105394),(4,t105395),(5,t105396)])
theorem t66347_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,7,3,8,5] [] [] t66347 = true := by
  dsimp only [t66347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105393_ok,t105394_ok,t105395_ok,t105396_ok]
  decide +kernel
def t66346 : CertTree := (.branch false t105389 [(2,t105390),(4,t105391),(8,t105392)])
theorem t66346_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,7,3,0,5] [] [] t66346 = true := by
  dsimp only [t66346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105389_ok,t105390_ok,t105391_ok,t105392_ok]
  decide +kernel
def t66345 : CertTree := (.dual 10000 [(741,p 0x54a4a0524e4c831441882c518828c2),(370,p 0x54a4a0524e44731439882c518828c2),(2593,p 0x4a52)] [])
theorem t66345_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,7,3,0,5] [] [] t66345 = true := by
  decide +kernel
def t66344 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t66344_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,7,3,0,5] [] [] t66344 = true := by
  decide +kernel
def t66343 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66343_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,7,3,0,5] [8] [] t66343 = true := by
  decide +kernel
def t66342 : CertTree := (.branch false t105385 [(2,t105386),(4,t105387),(6,t105388)])
theorem t66342_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,0,3,8,5] [] [] t66342 = true := by
  dsimp only [t66342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105385_ok,t105386_ok,t105387_ok,t105388_ok]
  decide +kernel
def t66341 : CertTree := (.branch false t105381 [(2,t105382),(4,t105383),(8,t105384)])
theorem t66341_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,8,3,0,5] [] [] t66341 = true := by
  dsimp only [t66341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105381_ok,t105382_ok,t105383_ok,t105384_ok]
  decide +kernel
def t66340 : CertTree := (.advance 3 5 t105380)
theorem t66340_ok : checkTreeNode 11 72 9 [2,4,0,1,8,7,0,3,0,5] [] [] t66340 = true := by
  dsimp only [t66340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105380_ok]
  decide +kernel
def t66339 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66339_ok : checkTreeNode 11 72 9 [2,4,8,1,0,7,0,3,0,5] [] [] t66339 = true := by
  decide +kernel
def t66338 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66338_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,0,3,0,5] [8] [] t66338 = true := by
  decide +kernel
def t66337 : CertTree := (.branch false t105375 [(2,t105376),(5,t105377),(6,t105378),(8,t105379)])
theorem t66337_ok : checkTreeNode 11 72 9 [2,4,0,1,7,0,0,3,0,5] [] [] t66337 = true := by
  dsimp only [t66337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105375_ok,t105376_ok,t105377_ok,t105378_ok,t105379_ok]
  decide +kernel
def t66336 : CertTree := (.branch false t105370 [(2,t105371),(4,t105372),(5,t105373),(6,t105374)])
theorem t66336_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,0,3,5,7] [] [] t66336 = true := by
  dsimp only [t66336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105370_ok,t105371_ok,t105372_ok,t105373_ok,t105374_ok]
  decide +kernel
def t66335 : CertTree := (.branch false t105366 [(2,t105367),(4,t105368),(6,t105369)])
theorem t66335_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,3,8,7] [] [] t66335 = true := by
  dsimp only [t66335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105366_ok,t105367_ok,t105368_ok,t105369_ok]
  decide +kernel
def t66334 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t66334_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,8,3,0,7] [] [] t66334 = true := by
  decide +kernel
def t66333 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t66333_ok : checkTreeNode 11 72 9 [2,4,0,1,8,5,0,3,0,7] [] [] t66333 = true := by
  decide +kernel
def t66332 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66332_ok : checkTreeNode 11 72 9 [2,4,8,1,0,5,0,3,0,7] [] [] t66332 = true := by
  decide +kernel
def t66331 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66331_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,3,0,7] [8] [] t66331 = true := by
  decide +kernel
def t35142 : CertTree := (.conflictDup 5 7 8 10)
theorem t35142_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,7,3,6,5] [] [] t35142 = true := by
  decide +kernel
def t35141 : CertTree := (.conflictDup 4 6 8 10)
theorem t35141_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,0,3,6,5] [] [] t35141 = true := by
  decide +kernel
def t35140 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35140_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,0,3,6,5] [] [] t35140 = true := by
  decide +kernel
def t35139 : CertTree := (.conflictDup 0 2 7 9)
theorem t35139_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,0,3,6,5] [] [] t35139 = true := by
  decide +kernel
def t35138 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35138_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,0,3,6,5] [7] [] t35138 = true := by
  decide +kernel
def t35137 : CertTree := (.advance 0 2 t66359)
theorem t35137_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,0,3,7,5] [] [] t35137 = true := by
  dsimp only [t35137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66359_ok]
  decide +kernel
def t35136 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35136_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,7,3,0,5] [] [] t35136 = true := by
  decide +kernel
def t35135 : CertTree := (.conflictDup 0 2 3 5)
theorem t35135_ok : checkTreeNode 11 72 8 [2,6,0,1,7,4,0,3,0,5] [] [] t35135 = true := by
  decide +kernel
def t35134 : CertTree := (.conflictDup 0 2 2 4)
theorem t35134_ok : checkTreeNode 11 72 8 [2,6,7,1,0,4,0,3,0,5] [] [] t35134 = true := by
  decide +kernel
def t35133 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35133_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,0,3,0,5] [7] [] t35133 = true := by
  decide +kernel
def t35132 : CertTree := (.conflictDup 5 7 8 10)
theorem t35132_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,7,3,5,6] [] [] t35132 = true := by
  decide +kernel
def t35131 : CertTree := (.conflictDup 4 6 8 10)
theorem t35131_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,0,3,5,6] [] [] t35131 = true := by
  decide +kernel
def t35130 : CertTree := (.conflictDup 2 4 7 9)
theorem t35130_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,0,3,5,6] [] [] t35130 = true := by
  decide +kernel
def t35129 : CertTree := (.advance 7 9 t66358)
theorem t35129_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,0,3,5,6] [] [] t35129 = true := by
  dsimp only [t35129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66358_ok]
  decide +kernel
def t35128 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35128_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,0,3,5,6] [7] [] t35128 = true := by
  decide +kernel
def t35127 : CertTree := (.branch false t66353 [(2,t66354),(4,t66355),(6,t66356),(8,t66357)])
theorem t35127_ok : checkTreeNode 11 72 8 [2,5,0,1,0,4,0,3,0,6] [] [] t35127 = true := by
  dsimp only [t35127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66353_ok,t66354_ok,t66355_ok,t66356_ok,t66357_ok]
  decide +kernel
def t35126 : CertTree := (.branch false t66348 [(2,t66349),(4,t66350),(5,t66351),(6,t66352)])
theorem t35126_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,3,7,5] [] [] t35126 = true := by
  dsimp only [t35126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66348_ok,t66349_ok,t66350_ok,t66351_ok,t66352_ok]
  decide +kernel
def t35125 : CertTree := (.branch false t66343 [(2,t66344),(4,t66345),(5,t66346),(8,t66347)])
theorem t35125_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,7,3,0,5] [] [] t35125 = true := by
  dsimp only [t35125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66343_ok,t66344_ok,t66345_ok,t66346_ok,t66347_ok]
  decide +kernel
def t35124 : CertTree := (.branch false t66338 [(2,t66339),(4,t66340),(6,t66341),(8,t66342)])
theorem t35124_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,0,3,0,5] [] [] t35124 = true := by
  dsimp only [t35124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66338_ok,t66339_ok,t66340_ok,t66341_ok,t66342_ok]
  decide +kernel
def t35123 : CertTree := (.advance 3 5 t66337)
theorem t35123_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,0,3,0,5] [] [] t35123 = true := by
  dsimp only [t35123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66337_ok]
  decide +kernel
def t35122 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t35122_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,0,3,0,5] [] [] t35122 = true := by
  decide +kernel
def t35121 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t35121_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,3,0,5] [7] [] t35121 = true := by
  decide +kernel
def t35120 : CertTree := (.advance 7 9 t66336)
theorem t35120_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,3,5,7] [] [] t35120 = true := by
  dsimp only [t35120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66336_ok]
  decide +kernel
def t35119 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c89a314824418820c2),(1666,p 0x54a5246962948)] [])
theorem t35119_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,7,3,5,0] [] [] t35119 = true := by
  decide +kernel
def t35118 : CertTree := (.dual 10004 [(417,p 0x15294914a41528e626494834618830c2),(833,p 0x15294914a41320e61a314824418820c2),(5417,p 0x5294)] [])
theorem t35118_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,0,3,5,0] [] [] t35118 = true := by
  decide +kernel
def t35117 : CertTree := (.conflictDup 3 5 7 9)
theorem t35117_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,0,3,5,0] [] [] t35117 = true := by
  decide +kernel
def t35116 : CertTree := (.conflictDup 2 4 7 9)
theorem t35116_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,0,3,5,0] [] [] t35116 = true := by
  decide +kernel
def t35115 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t35115_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,3,5,0] [7] [] t35115 = true := by
  decide +kernel
def t35114 : CertTree := (.branch false t66331 [(2,t66332),(4,t66333),(6,t66334),(8,t66335)])
theorem t35114_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,3,0,7] [] [] t35114 = true := by
  dsimp only [t35114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66331_ok,t66332_ok,t66333_ok,t66334_ok,t66335_ok]
  decide +kernel
def t35113 : CertTree := (.dual 50 [(1,p 0x15294914a41528e622414834618830c2),(1,p 0x15294914a41528e622414834518828c2),(1,p 0x15294914a41524e622414834518828c2),(3,p 0x15294914a41320e61a314824418820c2)] [])
theorem t35113_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,3,7,0] [] [] t35113 = true := by
  decide +kernel
def t35112 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e25261e39482c518820c2),(666,p 0xaaa525029271e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t35112_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,7,3,0,0] [] [] t35112 = true := by
  decide +kernel
def t35111 : CertTree := (.dual 10002 [(370,p 0x1554a4a0a92730839441c834618830c2),(618,p 0x1554a4a0a90730739439c82c518828c2),(308,p 0x155494a039ce),(679,p 0x54a4a439ce),(62,p 0x2a5252),(1296,p 0x2a4a52)] [])
theorem t35111_ok : checkTreeNode 11 72 8 [2,4,0,1,7,5,0,3,0,0] [] [] t35111 = true := by
  decide +kernel
def t35110 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t35110_ok : checkTreeNode 11 72 8 [2,4,7,1,0,5,0,3,0,0] [] [] t35110 = true := by
  decide +kernel
def t35109 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t35109_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,3,0,0] [7] [] t35109 = true := by
  decide +kernel
def t15705 : CertTree := (.branch false t35138 [(1,t35139),(2,t35140),(4,t35141),(6,t35142)])
theorem t15705_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,3,6,5] [] [] t15705 = true := by
  dsimp only [t15705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35138_ok,t35139_ok,t35140_ok,t35141_ok,t35142_ok]
  decide +kernel
def t15704 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15704_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,6,3,0,5] [] [] t15704 = true := by
  decide +kernel
def t15703 : CertTree := (.dual 10000 [(526,p 0xa94941528e612728939079a3082),(88,p 0xa94941528e610728839069a3082),(1053,p 0xa92940739c48a1082),(877,p 0x25290a1082)] [])
theorem t15703_ok : checkTreeNode 11 72 7 [2,0,0,1,6,4,0,3,0,5] [] [] t15703 = true := by
  decide +kernel
def t15702 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15702_ok : checkTreeNode 11 72 7 [2,0,6,1,0,4,0,3,0,5] [] [] t15702 = true := by
  decide +kernel
def t15701 : CertTree := (.branch false t35133 [(2,t35134),(4,t35135),(6,t35136),(8,t35137)])
theorem t15701_ok : checkTreeNode 11 72 7 [2,6,0,1,0,4,0,3,0,5] [] [] t15701 = true := by
  dsimp only [t15701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35133_ok,t35134_ok,t35135_ok,t35136_ok,t35137_ok]
  decide +kernel
def t15700 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t15700_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,3,0,5] [6] [] t15700 = true := by
  decide +kernel
def t15699 : CertTree := (.branch false t35128 [(1,t35129),(2,t35130),(4,t35131),(6,t35132)])
theorem t15699_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,3,5,6] [] [] t15699 = true := by
  dsimp only [t15699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35128_ok,t35129_ok,t35130_ok,t35131_ok,t35132_ok]
  decide +kernel
def t15698 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t15698_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,6,3,5,0] [] [] t15698 = true := by
  decide +kernel
def t15697 : CertTree := (.dual 50 [(2,p 0x15294914a41528e612728939069a2882),(1,p 0x15294914a41520e60e72873906962882),(2,p 0x15294914a4151ce60e72873905962882),(3,p 0x54a5241084),(5,p 0xa5281084),(17,p 0x5294)] [])
theorem t15697_ok : checkTreeNode 11 72 7 [2,0,0,1,6,4,0,3,5,0] [] [] t15697 = true := by
  decide +kernel
def t15696 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t15696_ok : checkTreeNode 11 72 7 [2,0,6,1,0,4,0,3,5,0] [] [] t15696 = true := by
  decide +kernel
def t15695 : CertTree := (.conflictDup 0 2 7 9)
theorem t15695_ok : checkTreeNode 11 72 7 [2,6,0,1,0,4,0,3,5,0] [] [] t15695 = true := by
  decide +kernel
def t15694 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t15694_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,3,5,0] [6] [] t15694 = true := by
  decide +kernel
def t15693 : CertTree := (.advance 0 2 t35127)
theorem t15693_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,3,0,6] [] [] t15693 = true := by
  dsimp only [t15693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35127_ok]
  decide +kernel
def t15692 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t15692_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,3,6,0] [] [] t15692 = true := by
  decide +kernel
def t15691 : CertTree := (.dual 20 [(1,p 0x1554a4a0524e25261e39482c418820c2),(1,p 0xaaa525025271e39482c418820c2),(1,p 0xaaa525025271e394824418820c2),(3,p 0x2a4a52)] [])
theorem t15691_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,6,3,0,0] [] [] t15691 = true := by
  decide +kernel
def t15690 : CertTree := (.conflictDup 0 2 3 5)
theorem t15690_ok : checkTreeNode 11 72 7 [2,5,0,1,6,4,0,3,0,0] [] [] t15690 = true := by
  decide +kernel
def t15689 : CertTree := (.conflictDup 0 2 2 4)
theorem t15689_ok : checkTreeNode 11 72 7 [2,5,6,1,0,4,0,3,0,0] [] [] t15689 = true := by
  decide +kernel
def t15688 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t15688_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,3,0,0] [6] [] t15688 = true := by
  decide +kernel
def t15687 : CertTree := (.branch false t35121 [(2,t35122),(4,t35123),(5,t35124),(6,t35125),(8,t35126)])
theorem t15687_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,0,3,0,5] [] [] t15687 = true := by
  dsimp only [t15687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35121_ok,t35122_ok,t35123_ok,t35124_ok,t35125_ok,t35126_ok]
  decide +kernel
def t15686 : CertTree := (.branch false t35115 [(2,t35116),(4,t35117),(5,t35118),(6,t35119),(9,t35120)])
theorem t15686_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,0,3,5,0] [] [] t15686 = true := by
  dsimp only [t15686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35115_ok,t35116_ok,t35117_ok,t35118_ok,t35119_ok,t35120_ok]
  decide +kernel
def t15685 : CertTree := (.branch false t35109 [(2,t35110),(4,t35111),(6,t35112),(8,t35113),(9,t35114)])
theorem t15685_ok : checkTreeNode 11 72 7 [2,4,0,1,0,5,0,3,0,0] [] [] t15685 = true := by
  dsimp only [t15685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35109_ok,t35110_ok,t35111_ok,t35112_ok,t35113_ok,t35114_ok]
  decide +kernel
def t5389 : CertTree := (.branch false t15700 [(1,t15701),(2,t15702),(4,t15703),(6,t15704),(8,t15705)])
theorem t5389_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,3,0,5] [] [] t5389 = true := by
  dsimp only [t5389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15700_ok,t15701_ok,t15702_ok,t15703_ok,t15704_ok,t15705_ok]
  decide +kernel
def t5388 : CertTree := (.branch false t15694 [(1,t15695),(2,t15696),(4,t15697),(6,t15698),(9,t15699)])
theorem t5388_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,3,5,0] [] [] t5388 = true := by
  dsimp only [t5388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15694_ok,t15695_ok,t15696_ok,t15697_ok,t15698_ok,t15699_ok]
  decide +kernel
def t5387 : CertTree := (.dual 10001 [(159,p 0x2aa94940a49c524c3c729079e3882),(952,p 0x2aa94940a49c524c3c72906922082),(1111,p 0x1525290a1082),(2857,p 0x5294)] [])
theorem t5387_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,5,3,0,0] [] [] t5387 = true := by
  decide +kernel
def t5386 : CertTree := (.dual 9998 [(816,p 0x2aa94941524e61072883906962882),(102,p 0x2aa94941520e60e72873905962882),(102,p 0x2aa94940839c5962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t5386_ok : checkTreeNode 11 72 6 [2,0,0,1,5,4,0,3,0,0] [] [] t5386 = true := by
  decide +kernel
def t5385 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t5385_ok : checkTreeNode 11 72 6 [2,0,5,1,0,4,0,3,0,0] [] [] t5385 = true := by
  decide +kernel
def t5384 : CertTree := (.branch false t15688 [(2,t15689),(4,t15690),(6,t15691),(8,t15692),(9,t15693)])
theorem t5384_ok : checkTreeNode 11 72 6 [2,5,0,1,0,4,0,3,0,0] [] [] t5384 = true := by
  dsimp only [t5384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15688_ok,t15689_ok,t15690_ok,t15691_ok,t15692_ok,t15693_ok]
  decide +kernel
def t5383 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t5383_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,3,0,0] [5] [] t5383 = true := by
  decide +kernel
def t5382 : CertTree := (.advance 0 2 t15687)
theorem t5382_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,3,0,5] [] [] t5382 = true := by
  dsimp only [t5382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15687_ok]
  decide +kernel
def t5381 : CertTree := (.advance 0 2 t15686)
theorem t5381_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,3,5,0] [] [] t5381 = true := by
  dsimp only [t5381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15686_ok]
  decide +kernel
def t5380 : CertTree := (.dual 9999 [(667,p 0x2aa94940a49c99e39482c518820c2),(666,p 0x2aa94940a49c89e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t5380_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,5,3,0,0] [] [] t5380 = true := by
  decide +kernel
def t5379 : CertTree := (.advance 0 2 t15685)
theorem t5379_ok : checkTreeNode 11 72 6 [2,4,0,1,0,5,0,3,0,0] [] [] t5379 = true := by
  dsimp only [t5379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15685_ok]
  decide +kernel
def t5378 : CertTree := (.conflictDup 0 2 3 5)
theorem t5378_ok : checkTreeNode 11 72 6 [2,4,0,1,5,0,0,3,0,0] [] [] t5378 = true := by
  decide +kernel
def t5377 : CertTree := (.conflictDup 0 2 2 4)
theorem t5377_ok : checkTreeNode 11 72 6 [2,4,5,1,0,0,0,3,0,0] [] [] t5377 = true := by
  decide +kernel
def t5376 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t5376_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,3,0,0] [5] [] t5376 = true := by
  decide +kernel
def t1438 : CertTree := (.branch false t5383 [(1,t5384),(2,t5385),(4,t5386),(6,t5387),(8,t5388),(9,t5389)])
theorem t1438_ok : checkTreeNode 11 72 5 [2,0,0,1,0,4,0,3,0,0] [] [] t1438 = true := by
  dsimp only [t1438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5383_ok,t5384_ok,t5385_ok,t5386_ok,t5387_ok,t5388_ok,t5389_ok]
  decide +kernel
def t1437 : CertTree := (.dual 10002 [(870,p 0x55529282a99062883106962882),(144,p 0x55529282668c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t1437_ok : checkTreeNode 11 72 5 [2,0,0,1,4,0,0,3,0,0] [] [] t1437 = true := by
  decide +kernel
def t1436 : CertTree := (.dual 10002 [(833,p 0x55529282a89e314818a3122082),(834,p 0x55529282689a314814a3122082),(416,p 0xaa64a50)] [])
theorem t1436_ok : checkTreeNode 11 72 5 [2,0,4,1,0,0,0,3,0,0] [] [] t1436 = true := by
  decide +kernel
def t1435 : CertTree := (.branch false t5376 [(2,t5377),(4,t5378),(5,t5379),(6,t5380),(8,t5381),(9,t5382)])
theorem t1435_ok : checkTreeNode 11 72 5 [2,4,0,1,0,0,0,3,0,0] [] [] t1435 = true := by
  dsimp only [t1435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5376_ok,t5377_ok,t5378_ok,t5379_ok,t5380_ok,t5381_ok,t5382_ok]
  decide +kernel
end Pure11L72
