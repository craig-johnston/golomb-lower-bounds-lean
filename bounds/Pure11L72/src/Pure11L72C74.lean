import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230555 : CertTree := (.conflictDup 0 4 6 10)
theorem t230555_ok : checkTreeNode 11 72 20 [1,5,19,2,8,7,11,3,9,4] [] [] t230555 = true := by
  decide +kernel
def t230554 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230554_ok : checkTreeNode 11 72 20 [1,5,0,2,8,7,11,3,9,4] [19] [] t230554 = true := by
  decide +kernel
def t230348 : CertTree := (.branch false t230554 [(2,t230555)])
theorem t230348_ok : checkTreeNode 11 72 19 [1,5,0,2,8,7,11,3,9,4] [] [] t230348 = true := by
  dsimp only [t230348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230554_ok,t230555_ok]
  decide +kernel
def t229877 : CertTree := (.advance 5 7 t230348)
theorem t229877_ok : checkTreeNode 11 72 18 [1,5,0,2,8,7,11,3,9,4] [] [] t229877 = true := by
  dsimp only [t229877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230348_ok]
  decide +kernel
def t228569 : CertTree := (.advance 3 6 t229877)
theorem t228569_ok : checkTreeNode 11 72 17 [1,5,0,2,8,7,11,3,9,4] [] [] t228569 = true := by
  dsimp only [t228569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229877_ok]
  decide +kernel
def t225998 : CertTree := (.conflictDup 0 3 6 10)
theorem t225998_ok : checkTreeNode 11 72 16 [1,6,15,2,14,11,10,3,5,4] [] [] t225998 = true := by
  decide +kernel
def t225997 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225997_ok : checkTreeNode 11 72 16 [1,6,0,2,14,11,10,3,5,4] [15] [] t225997 = true := by
  decide +kernel
def t225996 : CertTree := (.conflictDup 0 3 6 9)
theorem t225996_ok : checkTreeNode 11 72 16 [1,6,15,2,11,10,14,3,5,4] [] [] t225996 = true := by
  decide +kernel
def t225995 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225995_ok : checkTreeNode 11 72 16 [1,6,0,2,11,10,14,3,5,4] [15] [] t225995 = true := by
  decide +kernel
def t225994 : CertTree := (.advance 7 10 t228569)
theorem t225994_ok : checkTreeNode 11 72 16 [1,5,0,2,8,7,11,3,9,4] [] [] t225994 = true := by
  dsimp only [t225994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228569_ok]
  decide +kernel
def t220641 : CertTree := (.branch false t225997 [(2,t225998)])
theorem t220641_ok : checkTreeNode 11 72 15 [1,6,0,2,14,11,10,3,5,4] [] [] t220641 = true := by
  dsimp only [t220641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225997_ok,t225998_ok]
  decide +kernel
def t220640 : CertTree := (.conflictDup 1 4 6 10)
theorem t220640_ok : checkTreeNode 11 72 15 [1,6,14,2,0,11,10,3,5,4] [] [] t220640 = true := by
  decide +kernel
def t220639 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t220639_ok : checkTreeNode 11 72 15 [1,6,0,2,0,11,10,3,5,4] [14] [] t220639 = true := by
  decide +kernel
def t220638 : CertTree := (.branch false t225995 [(2,t225996)])
theorem t220638_ok : checkTreeNode 11 72 15 [1,6,0,2,11,10,14,3,5,4] [] [] t220638 = true := by
  dsimp only [t220638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225995_ok,t225996_ok]
  decide +kernel
def t220637 : CertTree := (.conflictDup 0 3 4 6)
theorem t220637_ok : checkTreeNode 11 72 15 [1,6,14,2,11,10,0,3,5,4] [] [] t220637 = true := by
  decide +kernel
def t220636 : CertTree := (.dual 1 [] [])
theorem t220636_ok : checkTreeNode 11 72 15 [1,6,0,2,11,10,0,3,5,4] [14] [] t220636 = true := by
  decide +kernel
def t220635 : CertTree := (.advance 4 6 t225994)
theorem t220635_ok : checkTreeNode 11 72 15 [1,5,0,2,8,7,11,3,9,4] [] [] t220635 = true := by
  dsimp only [t220635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225994_ok]
  decide +kernel
def t220634 : CertTree := (.conflictDup 4 6 6 9)
theorem t220634_ok : checkTreeNode 11 72 15 [1,5,0,2,7,14,10,3,8,4] [] [] t220634 = true := by
  decide +kernel
def t220633 : CertTree := (.conflictDup 1 4 6 9)
theorem t220633_ok : checkTreeNode 11 72 15 [1,5,14,2,7,0,10,3,8,4] [] [] t220633 = true := by
  decide +kernel
def t220632 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t220632_ok : checkTreeNode 11 72 15 [1,5,0,2,7,0,10,3,8,4] [14] [] t220632 = true := by
  decide +kernel
def t220631 : CertTree := (.conflictDup 1 5 6 10)
theorem t220631_ok : checkTreeNode 11 72 15 [1,5,14,2,7,10,13,3,8,4] [] [] t220631 = true := by
  decide +kernel
def t220630 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220630_ok : checkTreeNode 11 72 15 [1,5,0,2,7,10,13,3,8,4] [14] [] t220630 = true := by
  decide +kernel
def t208441 : CertTree := (.branch false t220639 [(2,t220640),(4,t220641)])
theorem t208441_ok : checkTreeNode 11 72 14 [1,6,0,2,0,11,10,3,5,4] [] [] t208441 = true := by
  dsimp only [t208441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220639_ok,t220640_ok,t220641_ok]
  decide +kernel
def t208440 : CertTree := (.conflictDup 4 6 6 10)
theorem t208440_ok : checkTreeNode 11 72 14 [1,6,0,2,13,10,11,3,5,4] [] [] t208440 = true := by
  decide +kernel
def t208439 : CertTree := (.conflictDup 1 3 6 9)
theorem t208439_ok : checkTreeNode 11 72 14 [1,6,13,2,0,10,11,3,5,4] [] [] t208439 = true := by
  decide +kernel
def t208438 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t208438_ok : checkTreeNode 11 72 14 [1,6,0,2,0,10,11,3,5,4] [13] [] t208438 = true := by
  decide +kernel
def t208437 : CertTree := (.branch false t220636 [(2,t220637),(6,t220638)])
theorem t208437_ok : checkTreeNode 11 72 14 [1,6,0,2,11,10,0,3,5,4] [] [] t208437 = true := by
  dsimp only [t208437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220636_ok,t220637_ok,t220638_ok]
  decide +kernel
def t208436 : CertTree := (.conflictDup 3 6 6 10)
theorem t208436_ok : checkTreeNode 11 72 14 [1,5,0,2,13,8,9,3,7,4] [] [] t208436 = true := by
  decide +kernel
def t208435 : CertTree := (.conflictDup 0 3 6 9)
theorem t208435_ok : checkTreeNode 11 72 14 [1,5,13,2,0,8,9,3,7,4] [] [] t208435 = true := by
  decide +kernel
def t208434 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208434_ok : checkTreeNode 11 72 14 [1,5,0,2,0,8,9,3,7,4] [13] [] t208434 = true := by
  decide +kernel
def t208433 : CertTree := (.conflictDup 3 5 7 10)
theorem t208433_ok : checkTreeNode 11 72 14 [1,5,0,2,13,9,7,3,8,4] [] [] t208433 = true := by
  decide +kernel
def t208432 : CertTree := (.conflictDup 2 4 7 10)
theorem t208432_ok : checkTreeNode 11 72 14 [1,5,13,2,0,9,7,3,8,4] [] [] t208432 = true := by
  decide +kernel
def t208431 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208431_ok : checkTreeNode 11 72 14 [1,5,0,2,0,9,7,3,8,4] [13] [] t208431 = true := by
  decide +kernel
def t208430 : CertTree := (.advance 6 8 t220635)
theorem t208430_ok : checkTreeNode 11 72 14 [1,5,0,2,8,7,11,3,9,4] [] [] t208430 = true := by
  dsimp only [t208430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220635_ok]
  decide +kernel
def t208429 : CertTree := (.branch false t220632 [(2,t220633),(5,t220634)])
theorem t208429_ok : checkTreeNode 11 72 14 [1,5,0,2,7,0,10,3,8,4] [] [] t208429 = true := by
  dsimp only [t208429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220632_ok,t220633_ok,t220634_ok]
  decide +kernel
def t208428 : CertTree := (.branch false t220630 [(2,t220631)])
theorem t208428_ok : checkTreeNode 11 72 14 [1,5,0,2,7,10,13,3,8,4] [] [] t208428 = true := by
  dsimp only [t208428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220630_ok,t220631_ok]
  decide +kernel
def t208427 : CertTree := (.conflictDup 2 4 7 10)
theorem t208427_ok : checkTreeNode 11 72 14 [1,5,13,2,7,10,0,3,8,4] [] [] t208427 = true := by
  decide +kernel
def t208426 : CertTree := (.dual 2 [(1,p 0x839c20c6)] [])
theorem t208426_ok : checkTreeNode 11 72 14 [1,5,0,2,7,10,0,3,8,4] [13] [] t208426 = true := by
  decide +kernel
def t185352 : CertTree := (.advance 6 8 t208441)
theorem t185352_ok : checkTreeNode 11 72 13 [1,6,0,2,0,11,10,3,5,4] [] [] t185352 = true := by
  dsimp only [t185352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208441_ok]
  decide +kernel
def t185351 : CertTree := (.branch false t208438 [(2,t208439),(4,t208440)])
theorem t185351_ok : checkTreeNode 11 72 13 [1,6,0,2,0,10,11,3,5,4] [] [] t185351 = true := by
  dsimp only [t185351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208438_ok,t208439_ok,t208440_ok]
  decide +kernel
def t185350 : CertTree := (.advance 3 5 t208437)
theorem t185350_ok : checkTreeNode 11 72 13 [1,6,0,2,11,10,0,3,5,4] [] [] t185350 = true := by
  dsimp only [t185350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208437_ok]
  decide +kernel
def t185349 : CertTree := (.conflictDup 5 7 7 10)
theorem t185349_ok : checkTreeNode 11 72 13 [1,6,0,2,9,12,5,3,10,4] [] [] t185349 = true := by
  decide +kernel
def t185348 : CertTree := (.conflictDup 2 4 8 10)
theorem t185348_ok : checkTreeNode 11 72 13 [1,6,12,2,9,0,5,3,10,4] [] [] t185348 = true := by
  decide +kernel
def t185347 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185347_ok : checkTreeNode 11 72 13 [1,6,0,2,9,0,5,3,10,4] [12] [] t185347 = true := by
  decide +kernel
def t185346 : CertTree := (.conflictDup 3 5 6 8)
theorem t185346_ok : checkTreeNode 11 72 13 [1,7,0,2,12,5,11,3,6,4] [] [] t185346 = true := by
  decide +kernel
def t185345 : CertTree := (.conflictDup 0 3 6 9)
theorem t185345_ok : checkTreeNode 11 72 13 [1,7,12,2,0,5,11,3,6,4] [] [] t185345 = true := by
  decide +kernel
def t185344 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185344_ok : checkTreeNode 11 72 13 [1,7,0,2,0,5,11,3,6,4] [12] [] t185344 = true := by
  decide +kernel
def t185343 : CertTree := (.branch false t208434 [(2,t208435),(4,t208436)])
theorem t185343_ok : checkTreeNode 11 72 13 [1,5,0,2,0,8,9,3,7,4] [] [] t185343 = true := by
  dsimp only [t185343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208434_ok,t208435_ok,t208436_ok]
  decide +kernel
def t185342 : CertTree := (.branch false t208431 [(2,t208432),(4,t208433)])
theorem t185342_ok : checkTreeNode 11 72 13 [1,5,0,2,0,9,7,3,8,4] [] [] t185342 = true := by
  dsimp only [t185342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208431_ok,t208432_ok,t208433_ok]
  decide +kernel
def t185341 : CertTree := (.advance 8 10 t208430)
theorem t185341_ok : checkTreeNode 11 72 13 [1,5,0,2,8,7,11,3,9,4] [] [] t185341 = true := by
  dsimp only [t185341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208430_ok]
  decide +kernel
def t185340 : CertTree := (.advance 6 8 t208429)
theorem t185340_ok : checkTreeNode 11 72 13 [1,5,0,2,7,0,10,3,8,4] [] [] t185340 = true := by
  dsimp only [t185340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208429_ok]
  decide +kernel
def t185339 : CertTree := (.branch false t208426 [(2,t208427),(6,t208428)])
theorem t185339_ok : checkTreeNode 11 72 13 [1,5,0,2,7,10,0,3,8,4] [] [] t185339 = true := by
  dsimp only [t185339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208426_ok,t208427_ok,t208428_ok]
  decide +kernel
def t185338 : CertTree := (.conflictDup 3 6 6 9)
theorem t185338_ok : checkTreeNode 11 72 13 [1,5,0,2,7,12,8,3,10,4] [] [] t185338 = true := by
  decide +kernel
def t185337 : CertTree := (.conflictDup 2 4 8 10)
theorem t185337_ok : checkTreeNode 11 72 13 [1,5,12,2,7,0,8,3,10,4] [] [] t185337 = true := by
  decide +kernel
def t185336 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185336_ok : checkTreeNode 11 72 13 [1,5,0,2,7,0,8,3,10,4] [12] [] t185336 = true := by
  decide +kernel
def t185335 : CertTree := (.conflictDup 3 6 7 10)
theorem t185335_ok : checkTreeNode 11 72 13 [1,5,0,2,7,10,8,3,12,4] [] [] t185335 = true := by
  decide +kernel
def t185334 : CertTree := (.conflictDup 2 5 5 8)
theorem t185334_ok : checkTreeNode 11 72 13 [1,5,12,2,7,10,8,3,0,4] [] [] t185334 = true := by
  decide +kernel
def t185333 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t185333_ok : checkTreeNode 11 72 13 [1,5,0,2,7,10,8,3,0,4] [12] [] t185333 = true := by
  decide +kernel
def t153585 : CertTree := (.advance 7 10 t185352)
theorem t153585_ok : checkTreeNode 11 72 12 [1,6,0,2,0,11,10,3,5,4] [] [] t153585 = true := by
  dsimp only [t153585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185352_ok]
  decide +kernel
def t153584 : CertTree := (.conflictDup 3 5 6 8)
theorem t153584_ok : checkTreeNode 11 72 12 [1,6,0,2,11,0,10,3,5,4] [] [] t153584 = true := by
  decide +kernel
def t153583 : CertTree := (.conflictDup 0 3 6 9)
theorem t153583_ok : checkTreeNode 11 72 12 [1,6,11,2,0,0,10,3,5,4] [] [] t153583 = true := by
  decide +kernel
def t153582 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t153582_ok : checkTreeNode 11 72 12 [1,6,0,2,0,0,10,3,5,4] [11] [] t153582 = true := by
  decide +kernel
def t153581 : CertTree := (.advance 7 10 t185351)
theorem t153581_ok : checkTreeNode 11 72 12 [1,6,0,2,0,10,11,3,5,4] [] [] t153581 = true := by
  dsimp only [t153581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185351_ok]
  decide +kernel
def t153580 : CertTree := (.advance 7 10 t185350)
theorem t153580_ok : checkTreeNode 11 72 12 [1,6,0,2,11,10,0,3,5,4] [] [] t153580 = true := by
  dsimp only [t153580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185350_ok]
  decide +kernel
def t153579 : CertTree := (.dual 2 [(1,p 0x20e7162948)] [])
theorem t153579_ok : checkTreeNode 11 72 12 [1,6,11,2,0,10,0,3,5,4] [] [] t153579 = true := by
  decide +kernel
def t153578 : CertTree := (.dual 16 [(2,p 0x1520e61e31482c418820c2),(1,p 0x1e39cc34629020c6)] [])
theorem t153578_ok : checkTreeNode 11 72 12 [1,6,0,2,0,10,0,3,5,4] [11] [] t153578 = true := by
  decide +kernel
def t153577 : CertTree := (.conflictDup 3 5 8 10)
theorem t153577_ok : checkTreeNode 11 72 12 [1,6,0,2,11,10,5,3,9,4] [] [] t153577 = true := by
  decide +kernel
def t153576 : CertTree := (.conflictDup 2 4 8 10)
theorem t153576_ok : checkTreeNode 11 72 12 [1,6,11,2,0,10,5,3,9,4] [] [] t153576 = true := by
  decide +kernel
def t153575 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153575_ok : checkTreeNode 11 72 12 [1,6,0,2,0,10,5,3,9,4] [11] [] t153575 = true := by
  decide +kernel
def t153574 : CertTree := (.branch false t185347 [(2,t185348),(5,t185349)])
theorem t153574_ok : checkTreeNode 11 72 12 [1,6,0,2,9,0,5,3,10,4] [] [] t153574 = true := by
  dsimp only [t153574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185347_ok,t185348_ok,t185349_ok]
  decide +kernel
def t153573 : CertTree := (.branch false t185344 [(2,t185345),(4,t185346)])
theorem t153573_ok : checkTreeNode 11 72 12 [1,7,0,2,0,5,11,3,6,4] [] [] t153573 = true := by
  dsimp only [t153573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185344_ok,t185345_ok,t185346_ok]
  decide +kernel
def t153572 : CertTree := (.conflictDup 3 5 7 10)
theorem t153572_ok : checkTreeNode 11 72 12 [1,7,0,2,11,5,0,3,6,4] [] [] t153572 = true := by
  decide +kernel
def t153571 : CertTree := (.conflictDup 2 4 7 10)
theorem t153571_ok : checkTreeNode 11 72 12 [1,7,11,2,0,5,0,3,6,4] [] [] t153571 = true := by
  decide +kernel
def t153570 : CertTree := (.dual 16 [(2,p 0x1520e61e31482c418820c2),(1,p 0x1e39cc34629020c6)] [])
theorem t153570_ok : checkTreeNode 11 72 12 [1,7,0,2,0,5,0,3,6,4] [11] [] t153570 = true := by
  decide +kernel
def t153569 : CertTree := (.advance 6 8 t185343)
theorem t153569_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,9,3,7,4] [] [] t153569 = true := by
  dsimp only [t153569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185343_ok]
  decide +kernel
def t153568 : CertTree := (.advance 8 10 t185342)
theorem t153568_ok : checkTreeNode 11 72 12 [1,5,0,2,0,9,7,3,8,4] [] [] t153568 = true := by
  dsimp only [t153568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185342_ok]
  decide +kernel
def t153567 : CertTree := (.conflictDup 3 5 8 10)
theorem t153567_ok : checkTreeNode 11 72 12 [1,5,0,2,11,8,7,3,9,4] [] [] t153567 = true := by
  decide +kernel
def t153566 : CertTree := (.conflictDup 2 4 8 10)
theorem t153566_ok : checkTreeNode 11 72 12 [1,5,11,2,0,8,7,3,9,4] [] [] t153566 = true := by
  decide +kernel
def t153565 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153565_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,7,3,9,4] [11] [] t153565 = true := by
  decide +kernel
def t153564 : CertTree := (.advance 7 9 t185341)
theorem t153564_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,11,3,9,4] [] [] t153564 = true := by
  dsimp only [t153564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185341_ok]
  decide +kernel
def t153563 : CertTree := (.conflictDup 2 4 8 10)
theorem t153563_ok : checkTreeNode 11 72 12 [1,5,11,2,8,7,0,3,9,4] [] [] t153563 = true := by
  decide +kernel
def t153562 : CertTree := (.dual 10002 [(698,p 0xa94730839439c834518828c2),(232,p 0x54839839ca2c418820c2),(233,p 0x2239cc24418820c2)] [])
theorem t153562_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,0,3,9,4] [11] [] t153562 = true := by
  decide +kernel
def t153561 : CertTree := (.conflictDup 4 6 8 10)
theorem t153561_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,9,3,11,4] [] [] t153561 = true := by
  decide +kernel
def t153560 : CertTree := (.conflictDup 0 4 5 8)
theorem t153560_ok : checkTreeNode 11 72 12 [1,5,11,2,8,7,9,3,0,4] [] [] t153560 = true := by
  decide +kernel
def t153559 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153559_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,9,3,0,4] [11] [] t153559 = true := by
  decide +kernel
def t153558 : CertTree := (.advance 8 10 t185340)
theorem t153558_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,10,3,8,4] [] [] t153558 = true := by
  dsimp only [t153558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185340_ok]
  decide +kernel
def t153557 : CertTree := (.advance 8 10 t185339)
theorem t153557_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,0,3,8,4] [] [] t153557 = true := by
  dsimp only [t153557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185339_ok]
  decide +kernel
def t153556 : CertTree := (.branch false t185336 [(2,t185337),(5,t185338)])
theorem t153556_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,8,3,10,4] [] [] t153556 = true := by
  dsimp only [t153556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185336_ok,t185337_ok,t185338_ok]
  decide +kernel
def t153555 : CertTree := (.branch false t185333 [(2,t185334),(8,t185335)])
theorem t153555_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,8,3,0,4] [] [] t153555 = true := by
  dsimp only [t153555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185333_ok,t185334_ok,t185335_ok]
  decide +kernel
def t153554 : CertTree := (.conflictDup 4 6 8 10)
theorem t153554_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,10,3,11,4] [] [] t153554 = true := by
  decide +kernel
def t153553 : CertTree := (.conflictDup 2 4 6 8)
theorem t153553_ok : checkTreeNode 11 72 12 [1,5,11,2,7,8,10,3,0,4] [] [] t153553 = true := by
  decide +kernel
def t153552 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153552_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,10,3,0,4] [11] [] t153552 = true := by
  decide +kernel
def t115807 : CertTree := (.branch false t153582 [(2,t153583),(4,t153584),(5,t153585)])
theorem t115807_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,10,3,5,4] [] [] t115807 = true := by
  dsimp only [t115807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153582_ok,t153583_ok,t153584_ok,t153585_ok]
  decide +kernel
def t115806 : CertTree := (.branch false t153578 [(2,t153579),(4,t153580),(6,t153581)])
theorem t115806_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,0,3,5,4] [] [] t115806 = true := by
  dsimp only [t115806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153578_ok,t153579_ok,t153580_ok,t153581_ok]
  decide +kernel
def t115805 : CertTree := (.conflictDup 3 5 7 10)
theorem t115805_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,0,3,5,4] [] [] t115805 = true := by
  decide +kernel
def t115804 : CertTree := (.conflictDup 2 4 7 10)
theorem t115804_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,0,3,5,4] [] [] t115804 = true := by
  decide +kernel
def t115803 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t115803_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,0,3,5,4] [10] [] t115803 = true := by
  decide +kernel
def t115802 : CertTree := (.branch false t153575 [(2,t153576),(4,t153577)])
theorem t115802_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,5,3,9,4] [] [] t115802 = true := by
  dsimp only [t115802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153575_ok,t153576_ok,t153577_ok]
  decide +kernel
def t115801 : CertTree := (.conflictDup 3 5 7 9)
theorem t115801_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,5,3,9,4] [] [] t115801 = true := by
  decide +kernel
def t115800 : CertTree := (.conflictDup 1 3 7 10)
theorem t115800_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,5,3,9,4] [] [] t115800 = true := by
  decide +kernel
def t115799 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115799_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,5,3,9,4] [10] [] t115799 = true := by
  decide +kernel
def t115798 : CertTree := (.conflictDup 5 7 8 10)
theorem t115798_ok : checkTreeNode 11 72 11 [1,6,0,2,0,9,5,3,10,4] [] [] t115798 = true := by
  decide +kernel
def t115797 : CertTree := (.dual 9999 [(667,p 0xa94940a49c524c2c518828c2),(666,p 0xa94940a49c4a4c24418820c2)] [])
theorem t115797_ok : checkTreeNode 11 72 11 [1,6,0,2,10,9,5,3,0,4] [] [] t115797 = true := by
  decide +kernel
def t115796 : CertTree := (.conflictDup 0 3 5 8)
theorem t115796_ok : checkTreeNode 11 72 11 [1,6,10,2,0,9,5,3,0,4] [] [] t115796 = true := by
  decide +kernel
def t115795 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t115795_ok : checkTreeNode 11 72 11 [1,6,0,2,0,9,5,3,0,4] [10] [] t115795 = true := by
  decide +kernel
def t115794 : CertTree := (.advance 3 5 t153574)
theorem t115794_ok : checkTreeNode 11 72 11 [1,6,0,2,9,0,5,3,10,4] [] [] t115794 = true := by
  dsimp only [t115794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153574_ok]
  decide +kernel
def t115793 : CertTree := (.dual 9999 [(667,p 0xa94940a49c524c2c518828c2),(666,p 0xa94940a49c4a4c24418820c2)] [])
theorem t115793_ok : checkTreeNode 11 72 11 [1,6,0,2,9,10,5,3,0,4] [] [] t115793 = true := by
  decide +kernel
def t115792 : CertTree := (.dual 5 [(1,p 0x54a4a04a4e4463143188)] [])
theorem t115792_ok : checkTreeNode 11 72 11 [1,6,10,2,9,0,5,3,0,4] [] [] t115792 = true := by
  decide +kernel
def t115791 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115791_ok : checkTreeNode 11 72 11 [1,6,0,2,9,0,5,3,0,4] [10] [] t115791 = true := by
  decide +kernel
def t115790 : CertTree := (.branch false t153570 [(2,t153571),(4,t153572),(6,t153573)])
theorem t115790_ok : checkTreeNode 11 72 11 [1,7,0,2,0,5,0,3,6,4] [] [] t115790 = true := by
  dsimp only [t115790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153570_ok,t153571_ok,t153572_ok,t153573_ok]
  decide +kernel
def t115789 : CertTree := (.conflictDup 5 8 8 10)
theorem t115789_ok : checkTreeNode 11 72 11 [1,7,0,2,0,5,6,3,10,4] [] [] t115789 = true := by
  decide +kernel
def t115788 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115788_ok : checkTreeNode 11 72 11 [1,7,0,2,10,5,6,3,0,4] [] [] t115788 = true := by
  decide +kernel
def t115787 : CertTree := (.dual 10004 [(556,p 0xa94940a49c524c4482903146),(1111,p 0x2a525025271a3148)] [])
theorem t115787_ok : checkTreeNode 11 72 11 [1,7,10,2,0,5,6,3,0,4] [] [] t115787 = true := by
  decide +kernel
def t115786 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t115786_ok : checkTreeNode 11 72 11 [1,7,0,2,0,5,6,3,0,4] [10] [] t115786 = true := by
  decide +kernel
def t115785 : CertTree := (.conflictDup 4 6 7 10)
theorem t115785_ok : checkTreeNode 11 72 11 [1,0,0,2,5,10,6,3,8,4] [] [] t115785 = true := by
  decide +kernel
def t115784 : CertTree := (.conflictDup 2 4 8 10)
theorem t115784_ok : checkTreeNode 11 72 11 [1,0,10,2,5,0,6,3,8,4] [] [] t115784 = true := by
  decide +kernel
def t115783 : CertTree := (.conflictDup 0 2 7 9)
theorem t115783_ok : checkTreeNode 11 72 11 [1,10,0,2,5,0,6,3,8,4] [] [] t115783 = true := by
  decide +kernel
def t115782 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t115782_ok : checkTreeNode 11 72 11 [1,0,0,2,5,0,6,3,8,4] [10] [] t115782 = true := by
  decide +kernel
def t115781 : CertTree := (.conflictDup 3 6 7 9)
theorem t115781_ok : checkTreeNode 11 72 11 [1,8,0,2,5,6,0,3,10,4] [] [] t115781 = true := by
  decide +kernel
def t115780 : CertTree := (.conflictDup 3 6 6 8)
theorem t115780_ok : checkTreeNode 11 72 11 [1,8,0,2,5,6,10,3,0,4] [] [] t115780 = true := by
  decide +kernel
def t115779 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t115779_ok : checkTreeNode 11 72 11 [1,8,10,2,5,6,0,3,0,4] [] [] t115779 = true := by
  decide +kernel
def t115778 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115778_ok : checkTreeNode 11 72 11 [1,8,0,2,5,6,0,3,0,4] [10] [] t115778 = true := by
  decide +kernel
def t115777 : CertTree := (.advance 8 10 t153569)
theorem t115777_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,9,3,7,4] [] [] t115777 = true := by
  dsimp only [t115777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153569_ok]
  decide +kernel
def t115776 : CertTree := (.advance 7 9 t153568)
theorem t115776_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,7,3,8,4] [] [] t115776 = true := by
  dsimp only [t115776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153568_ok]
  decide +kernel
def t115775 : CertTree := (.branch false t153565 [(2,t153566),(4,t153567)])
theorem t115775_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,7,3,9,4] [] [] t115775 = true := by
  dsimp only [t115775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153565_ok,t153566_ok,t153567_ok]
  decide +kernel
def t115774 : CertTree := (.conflictDup 3 5 7 9)
theorem t115774_ok : checkTreeNode 11 72 11 [1,5,0,2,10,7,8,3,9,4] [] [] t115774 = true := by
  decide +kernel
def t115773 : CertTree := (.conflictDup 0 3 7 10)
theorem t115773_ok : checkTreeNode 11 72 11 [1,5,10,2,0,7,8,3,9,4] [] [] t115773 = true := by
  decide +kernel
def t115772 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115772_ok : checkTreeNode 11 72 11 [1,5,0,2,0,7,8,3,9,4] [10] [] t115772 = true := by
  decide +kernel
def t115771 : CertTree := (.branch false t153562 [(2,t153563),(6,t153564)])
theorem t115771_ok : checkTreeNode 11 72 11 [1,5,0,2,8,7,0,3,9,4] [] [] t115771 = true := by
  dsimp only [t115771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153562_ok,t153563_ok,t153564_ok]
  decide +kernel
def t115770 : CertTree := (.branch false t153559 [(2,t153560),(8,t153561)])
theorem t115770_ok : checkTreeNode 11 72 11 [1,5,0,2,8,7,9,3,0,4] [] [] t115770 = true := by
  dsimp only [t115770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153559_ok,t153560_ok,t153561_ok]
  decide +kernel
def t115769 : CertTree := (.advance 7 9 t153558)
theorem t115769_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,10,3,8,4] [] [] t115769 = true := by
  dsimp only [t115769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153558_ok]
  decide +kernel
def t115768 : CertTree := (.advance 7 9 t153557)
theorem t115768_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,0,3,8,4] [] [] t115768 = true := by
  dsimp only [t115768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153557_ok]
  decide +kernel
def t115767 : CertTree := (.conflictDup 2 4 8 10)
theorem t115767_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,0,3,8,4] [] [] t115767 = true := by
  decide +kernel
def t115766 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t115766_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,0,3,8,4] [10] [] t115766 = true := by
  decide +kernel
def t115765 : CertTree := (.advance 6 8 t153556)
theorem t115765_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,8,3,10,4] [] [] t115765 = true := by
  dsimp only [t115765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153556_ok]
  decide +kernel
def t115764 : CertTree := (.advance 6 8 t153555)
theorem t115764_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,8,3,0,4] [] [] t115764 = true := by
  dsimp only [t115764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153555_ok]
  decide +kernel
def t115763 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t115763_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,8,3,0,4] [] [] t115763 = true := by
  decide +kernel
def t115762 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115762_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,8,3,0,4] [10] [] t115762 = true := by
  decide +kernel
def t115761 : CertTree := (.conflictDup 3 6 7 10)
theorem t115761_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,0,3,10,4] [] [] t115761 = true := by
  decide +kernel
def t115760 : CertTree := (.branch false t153552 [(2,t153553),(8,t153554)])
theorem t115760_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,10,3,0,4] [] [] t115760 = true := by
  dsimp only [t115760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153552_ok,t153553_ok,t153554_ok]
  decide +kernel
def t115759 : CertTree := (.conflictDup 1 3 4 6)
theorem t115759_ok : checkTreeNode 11 72 11 [1,5,10,2,7,8,0,3,0,4] [] [] t115759 = true := by
  decide +kernel
def t115758 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t115758_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,0,3,0,4] [10] [] t115758 = true := by
  decide +kernel
def t77356 : CertTree := (.branch false t115803 [(2,t115804),(4,t115805),(5,t115806),(6,t115807)])
theorem t77356_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,0,3,5,4] [] [] t77356 = true := by
  dsimp only [t77356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115803_ok,t115804_ok,t115805_ok,t115806_ok,t115807_ok]
  decide +kernel
def t77355 : CertTree := (.branch false t115799 [(2,t115800),(4,t115801),(5,t115802)])
theorem t77355_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,5,3,9,4] [] [] t77355 = true := by
  dsimp only [t77355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115799_ok,t115800_ok,t115801_ok,t115802_ok]
  decide +kernel
def t77354 : CertTree := (.branch false t115795 [(2,t115796),(4,t115797),(8,t115798)])
theorem t77354_ok : checkTreeNode 11 72 10 [1,6,0,2,0,9,5,3,0,4] [] [] t77354 = true := by
  dsimp only [t77354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115795_ok,t115796_ok,t115797_ok,t115798_ok]
  decide +kernel
def t77353 : CertTree := (.branch false t115791 [(2,t115792),(5,t115793),(8,t115794)])
theorem t77353_ok : checkTreeNode 11 72 10 [1,6,0,2,9,0,5,3,0,4] [] [] t77353 = true := by
  dsimp only [t77353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115791_ok,t115792_ok,t115793_ok,t115794_ok]
  decide +kernel
def t77352 : CertTree := (.dual 5 [(1,p 0x1529281293913462902946)] [])
theorem t77352_ok : checkTreeNode 11 72 10 [1,6,9,2,0,0,5,3,0,4] [] [] t77352 = true := by
  decide +kernel
def t77351 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t77351_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,5,3,0,4] [9] [] t77351 = true := by
  decide +kernel
def t77350 : CertTree := (.advance 8 10 t115790)
theorem t77350_ok : checkTreeNode 11 72 10 [1,7,0,2,0,5,0,3,6,4] [] [] t77350 = true := by
  dsimp only [t77350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115790_ok]
  decide +kernel
def t77349 : CertTree := (.branch false t115786 [(2,t115787),(4,t115788),(8,t115789)])
theorem t77349_ok : checkTreeNode 11 72 10 [1,7,0,2,0,5,6,3,0,4] [] [] t77349 = true := by
  dsimp only [t77349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115786_ok,t115787_ok,t115788_ok,t115789_ok]
  decide +kernel
def t77348 : CertTree := (.conflictDup 5 7 7 10)
theorem t77348_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,9,3,7,4] [] [] t77348 = true := by
  decide +kernel
def t77347 : CertTree := (.conflictDup 3 5 8 10)
theorem t77347_ok : checkTreeNode 11 72 10 [1,0,6,2,9,5,0,3,7,4] [] [] t77347 = true := by
  decide +kernel
def t77346 : CertTree := (.conflictDup 0 2 7 9)
theorem t77346_ok : checkTreeNode 11 72 10 [1,9,6,2,0,5,0,3,7,4] [] [] t77346 = true := by
  decide +kernel
def t77345 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77345_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,0,3,7,4] [9] [] t77345 = true := by
  decide +kernel
def t77344 : CertTree := (.conflictDup 6 8 8 10)
theorem t77344_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,9,3,8,4] [] [] t77344 = true := by
  decide +kernel
def t77343 : CertTree := (.conflictDup 3 5 7 9)
theorem t77343_ok : checkTreeNode 11 72 10 [1,6,0,2,9,5,0,3,8,4] [] [] t77343 = true := by
  decide +kernel
def t77342 : CertTree := (.conflictDup 1 3 7 10)
theorem t77342_ok : checkTreeNode 11 72 10 [1,6,9,2,0,5,0,3,8,4] [] [] t77342 = true := by
  decide +kernel
def t77341 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t77341_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,0,3,8,4] [9] [] t77341 = true := by
  decide +kernel
def t77340 : CertTree := (.conflictDup 5 7 8 10)
theorem t77340_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,8,3,9,4] [] [] t77340 = true := by
  decide +kernel
def t77339 : CertTree := (.conflictDup 3 5 6 8)
theorem t77339_ok : checkTreeNode 11 72 10 [1,6,0,2,9,5,8,3,0,4] [] [] t77339 = true := by
  decide +kernel
def t77338 : CertTree := (.conflictDup 2 4 6 8)
theorem t77338_ok : checkTreeNode 11 72 10 [1,6,9,2,0,5,8,3,0,4] [] [] t77338 = true := by
  decide +kernel
def t77337 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77337_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,8,3,0,4] [9] [] t77337 = true := by
  decide +kernel
def t77336 : CertTree := (.conflictDup 4 6 8 10)
theorem t77336_ok : checkTreeNode 11 72 10 [1,6,0,2,8,5,0,3,9,4] [] [] t77336 = true := by
  decide +kernel
def t77335 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t77335_ok : checkTreeNode 11 72 10 [1,6,0,2,8,5,9,3,0,4] [] [] t77335 = true := by
  decide +kernel
def t77334 : CertTree := (.conflictDup 1 3 3 6)
theorem t77334_ok : checkTreeNode 11 72 10 [1,6,9,2,8,5,0,3,0,4] [] [] t77334 = true := by
  decide +kernel
def t77333 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t77333_ok : checkTreeNode 11 72 10 [1,6,0,2,8,5,0,3,0,4] [9] [] t77333 = true := by
  decide +kernel
def t77332 : CertTree := (.branch false t115782 [(1,t115783),(2,t115784),(5,t115785)])
theorem t77332_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,6,3,8,4] [] [] t77332 = true := by
  dsimp only [t77332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115782_ok,t115783_ok,t115784_ok,t115785_ok]
  decide +kernel
def t77331 : CertTree := (.branch false t115778 [(2,t115779),(6,t115780),(8,t115781)])
theorem t77331_ok : checkTreeNode 11 72 10 [1,8,0,2,5,6,0,3,0,4] [] [] t77331 = true := by
  dsimp only [t77331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115778_ok,t115779_ok,t115780_ok,t115781_ok]
  decide +kernel
def t77330 : CertTree := (.advance 7 9 t115777)
theorem t77330_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,9,3,7,4] [] [] t77330 = true := by
  dsimp only [t77330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115777_ok]
  decide +kernel
def t77329 : CertTree := (.conflictDup 3 5 8 10)
theorem t77329_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,0,3,7,4] [] [] t77329 = true := by
  decide +kernel
def t77328 : CertTree := (.conflictDup 2 4 8 10)
theorem t77328_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,0,3,7,4] [] [] t77328 = true := by
  decide +kernel
def t77327 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t77327_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,3,7,4] [9] [] t77327 = true := by
  decide +kernel
def t77326 : CertTree := (.advance 6 8 t115776)
theorem t77326_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,7,3,8,4] [] [] t77326 = true := by
  dsimp only [t77326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115776_ok]
  decide +kernel
def t77325 : CertTree := (.conflictDup 3 5 7 9)
theorem t77325_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,7,3,8,4] [] [] t77325 = true := by
  decide +kernel
def t77324 : CertTree := (.conflictDup 0 3 7 10)
theorem t77324_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,7,3,8,4] [] [] t77324 = true := by
  decide +kernel
def t77323 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77323_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,7,3,8,4] [9] [] t77323 = true := by
  decide +kernel
def t77322 : CertTree := (.advance 6 8 t115775)
theorem t77322_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,7,3,9,4] [] [] t77322 = true := by
  dsimp only [t77322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115775_ok]
  decide +kernel
def t77321 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t77321_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,7,3,0,4] [] [] t77321 = true := by
  decide +kernel
def t77320 : CertTree := (.conflictDup 0 3 5 7)
theorem t77320_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,7,3,0,4] [] [] t77320 = true := by
  decide +kernel
def t77319 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77319_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,7,3,0,4] [9] [] t77319 = true := by
  decide +kernel
def t77318 : CertTree := (.conflictDup 6 8 8 10)
theorem t77318_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,9,3,8,4] [] [] t77318 = true := by
  decide +kernel
def t77317 : CertTree := (.conflictDup 3 5 7 9)
theorem t77317_ok : checkTreeNode 11 72 10 [1,5,0,2,9,7,0,3,8,4] [] [] t77317 = true := by
  decide +kernel
def t77316 : CertTree := (.conflictDup 0 3 7 10)
theorem t77316_ok : checkTreeNode 11 72 10 [1,5,9,2,0,7,0,3,8,4] [] [] t77316 = true := by
  decide +kernel
def t77315 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t77315_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,0,3,8,4] [9] [] t77315 = true := by
  decide +kernel
def t77314 : CertTree := (.branch false t115772 [(2,t115773),(4,t115774)])
theorem t77314_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,8,3,9,4] [] [] t77314 = true := by
  dsimp only [t77314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115772_ok,t115773_ok,t115774_ok]
  decide +kernel
def t77313 : CertTree := (.conflictDup 3 5 6 8)
theorem t77313_ok : checkTreeNode 11 72 10 [1,5,0,2,9,7,8,3,0,4] [] [] t77313 = true := by
  decide +kernel
def t77312 : CertTree := (.conflictDup 2 4 6 8)
theorem t77312_ok : checkTreeNode 11 72 10 [1,5,9,2,0,7,8,3,0,4] [] [] t77312 = true := by
  decide +kernel
def t77311 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77311_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,8,3,0,4] [9] [] t77311 = true := by
  decide +kernel
def t77310 : CertTree := (.advance 3 5 t115771)
theorem t77310_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,0,3,9,4] [] [] t77310 = true := by
  dsimp only [t77310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115771_ok]
  decide +kernel
def t77309 : CertTree := (.advance 3 5 t115770)
theorem t77309_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,9,3,0,4] [] [] t77309 = true := by
  dsimp only [t77309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115770_ok]
  decide +kernel
def t77308 : CertTree := (.conflictDup 0 3 4 6)
theorem t77308_ok : checkTreeNode 11 72 10 [1,5,9,2,8,7,0,3,0,4] [] [] t77308 = true := by
  decide +kernel
def t77307 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t77307_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,0,3,0,4] [9] [] t77307 = true := by
  decide +kernel
def t77306 : CertTree := (.branch false t115766 [(2,t115767),(5,t115768),(6,t115769)])
theorem t77306_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,0,3,8,4] [] [] t77306 = true := by
  dsimp only [t77306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115766_ok,t115767_ok,t115768_ok,t115769_ok]
  decide +kernel
def t77305 : CertTree := (.branch false t115762 [(2,t115763),(5,t115764),(8,t115765)])
theorem t77305_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,8,3,0,4] [] [] t77305 = true := by
  dsimp only [t77305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115762_ok,t115763_ok,t115764_ok,t115765_ok]
  decide +kernel
def t77304 : CertTree := (.branch false t115758 [(2,t115759),(6,t115760),(8,t115761)])
theorem t77304_ok : checkTreeNode 11 72 10 [1,5,0,2,7,8,0,3,0,4] [] [] t77304 = true := by
  dsimp only [t77304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115758_ok,t115759_ok,t115760_ok,t115761_ok]
  decide +kernel
def t44229 : CertTree := (.advance 8 10 t77356)
theorem t44229_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,0,3,5,4] [] [] t44229 = true := by
  dsimp only [t44229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77356_ok]
  decide +kernel
def t44228 : CertTree := (.branch false t77351 [(2,t77352),(4,t77353),(5,t77354),(8,t77355)])
theorem t44228_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,5,3,0,4] [] [] t44228 = true := by
  dsimp only [t44228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77351_ok,t77352_ok,t77353_ok,t77354_ok,t77355_ok]
  decide +kernel
def t44227 : CertTree := (.advance 7 9 t77350)
theorem t44227_ok : checkTreeNode 11 72 9 [1,7,0,2,0,5,0,3,6,4] [] [] t44227 = true := by
  dsimp only [t44227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77350_ok]
  decide +kernel
def t44226 : CertTree := (.advance 6 8 t77349)
theorem t44226_ok : checkTreeNode 11 72 9 [1,7,0,2,0,5,6,3,0,4] [] [] t44226 = true := by
  dsimp only [t44226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77349_ok]
  decide +kernel
def t44225 : CertTree := (.branch false t77345 [(1,t77346),(4,t77347),(6,t77348)])
theorem t44225_ok : checkTreeNode 11 72 9 [1,0,6,2,0,5,0,3,7,4] [] [] t44225 = true := by
  dsimp only [t44225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77345_ok,t77346_ok,t77347_ok,t77348_ok]
  decide +kernel
def t44224 : CertTree := (.branch false t77341 [(2,t77342),(4,t77343),(6,t77344)])
theorem t44224_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,0,3,8,4] [] [] t44224 = true := by
  dsimp only [t44224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77341_ok,t77342_ok,t77343_ok,t77344_ok]
  decide +kernel
def t44223 : CertTree := (.branch false t77337 [(2,t77338),(4,t77339),(8,t77340)])
theorem t44223_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,8,3,0,4] [] [] t44223 = true := by
  dsimp only [t44223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77337_ok,t77338_ok,t77339_ok,t77340_ok]
  decide +kernel
def t44222 : CertTree := (.branch false t77333 [(2,t77334),(6,t77335),(8,t77336)])
theorem t44222_ok : checkTreeNode 11 72 9 [1,6,0,2,8,5,0,3,0,4] [] [] t44222 = true := by
  dsimp only [t44222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77333_ok,t77334_ok,t77335_ok,t77336_ok]
  decide +kernel
def t44221 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44221_ok : checkTreeNode 11 72 9 [1,6,8,2,0,5,0,3,0,4] [] [] t44221 = true := by
  decide +kernel
def t44220 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t44220_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,0,3,0,4] [8] [] t44220 = true := by
  decide +kernel
def t44219 : CertTree := (.dual 10005 [(556,p 0xa9262883106962882),(2222,p 0x631848a1082),(555,p 0x18c60a1082)] [])
theorem t44219_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,8,3,6,4] [] [] t44219 = true := by
  decide +kernel
def t44218 : CertTree := (.conflictDup 4 6 7 10)
theorem t44218_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,0,3,6,4] [] [] t44218 = true := by
  decide +kernel
def t44217 : CertTree := (.conflictDup 2 4 8 10)
theorem t44217_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,0,3,6,4] [] [] t44217 = true := by
  decide +kernel
def t44216 : CertTree := (.conflictDup 0 2 7 9)
theorem t44216_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,0,3,6,4] [] [] t44216 = true := by
  decide +kernel
def t44215 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t44215_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,0,3,6,4] [8] [] t44215 = true := by
  decide +kernel
def t44214 : CertTree := (.advance 6 8 t77332)
theorem t44214_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,6,3,8,4] [] [] t44214 = true := by
  dsimp only [t44214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77332_ok]
  decide +kernel
def t44213 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t44213_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,6,3,0,4] [] [] t44213 = true := by
  decide +kernel
def t44212 : CertTree := (.dual 40 [(2,p 0x54a4a0524e4c8314418818c3162882),(3,p 0x2a5250292722398a18c4162882),(8,p 0x4a52)] [])
theorem t44212_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,6,3,0,4] [] [] t44212 = true := by
  decide +kernel
def t44211 : CertTree := (.conflictDup 0 2 6 8)
theorem t44211_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,6,3,0,4] [] [] t44211 = true := by
  decide +kernel
def t44210 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t44210_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,6,3,0,4] [8] [] t44210 = true := by
  decide +kernel
def t44209 : CertTree := (.conflictDup 4 6 7 9)
theorem t44209_ok : checkTreeNode 11 72 9 [1,0,0,2,5,6,0,3,8,4] [] [] t44209 = true := by
  decide +kernel
def t44208 : CertTree := (.conflictDup 4 6 6 8)
theorem t44208_ok : checkTreeNode 11 72 9 [1,0,0,2,5,6,8,3,0,4] [] [] t44208 = true := by
  decide +kernel
def t44207 : CertTree := (.dual 10002 [(294,p 0x54a4a0a94730839441c820e31a3082),(1177,p 0x1529282241cc1ce5122082)] [])
theorem t44207_ok : checkTreeNode 11 72 9 [1,0,8,2,5,6,0,3,0,4] [] [] t44207 = true := by
  decide +kernel
def t44206 : CertTree := (.advance 0 2 t77331)
theorem t44206_ok : checkTreeNode 11 72 9 [1,8,0,2,5,6,0,3,0,4] [] [] t44206 = true := by
  dsimp only [t44206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77331_ok]
  decide +kernel
def t44205 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t44205_ok : checkTreeNode 11 72 9 [1,0,0,2,5,6,0,3,0,4] [8] [] t44205 = true := by
  decide +kernel
def t44204 : CertTree := (.conflictDup 6 8 8 10)
theorem t44204_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,8,3,7,4] [] [] t44204 = true := by
  decide +kernel
def t44203 : CertTree := (.branch false t77327 [(2,t77328),(4,t77329),(6,t77330)])
theorem t44203_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,0,3,7,4] [] [] t44203 = true := by
  dsimp only [t44203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77327_ok,t77328_ok,t77329_ok,t77330_ok]
  decide +kernel
def t44202 : CertTree := (.conflictDup 3 5 7 9)
theorem t44202_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,0,3,7,4] [] [] t44202 = true := by
  decide +kernel
def t44201 : CertTree := (.conflictDup 0 3 7 10)
theorem t44201_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,0,3,7,4] [] [] t44201 = true := by
  decide +kernel
def t44200 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t44200_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,3,7,4] [8] [] t44200 = true := by
  decide +kernel
def t44199 : CertTree := (.branch false t77323 [(2,t77324),(4,t77325),(5,t77326)])
theorem t44199_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,7,3,8,4] [] [] t44199 = true := by
  dsimp only [t44199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77323_ok,t77324_ok,t77325_ok,t77326_ok]
  decide +kernel
def t44198 : CertTree := (.branch false t77319 [(2,t77320),(4,t77321),(8,t77322)])
theorem t44198_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,7,3,0,4] [] [] t44198 = true := by
  dsimp only [t44198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77319_ok,t77320_ok,t77321_ok,t77322_ok]
  decide +kernel
def t44197 : CertTree := (.conflictDup 3 5 6 8)
theorem t44197_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,7,3,0,4] [] [] t44197 = true := by
  decide +kernel
def t44196 : CertTree := (.conflictDup 2 4 6 8)
theorem t44196_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,7,3,0,4] [] [] t44196 = true := by
  decide +kernel
def t44195 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t44195_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,7,3,0,4] [8] [] t44195 = true := by
  decide +kernel
def t44194 : CertTree := (.branch false t77315 [(2,t77316),(4,t77317),(6,t77318)])
theorem t44194_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,0,3,8,4] [] [] t44194 = true := by
  dsimp only [t44194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77315_ok,t77316_ok,t77317_ok,t77318_ok]
  decide +kernel
def t44193 : CertTree := (.branch false t77311 [(2,t77312),(4,t77313),(8,t77314)])
theorem t44193_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,8,3,0,4] [] [] t44193 = true := by
  dsimp only [t44193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77311_ok,t77312_ok,t77313_ok,t77314_ok]
  decide +kernel
def t44192 : CertTree := (.branch false t77307 [(2,t77308),(6,t77309),(8,t77310)])
theorem t44192_ok : checkTreeNode 11 72 9 [1,5,0,2,8,7,0,3,0,4] [] [] t44192 = true := by
  dsimp only [t44192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77307_ok,t77308_ok,t77309_ok,t77310_ok]
  decide +kernel
def t44191 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44191_ok : checkTreeNode 11 72 9 [1,5,8,2,0,7,0,3,0,4] [] [] t44191 = true := by
  decide +kernel
def t44190 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t44190_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,0,3,0,4] [8] [] t44190 = true := by
  decide +kernel
def t44189 : CertTree := (.advance 3 5 t77306)
theorem t44189_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,0,3,8,4] [] [] t44189 = true := by
  dsimp only [t44189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77306_ok]
  decide +kernel
def t44188 : CertTree := (.advance 3 5 t77305)
theorem t44188_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,8,3,0,4] [] [] t44188 = true := by
  dsimp only [t44188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77305_ok]
  decide +kernel
def t44187 : CertTree := (.advance 3 5 t77304)
theorem t44187_ok : checkTreeNode 11 72 9 [1,5,0,2,7,8,0,3,0,4] [] [] t44187 = true := by
  dsimp only [t44187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77304_ok]
  decide +kernel
def t44186 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t44186_ok : checkTreeNode 11 72 9 [1,5,8,2,7,0,0,3,0,4] [] [] t44186 = true := by
  decide +kernel
def t44185 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t44185_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,0,3,0,4] [8] [] t44185 = true := by
  decide +kernel
def t21656 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t21656_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,7,3,5,4] [] [] t21656 = true := by
  decide +kernel
def t21655 : CertTree := (.conflictDup 3 5 8 10)
theorem t21655_ok : checkTreeNode 11 72 8 [1,0,0,2,7,6,0,3,5,4] [] [] t21655 = true := by
  decide +kernel
def t21654 : CertTree := (.conflictDup 2 4 8 10)
theorem t21654_ok : checkTreeNode 11 72 8 [1,0,7,2,0,6,0,3,5,4] [] [] t21654 = true := by
  decide +kernel
def t21653 : CertTree := (.conflictDup 0 2 7 9)
theorem t21653_ok : checkTreeNode 11 72 8 [1,7,0,2,0,6,0,3,5,4] [] [] t21653 = true := by
  decide +kernel
def t21652 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21652_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,0,3,5,4] [7] [] t21652 = true := by
  decide +kernel
def t21651 : CertTree := (.advance 7 9 t44229)
theorem t21651_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,0,3,5,4] [] [] t21651 = true := by
  dsimp only [t21651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44229_ok]
  decide +kernel
def t21650 : CertTree := (.advance 6 8 t44228)
theorem t21650_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,5,3,0,4] [] [] t21650 = true := by
  dsimp only [t21650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44228_ok]
  decide +kernel
def t21649 : CertTree := (.conflictDup 6 8 8 10)
theorem t21649_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,7,3,6,4] [] [] t21649 = true := by
  decide +kernel
def t21648 : CertTree := (.conflictDup 3 5 7 9)
theorem t21648_ok : checkTreeNode 11 72 8 [1,0,0,2,7,5,0,3,6,4] [] [] t21648 = true := by
  decide +kernel
def t21647 : CertTree := (.conflictDup 2 4 7 9)
theorem t21647_ok : checkTreeNode 11 72 8 [1,0,7,2,0,5,0,3,6,4] [] [] t21647 = true := by
  decide +kernel
def t21646 : CertTree := (.advance 0 2 t44227)
theorem t21646_ok : checkTreeNode 11 72 8 [1,7,0,2,0,5,0,3,6,4] [] [] t21646 = true := by
  dsimp only [t21646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44227_ok]
  decide +kernel
def t21645 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21645_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,0,3,6,4] [7] [] t21645 = true := by
  decide +kernel
def t21644 : CertTree := (.conflictDup 5 7 8 10)
theorem t21644_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,6,3,7,4] [] [] t21644 = true := by
  decide +kernel
def t21643 : CertTree := (.conflictDup 3 5 6 8)
theorem t21643_ok : checkTreeNode 11 72 8 [1,0,0,2,7,5,6,3,0,4] [] [] t21643 = true := by
  decide +kernel
def t21642 : CertTree := (.conflictDup 2 4 6 8)
theorem t21642_ok : checkTreeNode 11 72 8 [1,0,7,2,0,5,6,3,0,4] [] [] t21642 = true := by
  decide +kernel
def t21641 : CertTree := (.advance 0 2 t44226)
theorem t21641_ok : checkTreeNode 11 72 8 [1,7,0,2,0,5,6,3,0,4] [] [] t21641 = true := by
  dsimp only [t21641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44226_ok]
  decide +kernel
def t21640 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t21640_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,6,3,0,4] [7] [] t21640 = true := by
  decide +kernel
def t21639 : CertTree := (.conflictDup 4 6 8 10)
theorem t21639_ok : checkTreeNode 11 72 8 [1,0,0,2,6,5,0,3,7,4] [] [] t21639 = true := by
  decide +kernel
def t21638 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t21638_ok : checkTreeNode 11 72 8 [1,0,0,2,6,5,7,3,0,4] [] [] t21638 = true := by
  decide +kernel
def t21637 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21637_ok : checkTreeNode 11 72 8 [1,0,7,2,6,5,0,3,0,4] [] [] t21637 = true := by
  decide +kernel
def t21636 : CertTree := (.conflictDup 0 2 3 5)
theorem t21636_ok : checkTreeNode 11 72 8 [1,7,0,2,6,5,0,3,0,4] [] [] t21636 = true := by
  decide +kernel
def t21635 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t21635_ok : checkTreeNode 11 72 8 [1,0,0,2,6,5,0,3,0,4] [7] [] t21635 = true := by
  decide +kernel
def t21634 : CertTree := (.advance 2 4 t44225)
theorem t21634_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,0,3,7,4] [] [] t21634 = true := by
  dsimp only [t21634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44225_ok]
  decide +kernel
def t21633 : CertTree := (.dual 6 [(1,p 0x2a525029271e314814a3122082)] [])
theorem t21633_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,7,3,0,4] [] [] t21633 = true := by
  decide +kernel
def t21632 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21632_ok : checkTreeNode 11 72 8 [1,0,6,2,7,5,0,3,0,4] [] [] t21632 = true := by
  decide +kernel
def t21631 : CertTree := (.conflictDup 0 2 2 4)
theorem t21631_ok : checkTreeNode 11 72 8 [1,7,6,2,0,5,0,3,0,4] [] [] t21631 = true := by
  decide +kernel
def t21630 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t21630_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,0,3,0,4] [7] [] t21630 = true := by
  decide +kernel
def t21629 : CertTree := (.branch false t44220 [(2,t44221),(4,t44222),(6,t44223),(8,t44224)])
theorem t21629_ok : checkTreeNode 11 72 8 [1,6,0,2,0,5,0,3,0,4] [] [] t21629 = true := by
  dsimp only [t21629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44220_ok,t44221_ok,t44222_ok,t44223_ok,t44224_ok]
  decide +kernel
def t21628 : CertTree := (.branch false t44215 [(1,t44216),(2,t44217),(5,t44218),(6,t44219)])
theorem t21628_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,0,3,6,4] [] [] t21628 = true := by
  dsimp only [t21628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44215_ok,t44216_ok,t44217_ok,t44218_ok,t44219_ok]
  decide +kernel
def t21627 : CertTree := (.branch false t44210 [(1,t44211),(2,t44212),(5,t44213),(8,t44214)])
theorem t21627_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,6,3,0,4] [] [] t21627 = true := by
  dsimp only [t21627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44210_ok,t44211_ok,t44212_ok,t44213_ok,t44214_ok]
  decide +kernel
def t21626 : CertTree := (.branch false t44205 [(1,t44206),(2,t44207),(6,t44208),(8,t44209)])
theorem t21626_ok : checkTreeNode 11 72 8 [1,0,0,2,5,6,0,3,0,4] [] [] t21626 = true := by
  dsimp only [t21626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44205_ok,t44206_ok,t44207_ok,t44208_ok,t44209_ok]
  decide +kernel
def t21625 : CertTree := (.branch false t44200 [(2,t44201),(4,t44202),(5,t44203),(6,t44204)])
theorem t21625_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,0,3,7,4] [] [] t21625 = true := by
  dsimp only [t21625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44200_ok,t44201_ok,t44202_ok,t44203_ok,t44204_ok]
  decide +kernel
def t21624 : CertTree := (.branch false t44195 [(2,t44196),(4,t44197),(5,t44198),(8,t44199)])
theorem t21624_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,7,3,0,4] [] [] t21624 = true := by
  dsimp only [t21624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44195_ok,t44196_ok,t44197_ok,t44198_ok,t44199_ok]
  decide +kernel
def t21623 : CertTree := (.branch false t44190 [(2,t44191),(4,t44192),(6,t44193),(8,t44194)])
theorem t21623_ok : checkTreeNode 11 72 8 [1,5,0,2,0,7,0,3,0,4] [] [] t21623 = true := by
  dsimp only [t21623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44190_ok,t44191_ok,t44192_ok,t44193_ok,t44194_ok]
  decide +kernel
def t21622 : CertTree := (.branch false t44185 [(2,t44186),(5,t44187),(6,t44188),(8,t44189)])
theorem t21622_ok : checkTreeNode 11 72 8 [1,5,0,2,7,0,0,3,0,4] [] [] t21622 = true := by
  dsimp only [t21622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44185_ok,t44186_ok,t44187_ok,t44188_ok,t44189_ok]
  decide +kernel
def t21621 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t21621_ok : checkTreeNode 11 72 8 [1,5,7,2,0,0,0,3,0,4] [] [] t21621 = true := by
  decide +kernel
def t21620 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t21620_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,0,3,0,4] [7] [] t21620 = true := by
  decide +kernel
def t8137 : CertTree := (.conflictDup 6 8 8 10)
theorem t8137_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,6,3,5,4] [] [] t8137 = true := by
  decide +kernel
def t8136 : CertTree := (.branch false t21652 [(1,t21653),(2,t21654),(4,t21655),(6,t21656)])
theorem t8136_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,0,3,5,4] [] [] t8136 = true := by
  dsimp only [t8136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21652_ok,t21653_ok,t21654_ok,t21655_ok,t21656_ok]
  decide +kernel
def t8135 : CertTree := (.conflictDup 3 5 7 9)
theorem t8135_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,0,3,5,4] [] [] t8135 = true := by
  decide +kernel
def t8134 : CertTree := (.conflictDup 2 4 7 9)
theorem t8134_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,0,3,5,4] [] [] t8134 = true := by
  decide +kernel
def t8133 : CertTree := (.advance 0 2 t21651)
theorem t8133_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,0,3,5,4] [] [] t8133 = true := by
  dsimp only [t8133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21651_ok]
  decide +kernel
def t8132 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t8132_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,0,3,5,4] [6] [] t8132 = true := by
  decide +kernel
def t8131 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8131_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,5,3,6,4] [] [] t8131 = true := by
  decide +kernel
def t8130 : CertTree := (.dual 10002 [(588,p 0xa94940a49c524c4482905922082),(588,p 0x54a4a0524e3c62905922082),(295,p 0x54a4a0524e3462904922082),(588,p 0xa1082)] [])
theorem t8130_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,5,3,0,4] [] [] t8130 = true := by
  decide +kernel
def t8129 : CertTree := (.conflictDup 3 5 6 8)
theorem t8129_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,5,3,0,4] [] [] t8129 = true := by
  decide +kernel
def t8128 : CertTree := (.conflictDup 2 4 6 8)
theorem t8128_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,5,3,0,4] [] [] t8128 = true := by
  decide +kernel
def t8127 : CertTree := (.advance 0 2 t21650)
theorem t8127_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,5,3,0,4] [] [] t8127 = true := by
  dsimp only [t8127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21650_ok]
  decide +kernel
def t8126 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t8126_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,5,3,0,4] [6] [] t8126 = true := by
  decide +kernel
def t8125 : CertTree := (.branch false t21645 [(1,t21646),(2,t21647),(4,t21648),(6,t21649)])
theorem t8125_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,3,6,4] [] [] t8125 = true := by
  dsimp only [t8125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21645_ok,t21646_ok,t21647_ok,t21648_ok,t21649_ok]
  decide +kernel
def t8124 : CertTree := (.branch false t21640 [(1,t21641),(2,t21642),(4,t21643),(8,t21644)])
theorem t8124_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,6,3,0,4] [] [] t8124 = true := by
  dsimp only [t8124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21640_ok,t21641_ok,t21642_ok,t21643_ok,t21644_ok]
  decide +kernel
def t8123 : CertTree := (.branch false t21635 [(1,t21636),(2,t21637),(6,t21638),(8,t21639)])
theorem t8123_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,0,3,0,4] [] [] t8123 = true := by
  dsimp only [t8123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21635_ok,t21636_ok,t21637_ok,t21638_ok,t21639_ok]
  decide +kernel
def t8122 : CertTree := (.branch false t21630 [(1,t21631),(4,t21632),(6,t21633),(8,t21634)])
theorem t8122_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,0,3,0,4] [] [] t8122 = true := by
  dsimp only [t8122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21630_ok,t21631_ok,t21632_ok,t21633_ok,t21634_ok]
  decide +kernel
def t8121 : CertTree := (.advance 0 2 t21629)
theorem t8121_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,0,3,0,4] [] [] t8121 = true := by
  dsimp only [t8121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21629_ok]
  decide +kernel
def t8120 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t8120_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,3,0,4] [6] [] t8120 = true := by
  decide +kernel
def t8119 : CertTree := (.advance 3 5 t21628)
theorem t8119_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,0,3,6,4] [] [] t8119 = true := by
  dsimp only [t8119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21628_ok]
  decide +kernel
def t8118 : CertTree := (.advance 3 5 t21627)
theorem t8118_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,6,3,0,4] [] [] t8118 = true := by
  dsimp only [t8118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21627_ok]
  decide +kernel
def t8117 : CertTree := (.advance 3 5 t21626)
theorem t8117_ok : checkTreeNode 11 72 7 [1,0,0,2,5,6,0,3,0,4] [] [] t8117 = true := by
  dsimp only [t8117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21626_ok]
  decide +kernel
def t8116 : CertTree := (.dual 10000 [(952,p 0xa949415448314398818c3162882),(238,p 0xa9494133c6314318818c3162882),(239,p 0xa94941118c60a1082),(2142,p 0x4a52)] [])
theorem t8116_ok : checkTreeNode 11 72 7 [1,0,6,2,5,0,0,3,0,4] [] [] t8116 = true := by
  decide +kernel
def t8115 : CertTree := (.conflictDup 0 2 3 5)
theorem t8115_ok : checkTreeNode 11 72 7 [1,6,0,2,5,0,0,3,0,4] [] [] t8115 = true := by
  decide +kernel
def t8114 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t8114_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,0,3,0,4] [6] [] t8114 = true := by
  decide +kernel
def t8113 : CertTree := (.branch false t21620 [(2,t21621),(4,t21622),(5,t21623),(6,t21624),(8,t21625)])
theorem t8113_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,0,3,0,4] [] [] t8113 = true := by
  dsimp only [t8113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21620_ok,t21621_ok,t21622_ok,t21623_ok,t21624_ok,t21625_ok]
  decide +kernel
def t2382 : CertTree := (.branch false t8132 [(1,t8133),(2,t8134),(4,t8135),(5,t8136),(6,t8137)])
theorem t2382_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,3,5,4] [] [] t2382 = true := by
  dsimp only [t2382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8132_ok,t8133_ok,t8134_ok,t8135_ok,t8136_ok,t8137_ok]
  decide +kernel
def t2381 : CertTree := (.branch false t8126 [(1,t8127),(2,t8128),(4,t8129),(5,t8130),(8,t8131)])
theorem t2381_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,5,3,0,4] [] [] t2381 = true := by
  dsimp only [t2381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8126_ok,t8127_ok,t8128_ok,t8129_ok,t8130_ok,t8131_ok]
  decide +kernel
def t2380 : CertTree := (.branch false t8120 [(1,t8121),(2,t8122),(4,t8123),(6,t8124),(8,t8125)])
theorem t2380_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,0,3,0,4] [] [] t2380 = true := by
  dsimp only [t2380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8120_ok,t8121_ok,t8122_ok,t8123_ok,t8124_ok,t8125_ok]
  decide +kernel
def t2379 : CertTree := (.branch false t8114 [(1,t8115),(2,t8116),(5,t8117),(6,t8118),(8,t8119)])
theorem t2379_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,0,3,0,4] [] [] t2379 = true := by
  dsimp only [t2379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8114_ok,t8115_ok,t8116_ok,t8117_ok,t8118_ok,t8119_ok]
  decide +kernel
def t2378 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t2378_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,0,3,0,4] [] [] t2378 = true := by
  decide +kernel
def t2377 : CertTree := (.advance 0 2 t8113)
theorem t2377_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,0,3,0,4] [] [] t2377 = true := by
  dsimp only [t2377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8113_ok]
  decide +kernel
def t2376 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t2376_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,3,0,4] [5] [] t2376 = true := by
  decide +kernel
def t489 : CertTree := (.dual 30 [(1,p 0xa94a4955554472906962882),(2,p 0xa94a4955513c62905922082),(2,p 0xa94a4953cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t489_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,0,0,3,0] [4] [] t489 = true := by
  decide +kernel
def t488 : CertTree := (.branch false t2376 [(1,t2377),(2,t2378),(4,t2379),(5,t2380),(6,t2381),(8,t2382)])
theorem t488_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,0,3,0,4] [] [] t488 = true := by
  dsimp only [t488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2376_ok,t2377_ok,t2378_ok,t2379_ok,t2380_ok,t2381_ok,t2382_ok]
  decide +kernel
end Pure11L72
