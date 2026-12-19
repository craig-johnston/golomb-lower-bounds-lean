import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228163 : CertTree := (.conflictDup 2 5 6 10)
theorem t228163_ok : checkTreeNode 11 72 16 [5,2,15,1,11,8,14,4,6,3] [] [] t228163 = true := by
  decide +kernel
def t228162 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228162_ok : checkTreeNode 11 72 16 [5,2,0,1,11,8,14,4,6,3] [15] [] t228162 = true := by
  decide +kernel
def t228161 : CertTree := (.conflictDup 0 3 6 8)
theorem t228161_ok : checkTreeNode 11 72 16 [6,2,11,1,0,5,4,15,7,3] [] [] t228161 = true := by
  decide +kernel
def t228160 : CertTree := (.conflictDup 0 4 4 6)
theorem t228160_ok : checkTreeNode 11 72 16 [6,2,11,1,15,5,4,0,7,3] [] [] t228160 = true := by
  decide +kernel
def t228159 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t228159_ok : checkTreeNode 11 72 16 [6,2,11,1,0,5,4,0,7,3] [15] [] t228159 = true := by
  decide +kernel
def t225161 : CertTree := (.branch false t228162 [(2,t228163)])
theorem t225161_ok : checkTreeNode 11 72 15 [5,2,0,1,11,8,14,4,6,3] [] [] t225161 = true := by
  dsimp only [t225161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228162_ok,t228163_ok]
  decide +kernel
def t225160 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t225160_ok : checkTreeNode 11 72 15 [5,2,14,1,11,8,0,4,6,3] [] [] t225160 = true := by
  decide +kernel
def t225159 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225159_ok : checkTreeNode 11 72 15 [5,2,0,1,11,8,0,4,6,3] [14] [] t225159 = true := by
  decide +kernel
def t225158 : CertTree := (.branch false t228159 [(4,t228160),(7,t228161)])
theorem t225158_ok : checkTreeNode 11 72 15 [6,2,11,1,0,5,4,0,7,3] [] [] t225158 = true := by
  dsimp only [t225158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228159_ok,t228160_ok,t228161_ok]
  decide +kernel
def t218701 : CertTree := (.branch false t225159 [(2,t225160),(6,t225161)])
theorem t218701_ok : checkTreeNode 11 72 14 [5,2,0,1,11,8,0,4,6,3] [] [] t218701 = true := by
  dsimp only [t218701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225159_ok,t225160_ok,t225161_ok]
  decide +kernel
def t218700 : CertTree := (.advance 1 4 t225158)
theorem t218700_ok : checkTreeNode 11 72 14 [6,2,11,1,0,5,4,0,7,3] [] [] t218700 = true := by
  dsimp only [t218700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225158_ok]
  decide +kernel
def t218699 : CertTree := (.conflictDup 5 7 7 10)
theorem t218699_ok : checkTreeNode 11 72 14 [5,2,0,1,10,13,4,8,6,3] [] [] t218699 = true := by
  decide +kernel
def t218698 : CertTree := (.conflictDup 2 4 7 9)
theorem t218698_ok : checkTreeNode 11 72 14 [5,2,13,1,10,0,4,8,6,3] [] [] t218698 = true := by
  decide +kernel
def t218697 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218697_ok : checkTreeNode 11 72 14 [5,2,0,1,10,0,4,8,6,3] [13] [] t218697 = true := by
  decide +kernel
def t218696 : CertTree := (.conflictDup 4 7 7 10)
theorem t218696_ok : checkTreeNode 11 72 14 [5,2,0,1,10,8,4,13,6,3] [] [] t218696 = true := by
  decide +kernel
def t218695 : CertTree := (.dual 10001 [(1429,p 0x2a4a0e),(1428,p 0x4a10)] [])
theorem t218695_ok : checkTreeNode 11 72 14 [5,2,13,1,10,8,4,0,6,3] [] [] t218695 = true := by
  decide +kernel
def t218694 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218694_ok : checkTreeNode 11 72 14 [5,2,0,1,10,8,4,0,6,3] [13] [] t218694 = true := by
  decide +kernel
def t204717 : CertTree := (.conflictDup 3 5 7 10)
theorem t204717_ok : checkTreeNode 11 72 13 [5,2,0,1,12,8,11,4,6,3] [] [] t204717 = true := by
  decide +kernel
def t204716 : CertTree := (.conflictDup 2 4 7 10)
theorem t204716_ok : checkTreeNode 11 72 13 [5,2,12,1,0,8,11,4,6,3] [] [] t204716 = true := by
  decide +kernel
def t204715 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204715_ok : checkTreeNode 11 72 13 [5,2,0,1,0,8,11,4,6,3] [12] [] t204715 = true := by
  decide +kernel
def t204714 : CertTree := (.advance 7 10 t218701)
theorem t204714_ok : checkTreeNode 11 72 13 [5,2,0,1,11,8,0,4,6,3] [] [] t204714 = true := by
  dsimp only [t204714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218701_ok]
  decide +kernel
def t204713 : CertTree := (.advance 1 3 t218700)
theorem t204713_ok : checkTreeNode 11 72 13 [6,2,11,1,0,5,4,0,7,3] [] [] t204713 = true := by
  dsimp only [t204713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218700_ok]
  decide +kernel
def t204712 : CertTree := (.branch false t218697 [(2,t218698),(5,t218699)])
theorem t204712_ok : checkTreeNode 11 72 13 [5,2,0,1,10,0,4,8,6,3] [] [] t204712 = true := by
  dsimp only [t204712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218697_ok,t218698_ok,t218699_ok]
  decide +kernel
def t204711 : CertTree := (.branch false t218694 [(2,t218695),(7,t218696)])
theorem t204711_ok : checkTreeNode 11 72 13 [5,2,0,1,10,8,4,0,6,3] [] [] t204711 = true := by
  dsimp only [t204711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218694_ok,t218695_ok,t218696_ok]
  decide +kernel
def t179490 : CertTree := (.branch false t204715 [(2,t204716),(4,t204717)])
theorem t179490_ok : checkTreeNode 11 72 12 [5,2,0,1,0,8,11,4,6,3] [] [] t179490 = true := by
  dsimp only [t179490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204715_ok,t204716_ok,t204717_ok]
  decide +kernel
def t179489 : CertTree := (.advance 3 5 t204714)
theorem t179489_ok : checkTreeNode 11 72 12 [5,2,0,1,11,8,0,4,6,3] [] [] t179489 = true := by
  dsimp only [t179489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204714_ok]
  decide +kernel
def t179488 : CertTree := (.conflictDup 1 3 7 10)
theorem t179488_ok : checkTreeNode 11 72 12 [5,2,11,1,0,8,0,4,6,3] [] [] t179488 = true := by
  decide +kernel
def t179487 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179487_ok : checkTreeNode 11 72 12 [5,2,0,1,0,8,0,4,6,3] [11] [] t179487 = true := by
  decide +kernel
def t179486 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179486_ok : checkTreeNode 11 72 12 [6,2,0,1,0,5,4,11,7,3] [] [] t179486 = true := by
  decide +kernel
def t179485 : CertTree := (.dual 10000 [(682,p 0x15290714830841442083c618828c2),(227,p 0x15290714830841442082c518820c2)] [])
theorem t179485_ok : checkTreeNode 11 72 12 [6,2,0,1,11,5,4,0,7,3] [] [] t179485 = true := by
  decide +kernel
def t179484 : CertTree := (.advance 2 4 t204713)
theorem t179484_ok : checkTreeNode 11 72 12 [6,2,11,1,0,5,4,0,7,3] [] [] t179484 = true := by
  dsimp only [t179484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204713_ok]
  decide +kernel
def t179483 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t179483_ok : checkTreeNode 11 72 12 [6,2,0,1,0,5,4,0,7,3] [11] [] t179483 = true := by
  decide +kernel
def t179482 : CertTree := (.advance 6 8 t204712)
theorem t179482_ok : checkTreeNode 11 72 12 [5,2,0,1,10,0,4,8,6,3] [] [] t179482 = true := by
  dsimp only [t179482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204712_ok]
  decide +kernel
def t179481 : CertTree := (.conflictDup 4 6 7 10)
theorem t179481_ok : checkTreeNode 11 72 12 [5,2,0,1,11,8,4,10,6,3] [] [] t179481 = true := by
  decide +kernel
def t179480 : CertTree := (.conflictDup 0 4 7 10)
theorem t179480_ok : checkTreeNode 11 72 12 [5,2,11,1,0,8,4,10,6,3] [] [] t179480 = true := by
  decide +kernel
def t179479 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179479_ok : checkTreeNode 11 72 12 [5,2,0,1,0,8,4,10,6,3] [11] [] t179479 = true := by
  decide +kernel
def t179478 : CertTree := (.advance 5 7 t204711)
theorem t179478_ok : checkTreeNode 11 72 12 [5,2,0,1,10,8,4,0,6,3] [] [] t179478 = true := by
  dsimp only [t179478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204711_ok]
  decide +kernel
def t145679 : CertTree := (.branch false t179487 [(2,t179488),(4,t179489),(6,t179490)])
theorem t145679_ok : checkTreeNode 11 72 11 [5,2,0,1,0,8,0,4,6,3] [] [] t145679 = true := by
  dsimp only [t145679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179487_ok,t179488_ok,t179489_ok,t179490_ok]
  decide +kernel
def t145678 : CertTree := (.conflictDup 4 6 7 9)
theorem t145678_ok : checkTreeNode 11 72 11 [5,2,0,1,8,6,0,4,10,3] [] [] t145678 = true := by
  decide +kernel
def t145677 : CertTree := (.conflictDup 4 6 6 8)
theorem t145677_ok : checkTreeNode 11 72 11 [5,2,0,1,8,6,10,4,0,3] [] [] t145677 = true := by
  decide +kernel
def t145676 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t145676_ok : checkTreeNode 11 72 11 [5,2,10,1,8,6,0,4,0,3] [] [] t145676 = true := by
  decide +kernel
def t145675 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145675_ok : checkTreeNode 11 72 11 [5,2,0,1,8,6,0,4,0,3] [10] [] t145675 = true := by
  decide +kernel
def t145674 : CertTree := (.branch false t179483 [(2,t179484),(4,t179485),(7,t179486)])
theorem t145674_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,4,0,7,3] [] [] t145674 = true := by
  dsimp only [t145674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179483_ok,t179484_ok,t179485_ok,t179486_ok]
  decide +kernel
def t145673 : CertTree := (.conflictDup 5 7 7 9)
theorem t145673_ok : checkTreeNode 11 72 11 [5,2,0,1,0,10,4,8,6,3] [] [] t145673 = true := by
  decide +kernel
def t145672 : CertTree := (.advance 3 5 t179482)
theorem t145672_ok : checkTreeNode 11 72 11 [5,2,0,1,10,0,4,8,6,3] [] [] t145672 = true := by
  dsimp only [t145672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179482_ok]
  decide +kernel
def t145671 : CertTree := (.conflictDup 0 3 7 10)
theorem t145671_ok : checkTreeNode 11 72 11 [5,2,10,1,0,0,4,8,6,3] [] [] t145671 = true := by
  decide +kernel
def t145670 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145670_ok : checkTreeNode 11 72 11 [5,2,0,1,0,0,4,8,6,3] [10] [] t145670 = true := by
  decide +kernel
def t145669 : CertTree := (.branch false t179479 [(2,t179480),(4,t179481)])
theorem t145669_ok : checkTreeNode 11 72 11 [5,2,0,1,0,8,4,10,6,3] [] [] t145669 = true := by
  dsimp only [t145669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179479_ok,t179480_ok,t179481_ok]
  decide +kernel
def t145668 : CertTree := (.advance 3 5 t179478)
theorem t145668_ok : checkTreeNode 11 72 11 [5,2,0,1,10,8,4,0,6,3] [] [] t145668 = true := by
  dsimp only [t145668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179478_ok]
  decide +kernel
def t145667 : CertTree := (.conflictDup 1 3 5 7)
theorem t145667_ok : checkTreeNode 11 72 11 [5,2,10,1,0,8,4,0,6,3] [] [] t145667 = true := by
  decide +kernel
def t145666 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145666_ok : checkTreeNode 11 72 11 [5,2,0,1,0,8,4,0,6,3] [10] [] t145666 = true := by
  decide +kernel
def t106545 : CertTree := (.conflictDup 5 7 7 10)
theorem t106545_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,9,4,7,3] [] [] t106545 = true := by
  decide +kernel
def t106544 : CertTree := (.conflictDup 3 5 8 10)
theorem t106544_ok : checkTreeNode 11 72 10 [6,2,0,1,9,5,0,4,7,3] [] [] t106544 = true := by
  decide +kernel
def t106543 : CertTree := (.conflictDup 2 4 8 10)
theorem t106543_ok : checkTreeNode 11 72 10 [6,2,9,1,0,5,0,4,7,3] [] [] t106543 = true := by
  decide +kernel
def t106542 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106542_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,0,4,7,3] [9] [] t106542 = true := by
  decide +kernel
def t106541 : CertTree := (.advance 7 9 t145679)
theorem t106541_ok : checkTreeNode 11 72 10 [5,2,0,1,0,8,0,4,6,3] [] [] t106541 = true := by
  dsimp only [t106541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145679_ok]
  decide +kernel
def t106540 : CertTree := (.conflictDup 5 7 7 10)
theorem t106540_ok : checkTreeNode 11 72 10 [5,2,0,1,0,9,6,4,8,3] [] [] t106540 = true := by
  decide +kernel
def t106539 : CertTree := (.conflictDup 3 5 6 8)
theorem t106539_ok : checkTreeNode 11 72 10 [5,2,0,1,9,0,6,4,8,3] [] [] t106539 = true := by
  decide +kernel
def t106538 : CertTree := (.conflictDup 1 3 8 10)
theorem t106538_ok : checkTreeNode 11 72 10 [5,2,9,1,0,0,6,4,8,3] [] [] t106538 = true := by
  decide +kernel
def t106537 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106537_ok : checkTreeNode 11 72 10 [5,2,0,1,0,0,6,4,8,3] [9] [] t106537 = true := by
  decide +kernel
def t106536 : CertTree := (.conflictDup 5 7 7 10)
theorem t106536_ok : checkTreeNode 11 72 10 [5,2,0,1,0,6,9,4,8,3] [] [] t106536 = true := by
  decide +kernel
def t106535 : CertTree := (.conflictDup 4 6 7 10)
theorem t106535_ok : checkTreeNode 11 72 10 [5,2,0,1,9,6,0,4,8,3] [] [] t106535 = true := by
  decide +kernel
def t106534 : CertTree := (.conflictDup 1 3 8 10)
theorem t106534_ok : checkTreeNode 11 72 10 [5,2,9,1,0,6,0,4,8,3] [] [] t106534 = true := by
  decide +kernel
def t106533 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106533_ok : checkTreeNode 11 72 10 [5,2,0,1,0,6,0,4,8,3] [9] [] t106533 = true := by
  decide +kernel
def t106532 : CertTree := (.conflictDup 6 8 8 10)
theorem t106532_ok : checkTreeNode 11 72 10 [5,2,0,1,0,6,8,4,9,3] [] [] t106532 = true := by
  decide +kernel
def t106531 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e2c418820c2),(455,p 0x54a4a0524e24418818c2),(454,p 0x2a52501c318818c2)] [])
theorem t106531_ok : checkTreeNode 11 72 10 [5,2,0,1,9,6,8,4,0,3] [] [] t106531 = true := by
  decide +kernel
def t106530 : CertTree := (.conflictDup 1 4 6 8)
theorem t106530_ok : checkTreeNode 11 72 10 [5,2,9,1,0,6,8,4,0,3] [] [] t106530 = true := by
  decide +kernel
def t106529 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106529_ok : checkTreeNode 11 72 10 [5,2,0,1,0,6,8,4,0,3] [9] [] t106529 = true := by
  decide +kernel
def t106528 : CertTree := (.branch false t145675 [(2,t145676),(6,t145677),(8,t145678)])
theorem t106528_ok : checkTreeNode 11 72 10 [5,2,0,1,8,6,0,4,0,3] [] [] t106528 = true := by
  dsimp only [t106528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145675_ok,t145676_ok,t145677_ok,t145678_ok]
  decide +kernel
def t106527 : CertTree := (.advance 8 10 t145674)
theorem t106527_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,4,0,7,3] [] [] t106527 = true := by
  dsimp only [t106527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145674_ok]
  decide +kernel
def t106526 : CertTree := (.branch false t145670 [(2,t145671),(4,t145672),(5,t145673)])
theorem t106526_ok : checkTreeNode 11 72 10 [5,2,0,1,0,0,4,8,6,3] [] [] t106526 = true := by
  dsimp only [t106526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145670_ok,t145671_ok,t145672_ok,t145673_ok]
  decide +kernel
def t106525 : CertTree := (.branch false t145666 [(2,t145667),(4,t145668),(7,t145669)])
theorem t106525_ok : checkTreeNode 11 72 10 [5,2,0,1,0,8,4,0,6,3] [] [] t106525 = true := by
  dsimp only [t106525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145666_ok,t145667_ok,t145668_ok,t145669_ok]
  decide +kernel
def t106524 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106524_ok : checkTreeNode 11 72 10 [5,2,0,1,0,9,4,6,8,3] [] [] t106524 = true := by
  decide +kernel
def t106523 : CertTree := (.conflictDup 3 5 6 8)
theorem t106523_ok : checkTreeNode 11 72 10 [5,2,0,1,9,0,4,6,8,3] [] [] t106523 = true := by
  decide +kernel
def t106522 : CertTree := (.conflictDup 1 3 8 10)
theorem t106522_ok : checkTreeNode 11 72 10 [5,2,9,1,0,0,4,6,8,3] [] [] t106522 = true := by
  decide +kernel
def t106521 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106521_ok : checkTreeNode 11 72 10 [5,2,0,1,0,0,4,6,8,3] [9] [] t106521 = true := by
  decide +kernel
def t106520 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t106520_ok : checkTreeNode 11 72 10 [5,2,0,1,0,6,4,9,8,3] [] [] t106520 = true := by
  decide +kernel
def t106519 : CertTree := (.conflictDup 3 5 5 7)
theorem t106519_ok : checkTreeNode 11 72 10 [5,2,0,1,9,6,4,0,8,3] [] [] t106519 = true := by
  decide +kernel
def t106518 : CertTree := (.conflictDup 1 3 8 10)
theorem t106518_ok : checkTreeNode 11 72 10 [5,2,9,1,0,6,4,0,8,3] [] [] t106518 = true := by
  decide +kernel
def t106517 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106517_ok : checkTreeNode 11 72 10 [5,2,0,1,0,6,4,0,8,3] [9] [] t106517 = true := by
  decide +kernel
def t67197 : CertTree := (.branch false t106542 [(2,t106543),(4,t106544),(6,t106545)])
theorem t67197_ok : checkTreeNode 11 72 9 [6,2,0,1,0,5,0,4,7,3] [] [] t67197 = true := by
  dsimp only [t67197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106542_ok,t106543_ok,t106544_ok,t106545_ok]
  decide +kernel
def t67196 : CertTree := (.dual 4 [(1,p 0x44b14a41220c4),(1,p 0x6962948)] [])
theorem t67196_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,8,4,6,3] [] [] t67196 = true := by
  decide +kernel
def t67195 : CertTree := (.advance 8 10 t106541)
theorem t67195_ok : checkTreeNode 11 72 9 [5,2,0,1,0,8,0,4,6,3] [] [] t67195 = true := by
  dsimp only [t67195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106541_ok]
  decide +kernel
def t67194 : CertTree := (.conflictDup 3 5 8 10)
theorem t67194_ok : checkTreeNode 11 72 9 [5,2,0,1,8,0,0,4,6,3] [] [] t67194 = true := by
  decide +kernel
def t67193 : CertTree := (.conflictDup 2 4 8 10)
theorem t67193_ok : checkTreeNode 11 72 9 [5,2,8,1,0,0,0,4,6,3] [] [] t67193 = true := by
  decide +kernel
def t67192 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t67192_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,0,4,6,3] [8] [] t67192 = true := by
  decide +kernel
def t67191 : CertTree := (.branch false t106537 [(2,t106538),(4,t106539),(5,t106540)])
theorem t67191_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,6,4,8,3] [] [] t67191 = true := by
  dsimp only [t67191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106537_ok,t106538_ok,t106539_ok,t106540_ok]
  decide +kernel
def t67190 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67190_ok : checkTreeNode 11 72 9 [5,2,0,1,0,8,6,4,0,3] [] [] t67190 = true := by
  decide +kernel
def t67189 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t67189_ok : checkTreeNode 11 72 9 [5,2,0,1,8,0,6,4,0,3] [] [] t67189 = true := by
  decide +kernel
def t67188 : CertTree := (.conflictDup 1 3 6 8)
theorem t67188_ok : checkTreeNode 11 72 9 [5,2,8,1,0,0,6,4,0,3] [] [] t67188 = true := by
  decide +kernel
def t67187 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t67187_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,6,4,0,3] [8] [] t67187 = true := by
  decide +kernel
def t67186 : CertTree := (.branch false t106533 [(2,t106534),(4,t106535),(6,t106536)])
theorem t67186_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,0,4,8,3] [] [] t67186 = true := by
  dsimp only [t67186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106533_ok,t106534_ok,t106535_ok,t106536_ok]
  decide +kernel
def t67185 : CertTree := (.branch false t106529 [(2,t106530),(4,t106531),(8,t106532)])
theorem t67185_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,8,4,0,3] [] [] t67185 = true := by
  dsimp only [t67185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106529_ok,t106530_ok,t106531_ok,t106532_ok]
  decide +kernel
def t67184 : CertTree := (.advance 3 5 t106528)
theorem t67184_ok : checkTreeNode 11 72 9 [5,2,0,1,8,6,0,4,0,3] [] [] t67184 = true := by
  dsimp only [t67184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106528_ok]
  decide +kernel
def t67183 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67183_ok : checkTreeNode 11 72 9 [5,2,8,1,0,6,0,4,0,3] [] [] t67183 = true := by
  decide +kernel
def t67182 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67182_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,0,4,0,3] [8] [] t67182 = true := by
  decide +kernel
def t67181 : CertTree := (.advance 5 7 t106527)
theorem t67181_ok : checkTreeNode 11 72 9 [6,2,0,1,0,5,4,0,7,3] [] [] t67181 = true := by
  dsimp only [t67181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106527_ok]
  decide +kernel
def t67180 : CertTree := (.advance 8 10 t106526)
theorem t67180_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,4,8,6,3] [] [] t67180 = true := by
  dsimp only [t67180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106526_ok]
  decide +kernel
def t67179 : CertTree := (.advance 8 10 t106525)
theorem t67179_ok : checkTreeNode 11 72 9 [5,2,0,1,0,8,4,0,6,3] [] [] t67179 = true := by
  dsimp only [t67179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106525_ok]
  decide +kernel
def t67178 : CertTree := (.conflictDup 3 5 8 10)
theorem t67178_ok : checkTreeNode 11 72 9 [5,2,0,1,8,0,4,0,6,3] [] [] t67178 = true := by
  decide +kernel
def t67177 : CertTree := (.conflictDup 2 4 8 10)
theorem t67177_ok : checkTreeNode 11 72 9 [5,2,8,1,0,0,4,0,6,3] [] [] t67177 = true := by
  decide +kernel
def t67176 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67176_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,4,0,6,3] [8] [] t67176 = true := by
  decide +kernel
def t67175 : CertTree := (.branch false t106521 [(2,t106522),(4,t106523),(5,t106524)])
theorem t67175_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,4,6,8,3] [] [] t67175 = true := by
  dsimp only [t67175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106521_ok,t106522_ok,t106523_ok,t106524_ok]
  decide +kernel
def t67174 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67174_ok : checkTreeNode 11 72 9 [5,2,0,1,0,8,4,6,0,3] [] [] t67174 = true := by
  decide +kernel
def t67173 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t67173_ok : checkTreeNode 11 72 9 [5,2,0,1,8,0,4,6,0,3] [] [] t67173 = true := by
  decide +kernel
def t67172 : CertTree := (.conflictDup 1 3 6 8)
theorem t67172_ok : checkTreeNode 11 72 9 [5,2,8,1,0,0,4,6,0,3] [] [] t67172 = true := by
  decide +kernel
def t67171 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t67171_ok : checkTreeNode 11 72 9 [5,2,0,1,0,0,4,6,0,3] [8] [] t67171 = true := by
  decide +kernel
def t67170 : CertTree := (.branch false t106517 [(2,t106518),(4,t106519),(7,t106520)])
theorem t67170_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,4,0,8,3] [] [] t67170 = true := by
  dsimp only [t67170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106517_ok,t106518_ok,t106519_ok,t106520_ok]
  decide +kernel
def t67169 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67169_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,4,8,0,3] [] [] t67169 = true := by
  decide +kernel
def t67168 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t67168_ok : checkTreeNode 11 72 9 [5,2,0,1,8,6,4,0,0,3] [] [] t67168 = true := by
  decide +kernel
def t67167 : CertTree := (.conflictDup 1 3 5 7)
theorem t67167_ok : checkTreeNode 11 72 9 [5,2,8,1,0,6,4,0,0,3] [] [] t67167 = true := by
  decide +kernel
def t67166 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67166_ok : checkTreeNode 11 72 9 [5,2,0,1,0,6,4,0,0,3] [8] [] t67166 = true := by
  decide +kernel
def t35662 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t35662_ok : checkTreeNode 11 72 8 [0,2,0,1,0,6,7,4,5,3] [] [] t35662 = true := by
  decide +kernel
def t35661 : CertTree := (.conflictDup 3 5 8 10)
theorem t35661_ok : checkTreeNode 11 72 8 [0,2,0,1,7,6,0,4,5,3] [] [] t35661 = true := by
  decide +kernel
def t35660 : CertTree := (.conflictDup 2 4 8 10)
theorem t35660_ok : checkTreeNode 11 72 8 [0,2,7,1,0,6,0,4,5,3] [] [] t35660 = true := by
  decide +kernel
def t35659 : CertTree := (.conflictDup 0 2 7 9)
theorem t35659_ok : checkTreeNode 11 72 8 [7,2,0,1,0,6,0,4,5,3] [] [] t35659 = true := by
  decide +kernel
def t35658 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t35658_ok : checkTreeNode 11 72 8 [0,2,0,1,0,6,0,4,5,3] [7] [] t35658 = true := by
  decide +kernel
def t35657 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t35657_ok : checkTreeNode 11 72 8 [0,2,0,1,0,5,7,4,6,3] [] [] t35657 = true := by
  decide +kernel
def t35656 : CertTree := (.conflictDup 3 6 7 10)
theorem t35656_ok : checkTreeNode 11 72 8 [0,2,0,1,7,5,0,4,6,3] [] [] t35656 = true := by
  decide +kernel
def t35655 : CertTree := (.conflictDup 1 3 8 10)
theorem t35655_ok : checkTreeNode 11 72 8 [0,2,7,1,0,5,0,4,6,3] [] [] t35655 = true := by
  decide +kernel
def t35654 : CertTree := (.conflictDup 0 2 8 10)
theorem t35654_ok : checkTreeNode 11 72 8 [7,2,0,1,0,5,0,4,6,3] [] [] t35654 = true := by
  decide +kernel
def t35653 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t35653_ok : checkTreeNode 11 72 8 [0,2,0,1,0,5,0,4,6,3] [7] [] t35653 = true := by
  decide +kernel
def t35652 : CertTree := (.advance 0 2 t67197)
theorem t35652_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,0,4,7,3] [] [] t35652 = true := by
  dsimp only [t35652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67197_ok]
  decide +kernel
def t35651 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35651_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,7,4,0,3] [] [] t35651 = true := by
  decide +kernel
def t35650 : CertTree := (.conflictDup 0 2 3 5)
theorem t35650_ok : checkTreeNode 11 72 8 [6,2,0,1,7,5,0,4,0,3] [] [] t35650 = true := by
  decide +kernel
def t35649 : CertTree := (.conflictDup 0 2 2 4)
theorem t35649_ok : checkTreeNode 11 72 8 [6,2,7,1,0,5,0,4,0,3] [] [] t35649 = true := by
  decide +kernel
def t35648 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35648_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,0,4,0,3] [7] [] t35648 = true := by
  decide +kernel
def t35647 : CertTree := (.branch false t67192 [(2,t67193),(4,t67194),(5,t67195),(6,t67196)])
theorem t35647_ok : checkTreeNode 11 72 8 [5,2,0,1,0,0,0,4,6,3] [] [] t35647 = true := by
  dsimp only [t35647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67192_ok,t67193_ok,t67194_ok,t67195_ok,t67196_ok]
  decide +kernel
def t35646 : CertTree := (.branch false t67187 [(2,t67188),(4,t67189),(5,t67190),(8,t67191)])
theorem t35646_ok : checkTreeNode 11 72 8 [5,2,0,1,0,0,6,4,0,3] [] [] t35646 = true := by
  dsimp only [t35646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67187_ok,t67188_ok,t67189_ok,t67190_ok,t67191_ok]
  decide +kernel
def t35645 : CertTree := (.branch false t67182 [(2,t67183),(4,t67184),(6,t67185),(8,t67186)])
theorem t35645_ok : checkTreeNode 11 72 8 [5,2,0,1,0,6,0,4,0,3] [] [] t35645 = true := by
  dsimp only [t35645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67182_ok,t67183_ok,t67184_ok,t67185_ok,t67186_ok]
  decide +kernel
def t35644 : CertTree := (.advance 0 2 t67181)
theorem t35644_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,4,0,7,3] [] [] t35644 = true := by
  dsimp only [t35644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67181_ok]
  decide +kernel
def t35643 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35643_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,4,7,0,3] [] [] t35643 = true := by
  decide +kernel
def t35642 : CertTree := (.conflictDup 0 2 3 5)
theorem t35642_ok : checkTreeNode 11 72 8 [6,2,0,1,7,5,4,0,0,3] [] [] t35642 = true := by
  decide +kernel
def t35641 : CertTree := (.conflictDup 1 3 5 7)
theorem t35641_ok : checkTreeNode 11 72 8 [6,2,7,1,0,5,4,0,0,3] [] [] t35641 = true := by
  decide +kernel
def t35640 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t35640_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,4,0,0,3] [7] [] t35640 = true := by
  decide +kernel
def t35639 : CertTree := (.branch false t67176 [(2,t67177),(4,t67178),(5,t67179),(7,t67180)])
theorem t35639_ok : checkTreeNode 11 72 8 [5,2,0,1,0,0,4,0,6,3] [] [] t35639 = true := by
  dsimp only [t35639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67176_ok,t67177_ok,t67178_ok,t67179_ok,t67180_ok]
  decide +kernel
def t35638 : CertTree := (.branch false t67171 [(2,t67172),(4,t67173),(5,t67174),(8,t67175)])
theorem t35638_ok : checkTreeNode 11 72 8 [5,2,0,1,0,0,4,6,0,3] [] [] t35638 = true := by
  dsimp only [t35638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67171_ok,t67172_ok,t67173_ok,t67174_ok,t67175_ok]
  decide +kernel
def t35637 : CertTree := (.branch false t67166 [(2,t67167),(4,t67168),(7,t67169),(8,t67170)])
theorem t35637_ok : checkTreeNode 11 72 8 [5,2,0,1,0,6,4,0,0,3] [] [] t35637 = true := by
  dsimp only [t35637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67166_ok,t67167_ok,t67168_ok,t67169_ok,t67170_ok]
  decide +kernel
def t16123 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t16123_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,6,4,5,3] [] [] t16123 = true := by
  decide +kernel
def t16122 : CertTree := (.branch false t35658 [(0,t35659),(2,t35660),(4,t35661),(6,t35662)])
theorem t16122_ok : checkTreeNode 11 72 7 [0,2,0,1,0,6,0,4,5,3] [] [] t16122 = true := by
  dsimp only [t16122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35658_ok,t35659_ok,t35660_ok,t35661_ok,t35662_ok]
  decide +kernel
def t16121 : CertTree := (.dual 10000 [(833,p 0x2a88e628631058a3109),(834,p 0x2268c62863104883105),(2500,p 0x78c6305)] [])
theorem t16121_ok : checkTreeNode 11 72 7 [0,2,0,1,6,0,0,4,5,3] [] [] t16121 = true := by
  decide +kernel
def t16120 : CertTree := (.conflictDup 1 3 8 10)
theorem t16120_ok : checkTreeNode 11 72 7 [0,2,6,1,0,0,0,4,5,3] [] [] t16120 = true := by
  decide +kernel
def t16119 : CertTree := (.conflictDup 0 2 8 10)
theorem t16119_ok : checkTreeNode 11 72 7 [6,2,0,1,0,0,0,4,5,3] [] [] t16119 = true := by
  decide +kernel
def t16118 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t16118_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,0,4,5,3] [6] [] t16118 = true := by
  decide +kernel
def t16117 : CertTree := (.branch false t35653 [(0,t35654),(2,t35655),(4,t35656),(6,t35657)])
theorem t16117_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,0,4,6,3] [] [] t16117 = true := by
  dsimp only [t16117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35653_ok,t35654_ok,t35655_ok,t35656_ok,t35657_ok]
  decide +kernel
def t16116 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t16116_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,6,4,0,3] [] [] t16116 = true := by
  decide +kernel
def t16115 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t16115_ok : checkTreeNode 11 72 7 [0,2,0,1,6,5,0,4,0,3] [] [] t16115 = true := by
  decide +kernel
def t16114 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16114_ok : checkTreeNode 11 72 7 [0,2,6,1,0,5,0,4,0,3] [] [] t16114 = true := by
  decide +kernel
def t16113 : CertTree := (.branch false t35648 [(2,t35649),(4,t35650),(6,t35651),(8,t35652)])
theorem t16113_ok : checkTreeNode 11 72 7 [6,2,0,1,0,5,0,4,0,3] [] [] t16113 = true := by
  dsimp only [t16113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35648_ok,t35649_ok,t35650_ok,t35651_ok,t35652_ok]
  decide +kernel
def t16112 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16112_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,0,4,0,3] [6] [] t16112 = true := by
  decide +kernel
def t16111 : CertTree := (.advance 0 2 t35647)
theorem t16111_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,0,4,6,3] [] [] t16111 = true := by
  dsimp only [t16111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35647_ok]
  decide +kernel
def t16110 : CertTree := (.advance 0 2 t35646)
theorem t16110_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,6,4,0,3] [] [] t16110 = true := by
  dsimp only [t16110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35646_ok]
  decide +kernel
def t16109 : CertTree := (.advance 0 2 t35645)
theorem t16109_ok : checkTreeNode 11 72 7 [5,2,0,1,0,6,0,4,0,3] [] [] t16109 = true := by
  dsimp only [t16109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35645_ok]
  decide +kernel
def t16108 : CertTree := (.conflictDup 0 2 3 5)
theorem t16108_ok : checkTreeNode 11 72 7 [5,2,0,1,6,0,0,4,0,3] [] [] t16108 = true := by
  decide +kernel
def t16107 : CertTree := (.conflictDup 0 2 2 4)
theorem t16107_ok : checkTreeNode 11 72 7 [5,2,6,1,0,0,0,4,0,3] [] [] t16107 = true := by
  decide +kernel
def t16106 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16106_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,0,4,0,3] [6] [] t16106 = true := by
  decide +kernel
def t16105 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t16105_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,4,6,5,3] [] [] t16105 = true := by
  decide +kernel
def t16104 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t16104_ok : checkTreeNode 11 72 7 [0,2,0,1,0,6,4,0,5,3] [] [] t16104 = true := by
  decide +kernel
def t16103 : CertTree := (.dual 10003 [(1429,p 0x54a41c88e628731058a3107),(2857,p 0x5)] [])
theorem t16103_ok : checkTreeNode 11 72 7 [0,2,0,1,6,0,4,0,5,3] [] [] t16103 = true := by
  decide +kernel
def t16102 : CertTree := (.conflictDup 1 3 8 10)
theorem t16102_ok : checkTreeNode 11 72 7 [0,2,6,1,0,0,4,0,5,3] [] [] t16102 = true := by
  decide +kernel
def t16101 : CertTree := (.conflictDup 0 2 8 10)
theorem t16101_ok : checkTreeNode 11 72 7 [6,2,0,1,0,0,4,0,5,3] [] [] t16101 = true := by
  decide +kernel
def t16100 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t16100_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,4,0,5,3] [6] [] t16100 = true := by
  decide +kernel
def t16099 : CertTree := (.conflictDup 5 7 8 10)
theorem t16099_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,4,0,6,3] [] [] t16099 = true := by
  decide +kernel
def t16098 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t16098_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,4,6,0,3] [] [] t16098 = true := by
  decide +kernel
def t16097 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t16097_ok : checkTreeNode 11 72 7 [0,2,0,1,6,5,4,0,0,3] [] [] t16097 = true := by
  decide +kernel
def t16096 : CertTree := (.conflictDup 1 4 5 7)
theorem t16096_ok : checkTreeNode 11 72 7 [0,2,6,1,0,5,4,0,0,3] [] [] t16096 = true := by
  decide +kernel
def t16095 : CertTree := (.branch false t35640 [(2,t35641),(4,t35642),(7,t35643),(8,t35644)])
theorem t16095_ok : checkTreeNode 11 72 7 [6,2,0,1,0,5,4,0,0,3] [] [] t16095 = true := by
  dsimp only [t16095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35640_ok,t35641_ok,t35642_ok,t35643_ok,t35644_ok]
  decide +kernel
def t16094 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t16094_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,4,0,0,3] [6] [] t16094 = true := by
  decide +kernel
def t16093 : CertTree := (.advance 0 2 t35639)
theorem t16093_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,4,0,6,3] [] [] t16093 = true := by
  dsimp only [t16093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35639_ok]
  decide +kernel
def t16092 : CertTree := (.advance 0 2 t35638)
theorem t16092_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,4,6,0,3] [] [] t16092 = true := by
  dsimp only [t16092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35638_ok]
  decide +kernel
def t16091 : CertTree := (.advance 0 2 t35637)
theorem t16091_ok : checkTreeNode 11 72 7 [5,2,0,1,0,6,4,0,0,3] [] [] t16091 = true := by
  dsimp only [t16091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35637_ok]
  decide +kernel
def t16090 : CertTree := (.conflictDup 0 2 3 5)
theorem t16090_ok : checkTreeNode 11 72 7 [5,2,0,1,6,0,4,0,0,3] [] [] t16090 = true := by
  decide +kernel
def t16089 : CertTree := (.conflictDup 0 2 2 4)
theorem t16089_ok : checkTreeNode 11 72 7 [5,2,6,1,0,0,4,0,0,3] [] [] t16089 = true := by
  decide +kernel
def t16088 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t16088_ok : checkTreeNode 11 72 7 [5,2,0,1,0,0,4,0,0,3] [6] [] t16088 = true := by
  decide +kernel
def t5579 : CertTree := (.branch false t16118 [(0,t16119),(2,t16120),(4,t16121),(5,t16122),(6,t16123)])
theorem t5579_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,0,4,5,3] [] [] t5579 = true := by
  dsimp only [t5579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16118_ok,t16119_ok,t16120_ok,t16121_ok,t16122_ok,t16123_ok]
  decide +kernel
def t5578 : CertTree := (.dual 100 [(2,p 0x15292814939544829058a3109),(9,p 0x1529281493933c729058a3109),(3,p 0x15292814938f2c52904883105),(1,p 0x5494a058a5205)] [])
theorem t5578_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,5,4,0,3] [] [] t5578 = true := by
  decide +kernel
def t5577 : CertTree := (.branch false t16112 [(0,t16113),(2,t16114),(4,t16115),(6,t16116),(8,t16117)])
theorem t5577_ok : checkTreeNode 11 72 6 [0,2,0,1,0,5,0,4,0,3] [] [] t5577 = true := by
  dsimp only [t5577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16112_ok,t16113_ok,t16114_ok,t16115_ok,t16116_ok,t16117_ok]
  decide +kernel
def t5576 : CertTree := (.dual 20 [(1,p 0x1529282aa90628831068c310b),(1,p 0x1529282a88e628731058a310b),(6,p 0x129483),(4,p 0x3)] [])
theorem t5576_ok : checkTreeNode 11 72 6 [0,2,0,1,5,0,0,4,0,3] [] [] t5576 = true := by
  decide +kernel
def t5575 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5575_ok : checkTreeNode 11 72 6 [0,2,5,1,0,0,0,4,0,3] [] [] t5575 = true := by
  decide +kernel
def t5574 : CertTree := (.branch false t16106 [(2,t16107),(4,t16108),(5,t16109),(6,t16110),(8,t16111)])
theorem t5574_ok : checkTreeNode 11 72 6 [5,2,0,1,0,0,0,4,0,3] [] [] t5574 = true := by
  dsimp only [t5574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16106_ok,t16107_ok,t16108_ok,t16109_ok,t16110_ok,t16111_ok]
  decide +kernel
def t5573 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5573_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,0,4,0,3] [5] [] t5573 = true := by
  decide +kernel
def t5572 : CertTree := (.branch false t16100 [(0,t16101),(2,t16102),(4,t16103),(5,t16104),(7,t16105)])
theorem t5572_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,4,0,5,3] [] [] t5572 = true := by
  dsimp only [t5572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16100_ok,t16101_ok,t16102_ok,t16103_ok,t16104_ok,t16105_ok]
  decide +kernel
def t5571 : CertTree := (.dual 100 [(2,p 0x15292814939544829058a3109),(9,p 0x1529281493933c729058a3109),(3,p 0x15292814938f2c52904883105),(1,p 0x5494a058a5205)] [])
theorem t5571_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,4,5,0,3] [] [] t5571 = true := by
  decide +kernel
def t5570 : CertTree := (.branch false t16094 [(0,t16095),(2,t16096),(4,t16097),(7,t16098),(8,t16099)])
theorem t5570_ok : checkTreeNode 11 72 6 [0,2,0,1,0,5,4,0,0,3] [] [] t5570 = true := by
  dsimp only [t5570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16094_ok,t16095_ok,t16096_ok,t16097_ok,t16098_ok,t16099_ok]
  decide +kernel
def t5569 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t5569_ok : checkTreeNode 11 72 6 [0,2,0,1,5,0,4,0,0,3] [] [] t5569 = true := by
  decide +kernel
def t5568 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a30a510b),(2,p 0xaaa520e44f18a40a5189),(2,p 0x1529081e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t5568_ok : checkTreeNode 11 72 6 [0,2,5,1,0,0,4,0,0,3] [] [] t5568 = true := by
  decide +kernel
def t5567 : CertTree := (.branch false t16088 [(2,t16089),(4,t16090),(5,t16091),(7,t16092),(8,t16093)])
theorem t5567_ok : checkTreeNode 11 72 6 [5,2,0,1,0,0,4,0,0,3] [] [] t5567 = true := by
  dsimp only [t5567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16088_ok,t16089_ok,t16090_ok,t16091_ok,t16092_ok,t16093_ok]
  decide +kernel
def t5566 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t5566_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,4,0,0,3] [5] [] t5566 = true := by
  decide +kernel
def t1504 : CertTree := (.branch false t5573 [(0,t5574),(2,t5575),(4,t5576),(5,t5577),(6,t5578),(8,t5579)])
theorem t1504_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,4,0,3] [] [] t1504 = true := by
  dsimp only [t1504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5573_ok,t5574_ok,t5575_ok,t5576_ok,t5577_ok,t5578_ok,t5579_ok]
  decide +kernel
def t1503 : CertTree := (.branch false t5566 [(0,t5567),(2,t5568),(4,t5569),(5,t5570),(7,t5571),(8,t5572)])
theorem t1503_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,4,0,0,3] [] [] t1503 = true := by
  dsimp only [t1503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5566_ok,t5567_ok,t5568_ok,t5569_ok,t5570_ok,t5571_ok,t5572_ok]
  decide +kernel
end Pure11L72
