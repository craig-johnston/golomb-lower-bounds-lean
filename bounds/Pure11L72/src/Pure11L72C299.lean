import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228165 : CertTree := (.conflictDup 2 4 7 10)
theorem t228165_ok : checkTreeNode 11 72 16 [6,2,15,1,10,12,5,9,4,3] [] [] t228165 = true := by
  decide +kernel
def t228164 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228164_ok : checkTreeNode 11 72 16 [6,2,0,1,10,12,5,9,4,3] [15] [] t228164 = true := by
  decide +kernel
def t225162 : CertTree := (.branch false t228164 [(2,t228165)])
theorem t225162_ok : checkTreeNode 11 72 15 [6,2,0,1,10,12,5,9,4,3] [] [] t225162 = true := by
  dsimp only [t225162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228164_ok,t228165_ok]
  decide +kernel
def t218704 : CertTree := (.advance 6 8 t225162)
theorem t218704_ok : checkTreeNode 11 72 14 [6,2,0,1,10,12,5,9,4,3] [] [] t218704 = true := by
  dsimp only [t218704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225162_ok]
  decide +kernel
def t218703 : CertTree := (.conflictDup 1 3 7 9)
theorem t218703_ok : checkTreeNode 11 72 14 [6,2,13,1,9,12,5,11,4,3] [] [] t218703 = true := by
  decide +kernel
def t218702 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218702_ok : checkTreeNode 11 72 14 [6,2,0,1,9,12,5,11,4,3] [13] [] t218702 = true := by
  decide +kernel
def t204735 : CertTree := (.advance 7 9 t218704)
theorem t204735_ok : checkTreeNode 11 72 13 [6,2,0,1,10,12,5,9,4,3] [] [] t204735 = true := by
  dsimp only [t204735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218704_ok]
  decide +kernel
def t204734 : CertTree := (.conflictDup 2 4 7 9)
theorem t204734_ok : checkTreeNode 11 72 13 [6,2,12,1,10,0,5,9,4,3] [] [] t204734 = true := by
  decide +kernel
def t204733 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204733_ok : checkTreeNode 11 72 13 [6,2,0,1,10,0,5,9,4,3] [12] [] t204733 = true := by
  decide +kernel
def t204732 : CertTree := (.conflictDup 4 6 7 10)
theorem t204732_ok : checkTreeNode 11 72 13 [6,2,0,1,10,9,5,12,4,3] [] [] t204732 = true := by
  decide +kernel
def t204731 : CertTree := (.conflictDup 1 3 5 7)
theorem t204731_ok : checkTreeNode 11 72 13 [6,2,12,1,10,9,5,0,4,3] [] [] t204731 = true := by
  decide +kernel
def t204730 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204730_ok : checkTreeNode 11 72 13 [6,2,0,1,10,9,5,0,4,3] [12] [] t204730 = true := by
  decide +kernel
def t204729 : CertTree := (.branch false t218702 [(2,t218703)])
theorem t204729_ok : checkTreeNode 11 72 13 [6,2,0,1,9,12,5,11,4,3] [] [] t204729 = true := by
  dsimp only [t204729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218702_ok,t218703_ok]
  decide +kernel
def t204728 : CertTree := (.conflictDup 1 4 7 9)
theorem t204728_ok : checkTreeNode 11 72 13 [6,2,12,1,9,0,5,11,4,3] [] [] t204728 = true := by
  decide +kernel
def t204727 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204727_ok : checkTreeNode 11 72 13 [6,2,0,1,9,0,5,11,4,3] [12] [] t204727 = true := by
  decide +kernel
def t204726 : CertTree := (.conflictDup 5 7 7 9)
theorem t204726_ok : checkTreeNode 11 72 13 [6,2,0,1,9,11,5,12,4,3] [] [] t204726 = true := by
  decide +kernel
def t204725 : CertTree := (.conflictDup 0 3 4 6)
theorem t204725_ok : checkTreeNode 11 72 13 [6,2,12,1,9,11,5,0,4,3] [] [] t204725 = true := by
  decide +kernel
def t204724 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204724_ok : checkTreeNode 11 72 13 [6,2,0,1,9,11,5,0,4,3] [12] [] t204724 = true := by
  decide +kernel
def t204723 : CertTree := (.conflictDup 3 6 7 9)
theorem t204723_ok : checkTreeNode 11 72 13 [6,2,0,1,10,5,9,12,4,3] [] [] t204723 = true := by
  decide +kernel
def t204722 : CertTree := (.conflictDup 1 3 5 7)
theorem t204722_ok : checkTreeNode 11 72 13 [6,2,12,1,10,5,9,0,4,3] [] [] t204722 = true := by
  decide +kernel
def t204721 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204721_ok : checkTreeNode 11 72 13 [6,2,0,1,10,5,9,0,4,3] [12] [] t204721 = true := by
  decide +kernel
def t204720 : CertTree := (.conflictDup 5 7 7 9)
theorem t204720_ok : checkTreeNode 11 72 13 [6,2,0,1,9,5,11,12,4,3] [] [] t204720 = true := by
  decide +kernel
def t204719 : CertTree := (.conflictDup 1 3 4 6)
theorem t204719_ok : checkTreeNode 11 72 13 [6,2,12,1,9,5,11,0,4,3] [] [] t204719 = true := by
  decide +kernel
def t204718 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204718_ok : checkTreeNode 11 72 13 [6,2,0,1,9,5,11,0,4,3] [12] [] t204718 = true := by
  decide +kernel
def t179511 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t179511_ok : checkTreeNode 11 72 12 [6,2,0,1,0,10,11,5,4,3] [] [] t179511 = true := by
  decide +kernel
def t179510 : CertTree := (.conflictDup 3 5 7 10)
theorem t179510_ok : checkTreeNode 11 72 12 [6,2,0,1,11,10,0,5,4,3] [] [] t179510 = true := by
  decide +kernel
def t179509 : CertTree := (.conflictDup 2 4 7 10)
theorem t179509_ok : checkTreeNode 11 72 12 [6,2,11,1,0,10,0,5,4,3] [] [] t179509 = true := by
  decide +kernel
def t179508 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179508_ok : checkTreeNode 11 72 12 [6,2,0,1,0,10,0,5,4,3] [11] [] t179508 = true := by
  decide +kernel
def t179507 : CertTree := (.conflictDup 4 6 6 10)
theorem t179507_ok : checkTreeNode 11 72 12 [6,2,0,1,11,10,5,9,4,3] [] [] t179507 = true := by
  decide +kernel
def t179506 : CertTree := (.conflictDup 1 3 7 9)
theorem t179506_ok : checkTreeNode 11 72 12 [6,2,11,1,0,10,5,9,4,3] [] [] t179506 = true := by
  decide +kernel
def t179505 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179505_ok : checkTreeNode 11 72 12 [6,2,0,1,0,10,5,9,4,3] [11] [] t179505 = true := by
  decide +kernel
def t179504 : CertTree := (.branch false t204733 [(2,t204734),(5,t204735)])
theorem t179504_ok : checkTreeNode 11 72 12 [6,2,0,1,10,0,5,9,4,3] [] [] t179504 = true := by
  dsimp only [t179504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204733_ok,t204734_ok,t204735_ok]
  decide +kernel
def t179503 : CertTree := (.branch false t204730 [(2,t204731),(7,t204732)])
theorem t179503_ok : checkTreeNode 11 72 12 [6,2,0,1,10,9,5,0,4,3] [] [] t179503 = true := by
  dsimp only [t179503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204730_ok,t204731_ok,t204732_ok]
  decide +kernel
def t179502 : CertTree := (.branch false t204727 [(2,t204728),(5,t204729)])
theorem t179502_ok : checkTreeNode 11 72 12 [6,2,0,1,9,0,5,11,4,3] [] [] t179502 = true := by
  dsimp only [t179502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204727_ok,t204728_ok,t204729_ok]
  decide +kernel
def t179501 : CertTree := (.branch false t204724 [(2,t204725),(7,t204726)])
theorem t179501_ok : checkTreeNode 11 72 12 [6,2,0,1,9,11,5,0,4,3] [] [] t179501 = true := by
  dsimp only [t179501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204724_ok,t204725_ok,t204726_ok]
  decide +kernel
def t179500 : CertTree := (.dual 5 [(1,p 0x54941c398c),(3,p 0x318c)] [])
theorem t179500_ok : checkTreeNode 11 72 12 [6,2,11,1,9,0,5,0,4,3] [] [] t179500 = true := by
  decide +kernel
def t179499 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179499_ok : checkTreeNode 11 72 12 [6,2,0,1,9,0,5,0,4,3] [11] [] t179499 = true := by
  decide +kernel
def t179498 : CertTree := (.conflictDup 4 6 7 10)
theorem t179498_ok : checkTreeNode 11 72 12 [6,2,0,1,11,5,10,9,4,3] [] [] t179498 = true := by
  decide +kernel
def t179497 : CertTree := (.conflictDup 1 3 7 9)
theorem t179497_ok : checkTreeNode 11 72 12 [6,2,11,1,0,5,10,9,4,3] [] [] t179497 = true := by
  decide +kernel
def t179496 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179496_ok : checkTreeNode 11 72 12 [6,2,0,1,0,5,10,9,4,3] [11] [] t179496 = true := by
  decide +kernel
def t179495 : CertTree := (.branch false t204721 [(2,t204722),(7,t204723)])
theorem t179495_ok : checkTreeNode 11 72 12 [6,2,0,1,10,5,9,0,4,3] [] [] t179495 = true := by
  dsimp only [t179495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204721_ok,t204722_ok,t204723_ok]
  decide +kernel
def t179494 : CertTree := (.conflictDup 3 6 7 9)
theorem t179494_ok : checkTreeNode 11 72 12 [6,2,0,1,9,5,0,11,4,3] [] [] t179494 = true := by
  decide +kernel
def t179493 : CertTree := (.branch false t204718 [(2,t204719),(7,t204720)])
theorem t179493_ok : checkTreeNode 11 72 12 [6,2,0,1,9,5,11,0,4,3] [] [] t179493 = true := by
  dsimp only [t179493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204718_ok,t204719_ok,t204720_ok]
  decide +kernel
def t179492 : CertTree := (.conflictDup 1 4 4 6)
theorem t179492_ok : checkTreeNode 11 72 12 [6,2,11,1,9,5,0,0,4,3] [] [] t179492 = true := by
  decide +kernel
def t179491 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179491_ok : checkTreeNode 11 72 12 [6,2,0,1,9,5,0,0,4,3] [11] [] t179491 = true := by
  decide +kernel
def t145702 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t145702_ok : checkTreeNode 11 72 11 [6,2,0,1,0,0,10,5,4,3] [] [] t145702 = true := by
  decide +kernel
def t145701 : CertTree := (.branch false t179508 [(2,t179509),(4,t179510),(6,t179511)])
theorem t145701_ok : checkTreeNode 11 72 11 [6,2,0,1,0,10,0,5,4,3] [] [] t145701 = true := by
  dsimp only [t145701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179508_ok,t179509_ok,t179510_ok,t179511_ok]
  decide +kernel
def t145700 : CertTree := (.dual 4 [(1,p 0xf18c61220c4),(3,p 0x1e318c)] [])
theorem t145700_ok : checkTreeNode 11 72 11 [6,2,0,1,10,0,0,5,4,3] [] [] t145700 = true := by
  decide +kernel
def t145699 : CertTree := (.conflictDup 1 3 7 10)
theorem t145699_ok : checkTreeNode 11 72 11 [6,2,10,1,0,0,0,5,4,3] [] [] t145699 = true := by
  decide +kernel
def t145698 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t145698_ok : checkTreeNode 11 72 11 [6,2,0,1,0,0,0,5,4,3] [10] [] t145698 = true := by
  decide +kernel
def t145697 : CertTree := (.branch false t179505 [(2,t179506),(4,t179507)])
theorem t145697_ok : checkTreeNode 11 72 11 [6,2,0,1,0,10,5,9,4,3] [] [] t145697 = true := by
  dsimp only [t145697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179505_ok,t179506_ok,t179507_ok]
  decide +kernel
def t145696 : CertTree := (.advance 3 5 t179504)
theorem t145696_ok : checkTreeNode 11 72 11 [6,2,0,1,10,0,5,9,4,3] [] [] t145696 = true := by
  dsimp only [t145696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179504_ok]
  decide +kernel
def t145695 : CertTree := (.conflictDup 1 4 7 9)
theorem t145695_ok : checkTreeNode 11 72 11 [6,2,10,1,0,0,5,9,4,3] [] [] t145695 = true := by
  decide +kernel
def t145694 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145694_ok : checkTreeNode 11 72 11 [6,2,0,1,0,0,5,9,4,3] [10] [] t145694 = true := by
  decide +kernel
def t145693 : CertTree := (.conflictDup 5 7 7 9)
theorem t145693_ok : checkTreeNode 11 72 11 [6,2,0,1,0,9,5,10,4,3] [] [] t145693 = true := by
  decide +kernel
def t145692 : CertTree := (.advance 3 5 t179503)
theorem t145692_ok : checkTreeNode 11 72 11 [6,2,0,1,10,9,5,0,4,3] [] [] t145692 = true := by
  dsimp only [t145692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179503_ok]
  decide +kernel
def t145691 : CertTree := (.dual 10001 [(1667,p 0x152107162948),(3333,p 0x2108162948)] [])
theorem t145691_ok : checkTreeNode 11 72 11 [6,2,10,1,0,9,5,0,4,3] [] [] t145691 = true := by
  decide +kernel
def t145690 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145690_ok : checkTreeNode 11 72 11 [6,2,0,1,0,9,5,0,4,3] [10] [] t145690 = true := by
  decide +kernel
def t145689 : CertTree := (.branch false t179499 [(2,t179500),(5,t179501),(7,t179502)])
theorem t145689_ok : checkTreeNode 11 72 11 [6,2,0,1,9,0,5,0,4,3] [] [] t145689 = true := by
  dsimp only [t145689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179499_ok,t179500_ok,t179501_ok,t179502_ok]
  decide +kernel
def t145688 : CertTree := (.branch false t179496 [(2,t179497),(4,t179498)])
theorem t145688_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,10,9,4,3] [] [] t145688 = true := by
  dsimp only [t145688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179496_ok,t179497_ok,t179498_ok]
  decide +kernel
def t145687 : CertTree := (.conflictDup 3 6 7 10)
theorem t145687_ok : checkTreeNode 11 72 11 [6,2,0,1,10,5,0,9,4,3] [] [] t145687 = true := by
  decide +kernel
def t145686 : CertTree := (.conflictDup 1 4 7 9)
theorem t145686_ok : checkTreeNode 11 72 11 [6,2,10,1,0,5,0,9,4,3] [] [] t145686 = true := by
  decide +kernel
def t145685 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145685_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,0,9,4,3] [10] [] t145685 = true := by
  decide +kernel
def t145684 : CertTree := (.conflictDup 5 7 7 9)
theorem t145684_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,9,10,4,3] [] [] t145684 = true := by
  decide +kernel
def t145683 : CertTree := (.advance 3 5 t179495)
theorem t145683_ok : checkTreeNode 11 72 11 [6,2,0,1,10,5,9,0,4,3] [] [] t145683 = true := by
  dsimp only [t145683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179495_ok]
  decide +kernel
def t145682 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t145682_ok : checkTreeNode 11 72 11 [6,2,10,1,0,5,9,0,4,3] [] [] t145682 = true := by
  decide +kernel
def t145681 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145681_ok : checkTreeNode 11 72 11 [6,2,0,1,0,5,9,0,4,3] [10] [] t145681 = true := by
  decide +kernel
def t145680 : CertTree := (.branch false t179491 [(2,t179492),(6,t179493),(7,t179494)])
theorem t145680_ok : checkTreeNode 11 72 11 [6,2,0,1,9,5,0,0,4,3] [] [] t145680 = true := by
  dsimp only [t145680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179491_ok,t179492_ok,t179493_ok,t179494_ok]
  decide +kernel
def t106580 : CertTree := (.conflictDup 5 7 8 10)
theorem t106580_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,9,8,6,5] [] [] t106580 = true := by
  decide +kernel
def t106579 : CertTree := (.conflictDup 4 6 8 10)
theorem t106579_ok : checkTreeNode 11 72 10 [3,4,0,1,9,2,0,8,6,5] [] [] t106579 = true := by
  decide +kernel
def t106578 : CertTree := (.conflictDup 1 4 7 9)
theorem t106578_ok : checkTreeNode 11 72 10 [3,4,9,1,0,2,0,8,6,5] [] [] t106578 = true := by
  decide +kernel
def t106577 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106577_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,0,8,6,5] [9] [] t106577 = true := by
  decide +kernel
def t106576 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106576_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,8,9,6,5] [] [] t106576 = true := by
  decide +kernel
def t106575 : CertTree := (.conflictDup 4 6 8 10)
theorem t106575_ok : checkTreeNode 11 72 10 [3,4,0,1,9,2,8,0,6,5] [] [] t106575 = true := by
  decide +kernel
def t106574 : CertTree := (.conflictDup 2 4 5 7)
theorem t106574_ok : checkTreeNode 11 72 10 [3,4,9,1,0,2,8,0,6,5] [] [] t106574 = true := by
  decide +kernel
def t106573 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106573_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,8,0,6,5] [9] [] t106573 = true := by
  decide +kernel
def t106572 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106572_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,9,6,8,5] [] [] t106572 = true := by
  decide +kernel
def t106571 : CertTree := (.dual 12 [(1,p 0xa94730839441c834618830c2)] [])
theorem t106571_ok : checkTreeNode 11 72 10 [3,4,0,1,9,2,0,6,8,5] [] [] t106571 = true := by
  decide +kernel
def t106570 : CertTree := (.conflictDup 1 3 8 10)
theorem t106570_ok : checkTreeNode 11 72 10 [3,4,9,1,0,2,0,6,8,5] [] [] t106570 = true := by
  decide +kernel
def t106569 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106569_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,0,6,8,5] [9] [] t106569 = true := by
  decide +kernel
def t106568 : CertTree := (.conflictDup 5 7 8 10)
theorem t106568_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,9,8,5,6] [] [] t106568 = true := by
  decide +kernel
def t106567 : CertTree := (.conflictDup 4 6 8 10)
theorem t106567_ok : checkTreeNode 11 72 10 [3,4,0,1,9,2,0,8,5,6] [] [] t106567 = true := by
  decide +kernel
def t106566 : CertTree := (.conflictDup 1 3 7 9)
theorem t106566_ok : checkTreeNode 11 72 10 [3,4,9,1,0,2,0,8,5,6] [] [] t106566 = true := by
  decide +kernel
def t106565 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106565_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,0,8,5,6] [9] [] t106565 = true := by
  decide +kernel
def t106564 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106564_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,8,9,5,6] [] [] t106564 = true := by
  decide +kernel
def t106563 : CertTree := (.conflictDup 4 6 8 10)
theorem t106563_ok : checkTreeNode 11 72 10 [3,4,0,1,9,2,8,0,5,6] [] [] t106563 = true := by
  decide +kernel
def t106562 : CertTree := (.conflictDup 2 4 5 7)
theorem t106562_ok : checkTreeNode 11 72 10 [3,4,9,1,0,2,8,0,5,6] [] [] t106562 = true := by
  decide +kernel
def t106561 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106561_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,8,0,5,6] [9] [] t106561 = true := by
  decide +kernel
def t106560 : CertTree := (.conflictDup 6 8 8 10)
theorem t106560_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,9,5,8,6] [] [] t106560 = true := by
  decide +kernel
def t106559 : CertTree := (.dual 10000 [(455,p 0xa92730839441c834618830c2),(454,p 0xa92730839441c834518828c2)] [])
theorem t106559_ok : checkTreeNode 11 72 10 [3,4,0,1,9,2,0,5,8,6] [] [] t106559 = true := by
  decide +kernel
def t106558 : CertTree := (.conflictDup 1 4 8 10)
theorem t106558_ok : checkTreeNode 11 72 10 [3,4,9,1,0,2,0,5,8,6] [] [] t106558 = true := by
  decide +kernel
def t106557 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106557_ok : checkTreeNode 11 72 10 [3,4,0,1,0,2,0,5,8,6] [9] [] t106557 = true := by
  decide +kernel
def t106556 : CertTree := (.branch false t145698 [(2,t145699),(4,t145700),(5,t145701),(6,t145702)])
theorem t106556_ok : checkTreeNode 11 72 10 [6,2,0,1,0,0,0,5,4,3] [] [] t106556 = true := by
  dsimp only [t106556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145698_ok,t145699_ok,t145700_ok,t145701_ok,t145702_ok]
  decide +kernel
def t106555 : CertTree := (.branch false t145694 [(2,t145695),(4,t145696),(5,t145697)])
theorem t106555_ok : checkTreeNode 11 72 10 [6,2,0,1,0,0,5,9,4,3] [] [] t106555 = true := by
  dsimp only [t106555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145694_ok,t145695_ok,t145696_ok,t145697_ok]
  decide +kernel
def t106554 : CertTree := (.branch false t145690 [(2,t145691),(4,t145692),(7,t145693)])
theorem t106554_ok : checkTreeNode 11 72 10 [6,2,0,1,0,9,5,0,4,3] [] [] t106554 = true := by
  dsimp only [t106554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145690_ok,t145691_ok,t145692_ok,t145693_ok]
  decide +kernel
def t106553 : CertTree := (.advance 3 5 t145689)
theorem t106553_ok : checkTreeNode 11 72 10 [6,2,0,1,9,0,5,0,4,3] [] [] t106553 = true := by
  dsimp only [t106553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145689_ok]
  decide +kernel
def t106552 : CertTree := (.dual 10002 [(1667,p 0xa94838f3c52902946),(1666,p 0x1a294a),(1667,p 0x318c)] [])
theorem t106552_ok : checkTreeNode 11 72 10 [6,2,9,1,0,0,5,0,4,3] [] [] t106552 = true := by
  decide +kernel
def t106551 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106551_ok : checkTreeNode 11 72 10 [6,2,0,1,0,0,5,0,4,3] [9] [] t106551 = true := by
  decide +kernel
def t106550 : CertTree := (.branch false t145685 [(2,t145686),(4,t145687),(6,t145688)])
theorem t106550_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,0,9,4,3] [] [] t106550 = true := by
  dsimp only [t106550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145685_ok,t145686_ok,t145687_ok,t145688_ok]
  decide +kernel
def t106549 : CertTree := (.branch false t145681 [(2,t145682),(4,t145683),(7,t145684)])
theorem t106549_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,9,0,4,3] [] [] t106549 = true := by
  dsimp only [t106549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145681_ok,t145682_ok,t145683_ok,t145684_ok]
  decide +kernel
def t106548 : CertTree := (.advance 3 5 t145680)
theorem t106548_ok : checkTreeNode 11 72 10 [6,2,0,1,9,5,0,0,4,3] [] [] t106548 = true := by
  dsimp only [t106548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145680_ok]
  decide +kernel
def t106547 : CertTree := (.dual 10000 [(2222,p 0xa9e39cc3452902946),(1111,p 0x153c7398294a),(3334,p 0x39ce)] [])
theorem t106547_ok : checkTreeNode 11 72 10 [6,2,9,1,0,5,0,0,4,3] [] [] t106547 = true := by
  decide +kernel
def t106546 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106546_ok : checkTreeNode 11 72 10 [6,2,0,1,0,5,0,0,4,3] [9] [] t106546 = true := by
  decide +kernel
def t67225 : CertTree := (.branch false t106577 [(2,t106578),(4,t106579),(6,t106580)])
theorem t67225_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,0,8,6,5] [] [] t67225 = true := by
  dsimp only [t67225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106577_ok,t106578_ok,t106579_ok,t106580_ok]
  decide +kernel
def t67224 : CertTree := (.branch false t106573 [(2,t106574),(4,t106575),(7,t106576)])
theorem t67224_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,8,0,6,5] [] [] t67224 = true := by
  dsimp only [t67224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106573_ok,t106574_ok,t106575_ok,t106576_ok]
  decide +kernel
def t67223 : CertTree := (.conflictDup 3 6 8 10)
theorem t67223_ok : checkTreeNode 11 72 9 [3,4,0,1,8,2,0,0,6,5] [] [] t67223 = true := by
  decide +kernel
def t67222 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t67222_ok : checkTreeNode 11 72 9 [3,4,8,1,0,2,0,0,6,5] [] [] t67222 = true := by
  decide +kernel
def t67221 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67221_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,0,0,6,5] [8] [] t67221 = true := by
  decide +kernel
def t67220 : CertTree := (.branch false t106569 [(2,t106570),(4,t106571),(6,t106572)])
theorem t67220_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,0,6,8,5] [] [] t67220 = true := by
  dsimp only [t67220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106569_ok,t106570_ok,t106571_ok,t106572_ok]
  decide +kernel
def t67219 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67219_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,8,6,0,5] [] [] t67219 = true := by
  decide +kernel
def t67218 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67218_ok : checkTreeNode 11 72 9 [3,4,0,1,8,2,0,6,0,5] [] [] t67218 = true := by
  decide +kernel
def t67217 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67217_ok : checkTreeNode 11 72 9 [3,4,8,1,0,2,0,6,0,5] [] [] t67217 = true := by
  decide +kernel
def t67216 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67216_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,0,6,0,5] [8] [] t67216 = true := by
  decide +kernel
def t67215 : CertTree := (.branch false t106565 [(2,t106566),(4,t106567),(6,t106568)])
theorem t67215_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,0,8,5,6] [] [] t67215 = true := by
  dsimp only [t67215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106565_ok,t106566_ok,t106567_ok,t106568_ok]
  decide +kernel
def t67214 : CertTree := (.branch false t106561 [(2,t106562),(4,t106563),(7,t106564)])
theorem t67214_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,8,0,5,6] [] [] t67214 = true := by
  dsimp only [t67214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106561_ok,t106562_ok,t106563_ok,t106564_ok]
  decide +kernel
def t67213 : CertTree := (.conflictDup 3 6 8 10)
theorem t67213_ok : checkTreeNode 11 72 9 [3,4,0,1,8,2,0,0,5,6] [] [] t67213 = true := by
  decide +kernel
def t67212 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t67212_ok : checkTreeNode 11 72 9 [3,4,8,1,0,2,0,0,5,6] [] [] t67212 = true := by
  decide +kernel
def t67211 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67211_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,0,0,5,6] [8] [] t67211 = true := by
  decide +kernel
def t67210 : CertTree := (.branch false t106557 [(2,t106558),(4,t106559),(6,t106560)])
theorem t67210_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,0,5,8,6] [] [] t67210 = true := by
  dsimp only [t67210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106557_ok,t106558_ok,t106559_ok,t106560_ok]
  decide +kernel
def t67209 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67209_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,8,5,0,6] [] [] t67209 = true := by
  decide +kernel
def t67208 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67208_ok : checkTreeNode 11 72 9 [3,4,0,1,8,2,0,5,0,6] [] [] t67208 = true := by
  decide +kernel
def t67207 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67207_ok : checkTreeNode 11 72 9 [3,4,8,1,0,2,0,5,0,6] [] [] t67207 = true := by
  decide +kernel
def t67206 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67206_ok : checkTreeNode 11 72 9 [3,4,0,1,0,2,0,5,0,6] [8] [] t67206 = true := by
  decide +kernel
def t67205 : CertTree := (.advance 7 9 t106556)
theorem t67205_ok : checkTreeNode 11 72 9 [6,2,0,1,0,0,0,5,4,3] [] [] t67205 = true := by
  dsimp only [t67205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106556_ok]
  decide +kernel
def t67204 : CertTree := (.branch false t106551 [(2,t106552),(4,t106553),(5,t106554),(7,t106555)])
theorem t67204_ok : checkTreeNode 11 72 9 [6,2,0,1,0,0,5,0,4,3] [] [] t67204 = true := by
  dsimp only [t67204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106551_ok,t106552_ok,t106553_ok,t106554_ok,t106555_ok]
  decide +kernel
def t67203 : CertTree := (.conflictDup 5 7 7 10)
theorem t67203_ok : checkTreeNode 11 72 9 [0,2,0,1,0,5,8,6,4,3] [] [] t67203 = true := by
  decide +kernel
def t67202 : CertTree := (.conflictDup 4 6 7 10)
theorem t67202_ok : checkTreeNode 11 72 9 [0,2,0,1,8,5,0,6,4,3] [] [] t67202 = true := by
  decide +kernel
def t67201 : CertTree := (.conflictDup 1 3 7 9)
theorem t67201_ok : checkTreeNode 11 72 9 [0,2,8,1,0,5,0,6,4,3] [] [] t67201 = true := by
  decide +kernel
def t67200 : CertTree := (.conflictDup 0 2 7 9)
theorem t67200_ok : checkTreeNode 11 72 9 [8,2,0,1,0,5,0,6,4,3] [] [] t67200 = true := by
  decide +kernel
def t67199 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t67199_ok : checkTreeNode 11 72 9 [0,2,0,1,0,5,0,6,4,3] [8] [] t67199 = true := by
  decide +kernel
def t67198 : CertTree := (.branch false t106546 [(2,t106547),(4,t106548),(6,t106549),(7,t106550)])
theorem t67198_ok : checkTreeNode 11 72 9 [6,2,0,1,0,5,0,0,4,3] [] [] t67198 = true := by
  dsimp only [t67198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106546_ok,t106547_ok,t106548_ok,t106549_ok,t106550_ok]
  decide +kernel
def t35670 : CertTree := (.branch false t67221 [(2,t67222),(4,t67223),(6,t67224),(7,t67225)])
theorem t35670_ok : checkTreeNode 11 72 8 [3,4,0,1,0,2,0,0,6,5] [] [] t35670 = true := by
  dsimp only [t35670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67221_ok,t67222_ok,t67223_ok,t67224_ok,t67225_ok]
  decide +kernel
def t35669 : CertTree := (.branch false t67216 [(2,t67217),(4,t67218),(6,t67219),(8,t67220)])
theorem t35669_ok : checkTreeNode 11 72 8 [3,4,0,1,0,2,0,6,0,5] [] [] t35669 = true := by
  dsimp only [t35669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67216_ok,t67217_ok,t67218_ok,t67219_ok,t67220_ok]
  decide +kernel
def t35668 : CertTree := (.branch false t67211 [(2,t67212),(4,t67213),(6,t67214),(7,t67215)])
theorem t35668_ok : checkTreeNode 11 72 8 [3,4,0,1,0,2,0,0,5,6] [] [] t35668 = true := by
  dsimp only [t35668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67211_ok,t67212_ok,t67213_ok,t67214_ok,t67215_ok]
  decide +kernel
def t35667 : CertTree := (.branch false t67206 [(2,t67207),(4,t67208),(6,t67209),(8,t67210)])
theorem t35667_ok : checkTreeNode 11 72 8 [3,4,0,1,0,2,0,5,0,6] [] [] t35667 = true := by
  dsimp only [t35667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67206_ok,t67207_ok,t67208_ok,t67209_ok,t67210_ok]
  decide +kernel
def t35666 : CertTree := (.advance 0 2 t67205)
theorem t35666_ok : checkTreeNode 11 72 8 [6,2,0,1,0,0,0,5,4,3] [] [] t35666 = true := by
  dsimp only [t35666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67205_ok]
  decide +kernel
def t35665 : CertTree := (.advance 0 2 t67204)
theorem t35665_ok : checkTreeNode 11 72 8 [6,2,0,1,0,0,5,0,4,3] [] [] t35665 = true := by
  dsimp only [t35665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67204_ok]
  decide +kernel
def t35664 : CertTree := (.branch false t67199 [(0,t67200),(2,t67201),(4,t67202),(6,t67203)])
theorem t35664_ok : checkTreeNode 11 72 8 [0,2,0,1,0,5,0,6,4,3] [] [] t35664 = true := by
  dsimp only [t35664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67199_ok,t67200_ok,t67201_ok,t67202_ok,t67203_ok]
  decide +kernel
def t35663 : CertTree := (.advance 0 2 t67198)
theorem t35663_ok : checkTreeNode 11 72 8 [6,2,0,1,0,5,0,0,4,3] [] [] t35663 = true := by
  dsimp only [t35663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67198_ok]
  decide +kernel
def t16159 : CertTree := (.advance 0 2 t35670)
theorem t16159_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,0,6,5] [] [] t16159 = true := by
  dsimp only [t16159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35670_ok]
  decide +kernel
def t16158 : CertTree := (.advance 0 2 t35669)
theorem t16158_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,6,0,5] [] [] t16158 = true := by
  dsimp only [t16158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35669_ok]
  decide +kernel
def t16157 : CertTree := (.dual 20 [(1,p 0xaaa520e25061e39482c418820c2),(1,p 0xaaa4a0e21061e39482c418820c2),(1,p 0xaaa4a0e21061e394824418820c2),(3,p 0x4a52)] [])
theorem t16157_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,6,0,0,5] [] [] t16157 = true := by
  decide +kernel
def t16156 : CertTree := (.conflictDup 0 2 3 5)
theorem t16156_ok : checkTreeNode 11 72 7 [3,4,0,1,6,2,0,0,0,5] [] [] t16156 = true := by
  decide +kernel
def t16155 : CertTree := (.conflictDup 0 2 2 4)
theorem t16155_ok : checkTreeNode 11 72 7 [3,4,6,1,0,2,0,0,0,5] [] [] t16155 = true := by
  decide +kernel
def t16154 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16154_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,0,0,5] [6] [] t16154 = true := by
  decide +kernel
def t16153 : CertTree := (.advance 0 2 t35668)
theorem t16153_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,0,5,6] [] [] t16153 = true := by
  dsimp only [t16153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35668_ok]
  decide +kernel
def t16152 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16152_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,6,5,0] [] [] t16152 = true := by
  decide +kernel
def t16151 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16151_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,6,0,5,0] [] [] t16151 = true := by
  decide +kernel
def t16150 : CertTree := (.conflictDup 0 2 3 5)
theorem t16150_ok : checkTreeNode 11 72 7 [3,4,0,1,6,2,0,0,5,0] [] [] t16150 = true := by
  decide +kernel
def t16149 : CertTree := (.conflictDup 0 2 2 4)
theorem t16149_ok : checkTreeNode 11 72 7 [3,4,6,1,0,2,0,0,5,0] [] [] t16149 = true := by
  decide +kernel
def t16148 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16148_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,0,5,0] [6] [] t16148 = true := by
  decide +kernel
def t16147 : CertTree := (.advance 0 2 t35667)
theorem t16147_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,5,0,6] [] [] t16147 = true := by
  dsimp only [t16147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35667_ok]
  decide +kernel
def t16146 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16146_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,5,6,0] [] [] t16146 = true := by
  decide +kernel
def t16145 : CertTree := (.dual 20 [(1,p 0x1554a4a0524e25261e39482c418820c2),(1,p 0xaaa525025271e39482c418820c2),(1,p 0xaaa525025271e394824418820c2),(3,p 0x2a4a52)] [])
theorem t16145_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,6,5,0,0] [] [] t16145 = true := by
  decide +kernel
def t16144 : CertTree := (.conflictDup 0 2 3 5)
theorem t16144_ok : checkTreeNode 11 72 7 [3,4,0,1,6,2,0,5,0,0] [] [] t16144 = true := by
  decide +kernel
def t16143 : CertTree := (.conflictDup 0 2 2 4)
theorem t16143_ok : checkTreeNode 11 72 7 [3,4,6,1,0,2,0,5,0,0] [] [] t16143 = true := by
  decide +kernel
def t16142 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t16142_ok : checkTreeNode 11 72 7 [3,4,0,1,0,2,0,5,0,0] [6] [] t16142 = true := by
  decide +kernel
def t16141 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t16141_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,6,5,4,3] [] [] t16141 = true := by
  decide +kernel
def t16140 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105),(2,p 0x3)] [])
theorem t16140_ok : checkTreeNode 11 72 7 [0,2,0,1,0,6,0,5,4,3] [] [] t16140 = true := by
  decide +kernel
def t16139 : CertTree := (.conflictDup 3 5 8 10)
theorem t16139_ok : checkTreeNode 11 72 7 [0,2,0,1,6,0,0,5,4,3] [] [] t16139 = true := by
  decide +kernel
def t16138 : CertTree := (.conflictDup 2 4 8 10)
theorem t16138_ok : checkTreeNode 11 72 7 [0,2,6,1,0,0,0,5,4,3] [] [] t16138 = true := by
  decide +kernel
def t16137 : CertTree := (.advance 8 10 t35666)
theorem t16137_ok : checkTreeNode 11 72 7 [6,2,0,1,0,0,0,5,4,3] [] [] t16137 = true := by
  dsimp only [t16137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35666_ok]
  decide +kernel
def t16136 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t16136_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,0,5,4,3] [6] [] t16136 = true := by
  decide +kernel
def t16135 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t16135_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,5,6,4,3] [] [] t16135 = true := by
  decide +kernel
def t16134 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t16134_ok : checkTreeNode 11 72 7 [0,2,0,1,0,6,5,0,4,3] [] [] t16134 = true := by
  decide +kernel
def t16133 : CertTree := (.conflictDup 3 5 8 10)
theorem t16133_ok : checkTreeNode 11 72 7 [0,2,0,1,6,0,5,0,4,3] [] [] t16133 = true := by
  decide +kernel
def t16132 : CertTree := (.conflictDup 2 4 8 10)
theorem t16132_ok : checkTreeNode 11 72 7 [0,2,6,1,0,0,5,0,4,3] [] [] t16132 = true := by
  decide +kernel
def t16131 : CertTree := (.advance 8 10 t35665)
theorem t16131_ok : checkTreeNode 11 72 7 [6,2,0,1,0,0,5,0,4,3] [] [] t16131 = true := by
  dsimp only [t16131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35665_ok]
  decide +kernel
def t16130 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t16130_ok : checkTreeNode 11 72 7 [0,2,0,1,0,0,5,0,4,3] [6] [] t16130 = true := by
  decide +kernel
def t16129 : CertTree := (.advance 8 10 t35664)
theorem t16129_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,0,6,4,3] [] [] t16129 = true := by
  dsimp only [t16129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35664_ok]
  decide +kernel
def t16128 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t16128_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,6,0,4,3] [] [] t16128 = true := by
  decide +kernel
def t16127 : CertTree := (.conflictDup 3 5 8 10)
theorem t16127_ok : checkTreeNode 11 72 7 [0,2,0,1,6,5,0,0,4,3] [] [] t16127 = true := by
  decide +kernel
def t16126 : CertTree := (.conflictDup 2 4 8 10)
theorem t16126_ok : checkTreeNode 11 72 7 [0,2,6,1,0,5,0,0,4,3] [] [] t16126 = true := by
  decide +kernel
def t16125 : CertTree := (.advance 8 10 t35663)
theorem t16125_ok : checkTreeNode 11 72 7 [6,2,0,1,0,5,0,0,4,3] [] [] t16125 = true := by
  dsimp only [t16125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35663_ok]
  decide +kernel
def t16124 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16124_ok : checkTreeNode 11 72 7 [0,2,0,1,0,5,0,0,4,3] [6] [] t16124 = true := by
  decide +kernel
def t5593 : CertTree := (.branch false t16154 [(2,t16155),(4,t16156),(6,t16157),(7,t16158),(8,t16159)])
theorem t5593_ok : checkTreeNode 11 72 6 [3,4,0,1,0,2,0,0,0,5] [] [] t5593 = true := by
  dsimp only [t5593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16154_ok,t16155_ok,t16156_ok,t16157_ok,t16158_ok,t16159_ok]
  decide +kernel
def t5592 : CertTree := (.branch false t16148 [(2,t16149),(4,t16150),(6,t16151),(7,t16152),(9,t16153)])
theorem t5592_ok : checkTreeNode 11 72 6 [3,4,0,1,0,2,0,0,5,0] [] [] t5592 = true := by
  dsimp only [t5592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16148_ok,t16149_ok,t16150_ok,t16151_ok,t16152_ok,t16153_ok]
  decide +kernel
def t5591 : CertTree := (.branch false t16142 [(2,t16143),(4,t16144),(6,t16145),(8,t16146),(9,t16147)])
theorem t5591_ok : checkTreeNode 11 72 6 [3,4,0,1,0,2,0,5,0,0] [] [] t5591 = true := by
  dsimp only [t5591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16142_ok,t16143_ok,t16144_ok,t16145_ok,t16146_ok,t16147_ok]
  decide +kernel
def t5590 : CertTree := (.conflictDup 0 2 5 7)
theorem t5590_ok : checkTreeNode 11 72 6 [3,4,0,1,0,2,5,0,0,0] [] [] t5590 = true := by
  decide +kernel
def t5589 : CertTree := (.conflictDup 0 2 4 6)
theorem t5589_ok : checkTreeNode 11 72 6 [3,4,0,1,5,2,0,0,0,0] [] [] t5589 = true := by
  decide +kernel
def t5588 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t5588_ok : checkTreeNode 11 72 6 [3,4,5,1,0,2,0,0,0,0] [] [] t5588 = true := by
  decide +kernel
def t5587 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t5587_ok : checkTreeNode 11 72 6 [3,4,0,1,0,2,0,0,0,0] [5] [] t5587 = true := by
  decide +kernel
def t5586 : CertTree := (.branch false t16136 [(0,t16137),(2,t16138),(4,t16139),(5,t16140),(6,t16141)])
theorem t5586_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,0,5,4,3] [] [] t5586 = true := by
  dsimp only [t5586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16136_ok,t16137_ok,t16138_ok,t16139_ok,t16140_ok,t16141_ok]
  decide +kernel
def t5585 : CertTree := (.branch false t16130 [(0,t16131),(2,t16132),(4,t16133),(5,t16134),(7,t16135)])
theorem t5585_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,5,0,4,3] [] [] t5585 = true := by
  dsimp only [t5585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16130_ok,t16131_ok,t16132_ok,t16133_ok,t16134_ok,t16135_ok]
  decide +kernel
def t5584 : CertTree := (.branch false t16124 [(0,t16125),(2,t16126),(4,t16127),(6,t16128),(7,t16129)])
theorem t5584_ok : checkTreeNode 11 72 6 [0,2,0,1,0,5,0,0,4,3] [] [] t5584 = true := by
  dsimp only [t5584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16124_ok,t16125_ok,t16126_ok,t16127_ok,t16128_ok,t16129_ok]
  decide +kernel
def t5583 : CertTree := (.dual 10003 [(526,p 0xaaa88e628731068c310b),(527,p 0xaaa88e628731058a3109),(1579,p 0x2278c6305),(1052,p 0x108405)] [])
theorem t5583_ok : checkTreeNode 11 72 6 [0,2,0,1,5,0,0,0,4,3] [] [] t5583 = true := by
  decide +kernel
def t5582 : CertTree := (.conflictDup 1 3 8 10)
theorem t5582_ok : checkTreeNode 11 72 6 [0,2,5,1,0,0,0,0,4,3] [] [] t5582 = true := by
  decide +kernel
def t5581 : CertTree := (.conflictDup 0 2 8 10)
theorem t5581_ok : checkTreeNode 11 72 6 [5,2,0,1,0,0,0,0,4,3] [] [] t5581 = true := by
  decide +kernel
def t5580 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t5580_ok : checkTreeNode 11 72 6 [0,2,0,1,0,0,0,0,4,3] [5] [] t5580 = true := by
  decide +kernel
def t1510 : CertTree := (.dual 8 [(1,p 0x55554a41c4a0c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t1510_ok : checkTreeNode 11 72 5 [3,0,0,1,0,2,4,0,0,0] [] [] t1510 = true := by
  decide +kernel
def t1509 : CertTree := (.dual 10004 [(650,p 0x55555528e612728939069a3082),(73,p 0x55554f1ce60e728739069a3082),(606,p 0x5554c739c48a1082),(58,p 0x1554942048a1082),(607,p 0x1529290a1082)] [])
theorem t1509_ok : checkTreeNode 11 72 5 [3,0,0,1,4,2,0,0,0,0] [] [] t1509 = true := by
  decide +kernel
def t1508 : CertTree := (.dual 10000 [(263,p 0x55555524e61e39481ca3162882),(921,p 0x55555520e61a314818a3122082),(132,p 0x5555531ce61a314818a3122082),(263,p 0x5554d11ce616294814a3122082),(526,p 0x5494a439ce),(658,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t1508_ok : checkTreeNode 11 72 5 [3,0,4,1,0,2,0,0,0,0] [] [] t1508 = true := by
  decide +kernel
def t1507 : CertTree := (.branch false t5587 [(2,t5588),(4,t5589),(6,t5590),(7,t5591),(8,t5592),(9,t5593)])
theorem t1507_ok : checkTreeNode 11 72 5 [3,4,0,1,0,2,0,0,0,0] [] [] t1507 = true := by
  dsimp only [t1507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5587_ok,t5588_ok,t5589_ok,t5590_ok,t5591_ok,t5592_ok,t5593_ok]
  decide +kernel
def t1506 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc4472906962882),(2,p 0xaaaaaa41cc3c62905922082),(2,p 0xaaaa9e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t1506_ok : checkTreeNode 11 72 5 [3,0,0,1,0,2,0,0,0,0] [4] [] t1506 = true := by
  decide +kernel
def t1505 : CertTree := (.branch false t5580 [(0,t5581),(2,t5582),(4,t5583),(5,t5584),(6,t5585),(7,t5586)])
theorem t1505_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,0,4,3] [] [] t1505 = true := by
  dsimp only [t1505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5580_ok,t5581_ok,t5582_ok,t5583_ok,t5584_ok,t5585_ok,t5586_ok]
  decide +kernel
end Pure11L72
