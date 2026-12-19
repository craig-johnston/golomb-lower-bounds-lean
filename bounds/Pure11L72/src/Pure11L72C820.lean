import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229435 : CertTree := (.conflictDup 0 4 6 10)
theorem t229435_ok : checkTreeNode 11 72 17 [2,1,9,16,7,8,6,5,13,4] [] [] t229435 = true := by
  decide +kernel
def t229434 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229434_ok : checkTreeNode 11 72 17 [2,1,9,0,7,8,6,5,13,4] [16] [] t229434 = true := by
  decide +kernel
def t229433 : CertTree := (.conflictDup 3 5 8 10)
theorem t229433_ok : checkTreeNode 11 72 17 [2,1,9,13,7,8,6,5,16,4] [] [] t229433 = true := by
  decide +kernel
def t229432 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t229432_ok : checkTreeNode 11 72 17 [2,1,9,13,7,8,6,5,0,4] [16] [] t229432 = true := by
  decide +kernel
def t227552 : CertTree := (.conflictDup 1 3 7 10)
theorem t227552_ok : checkTreeNode 11 72 16 [2,1,15,6,8,11,10,7,5,4] [13] [] t227552 = true := by
  decide +kernel
def t227551 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227551_ok : checkTreeNode 11 72 16 [2,1,0,6,8,11,10,7,5,4] [15,13] [] t227551 = true := by
  decide +kernel
def t227550 : CertTree := (.branch false t229434 [(3,t229435)])
theorem t227550_ok : checkTreeNode 11 72 16 [2,1,9,0,7,8,6,5,13,4] [] [] t227550 = true := by
  dsimp only [t227550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229434_ok,t229435_ok]
  decide +kernel
def t227549 : CertTree := (.branch false t229432 [(8,t229433)])
theorem t227549_ok : checkTreeNode 11 72 16 [2,1,9,13,7,8,6,5,0,4] [] [] t227549 = true := by
  dsimp only [t227549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229432_ok,t229433_ok]
  decide +kernel
def t224006 : CertTree := (.branch false t227551 [(2,t227552)])
theorem t224006_ok : checkTreeNode 11 72 15 [2,1,0,6,8,11,10,7,5,4] [13] [] t224006 = true := by
  dsimp only [t224006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227551_ok,t227552_ok]
  decide +kernel
def t224005 : CertTree := (.conflictDup 0 4 7 9)
theorem t224005_ok : checkTreeNode 11 72 15 [2,1,10,6,12,8,7,14,5,4] [] [] t224005 = true := by
  decide +kernel
def t224004 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t224004_ok : checkTreeNode 11 72 15 [2,1,10,6,12,8,7,0,5,4] [14] [] t224004 = true := by
  decide +kernel
def t224003 : CertTree := (.conflictDup 2 4 7 10)
theorem t224003_ok : checkTreeNode 11 72 15 [2,1,14,6,7,10,8,11,5,4] [12] [] t224003 = true := by
  decide +kernel
def t224002 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224002_ok : checkTreeNode 11 72 15 [2,1,0,6,7,10,8,11,5,4] [14,12] [] t224002 = true := by
  decide +kernel
def t224001 : CertTree := (.conflictDup 1 3 7 10)
theorem t224001_ok : checkTreeNode 11 72 15 [2,1,14,9,8,13,7,5,6,4] [] [] t224001 = true := by
  decide +kernel
def t224000 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t224000_ok : checkTreeNode 11 72 15 [2,1,0,9,8,13,7,5,6,4] [14] [] t224000 = true := by
  decide +kernel
def t223999 : CertTree := (.conflictDup 1 3 7 10)
theorem t223999_ok : checkTreeNode 11 72 15 [2,1,14,7,9,12,8,5,6,4] [] [] t223999 = true := by
  decide +kernel
def t223998 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t223998_ok : checkTreeNode 11 72 15 [2,1,0,7,9,12,8,5,6,4] [14] [] t223998 = true := by
  decide +kernel
def t223997 : CertTree := (.advance 4 6 t227550)
theorem t223997_ok : checkTreeNode 11 72 15 [2,1,9,0,7,8,6,5,13,4] [] [] t223997 = true := by
  dsimp only [t223997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227550_ok]
  decide +kernel
def t223996 : CertTree := (.advance 4 6 t227549)
theorem t223996_ok : checkTreeNode 11 72 15 [2,1,9,13,7,8,6,5,0,4] [] [] t223996 = true := by
  dsimp only [t223996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227549_ok]
  decide +kernel
def t215646 : CertTree := (.conflictDup 0 3 7 10)
theorem t215646_ok : checkTreeNode 11 72 14 [2,1,13,6,11,10,8,7,5,4] [] [] t215646 = true := by
  decide +kernel
def t215645 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t215645_ok : checkTreeNode 11 72 14 [2,1,0,6,11,10,8,7,5,4] [13] [] t215645 = true := by
  decide +kernel
def t215644 : CertTree := (.conflictDup 0 3 7 10)
theorem t215644_ok : checkTreeNode 11 72 14 [2,1,13,6,8,11,10,7,5,4] [] [] t215644 = true := by
  decide +kernel
def t215643 : CertTree := (.advance 3 5 t224006)
theorem t215643_ok : checkTreeNode 11 72 14 [2,1,0,6,8,11,10,7,5,4] [13] [] t215643 = true := by
  dsimp only [t215643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224006_ok]
  decide +kernel
def t215642 : CertTree := (.branch false t224004 [(7,t224005)])
theorem t215642_ok : checkTreeNode 11 72 14 [2,1,10,6,12,8,7,0,5,4] [] [] t215642 = true := by
  dsimp only [t215642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224004_ok,t224005_ok]
  decide +kernel
def t215641 : CertTree := (.branch false t224002 [(2,t224003)])
theorem t215641_ok : checkTreeNode 11 72 14 [2,1,0,6,7,10,8,11,5,4] [12] [] t215641 = true := by
  dsimp only [t215641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224002_ok,t224003_ok]
  decide +kernel
def t215640 : CertTree := (.branch false t224000 [(2,t224001)])
theorem t215640_ok : checkTreeNode 11 72 14 [2,1,0,9,8,13,7,5,6,4] [] [] t215640 = true := by
  dsimp only [t215640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224000_ok,t224001_ok]
  decide +kernel
def t215639 : CertTree := (.conflictDup 2 4 6 10)
theorem t215639_ok : checkTreeNode 11 72 14 [2,1,13,9,8,0,7,5,6,4] [] [] t215639 = true := by
  decide +kernel
def t215638 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215638_ok : checkTreeNode 11 72 14 [2,1,0,9,8,0,7,5,6,4] [13] [] t215638 = true := by
  decide +kernel
def t215637 : CertTree := (.conflictDup 4 6 6 10)
theorem t215637_ok : checkTreeNode 11 72 14 [2,1,0,8,13,9,7,5,6,4] [] [] t215637 = true := by
  decide +kernel
def t215636 : CertTree := (.conflictDup 1 4 6 10)
theorem t215636_ok : checkTreeNode 11 72 14 [2,1,13,8,0,9,7,5,6,4] [] [] t215636 = true := by
  decide +kernel
def t215635 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t215635_ok : checkTreeNode 11 72 14 [2,1,0,8,0,9,7,5,6,4] [13] [] t215635 = true := by
  decide +kernel
def t215634 : CertTree := (.conflictDup 4 6 6 10)
theorem t215634_ok : checkTreeNode 11 72 14 [2,1,0,8,9,13,7,5,6,4] [] [] t215634 = true := by
  decide +kernel
def t215633 : CertTree := (.conflictDup 1 4 6 10)
theorem t215633_ok : checkTreeNode 11 72 14 [2,1,13,8,9,0,7,5,6,4] [] [] t215633 = true := by
  decide +kernel
def t215632 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215632_ok : checkTreeNode 11 72 14 [2,1,0,8,9,0,7,5,6,4] [13] [] t215632 = true := by
  decide +kernel
def t215631 : CertTree := (.branch false t223998 [(2,t223999)])
theorem t215631_ok : checkTreeNode 11 72 14 [2,1,0,7,9,12,8,5,6,4] [] [] t215631 = true := by
  dsimp only [t215631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223998_ok,t223999_ok]
  decide +kernel
def t215630 : CertTree := (.advance 5 7 t223997)
theorem t215630_ok : checkTreeNode 11 72 14 [2,1,9,0,7,8,6,5,13,4] [] [] t215630 = true := by
  dsimp only [t215630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223997_ok]
  decide +kernel
def t215629 : CertTree := (.advance 5 7 t223996)
theorem t215629_ok : checkTreeNode 11 72 14 [2,1,9,13,7,8,6,5,0,4] [] [] t215629 = true := by
  dsimp only [t215629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223996_ok]
  decide +kernel
def t215628 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215628_ok : checkTreeNode 11 72 14 [2,1,9,0,7,8,6,5,0,4] [13] [] t215628 = true := by
  decide +kernel
def t198682 : CertTree := (.branch false t215645 [(2,t215646)])
theorem t198682_ok : checkTreeNode 11 72 13 [2,1,0,6,11,10,8,7,5,4] [] [] t198682 = true := by
  dsimp only [t198682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215645_ok,t215646_ok]
  decide +kernel
def t198681 : CertTree := (.branch false t215643 [(2,t215644)])
theorem t198681_ok : checkTreeNode 11 72 13 [2,1,0,6,8,11,10,7,5,4] [] [] t198681 = true := by
  dsimp only [t198681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215643_ok,t215644_ok]
  decide +kernel
def t198680 : CertTree := (.conflictDup 1 3 7 9)
theorem t198680_ok : checkTreeNode 11 72 13 [2,1,12,6,10,11,7,8,5,4] [] [] t198680 = true := by
  decide +kernel
def t198679 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t198679_ok : checkTreeNode 11 72 13 [2,1,0,6,10,11,7,8,5,4] [12] [] t198679 = true := by
  decide +kernel
def t198678 : CertTree := (.conflictDup 3 6 6 9)
theorem t198678_ok : checkTreeNode 11 72 13 [2,1,0,6,10,8,7,12,5,4] [11] [] t198678 = true := by
  decide +kernel
def t198677 : CertTree := (.conflictDup 0 3 5 7)
theorem t198677_ok : checkTreeNode 11 72 13 [2,1,12,6,10,8,7,0,5,4] [11] [] t198677 = true := by
  decide +kernel
def t198676 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198676_ok : checkTreeNode 11 72 13 [2,1,0,6,10,8,7,0,5,4] [12,11] [] t198676 = true := by
  decide +kernel
def t198675 : CertTree := (.conflictDup 1 4 7 9)
theorem t198675_ok : checkTreeNode 11 72 13 [2,1,10,6,0,8,7,12,5,4] [] [] t198675 = true := by
  decide +kernel
def t198674 : CertTree := (.advance 0 3 t215642)
theorem t198674_ok : checkTreeNode 11 72 13 [2,1,10,6,12,8,7,0,5,4] [] [] t198674 = true := by
  dsimp only [t198674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215642_ok]
  decide +kernel
def t198673 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t198673_ok : checkTreeNode 11 72 13 [2,1,10,6,0,8,7,0,5,4] [12] [] t198673 = true := by
  decide +kernel
def t198672 : CertTree := (.conflictDup 5 7 7 9)
theorem t198672_ok : checkTreeNode 11 72 13 [2,1,0,6,8,10,7,12,5,4] [11] [] t198672 = true := by
  decide +kernel
def t198671 : CertTree := (.conflictDup 2 4 4 6)
theorem t198671_ok : checkTreeNode 11 72 13 [2,1,12,6,8,10,7,0,5,4] [11] [] t198671 = true := by
  decide +kernel
def t198670 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198670_ok : checkTreeNode 11 72 13 [2,1,0,6,8,10,7,0,5,4] [12,11] [] t198670 = true := by
  decide +kernel
def t198669 : CertTree := (.conflictDup 1 4 7 9)
theorem t198669_ok : checkTreeNode 11 72 13 [2,1,10,6,8,0,7,12,5,4] [] [] t198669 = true := by
  decide +kernel
def t198668 : CertTree := (.conflictDup 0 4 5 7)
theorem t198668_ok : checkTreeNode 11 72 13 [2,1,10,6,8,12,7,0,5,4] [] [] t198668 = true := by
  decide +kernel
def t198667 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198667_ok : checkTreeNode 11 72 13 [2,1,10,6,8,0,7,0,5,4] [12] [] t198667 = true := by
  decide +kernel
def t198666 : CertTree := (.conflictDup 4 6 7 9)
theorem t198666_ok : checkTreeNode 11 72 13 [2,1,0,6,10,7,8,12,5,4] [11] [] t198666 = true := by
  decide +kernel
def t198665 : CertTree := (.conflictDup 0 3 5 7)
theorem t198665_ok : checkTreeNode 11 72 13 [2,1,12,6,10,7,8,0,5,4] [11] [] t198665 = true := by
  decide +kernel
def t198664 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198664_ok : checkTreeNode 11 72 13 [2,1,0,6,10,7,8,0,5,4] [12,11] [] t198664 = true := by
  decide +kernel
def t198663 : CertTree := (.conflictDup 1 4 7 9)
theorem t198663_ok : checkTreeNode 11 72 13 [2,1,10,6,0,7,8,12,5,4] [] [] t198663 = true := by
  decide +kernel
def t198662 : CertTree := (.conflictDup 0 4 4 6)
theorem t198662_ok : checkTreeNode 11 72 13 [2,1,10,6,12,7,8,0,5,4] [] [] t198662 = true := by
  decide +kernel
def t198661 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t198661_ok : checkTreeNode 11 72 13 [2,1,10,6,0,7,8,0,5,4] [12] [] t198661 = true := by
  decide +kernel
def t198660 : CertTree := (.conflictDup 3 6 7 10)
theorem t198660_ok : checkTreeNode 11 72 13 [2,1,0,6,8,7,10,12,5,4] [11] [] t198660 = true := by
  decide +kernel
def t198659 : CertTree := (.conflictDup 0 3 4 6)
theorem t198659_ok : checkTreeNode 11 72 13 [2,1,12,6,8,7,10,0,5,4] [11] [] t198659 = true := by
  decide +kernel
def t198658 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198658_ok : checkTreeNode 11 72 13 [2,1,0,6,8,7,10,0,5,4] [12,11] [] t198658 = true := by
  decide +kernel
def t198657 : CertTree := (.conflictDup 0 5 6 10)
theorem t198657_ok : checkTreeNode 11 72 13 [2,1,12,6,7,10,8,11,5,4] [] [] t198657 = true := by
  decide +kernel
def t198656 : CertTree := (.advance 3 5 t215641)
theorem t198656_ok : checkTreeNode 11 72 13 [2,1,0,6,7,10,8,11,5,4] [12] [] t198656 = true := by
  dsimp only [t198656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215641_ok]
  decide +kernel
def t198655 : CertTree := (.conflictDup 3 6 7 10)
theorem t198655_ok : checkTreeNode 11 72 13 [2,1,0,6,7,8,10,12,5,4] [11] [] t198655 = true := by
  decide +kernel
def t198654 : CertTree := (.conflictDup 2 4 5 7)
theorem t198654_ok : checkTreeNode 11 72 13 [2,1,12,6,7,8,10,0,5,4] [11] [] t198654 = true := by
  decide +kernel
def t198653 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198653_ok : checkTreeNode 11 72 13 [2,1,0,6,7,8,10,0,5,4] [12,11] [] t198653 = true := by
  decide +kernel
def t198652 : CertTree := (.branch false t215638 [(2,t215639),(5,t215640)])
theorem t198652_ok : checkTreeNode 11 72 13 [2,1,0,9,8,0,7,5,6,4] [] [] t198652 = true := by
  dsimp only [t198652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215638_ok,t215639_ok,t215640_ok]
  decide +kernel
def t198651 : CertTree := (.branch false t215635 [(2,t215636),(4,t215637)])
theorem t198651_ok : checkTreeNode 11 72 13 [2,1,0,8,0,9,7,5,6,4] [] [] t198651 = true := by
  dsimp only [t198651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215635_ok,t215636_ok,t215637_ok]
  decide +kernel
def t198650 : CertTree := (.branch false t215632 [(2,t215633),(5,t215634)])
theorem t198650_ok : checkTreeNode 11 72 13 [2,1,0,8,9,0,7,5,6,4] [] [] t198650 = true := by
  dsimp only [t198650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215632_ok,t215633_ok,t215634_ok]
  decide +kernel
def t198649 : CertTree := (.conflictDup 3 5 6 9)
theorem t198649_ok : checkTreeNode 11 72 13 [2,1,0,8,12,7,9,5,6,4] [] [] t198649 = true := by
  decide +kernel
def t198648 : CertTree := (.conflictDup 0 3 7 10)
theorem t198648_ok : checkTreeNode 11 72 13 [2,1,12,8,0,7,9,5,6,4] [] [] t198648 = true := by
  decide +kernel
def t198647 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198647_ok : checkTreeNode 11 72 13 [2,1,0,8,0,7,9,5,6,4] [12] [] t198647 = true := by
  decide +kernel
def t198646 : CertTree := (.conflictDup 3 5 6 8)
theorem t198646_ok : checkTreeNode 11 72 13 [2,1,0,8,9,7,12,5,6,4] [] [] t198646 = true := by
  decide +kernel
def t198645 : CertTree := (.conflictDup 0 3 7 10)
theorem t198645_ok : checkTreeNode 11 72 13 [2,1,12,8,9,7,0,5,6,4] [] [] t198645 = true := by
  decide +kernel
def t198644 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t198644_ok : checkTreeNode 11 72 13 [2,1,0,8,9,7,0,5,6,4] [12] [] t198644 = true := by
  decide +kernel
def t198643 : CertTree := (.conflictDup 3 5 6 9)
theorem t198643_ok : checkTreeNode 11 72 13 [2,1,0,12,7,9,8,5,6,4] [] [] t198643 = true := by
  decide +kernel
def t198642 : CertTree := (.conflictDup 0 3 7 10)
theorem t198642_ok : checkTreeNode 11 72 13 [2,1,12,0,7,9,8,5,6,4] [] [] t198642 = true := by
  decide +kernel
def t198641 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t198641_ok : checkTreeNode 11 72 13 [2,1,0,0,7,9,8,5,6,4] [12] [] t198641 = true := by
  decide +kernel
def t198640 : CertTree := (.conflictDup 4 6 6 9)
theorem t198640_ok : checkTreeNode 11 72 13 [2,1,0,9,7,12,8,5,6,4] [] [] t198640 = true := by
  decide +kernel
def t198639 : CertTree := (.conflictDup 0 3 7 10)
theorem t198639_ok : checkTreeNode 11 72 13 [2,1,12,9,7,0,8,5,6,4] [] [] t198639 = true := by
  decide +kernel
def t198638 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198638_ok : checkTreeNode 11 72 13 [2,1,0,9,7,0,8,5,6,4] [12] [] t198638 = true := by
  decide +kernel
def t198637 : CertTree := (.conflictDup 3 5 6 9)
theorem t198637_ok : checkTreeNode 11 72 13 [2,1,0,7,12,9,8,5,6,4] [] [] t198637 = true := by
  decide +kernel
def t198636 : CertTree := (.conflictDup 0 3 7 10)
theorem t198636_ok : checkTreeNode 11 72 13 [2,1,12,7,0,9,8,5,6,4] [] [] t198636 = true := by
  decide +kernel
def t198635 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198635_ok : checkTreeNode 11 72 13 [2,1,0,7,0,9,8,5,6,4] [12] [] t198635 = true := by
  decide +kernel
def t198634 : CertTree := (.advance 6 8 t215631)
theorem t198634_ok : checkTreeNode 11 72 13 [2,1,0,7,9,12,8,5,6,4] [] [] t198634 = true := by
  dsimp only [t198634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215631_ok]
  decide +kernel
def t198633 : CertTree := (.conflictDup 0 3 7 10)
theorem t198633_ok : checkTreeNode 11 72 13 [2,1,12,7,9,0,8,5,6,4] [] [] t198633 = true := by
  decide +kernel
def t198632 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198632_ok : checkTreeNode 11 72 13 [2,1,0,7,9,0,8,5,6,4] [12] [] t198632 = true := by
  decide +kernel
def t198631 : CertTree := (.conflictDup 4 6 6 9)
theorem t198631_ok : checkTreeNode 11 72 13 [2,1,0,7,12,8,9,5,6,4] [] [] t198631 = true := by
  decide +kernel
def t198630 : CertTree := (.conflictDup 0 3 7 10)
theorem t198630_ok : checkTreeNode 11 72 13 [2,1,12,7,0,8,9,5,6,4] [] [] t198630 = true := by
  decide +kernel
def t198629 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198629_ok : checkTreeNode 11 72 13 [2,1,0,7,0,8,9,5,6,4] [12] [] t198629 = true := by
  decide +kernel
def t198628 : CertTree := (.conflictDup 4 6 6 8)
theorem t198628_ok : checkTreeNode 11 72 13 [2,1,0,7,9,8,12,5,6,4] [] [] t198628 = true := by
  decide +kernel
def t198627 : CertTree := (.conflictDup 0 3 7 10)
theorem t198627_ok : checkTreeNode 11 72 13 [2,1,12,7,9,8,0,5,6,4] [] [] t198627 = true := by
  decide +kernel
def t198626 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t198626_ok : checkTreeNode 11 72 13 [2,1,0,7,9,8,0,5,6,4] [12] [] t198626 = true := by
  decide +kernel
def t198625 : CertTree := (.conflictDup 0 3 7 9)
theorem t198625_ok : checkTreeNode 11 72 13 [2,1,12,8,9,7,6,5,10,4] [] [] t198625 = true := by
  decide +kernel
def t198624 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198624_ok : checkTreeNode 11 72 13 [2,1,0,8,9,7,6,5,10,4] [12] [] t198624 = true := by
  decide +kernel
def t198623 : CertTree := (.branch false t215628 [(3,t215629),(8,t215630)])
theorem t198623_ok : checkTreeNode 11 72 13 [2,1,9,0,7,8,6,5,0,4] [] [] t198623 = true := by
  dsimp only [t198623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215628_ok,t215629_ok,t215630_ok]
  decide +kernel
def t198622 : CertTree := (.conflictDup 1 3 8 10)
theorem t198622_ok : checkTreeNode 11 72 13 [2,1,12,8,7,10,6,5,9,4] [] [] t198622 = true := by
  decide +kernel
def t198621 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198621_ok : checkTreeNode 11 72 13 [2,1,0,8,7,10,6,5,9,4] [12] [] t198621 = true := by
  decide +kernel
def t171183 : CertTree := (.advance 7 9 t198682)
theorem t171183_ok : checkTreeNode 11 72 12 [2,1,0,6,11,10,8,7,5,4] [] [] t171183 = true := by
  dsimp only [t171183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198682_ok]
  decide +kernel
def t171182 : CertTree := (.conflictDup 1 3 7 9)
theorem t171182_ok : checkTreeNode 11 72 12 [2,1,11,6,0,10,8,7,5,4] [] [] t171182 = true := by
  decide +kernel
def t171181 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171181_ok : checkTreeNode 11 72 12 [2,1,0,6,0,10,8,7,5,4] [11] [] t171181 = true := by
  decide +kernel
def t171180 : CertTree := (.conflictDup 3 5 6 8)
theorem t171180_ok : checkTreeNode 11 72 12 [2,1,0,6,11,8,10,7,5,4] [] [] t171180 = true := by
  decide +kernel
def t171179 : CertTree := (.conflictDup 1 3 7 9)
theorem t171179_ok : checkTreeNode 11 72 12 [2,1,11,6,0,8,10,7,5,4] [] [] t171179 = true := by
  decide +kernel
def t171178 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t171178_ok : checkTreeNode 11 72 12 [2,1,0,6,0,8,10,7,5,4] [11] [] t171178 = true := by
  decide +kernel
def t171177 : CertTree := (.advance 7 9 t198681)
theorem t171177_ok : checkTreeNode 11 72 12 [2,1,0,6,8,11,10,7,5,4] [] [] t171177 = true := by
  dsimp only [t171177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198681_ok]
  decide +kernel
def t171176 : CertTree := (.conflictDup 1 3 7 9)
theorem t171176_ok : checkTreeNode 11 72 12 [2,1,11,6,8,0,10,7,5,4] [] [] t171176 = true := by
  decide +kernel
def t171175 : CertTree := (.dual 8 [(1,p 0x44731431882c518820c2)] [])
theorem t171175_ok : checkTreeNode 11 72 12 [2,1,0,6,8,0,10,7,5,4] [11] [] t171175 = true := by
  decide +kernel
def t171174 : CertTree := (.conflictDup 4 6 6 8)
theorem t171174_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,11,7,5,4] [] [] t171174 = true := by
  decide +kernel
def t171173 : CertTree := (.conflictDup 1 3 7 9)
theorem t171173_ok : checkTreeNode 11 72 12 [2,1,11,6,8,10,0,7,5,4] [] [] t171173 = true := by
  decide +kernel
def t171172 : CertTree := (.dual 10000 [(3333,p 0x41ce1c318818c2),(3334,p 0x39ce)] [])
theorem t171172_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,0,7,5,4] [11] [] t171172 = true := by
  decide +kernel
def t171171 : CertTree := (.branch false t198679 [(2,t198680)])
theorem t171171_ok : checkTreeNode 11 72 12 [2,1,0,6,10,11,7,8,5,4] [] [] t171171 = true := by
  dsimp only [t171171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198679_ok,t198680_ok]
  decide +kernel
def t171170 : CertTree := (.conflictDup 2 4 7 10)
theorem t171170_ok : checkTreeNode 11 72 12 [2,1,11,6,10,0,7,8,5,4] [] [] t171170 = true := by
  decide +kernel
def t171169 : CertTree := (.dual 8 [(1,p 0x44731431882c518820c2)] [])
theorem t171169_ok : checkTreeNode 11 72 12 [2,1,0,6,10,0,7,8,5,4] [11] [] t171169 = true := by
  decide +kernel
def t171168 : CertTree := (.conflictDup 3 5 7 9)
theorem t171168_ok : checkTreeNode 11 72 12 [2,1,0,6,10,8,7,11,5,4] [] [] t171168 = true := by
  decide +kernel
def t171167 : CertTree := (.conflictDup 1 4 4 6)
theorem t171167_ok : checkTreeNode 11 72 12 [2,1,11,6,10,8,7,0,5,4] [] [] t171167 = true := by
  decide +kernel
def t171166 : CertTree := (.branch false t198676 [(2,t198677),(7,t198678)])
theorem t171166_ok : checkTreeNode 11 72 12 [2,1,0,6,10,8,7,0,5,4] [11] [] t171166 = true := by
  dsimp only [t171166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198676_ok,t198677_ok,t198678_ok]
  decide +kernel
def t171165 : CertTree := (.branch false t198673 [(4,t198674),(7,t198675)])
theorem t171165_ok : checkTreeNode 11 72 12 [2,1,10,6,0,8,7,0,5,4] [] [] t171165 = true := by
  dsimp only [t171165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198673_ok,t198674_ok,t198675_ok]
  decide +kernel
def t171164 : CertTree := (.conflictDup 4 6 7 10)
theorem t171164_ok : checkTreeNode 11 72 12 [2,1,0,6,8,11,7,10,5,4] [] [] t171164 = true := by
  decide +kernel
def t171163 : CertTree := (.conflictDup 1 5 6 10)
theorem t171163_ok : checkTreeNode 11 72 12 [2,1,11,6,8,0,7,10,5,4] [] [] t171163 = true := by
  decide +kernel
def t171162 : CertTree := (.dual 8 [(1,p 0x44731431882c518820c2)] [])
theorem t171162_ok : checkTreeNode 11 72 12 [2,1,0,6,8,0,7,10,5,4] [11] [] t171162 = true := by
  decide +kernel
def t171161 : CertTree := (.conflictDup 4 6 6 8)
theorem t171161_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,7,11,5,4] [] [] t171161 = true := by
  decide +kernel
def t171160 : CertTree := (.conflictDup 2 4 5 7)
theorem t171160_ok : checkTreeNode 11 72 12 [2,1,11,6,8,10,7,0,5,4] [] [] t171160 = true := by
  decide +kernel
def t171159 : CertTree := (.branch false t198670 [(2,t198671),(7,t198672)])
theorem t171159_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,7,0,5,4] [11] [] t171159 = true := by
  dsimp only [t171159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198670_ok,t198671_ok,t198672_ok]
  decide +kernel
def t171158 : CertTree := (.branch false t198667 [(5,t198668),(7,t198669)])
theorem t171158_ok : checkTreeNode 11 72 12 [2,1,10,6,8,0,7,0,5,4] [] [] t171158 = true := by
  dsimp only [t171158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198667_ok,t198668_ok,t198669_ok]
  decide +kernel
def t171157 : CertTree := (.conflictDup 3 5 7 9)
theorem t171157_ok : checkTreeNode 11 72 12 [2,1,0,6,10,7,8,11,5,4] [] [] t171157 = true := by
  decide +kernel
def t171156 : CertTree := (.conflictDup 2 4 4 6)
theorem t171156_ok : checkTreeNode 11 72 12 [2,1,11,6,10,7,8,0,5,4] [] [] t171156 = true := by
  decide +kernel
def t171155 : CertTree := (.branch false t198664 [(2,t198665),(7,t198666)])
theorem t171155_ok : checkTreeNode 11 72 12 [2,1,0,6,10,7,8,0,5,4] [11] [] t171155 = true := by
  dsimp only [t171155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198664_ok,t198665_ok,t198666_ok]
  decide +kernel
def t171154 : CertTree := (.branch false t198661 [(4,t198662),(7,t198663)])
theorem t171154_ok : checkTreeNode 11 72 12 [2,1,10,6,0,7,8,0,5,4] [] [] t171154 = true := by
  dsimp only [t171154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198661_ok,t198662_ok,t198663_ok]
  decide +kernel
def t171153 : CertTree := (.conflictDup 3 6 6 8)
theorem t171153_ok : checkTreeNode 11 72 12 [2,1,0,6,8,7,10,11,5,4] [] [] t171153 = true := by
  decide +kernel
def t171152 : CertTree := (.conflictDup 2 4 5 7)
theorem t171152_ok : checkTreeNode 11 72 12 [2,1,11,6,8,7,10,0,5,4] [] [] t171152 = true := by
  decide +kernel
def t171151 : CertTree := (.branch false t198658 [(2,t198659),(7,t198660)])
theorem t171151_ok : checkTreeNode 11 72 12 [2,1,0,6,8,7,10,0,5,4] [11] [] t171151 = true := by
  dsimp only [t171151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198658_ok,t198659_ok,t198660_ok]
  decide +kernel
def t171150 : CertTree := (.conflictDup 5 7 7 10)
theorem t171150_ok : checkTreeNode 11 72 12 [2,1,0,6,7,11,8,10,5,4] [] [] t171150 = true := by
  decide +kernel
def t171149 : CertTree := (.conflictDup 0 5 6 10)
theorem t171149_ok : checkTreeNode 11 72 12 [2,1,11,6,7,0,8,10,5,4] [] [] t171149 = true := by
  decide +kernel
def t171148 : CertTree := (.dual 8 [(1,p 0x44731431882c518820c2)] [])
theorem t171148_ok : checkTreeNode 11 72 12 [2,1,0,6,7,0,8,10,5,4] [11] [] t171148 = true := by
  decide +kernel
def t171147 : CertTree := (.branch false t198656 [(2,t198657)])
theorem t171147_ok : checkTreeNode 11 72 12 [2,1,0,6,7,10,8,11,5,4] [] [] t171147 = true := by
  dsimp only [t171147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198656_ok,t198657_ok]
  decide +kernel
def t171146 : CertTree := (.conflictDup 1 4 5 7)
theorem t171146_ok : checkTreeNode 11 72 12 [2,1,11,6,7,10,8,0,5,4] [] [] t171146 = true := by
  decide +kernel
def t171145 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2)] [])
theorem t171145_ok : checkTreeNode 11 72 12 [2,1,0,6,7,10,8,0,5,4] [11] [] t171145 = true := by
  decide +kernel
def t171144 : CertTree := (.conflictDup 3 6 6 8)
theorem t171144_ok : checkTreeNode 11 72 12 [2,1,0,6,7,8,10,11,5,4] [] [] t171144 = true := by
  decide +kernel
def t171143 : CertTree := (.conflictDup 1 4 5 7)
theorem t171143_ok : checkTreeNode 11 72 12 [2,1,11,6,7,8,10,0,5,4] [] [] t171143 = true := by
  decide +kernel
def t171142 : CertTree := (.branch false t198653 [(2,t198654),(7,t198655)])
theorem t171142_ok : checkTreeNode 11 72 12 [2,1,0,6,7,8,10,0,5,4] [11] [] t171142 = true := by
  dsimp only [t171142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198653_ok,t198654_ok,t198655_ok]
  decide +kernel
def t171141 : CertTree := (.advance 6 8 t198652)
theorem t171141_ok : checkTreeNode 11 72 12 [2,1,0,9,8,0,7,5,6,4] [] [] t171141 = true := by
  dsimp only [t171141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198652_ok]
  decide +kernel
def t171140 : CertTree := (.advance 6 8 t198651)
theorem t171140_ok : checkTreeNode 11 72 12 [2,1,0,8,0,9,7,5,6,4] [] [] t171140 = true := by
  dsimp only [t171140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198651_ok]
  decide +kernel
def t171139 : CertTree := (.advance 6 8 t198650)
theorem t171139_ok : checkTreeNode 11 72 12 [2,1,0,8,9,0,7,5,6,4] [] [] t171139 = true := by
  dsimp only [t171139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198650_ok]
  decide +kernel
def t171138 : CertTree := (.branch false t198647 [(2,t198648),(4,t198649)])
theorem t171138_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,9,5,6,4] [] [] t171138 = true := by
  dsimp only [t171138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198647_ok,t198648_ok,t198649_ok]
  decide +kernel
def t171137 : CertTree := (.branch false t198644 [(2,t198645),(6,t198646)])
theorem t171137_ok : checkTreeNode 11 72 12 [2,1,0,8,9,7,0,5,6,4] [] [] t171137 = true := by
  dsimp only [t171137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198644_ok,t198645_ok,t198646_ok]
  decide +kernel
def t171136 : CertTree := (.branch false t198641 [(2,t198642),(3,t198643)])
theorem t171136_ok : checkTreeNode 11 72 12 [2,1,0,0,7,9,8,5,6,4] [] [] t171136 = true := by
  dsimp only [t171136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198641_ok,t198642_ok,t198643_ok]
  decide +kernel
def t171135 : CertTree := (.branch false t198638 [(2,t198639),(5,t198640)])
theorem t171135_ok : checkTreeNode 11 72 12 [2,1,0,9,7,0,8,5,6,4] [] [] t171135 = true := by
  dsimp only [t171135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198638_ok,t198639_ok,t198640_ok]
  decide +kernel
def t171134 : CertTree := (.branch false t198635 [(2,t198636),(4,t198637)])
theorem t171134_ok : checkTreeNode 11 72 12 [2,1,0,7,0,9,8,5,6,4] [] [] t171134 = true := by
  dsimp only [t171134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198635_ok,t198636_ok,t198637_ok]
  decide +kernel
def t171133 : CertTree := (.branch false t198632 [(2,t198633),(5,t198634)])
theorem t171133_ok : checkTreeNode 11 72 12 [2,1,0,7,9,0,8,5,6,4] [] [] t171133 = true := by
  dsimp only [t171133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198632_ok,t198633_ok,t198634_ok]
  decide +kernel
def t171132 : CertTree := (.branch false t198629 [(2,t198630),(4,t198631)])
theorem t171132_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,9,5,6,4] [] [] t171132 = true := by
  dsimp only [t171132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198629_ok,t198630_ok,t198631_ok]
  decide +kernel
def t171131 : CertTree := (.branch false t198626 [(2,t198627),(6,t198628)])
theorem t171131_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,0,5,6,4] [] [] t171131 = true := by
  dsimp only [t171131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198626_ok,t198627_ok,t198628_ok]
  decide +kernel
def t171130 : CertTree := (.branch false t198624 [(2,t198625)])
theorem t171130_ok : checkTreeNode 11 72 12 [2,1,0,8,9,7,6,5,10,4] [] [] t171130 = true := by
  dsimp only [t171130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198624_ok,t198625_ok]
  decide +kernel
def t171129 : CertTree := (.advance 0 3 t198623)
theorem t171129_ok : checkTreeNode 11 72 12 [2,1,9,0,7,8,6,5,0,4] [] [] t171129 = true := by
  dsimp only [t171129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198623_ok]
  decide +kernel
def t171128 : CertTree := (.branch false t198621 [(2,t198622)])
theorem t171128_ok : checkTreeNode 11 72 12 [2,1,0,8,7,10,6,5,9,4] [] [] t171128 = true := by
  dsimp only [t171128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198621_ok,t198622_ok]
  decide +kernel
def t135548 : CertTree := (.branch false t171181 [(2,t171182),(4,t171183)])
theorem t135548_ok : checkTreeNode 11 72 11 [2,1,0,6,0,10,8,7,5,4] [] [] t135548 = true := by
  dsimp only [t135548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171181_ok,t171182_ok,t171183_ok]
  decide +kernel
def t135547 : CertTree := (.conflictDup 3 5 7 10)
theorem t135547_ok : checkTreeNode 11 72 11 [2,1,0,6,10,0,8,7,5,4] [] [] t135547 = true := by
  decide +kernel
def t135546 : CertTree := (.conflictDup 2 4 7 10)
theorem t135546_ok : checkTreeNode 11 72 11 [2,1,10,6,0,0,8,7,5,4] [] [] t135546 = true := by
  decide +kernel
def t135545 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135545_ok : checkTreeNode 11 72 11 [2,1,0,6,0,0,8,7,5,4] [10] [] t135545 = true := by
  decide +kernel
def t135544 : CertTree := (.branch false t171178 [(2,t171179),(4,t171180)])
theorem t135544_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,10,7,5,4] [] [] t135544 = true := by
  dsimp only [t135544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171178_ok,t171179_ok,t171180_ok]
  decide +kernel
def t135543 : CertTree := (.conflictDup 3 5 7 10)
theorem t135543_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,0,7,5,4] [] [] t135543 = true := by
  decide +kernel
def t135542 : CertTree := (.conflictDup 2 4 7 10)
theorem t135542_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,0,7,5,4] [] [] t135542 = true := by
  decide +kernel
def t135541 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t135541_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,0,7,5,4] [10] [] t135541 = true := by
  decide +kernel
def t135540 : CertTree := (.branch false t171175 [(2,t171176),(5,t171177)])
theorem t135540_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,10,7,5,4] [] [] t135540 = true := by
  dsimp only [t135540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171175_ok,t171176_ok,t171177_ok]
  decide +kernel
def t135539 : CertTree := (.branch false t171172 [(2,t171173),(6,t171174)])
theorem t135539_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,0,7,5,4] [] [] t135539 = true := by
  dsimp only [t135539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171172_ok,t171173_ok,t171174_ok]
  decide +kernel
def t135538 : CertTree := (.conflictDup 2 4 7 10)
theorem t135538_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,0,7,5,4] [] [] t135538 = true := by
  decide +kernel
def t135537 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t135537_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,0,7,5,4] [10] [] t135537 = true := by
  decide +kernel
def t135536 : CertTree := (.conflictDup 5 7 7 10)
theorem t135536_ok : checkTreeNode 11 72 11 [2,1,0,6,0,10,7,8,5,4] [] [] t135536 = true := by
  decide +kernel
def t135535 : CertTree := (.branch false t171169 [(2,t171170),(5,t171171)])
theorem t135535_ok : checkTreeNode 11 72 11 [2,1,0,6,10,0,7,8,5,4] [] [] t135535 = true := by
  dsimp only [t135535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171169_ok,t171170_ok,t171171_ok]
  decide +kernel
def t135534 : CertTree := (.conflictDup 1 4 7 10)
theorem t135534_ok : checkTreeNode 11 72 11 [2,1,10,6,0,0,7,8,5,4] [] [] t135534 = true := by
  decide +kernel
def t135533 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135533_ok : checkTreeNode 11 72 11 [2,1,0,6,0,0,7,8,5,4] [10] [] t135533 = true := by
  decide +kernel
def t135532 : CertTree := (.conflictDup 5 7 7 9)
theorem t135532_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,7,10,5,4] [] [] t135532 = true := by
  decide +kernel
def t135531 : CertTree := (.branch false t171166 [(2,t171167),(7,t171168)])
theorem t135531_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,7,0,5,4] [] [] t135531 = true := by
  dsimp only [t135531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171166_ok,t171167_ok,t171168_ok]
  decide +kernel
def t135530 : CertTree := (.advance 1 3 t171165)
theorem t135530_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,7,0,5,4] [] [] t135530 = true := by
  dsimp only [t135530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171165_ok]
  decide +kernel
def t135529 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t135529_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,7,0,5,4] [10] [] t135529 = true := by
  decide +kernel
def t135528 : CertTree := (.branch false t171162 [(2,t171163),(5,t171164)])
theorem t135528_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,7,10,5,4] [] [] t135528 = true := by
  dsimp only [t135528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171162_ok,t171163_ok,t171164_ok]
  decide +kernel
def t135527 : CertTree := (.branch false t171159 [(2,t171160),(7,t171161)])
theorem t135527_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,7,0,5,4] [] [] t135527 = true := by
  dsimp only [t135527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171159_ok,t171160_ok,t171161_ok]
  decide +kernel
def t135526 : CertTree := (.advance 1 3 t171158)
theorem t135526_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,7,0,5,4] [] [] t135526 = true := by
  dsimp only [t135526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171158_ok]
  decide +kernel
def t135525 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t135525_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,7,0,5,4] [10] [] t135525 = true := by
  decide +kernel
def t135524 : CertTree := (.conflictDup 5 7 7 10)
theorem t135524_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,10,8,5,4] [] [] t135524 = true := by
  decide +kernel
def t135523 : CertTree := (.conflictDup 4 6 7 10)
theorem t135523_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,0,8,5,4] [] [] t135523 = true := by
  decide +kernel
def t135522 : CertTree := (.conflictDup 1 4 7 10)
theorem t135522_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,0,8,5,4] [] [] t135522 = true := by
  decide +kernel
def t135521 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t135521_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,0,8,5,4] [10] [] t135521 = true := by
  decide +kernel
def t135520 : CertTree := (.conflictDup 5 7 7 9)
theorem t135520_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,8,10,5,4] [] [] t135520 = true := by
  decide +kernel
def t135519 : CertTree := (.branch false t171155 [(2,t171156),(7,t171157)])
theorem t135519_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,8,0,5,4] [] [] t135519 = true := by
  dsimp only [t135519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171155_ok,t171156_ok,t171157_ok]
  decide +kernel
def t135518 : CertTree := (.advance 1 3 t171154)
theorem t135518_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,8,0,5,4] [] [] t135518 = true := by
  dsimp only [t135518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171154_ok]
  decide +kernel
def t135517 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t135517_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,8,0,5,4] [10] [] t135517 = true := by
  decide +kernel
def t135516 : CertTree := (.conflictDup 4 6 7 9)
theorem t135516_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,0,10,5,4] [] [] t135516 = true := by
  decide +kernel
def t135515 : CertTree := (.branch false t171151 [(2,t171152),(7,t171153)])
theorem t135515_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,10,0,5,4] [] [] t135515 = true := by
  dsimp only [t135515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171151_ok,t171152_ok,t171153_ok]
  decide +kernel
def t135514 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t135514_ok : checkTreeNode 11 72 11 [2,1,10,6,8,7,0,0,5,4] [] [] t135514 = true := by
  decide +kernel
def t135513 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t135513_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,0,0,5,4] [10] [] t135513 = true := by
  decide +kernel
def t135512 : CertTree := (.branch false t171148 [(2,t171149),(5,t171150)])
theorem t135512_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,8,10,5,4] [] [] t135512 = true := by
  dsimp only [t135512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171148_ok,t171149_ok,t171150_ok]
  decide +kernel
def t135511 : CertTree := (.branch false t171145 [(2,t171146),(7,t171147)])
theorem t135511_ok : checkTreeNode 11 72 11 [2,1,0,6,7,10,8,0,5,4] [] [] t135511 = true := by
  dsimp only [t135511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171145_ok,t171146_ok,t171147_ok]
  decide +kernel
def t135510 : CertTree := (.conflictDup 0 3 3 5)
theorem t135510_ok : checkTreeNode 11 72 11 [2,1,10,6,7,0,8,0,5,4] [] [] t135510 = true := by
  decide +kernel
def t135509 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t135509_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,8,0,5,4] [10] [] t135509 = true := by
  decide +kernel
def t135508 : CertTree := (.conflictDup 4 6 7 9)
theorem t135508_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,0,10,5,4] [] [] t135508 = true := by
  decide +kernel
def t135507 : CertTree := (.branch false t171142 [(2,t171143),(7,t171144)])
theorem t135507_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,10,0,5,4] [] [] t135507 = true := by
  dsimp only [t135507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171142_ok,t171143_ok,t171144_ok]
  decide +kernel
def t135506 : CertTree := (.conflictDup 0 3 3 5)
theorem t135506_ok : checkTreeNode 11 72 11 [2,1,10,6,7,8,0,0,5,4] [] [] t135506 = true := by
  decide +kernel
def t135505 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t135505_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,0,0,5,4] [10] [] t135505 = true := by
  decide +kernel
def t135504 : CertTree := (.advance 7 9 t171141)
theorem t135504_ok : checkTreeNode 11 72 11 [2,1,0,9,8,0,7,5,6,4] [] [] t135504 = true := by
  dsimp only [t135504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171141_ok]
  decide +kernel
def t135503 : CertTree := (.advance 7 9 t171140)
theorem t135503_ok : checkTreeNode 11 72 11 [2,1,0,8,0,9,7,5,6,4] [] [] t135503 = true := by
  dsimp only [t135503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171140_ok]
  decide +kernel
def t135502 : CertTree := (.advance 7 9 t171139)
theorem t135502_ok : checkTreeNode 11 72 11 [2,1,0,8,9,0,7,5,6,4] [] [] t135502 = true := by
  dsimp only [t135502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171139_ok]
  decide +kernel
def t135501 : CertTree := (.advance 7 9 t171138)
theorem t135501_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,9,5,6,4] [] [] t135501 = true := by
  dsimp only [t135501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171138_ok]
  decide +kernel
def t135500 : CertTree := (.advance 7 9 t171137)
theorem t135500_ok : checkTreeNode 11 72 11 [2,1,0,8,9,7,0,5,6,4] [] [] t135500 = true := by
  dsimp only [t135500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171137_ok]
  decide +kernel
def t135499 : CertTree := (.advance 7 9 t171136)
theorem t135499_ok : checkTreeNode 11 72 11 [2,1,0,0,7,9,8,5,6,4] [] [] t135499 = true := by
  dsimp only [t135499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171136_ok]
  decide +kernel
def t135498 : CertTree := (.advance 7 9 t171135)
theorem t135498_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,8,5,6,4] [] [] t135498 = true := by
  dsimp only [t135498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171135_ok]
  decide +kernel
def t135497 : CertTree := (.advance 7 9 t171134)
theorem t135497_ok : checkTreeNode 11 72 11 [2,1,0,7,0,9,8,5,6,4] [] [] t135497 = true := by
  dsimp only [t135497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171134_ok]
  decide +kernel
def t135496 : CertTree := (.advance 7 9 t171133)
theorem t135496_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,8,5,6,4] [] [] t135496 = true := by
  dsimp only [t135496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171133_ok]
  decide +kernel
def t135495 : CertTree := (.advance 7 9 t171132)
theorem t135495_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,9,5,6,4] [] [] t135495 = true := by
  dsimp only [t135495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171132_ok]
  decide +kernel
def t135494 : CertTree := (.advance 7 9 t171131)
theorem t135494_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,0,5,6,4] [] [] t135494 = true := by
  dsimp only [t135494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171131_ok]
  decide +kernel
def t135493 : CertTree := (.conflictDup 4 6 7 9)
theorem t135493_ok : checkTreeNode 11 72 11 [2,1,0,9,8,7,6,5,10,4] [] [] t135493 = true := by
  decide +kernel
def t135492 : CertTree := (.conflictDup 1 3 6 8)
theorem t135492_ok : checkTreeNode 11 72 11 [2,1,10,9,8,7,6,5,0,4] [] [] t135492 = true := by
  decide +kernel
def t135491 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135491_ok : checkTreeNode 11 72 11 [2,1,0,9,8,7,6,5,0,4] [10] [] t135491 = true := by
  decide +kernel
def t135490 : CertTree := (.advance 6 8 t171130)
theorem t135490_ok : checkTreeNode 11 72 11 [2,1,0,8,9,7,6,5,10,4] [] [] t135490 = true := by
  dsimp only [t135490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171130_ok]
  decide +kernel
def t135489 : CertTree := (.conflictDup 1 3 6 8)
theorem t135489_ok : checkTreeNode 11 72 11 [2,1,10,8,9,7,6,5,0,4] [] [] t135489 = true := by
  decide +kernel
def t135488 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135488_ok : checkTreeNode 11 72 11 [2,1,0,8,9,7,6,5,0,4] [10] [] t135488 = true := by
  decide +kernel
def t135487 : CertTree := (.conflictDup 3 5 7 10)
theorem t135487_ok : checkTreeNode 11 72 11 [2,1,0,10,7,9,6,5,8,4] [] [] t135487 = true := by
  decide +kernel
def t135486 : CertTree := (.conflictDup 0 3 7 9)
theorem t135486_ok : checkTreeNode 11 72 11 [2,1,10,0,7,9,6,5,8,4] [] [] t135486 = true := by
  decide +kernel
def t135485 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135485_ok : checkTreeNode 11 72 11 [2,1,0,0,7,9,6,5,8,4] [10] [] t135485 = true := by
  decide +kernel
def t135484 : CertTree := (.conflictDup 4 6 7 10)
theorem t135484_ok : checkTreeNode 11 72 11 [2,1,0,9,7,10,6,5,8,4] [] [] t135484 = true := by
  decide +kernel
def t135483 : CertTree := (.conflictDup 0 3 7 9)
theorem t135483_ok : checkTreeNode 11 72 11 [2,1,10,9,7,0,6,5,8,4] [] [] t135483 = true := by
  decide +kernel
def t135482 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135482_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,6,5,8,4] [10] [] t135482 = true := by
  decide +kernel
def t135481 : CertTree := (.conflictDup 5 7 8 10)
theorem t135481_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,6,5,10,4] [] [] t135481 = true := by
  decide +kernel
def t135480 : CertTree := (.conflictDup 1 3 6 8)
theorem t135480_ok : checkTreeNode 11 72 11 [2,1,10,9,7,8,6,5,0,4] [] [] t135480 = true := by
  decide +kernel
def t135479 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135479_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,6,5,0,4] [10] [] t135479 = true := by
  decide +kernel
def t135478 : CertTree := (.advance 6 8 t171129)
theorem t135478_ok : checkTreeNode 11 72 11 [2,1,9,0,7,8,6,5,0,4] [] [] t135478 = true := by
  dsimp only [t135478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171129_ok]
  decide +kernel
def t135477 : CertTree := (.advance 6 8 t171128)
theorem t135477_ok : checkTreeNode 11 72 11 [2,1,0,8,7,10,6,5,9,4] [] [] t135477 = true := by
  dsimp only [t135477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171128_ok]
  decide +kernel
def t135476 : CertTree := (.conflictDup 0 3 8 10)
theorem t135476_ok : checkTreeNode 11 72 11 [2,1,10,8,7,0,6,5,9,4] [] [] t135476 = true := by
  decide +kernel
def t135475 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135475_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,6,5,9,4] [10] [] t135475 = true := by
  decide +kernel
def t135474 : CertTree := (.conflictDup 3 5 7 10)
theorem t135474_ok : checkTreeNode 11 72 11 [2,1,0,7,10,9,6,5,8,4] [] [] t135474 = true := by
  decide +kernel
def t135473 : CertTree := (.conflictDup 2 4 7 10)
theorem t135473_ok : checkTreeNode 11 72 11 [2,1,10,7,0,9,6,5,8,4] [] [] t135473 = true := by
  decide +kernel
def t135472 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135472_ok : checkTreeNode 11 72 11 [2,1,0,7,0,9,6,5,8,4] [10] [] t135472 = true := by
  decide +kernel
def t135471 : CertTree := (.conflictDup 4 6 6 9)
theorem t135471_ok : checkTreeNode 11 72 11 [2,1,0,7,9,10,6,5,8,4] [] [] t135471 = true := by
  decide +kernel
def t135470 : CertTree := (.conflictDup 2 4 7 10)
theorem t135470_ok : checkTreeNode 11 72 11 [2,1,10,7,9,0,6,5,8,4] [] [] t135470 = true := by
  decide +kernel
def t135469 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135469_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,6,5,8,4] [10] [] t135469 = true := by
  decide +kernel
def t135468 : CertTree := (.conflictDup 5 7 8 10)
theorem t135468_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,6,5,10,4] [] [] t135468 = true := by
  decide +kernel
def t135467 : CertTree := (.conflictDup 1 3 6 8)
theorem t135467_ok : checkTreeNode 11 72 11 [2,1,10,7,9,8,6,5,0,4] [] [] t135467 = true := by
  decide +kernel
def t135466 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135466_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,6,5,0,4] [10] [] t135466 = true := by
  decide +kernel
def t135465 : CertTree := (.conflictDup 4 6 7 10)
theorem t135465_ok : checkTreeNode 11 72 11 [2,1,0,7,8,10,6,5,9,4] [] [] t135465 = true := by
  decide +kernel
def t135464 : CertTree := (.conflictDup 0 3 8 10)
theorem t135464_ok : checkTreeNode 11 72 11 [2,1,10,7,8,0,6,5,9,4] [] [] t135464 = true := by
  decide +kernel
def t135463 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135463_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,6,5,9,4] [10] [] t135463 = true := by
  decide +kernel
def t96713 : CertTree := (.branch false t135545 [(2,t135546),(4,t135547),(5,t135548)])
theorem t96713_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,8,7,5,4] [] [] t96713 = true := by
  dsimp only [t96713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135545_ok,t135546_ok,t135547_ok,t135548_ok]
  decide +kernel
def t96712 : CertTree := (.branch false t135541 [(2,t135542),(4,t135543),(6,t135544)])
theorem t96712_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,0,7,5,4] [] [] t96712 = true := by
  dsimp only [t96712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135541_ok,t135542_ok,t135543_ok,t135544_ok]
  decide +kernel
def t96711 : CertTree := (.branch false t135537 [(2,t135538),(5,t135539),(6,t135540)])
theorem t96711_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,0,7,5,4] [] [] t96711 = true := by
  dsimp only [t96711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135537_ok,t135538_ok,t135539_ok,t135540_ok]
  decide +kernel
def t96710 : CertTree := (.branch false t135533 [(2,t135534),(4,t135535),(5,t135536)])
theorem t96710_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,7,8,5,4] [] [] t96710 = true := by
  dsimp only [t96710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135533_ok,t135534_ok,t135535_ok,t135536_ok]
  decide +kernel
def t96709 : CertTree := (.branch false t135529 [(2,t135530),(4,t135531),(7,t135532)])
theorem t96709_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,7,0,5,4] [] [] t96709 = true := by
  dsimp only [t96709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135529_ok,t135530_ok,t135531_ok,t135532_ok]
  decide +kernel
def t96708 : CertTree := (.branch false t135525 [(2,t135526),(5,t135527),(7,t135528)])
theorem t96708_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,7,0,5,4] [] [] t96708 = true := by
  dsimp only [t96708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135525_ok,t135526_ok,t135527_ok,t135528_ok]
  decide +kernel
def t96707 : CertTree := (.branch false t135521 [(2,t135522),(4,t135523),(6,t135524)])
theorem t96707_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,0,8,5,4] [] [] t96707 = true := by
  dsimp only [t96707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135521_ok,t135522_ok,t135523_ok,t135524_ok]
  decide +kernel
def t96706 : CertTree := (.branch false t135517 [(2,t135518),(4,t135519),(7,t135520)])
theorem t96706_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,8,0,5,4] [] [] t96706 = true := by
  dsimp only [t96706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135517_ok,t135518_ok,t135519_ok,t135520_ok]
  decide +kernel
def t96705 : CertTree := (.branch false t135513 [(2,t135514),(6,t135515),(7,t135516)])
theorem t96705_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,0,0,5,4] [] [] t96705 = true := by
  dsimp only [t96705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135513_ok,t135514_ok,t135515_ok,t135516_ok]
  decide +kernel
def t96704 : CertTree := (.branch false t135509 [(2,t135510),(5,t135511),(7,t135512)])
theorem t96704_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,8,0,5,4] [] [] t96704 = true := by
  dsimp only [t96704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135509_ok,t135510_ok,t135511_ok,t135512_ok]
  decide +kernel
def t96703 : CertTree := (.branch false t135505 [(2,t135506),(6,t135507),(7,t135508)])
theorem t96703_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,0,0,5,4] [] [] t96703 = true := by
  dsimp only [t96703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135505_ok,t135506_ok,t135507_ok,t135508_ok]
  decide +kernel
def t96702 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t96702_ok : checkTreeNode 11 72 10 [2,1,0,0,8,9,7,5,6,4] [] [] t96702 = true := by
  decide +kernel
def t96701 : CertTree := (.advance 8 10 t135504)
theorem t96701_ok : checkTreeNode 11 72 10 [2,1,0,9,8,0,7,5,6,4] [] [] t96701 = true := by
  dsimp only [t96701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135504_ok]
  decide +kernel
def t96700 : CertTree := (.conflictDup 1 3 8 10)
theorem t96700_ok : checkTreeNode 11 72 10 [2,1,9,0,8,0,7,5,6,4] [] [] t96700 = true := by
  decide +kernel
def t96699 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96699_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,7,5,6,4] [9] [] t96699 = true := by
  decide +kernel
def t96698 : CertTree := (.advance 8 10 t135503)
theorem t96698_ok : checkTreeNode 11 72 10 [2,1,0,8,0,9,7,5,6,4] [] [] t96698 = true := by
  dsimp only [t96698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135503_ok]
  decide +kernel
def t96697 : CertTree := (.advance 8 10 t135502)
theorem t96697_ok : checkTreeNode 11 72 10 [2,1,0,8,9,0,7,5,6,4] [] [] t96697 = true := by
  dsimp only [t96697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135502_ok]
  decide +kernel
def t96696 : CertTree := (.conflictDup 1 3 8 10)
theorem t96696_ok : checkTreeNode 11 72 10 [2,1,9,8,0,0,7,5,6,4] [] [] t96696 = true := by
  decide +kernel
def t96695 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96695_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,7,5,6,4] [9] [] t96695 = true := by
  decide +kernel
def t96694 : CertTree := (.advance 8 10 t135501)
theorem t96694_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,9,5,6,4] [] [] t96694 = true := by
  dsimp only [t96694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135501_ok]
  decide +kernel
def t96693 : CertTree := (.advance 8 10 t135500)
theorem t96693_ok : checkTreeNode 11 72 10 [2,1,0,8,9,7,0,5,6,4] [] [] t96693 = true := by
  dsimp only [t96693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135500_ok]
  decide +kernel
def t96692 : CertTree := (.conflictDup 1 3 8 10)
theorem t96692_ok : checkTreeNode 11 72 10 [2,1,9,8,0,7,0,5,6,4] [] [] t96692 = true := by
  decide +kernel
def t96691 : CertTree := (.dual 9 [(1,p 0x1120e61a29481c318818c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x3c7398314a1c318818c2),(1,p 0x739c294a)] [])
theorem t96691_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,0,5,6,4] [9] [] t96691 = true := by
  decide +kernel
def t96690 : CertTree := (.advance 8 10 t135499)
theorem t96690_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,8,5,6,4] [] [] t96690 = true := by
  dsimp only [t96690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135499_ok]
  decide +kernel
def t96689 : CertTree := (.advance 8 10 t135498)
theorem t96689_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,8,5,6,4] [] [] t96689 = true := by
  dsimp only [t96689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135498_ok]
  decide +kernel
def t96688 : CertTree := (.conflictDup 1 3 8 10)
theorem t96688_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,8,5,6,4] [] [] t96688 = true := by
  decide +kernel
def t96687 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96687_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,8,5,6,4] [9] [] t96687 = true := by
  decide +kernel
def t96686 : CertTree := (.advance 8 10 t135497)
theorem t96686_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,8,5,6,4] [] [] t96686 = true := by
  dsimp only [t96686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135497_ok]
  decide +kernel
def t96685 : CertTree := (.advance 8 10 t135496)
theorem t96685_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,8,5,6,4] [] [] t96685 = true := by
  dsimp only [t96685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135496_ok]
  decide +kernel
def t96684 : CertTree := (.conflictDup 1 3 8 10)
theorem t96684_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,8,5,6,4] [] [] t96684 = true := by
  decide +kernel
def t96683 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96683_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,8,5,6,4] [9] [] t96683 = true := by
  decide +kernel
def t96682 : CertTree := (.advance 8 10 t135495)
theorem t96682_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,9,5,6,4] [] [] t96682 = true := by
  dsimp only [t96682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135495_ok]
  decide +kernel
def t96681 : CertTree := (.advance 8 10 t135494)
theorem t96681_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,0,5,6,4] [] [] t96681 = true := by
  dsimp only [t96681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135494_ok]
  decide +kernel
def t96680 : CertTree := (.conflictDup 1 3 8 10)
theorem t96680_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,0,5,6,4] [] [] t96680 = true := by
  decide +kernel
def t96679 : CertTree := (.dual 9 [(1,p 0x1120e61a29481c318818c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x3c7398314a1c318818c2),(1,p 0x739c294a)] [])
theorem t96679_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,0,5,6,4] [9] [] t96679 = true := by
  decide +kernel
def t96678 : CertTree := (.conflictDup 5 7 8 10)
theorem t96678_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,6,5,9,4] [] [] t96678 = true := by
  decide +kernel
def t96677 : CertTree := (.branch false t135491 [(2,t135492),(8,t135493)])
theorem t96677_ok : checkTreeNode 11 72 10 [2,1,0,9,8,7,6,5,0,4] [] [] t96677 = true := by
  dsimp only [t96677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135491_ok,t135492_ok,t135493_ok]
  decide +kernel
def t96676 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t96676_ok : checkTreeNode 11 72 10 [2,1,9,0,8,7,6,5,0,4] [] [] t96676 = true := by
  decide +kernel
def t96675 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96675_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,6,5,0,4] [9] [] t96675 = true := by
  decide +kernel
def t96674 : CertTree := (.conflictDup 5 7 8 10)
theorem t96674_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,6,5,9,4] [] [] t96674 = true := by
  decide +kernel
def t96673 : CertTree := (.branch false t135488 [(2,t135489),(8,t135490)])
theorem t96673_ok : checkTreeNode 11 72 10 [2,1,0,8,9,7,6,5,0,4] [] [] t96673 = true := by
  dsimp only [t96673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135488_ok,t135489_ok,t135490_ok]
  decide +kernel
def t96672 : CertTree := (.conflictDup 1 4 5 8)
theorem t96672_ok : checkTreeNode 11 72 10 [2,1,9,8,0,7,6,5,0,4] [] [] t96672 = true := by
  decide +kernel
def t96671 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96671_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,6,5,0,4] [9] [] t96671 = true := by
  decide +kernel
def t96670 : CertTree := (.branch false t135485 [(2,t135486),(3,t135487)])
theorem t96670_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,6,5,8,4] [] [] t96670 = true := by
  dsimp only [t96670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135485_ok,t135486_ok,t135487_ok]
  decide +kernel
def t96669 : CertTree := (.branch false t135482 [(2,t135483),(5,t135484)])
theorem t96669_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,6,5,8,4] [] [] t96669 = true := by
  dsimp only [t96669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135482_ok,t135483_ok,t135484_ok]
  decide +kernel
def t96668 : CertTree := (.conflictDup 0 3 8 10)
theorem t96668_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,6,5,8,4] [] [] t96668 = true := by
  decide +kernel
def t96667 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96667_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,6,5,8,4] [9] [] t96667 = true := by
  decide +kernel
def t96666 : CertTree := (.conflictDup 5 7 7 9)
theorem t96666_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,6,5,9,4] [] [] t96666 = true := by
  decide +kernel
def t96665 : CertTree := (.branch false t135479 [(2,t135480),(8,t135481)])
theorem t96665_ok : checkTreeNode 11 72 10 [2,1,0,9,7,8,6,5,0,4] [] [] t96665 = true := by
  dsimp only [t96665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135479_ok,t135480_ok,t135481_ok]
  decide +kernel
def t96664 : CertTree := (.advance 1 3 t135478)
theorem t96664_ok : checkTreeNode 11 72 10 [2,1,9,0,7,8,6,5,0,4] [] [] t96664 = true := by
  dsimp only [t96664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135478_ok]
  decide +kernel
def t96663 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96663_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,6,5,0,4] [9] [] t96663 = true := by
  decide +kernel
def t96662 : CertTree := (.branch false t135475 [(2,t135476),(5,t135477)])
theorem t96662_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,6,5,9,4] [] [] t96662 = true := by
  dsimp only [t96662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135475_ok,t135476_ok,t135477_ok]
  decide +kernel
def t96661 : CertTree := (.conflictDup 3 5 5 7)
theorem t96661_ok : checkTreeNode 11 72 10 [2,1,0,8,7,9,6,5,0,4] [] [] t96661 = true := by
  decide +kernel
def t96660 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t96660_ok : checkTreeNode 11 72 10 [2,1,9,8,7,0,6,5,0,4] [] [] t96660 = true := by
  decide +kernel
def t96659 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96659_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,6,5,0,4] [9] [] t96659 = true := by
  decide +kernel
def t96658 : CertTree := (.branch false t135472 [(2,t135473),(4,t135474)])
theorem t96658_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,6,5,8,4] [] [] t96658 = true := by
  dsimp only [t96658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135472_ok,t135473_ok,t135474_ok]
  decide +kernel
def t96657 : CertTree := (.branch false t135469 [(2,t135470),(5,t135471)])
theorem t96657_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,6,5,8,4] [] [] t96657 = true := by
  dsimp only [t96657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135469_ok,t135470_ok,t135471_ok]
  decide +kernel
def t96656 : CertTree := (.conflictDup 0 3 8 10)
theorem t96656_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,6,5,8,4] [] [] t96656 = true := by
  decide +kernel
def t96655 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96655_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,6,5,8,4] [9] [] t96655 = true := by
  decide +kernel
def t96654 : CertTree := (.conflictDup 5 7 7 9)
theorem t96654_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,6,5,9,4] [] [] t96654 = true := by
  decide +kernel
def t96653 : CertTree := (.branch false t135466 [(2,t135467),(8,t135468)])
theorem t96653_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,6,5,0,4] [] [] t96653 = true := by
  dsimp only [t96653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135466_ok,t135467_ok,t135468_ok]
  decide +kernel
def t96652 : CertTree := (.conflictDup 0 4 5 8)
theorem t96652_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,6,5,0,4] [] [] t96652 = true := by
  decide +kernel
def t96651 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96651_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,6,5,0,4] [9] [] t96651 = true := by
  decide +kernel
def t96650 : CertTree := (.branch false t135463 [(2,t135464),(5,t135465)])
theorem t96650_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,6,5,9,4] [] [] t96650 = true := by
  dsimp only [t96650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135463_ok,t135464_ok,t135465_ok]
  decide +kernel
def t96649 : CertTree := (.conflictDup 3 5 5 7)
theorem t96649_ok : checkTreeNode 11 72 10 [2,1,0,7,8,9,6,5,0,4] [] [] t96649 = true := by
  decide +kernel
def t96648 : CertTree := (.dual 10002 [(357,p 0x54a4a0524e4483143988),(1072,p 0x54a4a0524e4473143188),(714,p 0xa4a4318c)] [])
theorem t96648_ok : checkTreeNode 11 72 10 [2,1,9,7,8,0,6,5,0,4] [] [] t96648 = true := by
  decide +kernel
def t96647 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96647_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,6,5,0,4] [9] [] t96647 = true := by
  decide +kernel
def t59072 : CertTree := (.advance 8 10 t96713)
theorem t59072_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,8,7,5,4] [] [] t59072 = true := by
  dsimp only [t59072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96713_ok]
  decide +kernel
def t59071 : CertTree := (.advance 8 10 t96712)
theorem t59071_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,0,7,5,4] [] [] t59071 = true := by
  dsimp only [t59071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96712_ok]
  decide +kernel
def t59070 : CertTree := (.advance 8 10 t96711)
theorem t59070_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,0,7,5,4] [] [] t59070 = true := by
  dsimp only [t59070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96711_ok]
  decide +kernel
def t59069 : CertTree := (.conflictDup 1 3 8 10)
theorem t59069_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,0,7,5,4] [] [] t59069 = true := by
  decide +kernel
def t59068 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59068_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,0,7,5,4] [8] [] t59068 = true := by
  decide +kernel
def t59067 : CertTree := (.advance 8 10 t96710)
theorem t59067_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,8,5,4] [] [] t59067 = true := by
  dsimp only [t59067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96710_ok]
  decide +kernel
def t59066 : CertTree := (.advance 8 10 t96709)
theorem t59066_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,7,0,5,4] [] [] t59066 = true := by
  dsimp only [t59066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96709_ok]
  decide +kernel
def t59065 : CertTree := (.advance 8 10 t96708)
theorem t59065_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,7,0,5,4] [] [] t59065 = true := by
  dsimp only [t59065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96708_ok]
  decide +kernel
def t59064 : CertTree := (.conflictDup 1 3 8 10)
theorem t59064_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,7,0,5,4] [] [] t59064 = true := by
  decide +kernel
def t59063 : CertTree := (.dual 10002 [(1667,p 0x54941c79a314824418820c2),(1666,p 0x21081a294a),(1667,p 0x1a294a)] [])
theorem t59063_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,0,5,4] [8] [] t59063 = true := by
  decide +kernel
def t59062 : CertTree := (.advance 8 10 t96707)
theorem t59062_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,8,5,4] [] [] t59062 = true := by
  dsimp only [t59062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96707_ok]
  decide +kernel
def t59061 : CertTree := (.advance 8 10 t96706)
theorem t59061_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,8,0,5,4] [] [] t59061 = true := by
  dsimp only [t59061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96706_ok]
  decide +kernel
def t59060 : CertTree := (.advance 8 10 t96705)
theorem t59060_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,0,0,5,4] [] [] t59060 = true := by
  dsimp only [t59060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96705_ok]
  decide +kernel
def t59059 : CertTree := (.conflictDup 1 3 8 10)
theorem t59059_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,0,0,5,4] [] [] t59059 = true := by
  decide +kernel
def t59058 : CertTree := (.dual 6 [(1,p 0x55320e61e314824418820c2)] [])
theorem t59058_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,0,5,4] [8] [] t59058 = true := by
  decide +kernel
def t59057 : CertTree := (.conflictDup 3 5 7 9)
theorem t59057_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,8,5,4] [] [] t59057 = true := by
  decide +kernel
def t59056 : CertTree := (.advance 8 10 t96704)
theorem t59056_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,8,0,5,4] [] [] t59056 = true := by
  dsimp only [t59056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96704_ok]
  decide +kernel
def t59055 : CertTree := (.advance 8 10 t96703)
theorem t59055_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,0,0,5,4] [] [] t59055 = true := by
  dsimp only [t59055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96703_ok]
  decide +kernel
def t59054 : CertTree := (.conflictDup 1 3 8 10)
theorem t59054_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,0,0,5,4] [] [] t59054 = true := by
  decide +kernel
def t59053 : CertTree := (.dual 10002 [(1667,p 0x5533c6314318824418820c2),(1666,p 0x89e318c),(1667,p 0x1e318c)] [])
theorem t59053_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,0,5,4] [8] [] t59053 = true := by
  decide +kernel
def t59052 : CertTree := (.conflictDup 5 7 7 10)
theorem t59052_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,7,5,6,4] [] [] t59052 = true := by
  decide +kernel
def t59051 : CertTree := (.branch false t96699 [(2,t96700),(3,t96701),(5,t96702)])
theorem t59051_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,7,5,6,4] [] [] t59051 = true := by
  dsimp only [t59051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96699_ok,t96700_ok,t96701_ok,t96702_ok]
  decide +kernel
def t59050 : CertTree := (.branch false t96695 [(2,t96696),(4,t96697),(5,t96698)])
theorem t59050_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,7,5,6,4] [] [] t59050 = true := by
  dsimp only [t59050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96695_ok,t96696_ok,t96697_ok,t96698_ok]
  decide +kernel
def t59049 : CertTree := (.conflictDup 0 3 7 9)
theorem t59049_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,7,5,6,4] [] [] t59049 = true := by
  decide +kernel
def t59048 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t59048_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,7,5,6,4] [8] [] t59048 = true := by
  decide +kernel
def t59047 : CertTree := (.conflictDup 5 7 7 10)
theorem t59047_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,8,5,6,4] [] [] t59047 = true := by
  decide +kernel
def t59046 : CertTree := (.conflictDup 4 6 7 10)
theorem t59046_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,0,5,6,4] [] [] t59046 = true := by
  decide +kernel
def t59045 : CertTree := (.branch false t96691 [(2,t96692),(4,t96693),(6,t96694)])
theorem t59045_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,0,5,6,4] [] [] t59045 = true := by
  dsimp only [t59045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96691_ok,t96692_ok,t96693_ok,t96694_ok]
  decide +kernel
def t59044 : CertTree := (.conflictDup 0 3 7 9)
theorem t59044_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,0,5,6,4] [] [] t59044 = true := by
  decide +kernel
def t59043 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t59043_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,0,5,6,4] [8] [] t59043 = true := by
  decide +kernel
def t59042 : CertTree := (.branch false t96687 [(2,t96688),(3,t96689),(5,t96690)])
theorem t59042_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,8,5,6,4] [] [] t59042 = true := by
  dsimp only [t59042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96687_ok,t96688_ok,t96689_ok,t96690_ok]
  decide +kernel
def t59041 : CertTree := (.conflictDup 4 6 7 10)
theorem t59041_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,0,5,6,4] [] [] t59041 = true := by
  decide +kernel
def t59040 : CertTree := (.conflictDup 3 5 7 10)
theorem t59040_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,0,5,6,4] [] [] t59040 = true := by
  decide +kernel
def t59039 : CertTree := (.conflictDup 0 3 7 9)
theorem t59039_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,0,5,6,4] [] [] t59039 = true := by
  decide +kernel
def t59038 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59038_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,0,5,6,4] [8] [] t59038 = true := by
  decide +kernel
def t59037 : CertTree := (.branch false t96683 [(2,t96684),(4,t96685),(5,t96686)])
theorem t59037_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,8,5,6,4] [] [] t59037 = true := by
  dsimp only [t59037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96683_ok,t96684_ok,t96685_ok,t96686_ok]
  decide +kernel
def t59036 : CertTree := (.branch false t96679 [(2,t96680),(4,t96681),(6,t96682)])
theorem t59036_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,0,5,6,4] [] [] t59036 = true := by
  dsimp only [t59036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96679_ok,t96680_ok,t96681_ok,t96682_ok]
  decide +kernel
def t59035 : CertTree := (.conflictDup 3 5 7 10)
theorem t59035_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,0,5,6,4] [] [] t59035 = true := by
  decide +kernel
def t59034 : CertTree := (.conflictDup 2 4 7 10)
theorem t59034_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,0,5,6,4] [] [] t59034 = true := by
  decide +kernel
def t59033 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59033_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,0,5,6,4] [8] [] t59033 = true := by
  decide +kernel
def t59032 : CertTree := (.conflictDup 5 7 7 9)
theorem t59032_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,6,5,8,4] [] [] t59032 = true := by
  decide +kernel
def t59031 : CertTree := (.branch false t96675 [(2,t96676),(3,t96677),(8,t96678)])
theorem t59031_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,6,5,0,4] [] [] t59031 = true := by
  dsimp only [t59031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96675_ok,t96676_ok,t96677_ok,t96678_ok]
  decide +kernel
def t59030 : CertTree := (.branch false t96671 [(2,t96672),(4,t96673),(8,t96674)])
theorem t59030_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,6,5,0,4] [] [] t59030 = true := by
  dsimp only [t59030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96671_ok,t96672_ok,t96673_ok,t96674_ok]
  decide +kernel
def t59029 : CertTree := (.conflictDup 0 3 6 8)
theorem t59029_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,6,5,0,4] [] [] t59029 = true := by
  decide +kernel
def t59028 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t59028_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,6,5,0,4] [8] [] t59028 = true := by
  decide +kernel
def t59027 : CertTree := (.branch false t96667 [(2,t96668),(3,t96669),(5,t96670)])
theorem t59027_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,6,5,8,4] [] [] t59027 = true := by
  dsimp only [t59027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96667_ok,t96668_ok,t96669_ok,t96670_ok]
  decide +kernel
def t59026 : CertTree := (.branch false t96663 [(2,t96664),(3,t96665),(8,t96666)])
theorem t59026_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,6,5,0,4] [] [] t59026 = true := by
  dsimp only [t59026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96663_ok,t96664_ok,t96665_ok,t96666_ok]
  decide +kernel
def t59025 : CertTree := (.branch false t96659 [(2,t96660),(5,t96661),(8,t96662)])
theorem t59025_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,6,5,0,4] [] [] t59025 = true := by
  dsimp only [t59025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96659_ok,t96660_ok,t96661_ok,t96662_ok]
  decide +kernel
def t59024 : CertTree := (.conflictDup 0 3 6 8)
theorem t59024_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,6,5,0,4] [] [] t59024 = true := by
  decide +kernel
def t59023 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59023_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,6,5,0,4] [8] [] t59023 = true := by
  decide +kernel
def t59022 : CertTree := (.branch false t96655 [(2,t96656),(4,t96657),(5,t96658)])
theorem t59022_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,6,5,8,4] [] [] t59022 = true := by
  dsimp only [t59022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96655_ok,t96656_ok,t96657_ok,t96658_ok]
  decide +kernel
def t59021 : CertTree := (.branch false t96651 [(2,t96652),(4,t96653),(8,t96654)])
theorem t59021_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,6,5,0,4] [] [] t59021 = true := by
  dsimp only [t59021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96651_ok,t96652_ok,t96653_ok,t96654_ok]
  decide +kernel
def t59020 : CertTree := (.branch false t96647 [(2,t96648),(5,t96649),(8,t96650)])
theorem t59020_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,6,5,0,4] [] [] t59020 = true := by
  dsimp only [t59020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96647_ok,t96648_ok,t96649_ok,t96650_ok]
  decide +kernel
def t59019 : CertTree := (.conflictDup 0 3 6 8)
theorem t59019_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,6,5,0,4] [] [] t59019 = true := by
  decide +kernel
def t59018 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59018_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,6,5,0,4] [8] [] t59018 = true := by
  decide +kernel
def t30071 : CertTree := (.branch false t59068 [(2,t59069),(4,t59070),(5,t59071),(6,t59072)])
theorem t30071_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,7,5,4] [] [] t30071 = true := by
  dsimp only [t30071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59068_ok,t59069_ok,t59070_ok,t59071_ok,t59072_ok]
  decide +kernel
def t30070 : CertTree := (.branch false t59063 [(2,t59064),(4,t59065),(5,t59066),(7,t59067)])
theorem t30070_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,7,0,5,4] [] [] t30070 = true := by
  dsimp only [t30070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59063_ok,t59064_ok,t59065_ok,t59066_ok,t59067_ok]
  decide +kernel
def t30069 : CertTree := (.branch false t59058 [(2,t59059),(4,t59060),(6,t59061),(7,t59062)])
theorem t30069_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,0,0,5,4] [] [] t30069 = true := by
  dsimp only [t30069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59058_ok,t59059_ok,t59060_ok,t59061_ok,t59062_ok]
  decide +kernel
def t30068 : CertTree := (.branch false t59053 [(2,t59054),(5,t59055),(6,t59056),(7,t59057)])
theorem t30068_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,0,0,5,4] [] [] t30068 = true := by
  dsimp only [t30068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59053_ok,t59054_ok,t59055_ok,t59056_ok,t59057_ok]
  decide +kernel
def t30067 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t30067_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,0,0,5,4] [] [] t30067 = true := by
  decide +kernel
def t30066 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t30066_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,0,5,4] [7] [] t30066 = true := by
  decide +kernel
def t30065 : CertTree := (.branch false t59048 [(2,t59049),(3,t59050),(4,t59051),(5,t59052)])
theorem t30065_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,7,5,6,4] [] [] t30065 = true := by
  dsimp only [t30065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59048_ok,t59049_ok,t59050_ok,t59051_ok,t59052_ok]
  decide +kernel
def t30064 : CertTree := (.branch false t59043 [(2,t59044),(3,t59045),(4,t59046),(6,t59047)])
theorem t30064_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,0,5,6,4] [] [] t30064 = true := by
  dsimp only [t30064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59043_ok,t59044_ok,t59045_ok,t59046_ok,t59047_ok]
  decide +kernel
def t30063 : CertTree := (.branch false t59038 [(2,t59039),(3,t59040),(5,t59041),(6,t59042)])
theorem t30063_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,0,5,6,4] [] [] t30063 = true := by
  dsimp only [t30063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59038_ok,t59039_ok,t59040_ok,t59041_ok,t59042_ok]
  decide +kernel
def t30062 : CertTree := (.branch false t59033 [(2,t59034),(4,t59035),(5,t59036),(6,t59037)])
theorem t30062_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,0,5,6,4] [] [] t30062 = true := by
  dsimp only [t30062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59033_ok,t59034_ok,t59035_ok,t59036_ok,t59037_ok]
  decide +kernel
def t30061 : CertTree := (.conflictDup 0 3 8 10)
theorem t30061_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,0,5,6,4] [] [] t30061 = true := by
  decide +kernel
def t30060 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t30060_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,0,5,6,4] [7] [] t30060 = true := by
  decide +kernel
def t30059 : CertTree := (.conflictDup 6 8 8 10)
theorem t30059_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,6,5,7,4] [] [] t30059 = true := by
  decide +kernel
def t30058 : CertTree := (.branch false t59028 [(2,t59029),(3,t59030),(4,t59031),(8,t59032)])
theorem t30058_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,6,5,0,4] [] [] t30058 = true := by
  dsimp only [t30058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59028_ok,t59029_ok,t59030_ok,t59031_ok,t59032_ok]
  decide +kernel
def t30057 : CertTree := (.branch false t59023 [(2,t59024),(3,t59025),(5,t59026),(8,t59027)])
theorem t30057_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,6,5,0,4] [] [] t30057 = true := by
  dsimp only [t30057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59023_ok,t59024_ok,t59025_ok,t59026_ok,t59027_ok]
  decide +kernel
def t30056 : CertTree := (.branch false t59018 [(2,t59019),(4,t59020),(5,t59021),(8,t59022)])
theorem t30056_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,6,5,0,4] [] [] t30056 = true := by
  dsimp only [t30056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59018_ok,t59019_ok,t59020_ok,t59021_ok,t59022_ok]
  decide +kernel
def t30055 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t30055_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,6,5,0,4] [] [] t30055 = true := by
  decide +kernel
def t30054 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t30054_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,6,5,0,4] [7] [] t30054 = true := by
  decide +kernel
def t12377 : CertTree := (.branch false t30066 [(2,t30067),(4,t30068),(5,t30069),(6,t30070),(7,t30071)])
theorem t12377_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,0,0,5,4] [] [] t12377 = true := by
  dsimp only [t12377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30066_ok,t30067_ok,t30068_ok,t30069_ok,t30070_ok,t30071_ok]
  decide +kernel
def t12376 : CertTree := (.conflictDup 0 3 8 10)
theorem t12376_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,0,0,5,4] [] [] t12376 = true := by
  decide +kernel
def t12375 : CertTree := (.dual 30 [(1,p 0x1555544f34518828c2),(2,p 0x155513cd2c418820c2),(2,p 0x153cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t12375_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,0,5,4] [6] [] t12375 = true := by
  decide +kernel
def t12374 : CertTree := (.branch false t30060 [(2,t30061),(3,t30062),(4,t30063),(5,t30064),(6,t30065)])
theorem t12374_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,5,6,4] [] [] t12374 = true := by
  dsimp only [t12374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30060_ok,t30061_ok,t30062_ok,t30063_ok,t30064_ok,t30065_ok]
  decide +kernel
def t12373 : CertTree := (.branch false t30054 [(2,t30055),(3,t30056),(4,t30057),(5,t30058),(8,t30059)])
theorem t12373_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,6,5,0,4] [] [] t12373 = true := by
  dsimp only [t12373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30054_ok,t30055_ok,t30056_ok,t30057_ok,t30058_ok,t30059_ok]
  decide +kernel
end Pure11L72
