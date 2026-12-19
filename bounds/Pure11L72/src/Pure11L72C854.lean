import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227726 : CertTree := (.conflictDup 3 5 7 10)
theorem t227726_ok : checkTreeNode 11 72 16 [8,1,11,15,4,6,7,14,2,3] [] [] t227726 = true := by
  decide +kernel
def t227725 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227725_ok : checkTreeNode 11 72 16 [8,1,11,0,4,6,7,14,2,3] [15] [] t227725 = true := by
  decide +kernel
def t227724 : CertTree := (.conflictDup 0 3 7 10)
theorem t227724_ok : checkTreeNode 11 72 16 [8,1,11,14,4,6,7,15,2,3] [] [] t227724 = true := by
  decide +kernel
def t227723 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227723_ok : checkTreeNode 11 72 16 [8,1,11,14,4,6,7,0,2,3] [15] [] t227723 = true := by
  decide +kernel
def t227722 : CertTree := (.conflictDup 2 5 6 9)
theorem t227722_ok : checkTreeNode 11 72 16 [7,1,15,6,4,9,11,12,2,3] [] [] t227722 = true := by
  decide +kernel
def t227721 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227721_ok : checkTreeNode 11 72 16 [7,1,0,6,4,9,11,12,2,3] [15] [] t227721 = true := by
  decide +kernel
def t224375 : CertTree := (.branch false t227725 [(3,t227726)])
theorem t224375_ok : checkTreeNode 11 72 15 [8,1,11,0,4,6,7,14,2,3] [] [] t224375 = true := by
  dsimp only [t224375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227725_ok,t227726_ok]
  decide +kernel
def t224374 : CertTree := (.branch false t227723 [(7,t227724)])
theorem t224374_ok : checkTreeNode 11 72 15 [8,1,11,14,4,6,7,0,2,3] [] [] t224374 = true := by
  dsimp only [t224374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227723_ok,t227724_ok]
  decide +kernel
def t224373 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t224373_ok : checkTreeNode 11 72 15 [8,1,11,0,4,6,7,0,2,3] [14] [] t224373 = true := by
  decide +kernel
def t224372 : CertTree := (.conflictDup 1 3 7 9)
theorem t224372_ok : checkTreeNode 11 72 15 [8,1,14,6,4,7,12,13,2,3] [] [] t224372 = true := by
  decide +kernel
def t224371 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224371_ok : checkTreeNode 11 72 15 [8,1,0,6,4,7,12,13,2,3] [14] [] t224371 = true := by
  decide +kernel
def t224370 : CertTree := (.branch false t227721 [(2,t227722)])
theorem t224370_ok : checkTreeNode 11 72 15 [7,1,0,6,4,9,11,12,2,3] [] [] t224370 = true := by
  dsimp only [t224370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227721_ok,t227722_ok]
  decide +kernel
def t224369 : CertTree := (.conflictDup 3 5 7 10)
theorem t224369_ok : checkTreeNode 11 72 15 [9,1,6,14,4,8,11,13,2,3] [] [] t224369 = true := by
  decide +kernel
def t224368 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224368_ok : checkTreeNode 11 72 15 [9,1,6,0,4,8,11,13,2,3] [14] [] t224368 = true := by
  decide +kernel
def t216690 : CertTree := (.branch false t224373 [(3,t224374),(7,t224375)])
theorem t216690_ok : checkTreeNode 11 72 14 [8,1,11,0,4,6,7,0,2,3] [] [] t216690 = true := by
  dsimp only [t216690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224373_ok,t224374_ok,t224375_ok]
  decide +kernel
def t216689 : CertTree := (.conflictDup 5 7 7 10)
theorem t216689_ok : checkTreeNode 11 72 14 [8,1,0,7,4,6,12,13,2,3] [] [] t216689 = true := by
  decide +kernel
def t216688 : CertTree := (.conflictDup 0 3 4 7)
theorem t216688_ok : checkTreeNode 11 72 14 [8,1,13,7,4,6,12,0,2,3] [] [] t216688 = true := by
  decide +kernel
def t216687 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216687_ok : checkTreeNode 11 72 14 [8,1,0,7,4,6,12,0,2,3] [13] [] t216687 = true := by
  decide +kernel
def t216686 : CertTree := (.branch false t224371 [(2,t224372)])
theorem t216686_ok : checkTreeNode 11 72 14 [8,1,0,6,4,7,12,13,2,3] [] [] t216686 = true := by
  dsimp only [t216686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224371_ok,t224372_ok]
  decide +kernel
def t216685 : CertTree := (.conflictDup 2 4 5 7)
theorem t216685_ok : checkTreeNode 11 72 14 [8,1,13,6,4,7,12,0,2,3] [] [] t216685 = true := by
  decide +kernel
def t216684 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216684_ok : checkTreeNode 11 72 14 [8,1,0,6,4,7,12,0,2,3] [13] [] t216684 = true := by
  decide +kernel
def t216683 : CertTree := (.advance 7 9 t224370)
theorem t216683_ok : checkTreeNode 11 72 14 [7,1,0,6,4,9,11,12,2,3] [] [] t216683 = true := by
  dsimp only [t216683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224370_ok]
  decide +kernel
def t216682 : CertTree := (.branch false t224368 [(3,t224369)])
theorem t216682_ok : checkTreeNode 11 72 14 [9,1,6,0,4,8,11,13,2,3] [] [] t216682 = true := by
  dsimp only [t216682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224368_ok,t224369_ok]
  decide +kernel
def t216681 : CertTree := (.conflictDup 2 4 5 7)
theorem t216681_ok : checkTreeNode 11 72 14 [9,1,6,13,4,8,11,0,2,3] [] [] t216681 = true := by
  decide +kernel
def t216680 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t216680_ok : checkTreeNode 11 72 14 [9,1,6,0,4,8,11,0,2,3] [13] [] t216680 = true := by
  decide +kernel
def t200825 : CertTree := (.conflictDup 4 7 7 10)
theorem t200825_ok : checkTreeNode 11 72 13 [8,1,0,11,4,6,7,12,2,3] [] [] t200825 = true := by
  decide +kernel
def t200824 : CertTree := (.conflictDup 1 3 5 7)
theorem t200824_ok : checkTreeNode 11 72 13 [8,1,12,11,4,6,7,0,2,3] [] [] t200824 = true := by
  decide +kernel
def t200823 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200823_ok : checkTreeNode 11 72 13 [8,1,0,11,4,6,7,0,2,3] [12] [] t200823 = true := by
  decide +kernel
def t200822 : CertTree := (.advance 5 7 t216690)
theorem t200822_ok : checkTreeNode 11 72 13 [8,1,11,0,4,6,7,0,2,3] [] [] t200822 = true := by
  dsimp only [t200822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216690_ok]
  decide +kernel
def t200821 : CertTree := (.conflictDup 3 6 7 10)
theorem t200821_ok : checkTreeNode 11 72 13 [8,1,0,7,4,6,0,12,2,3] [] [] t200821 = true := by
  decide +kernel
def t200820 : CertTree := (.branch false t216687 [(2,t216688),(7,t216689)])
theorem t200820_ok : checkTreeNode 11 72 13 [8,1,0,7,4,6,12,0,2,3] [] [] t200820 = true := by
  dsimp only [t200820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216687_ok,t216688_ok,t216689_ok]
  decide +kernel
def t200819 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t200819_ok : checkTreeNode 11 72 13 [8,1,12,7,4,6,0,0,2,3] [] [] t200819 = true := by
  decide +kernel
def t200818 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200818_ok : checkTreeNode 11 72 13 [8,1,0,7,4,6,0,0,2,3] [12] [] t200818 = true := by
  decide +kernel
def t200817 : CertTree := (.conflictDup 3 5 7 10)
theorem t200817_ok : checkTreeNode 11 72 13 [7,1,0,12,4,6,9,11,2,3] [] [] t200817 = true := by
  decide +kernel
def t200816 : CertTree := (.conflictDup 1 3 7 9)
theorem t200816_ok : checkTreeNode 11 72 13 [7,1,12,0,4,6,9,11,2,3] [] [] t200816 = true := by
  decide +kernel
def t200815 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t200815_ok : checkTreeNode 11 72 13 [7,1,0,0,4,6,9,11,2,3] [12] [] t200815 = true := by
  decide +kernel
def t200814 : CertTree := (.conflictDup 5 7 7 10)
theorem t200814_ok : checkTreeNode 11 72 13 [7,1,0,9,4,6,11,12,2,3] [] [] t200814 = true := by
  decide +kernel
def t200813 : CertTree := (.conflictDup 2 4 4 7)
theorem t200813_ok : checkTreeNode 11 72 13 [7,1,12,9,4,6,11,0,2,3] [] [] t200813 = true := by
  decide +kernel
def t200812 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200812_ok : checkTreeNode 11 72 13 [7,1,0,9,4,6,11,0,2,3] [12] [] t200812 = true := by
  decide +kernel
def t200811 : CertTree := (.conflictDup 4 6 7 10)
theorem t200811_ok : checkTreeNode 11 72 13 [8,1,0,6,4,12,7,11,2,3] [] [] t200811 = true := by
  decide +kernel
def t200810 : CertTree := (.conflictDup 1 3 7 9)
theorem t200810_ok : checkTreeNode 11 72 13 [8,1,12,6,4,0,7,11,2,3] [] [] t200810 = true := by
  decide +kernel
def t200809 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200809_ok : checkTreeNode 11 72 13 [8,1,0,6,4,0,7,11,2,3] [12] [] t200809 = true := by
  decide +kernel
def t200808 : CertTree := (.conflictDup 3 6 6 9)
theorem t200808_ok : checkTreeNode 11 72 13 [8,1,0,6,4,11,7,12,2,3] [] [] t200808 = true := by
  decide +kernel
def t200807 : CertTree := (.conflictDup 2 4 5 7)
theorem t200807_ok : checkTreeNode 11 72 13 [8,1,12,6,4,11,7,0,2,3] [] [] t200807 = true := by
  decide +kernel
def t200806 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200806_ok : checkTreeNode 11 72 13 [8,1,0,6,4,11,7,0,2,3] [12] [] t200806 = true := by
  decide +kernel
def t200805 : CertTree := (.conflictDup 3 6 7 10)
theorem t200805_ok : checkTreeNode 11 72 13 [8,1,0,6,4,7,0,12,2,3] [] [] t200805 = true := by
  decide +kernel
def t200804 : CertTree := (.branch false t216684 [(2,t216685),(7,t216686)])
theorem t200804_ok : checkTreeNode 11 72 13 [8,1,0,6,4,7,12,0,2,3] [] [] t200804 = true := by
  dsimp only [t200804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216684_ok,t216685_ok,t216686_ok]
  decide +kernel
def t200803 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t200803_ok : checkTreeNode 11 72 13 [8,1,12,6,4,7,0,0,2,3] [] [] t200803 = true := by
  decide +kernel
def t200802 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200802_ok : checkTreeNode 11 72 13 [8,1,0,6,4,7,0,0,2,3] [12] [] t200802 = true := by
  decide +kernel
def t200801 : CertTree := (.conflictDup 4 6 7 10)
theorem t200801_ok : checkTreeNode 11 72 13 [7,1,0,6,4,12,9,11,2,3] [] [] t200801 = true := by
  decide +kernel
def t200800 : CertTree := (.conflictDup 1 3 7 9)
theorem t200800_ok : checkTreeNode 11 72 13 [7,1,12,6,4,0,9,11,2,3] [] [] t200800 = true := by
  decide +kernel
def t200799 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200799_ok : checkTreeNode 11 72 13 [7,1,0,6,4,0,9,11,2,3] [12] [] t200799 = true := by
  decide +kernel
def t200798 : CertTree := (.conflictDup 3 6 6 8)
theorem t200798_ok : checkTreeNode 11 72 13 [7,1,0,6,4,11,9,12,2,3] [] [] t200798 = true := by
  decide +kernel
def t200797 : CertTree := (.conflictDup 0 3 5 7)
theorem t200797_ok : checkTreeNode 11 72 13 [7,1,12,6,4,11,9,0,2,3] [] [] t200797 = true := by
  decide +kernel
def t200796 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200796_ok : checkTreeNode 11 72 13 [7,1,0,6,4,11,9,0,2,3] [12] [] t200796 = true := by
  decide +kernel
def t200795 : CertTree := (.advance 4 6 t216683)
theorem t200795_ok : checkTreeNode 11 72 13 [7,1,0,6,4,9,11,12,2,3] [] [] t200795 = true := by
  dsimp only [t200795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216683_ok]
  decide +kernel
def t200794 : CertTree := (.conflictDup 0 3 5 7)
theorem t200794_ok : checkTreeNode 11 72 13 [7,1,12,6,4,9,11,0,2,3] [] [] t200794 = true := by
  decide +kernel
def t200793 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200793_ok : checkTreeNode 11 72 13 [7,1,0,6,4,9,11,0,2,3] [12] [] t200793 = true := by
  decide +kernel
def t200792 : CertTree := (.branch false t216680 [(3,t216681),(7,t216682)])
theorem t200792_ok : checkTreeNode 11 72 13 [9,1,6,0,4,8,11,0,2,3] [] [] t200792 = true := by
  dsimp only [t200792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216680_ok,t216681_ok,t216682_ok]
  decide +kernel
def t200791 : CertTree := (.conflictDup 4 6 7 9)
theorem t200791_ok : checkTreeNode 11 72 13 [8,1,6,0,4,10,11,12,2,3] [] [] t200791 = true := by
  decide +kernel
def t200790 : CertTree := (.dual 3 [(1,p 0x5210)] [])
theorem t200790_ok : checkTreeNode 11 72 13 [8,1,6,12,4,10,11,0,2,3] [] [] t200790 = true := by
  decide +kernel
def t200789 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200789_ok : checkTreeNode 11 72 13 [8,1,6,0,4,10,11,0,2,3] [12] [] t200789 = true := by
  decide +kernel
def t174133 : CertTree := (.conflictDup 5 7 7 9)
theorem t174133_ok : checkTreeNode 11 72 12 [8,1,0,0,4,6,7,11,2,3] [] [] t174133 = true := by
  decide +kernel
def t174132 : CertTree := (.branch false t200823 [(2,t200824),(7,t200825)])
theorem t174132_ok : checkTreeNode 11 72 12 [8,1,0,11,4,6,7,0,2,3] [] [] t174132 = true := by
  dsimp only [t174132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200823_ok,t200824_ok,t200825_ok]
  decide +kernel
def t174131 : CertTree := (.advance 1 3 t200822)
theorem t174131_ok : checkTreeNode 11 72 12 [8,1,11,0,4,6,7,0,2,3] [] [] t174131 = true := by
  dsimp only [t174131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200822_ok]
  decide +kernel
def t174130 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174130_ok : checkTreeNode 11 72 12 [8,1,0,0,4,6,7,0,2,3] [11] [] t174130 = true := by
  decide +kernel
def t174129 : CertTree := (.branch false t200818 [(2,t200819),(6,t200820),(7,t200821)])
theorem t174129_ok : checkTreeNode 11 72 12 [8,1,0,7,4,6,0,0,2,3] [] [] t174129 = true := by
  dsimp only [t174129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200818_ok,t200819_ok,t200820_ok,t200821_ok]
  decide +kernel
def t174128 : CertTree := (.branch false t200815 [(2,t200816),(3,t200817)])
theorem t174128_ok : checkTreeNode 11 72 12 [7,1,0,0,4,6,9,11,2,3] [] [] t174128 = true := by
  dsimp only [t174128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200815_ok,t200816_ok,t200817_ok]
  decide +kernel
def t174127 : CertTree := (.conflictDup 3 5 5 7)
theorem t174127_ok : checkTreeNode 11 72 12 [7,1,0,11,4,6,9,0,2,3] [] [] t174127 = true := by
  decide +kernel
def t174126 : CertTree := (.conflictDup 0 3 4 7)
theorem t174126_ok : checkTreeNode 11 72 12 [7,1,11,0,4,6,9,0,2,3] [] [] t174126 = true := by
  decide +kernel
def t174125 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t174125_ok : checkTreeNode 11 72 12 [7,1,0,0,4,6,9,0,2,3] [11] [] t174125 = true := by
  decide +kernel
def t174124 : CertTree := (.conflictDup 3 5 7 9)
theorem t174124_ok : checkTreeNode 11 72 12 [7,1,0,9,4,6,0,11,2,3] [] [] t174124 = true := by
  decide +kernel
def t174123 : CertTree := (.branch false t200812 [(2,t200813),(7,t200814)])
theorem t174123_ok : checkTreeNode 11 72 12 [7,1,0,9,4,6,11,0,2,3] [] [] t174123 = true := by
  dsimp only [t174123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200812_ok,t200813_ok,t200814_ok]
  decide +kernel
def t174122 : CertTree := (.conflictDup 0 3 3 6)
theorem t174122_ok : checkTreeNode 11 72 12 [7,1,11,9,4,6,0,0,2,3] [] [] t174122 = true := by
  decide +kernel
def t174121 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174121_ok : checkTreeNode 11 72 12 [7,1,0,9,4,6,0,0,2,3] [11] [] t174121 = true := by
  decide +kernel
def t174120 : CertTree := (.branch false t200809 [(2,t200810),(5,t200811)])
theorem t174120_ok : checkTreeNode 11 72 12 [8,1,0,6,4,0,7,11,2,3] [] [] t174120 = true := by
  dsimp only [t174120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200809_ok,t200810_ok,t200811_ok]
  decide +kernel
def t174119 : CertTree := (.branch false t200806 [(2,t200807),(7,t200808)])
theorem t174119_ok : checkTreeNode 11 72 12 [8,1,0,6,4,11,7,0,2,3] [] [] t174119 = true := by
  dsimp only [t174119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200806_ok,t200807_ok,t200808_ok]
  decide +kernel
def t174118 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t174118_ok : checkTreeNode 11 72 12 [8,1,11,6,4,0,7,0,2,3] [] [] t174118 = true := by
  decide +kernel
def t174117 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174117_ok : checkTreeNode 11 72 12 [8,1,0,6,4,0,7,0,2,3] [11] [] t174117 = true := by
  decide +kernel
def t174116 : CertTree := (.branch false t200802 [(2,t200803),(6,t200804),(7,t200805)])
theorem t174116_ok : checkTreeNode 11 72 12 [8,1,0,6,4,7,0,0,2,3] [] [] t174116 = true := by
  dsimp only [t174116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200802_ok,t200803_ok,t200804_ok,t200805_ok]
  decide +kernel
def t174115 : CertTree := (.branch false t200799 [(2,t200800),(5,t200801)])
theorem t174115_ok : checkTreeNode 11 72 12 [7,1,0,6,4,0,9,11,2,3] [] [] t174115 = true := by
  dsimp only [t174115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200799_ok,t200800_ok,t200801_ok]
  decide +kernel
def t174114 : CertTree := (.branch false t200796 [(2,t200797),(7,t200798)])
theorem t174114_ok : checkTreeNode 11 72 12 [7,1,0,6,4,11,9,0,2,3] [] [] t174114 = true := by
  dsimp only [t174114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200796_ok,t200797_ok,t200798_ok]
  decide +kernel
def t174113 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t174113_ok : checkTreeNode 11 72 12 [7,1,11,6,4,0,9,0,2,3] [] [] t174113 = true := by
  decide +kernel
def t174112 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174112_ok : checkTreeNode 11 72 12 [7,1,0,6,4,0,9,0,2,3] [11] [] t174112 = true := by
  decide +kernel
def t174111 : CertTree := (.conflictDup 4 6 7 9)
theorem t174111_ok : checkTreeNode 11 72 12 [7,1,0,6,4,9,0,11,2,3] [] [] t174111 = true := by
  decide +kernel
def t174110 : CertTree := (.branch false t200793 [(2,t200794),(7,t200795)])
theorem t174110_ok : checkTreeNode 11 72 12 [7,1,0,6,4,9,11,0,2,3] [] [] t174110 = true := by
  dsimp only [t174110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200793_ok,t200794_ok,t200795_ok]
  decide +kernel
def t174109 : CertTree := (.conflictDup 0 3 3 6)
theorem t174109_ok : checkTreeNode 11 72 12 [7,1,11,6,4,9,0,0,2,3] [] [] t174109 = true := by
  decide +kernel
def t174108 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174108_ok : checkTreeNode 11 72 12 [7,1,0,6,4,9,0,0,2,3] [11] [] t174108 = true := by
  decide +kernel
def t174107 : CertTree := (.conflictDup 0 3 7 10)
theorem t174107_ok : checkTreeNode 11 72 12 [9,1,6,0,4,8,0,11,2,3] [] [] t174107 = true := by
  decide +kernel
def t174106 : CertTree := (.advance 4 6 t200792)
theorem t174106_ok : checkTreeNode 11 72 12 [9,1,6,0,4,8,11,0,2,3] [] [] t174106 = true := by
  dsimp only [t174106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200792_ok]
  decide +kernel
def t174105 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t174105_ok : checkTreeNode 11 72 12 [9,1,6,11,4,8,0,0,2,3] [] [] t174105 = true := by
  decide +kernel
def t174104 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t174104_ok : checkTreeNode 11 72 12 [9,1,6,0,4,8,0,0,2,3] [11] [] t174104 = true := by
  decide +kernel
def t174103 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t174103_ok : checkTreeNode 11 72 12 [8,1,6,0,4,0,10,11,2,3] [] [] t174103 = true := by
  decide +kernel
def t174102 : CertTree := (.conflictDup 0 3 4 6)
theorem t174102_ok : checkTreeNode 11 72 12 [8,1,6,0,4,11,10,0,2,3] [] [] t174102 = true := by
  decide +kernel
def t174101 : CertTree := (.conflictDup 0 3 3 5)
theorem t174101_ok : checkTreeNode 11 72 12 [8,1,6,11,4,0,10,0,2,3] [] [] t174101 = true := by
  decide +kernel
def t174100 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174100_ok : checkTreeNode 11 72 12 [8,1,6,0,4,0,10,0,2,3] [11] [] t174100 = true := by
  decide +kernel
def t174099 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t174099_ok : checkTreeNode 11 72 12 [8,1,6,0,4,10,0,11,2,3] [] [] t174099 = true := by
  decide +kernel
def t174098 : CertTree := (.branch false t200789 [(3,t200790),(7,t200791)])
theorem t174098_ok : checkTreeNode 11 72 12 [8,1,6,0,4,10,11,0,2,3] [] [] t174098 = true := by
  dsimp only [t174098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200789_ok,t200790_ok,t200791_ok]
  decide +kernel
def t174097 : CertTree := (.conflictDup 0 3 3 5)
theorem t174097_ok : checkTreeNode 11 72 12 [8,1,6,11,4,10,0,0,2,3] [] [] t174097 = true := by
  decide +kernel
def t174096 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t174096_ok : checkTreeNode 11 72 12 [8,1,6,0,4,10,0,0,2,3] [11] [] t174096 = true := by
  decide +kernel
def t139395 : CertTree := (.branch false t174130 [(2,t174131),(3,t174132),(7,t174133)])
theorem t139395_ok : checkTreeNode 11 72 11 [8,1,0,0,4,6,7,0,2,3] [] [] t139395 = true := by
  dsimp only [t139395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174130_ok,t174131_ok,t174132_ok,t174133_ok]
  decide +kernel
def t139394 : CertTree := (.advance 3 5 t174129)
theorem t139394_ok : checkTreeNode 11 72 11 [8,1,0,7,4,6,0,0,2,3] [] [] t139394 = true := by
  dsimp only [t139394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174129_ok]
  decide +kernel
def t139393 : CertTree := (.branch false t174125 [(2,t174126),(3,t174127),(7,t174128)])
theorem t139393_ok : checkTreeNode 11 72 11 [7,1,0,0,4,6,9,0,2,3] [] [] t139393 = true := by
  dsimp only [t139393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174125_ok,t174126_ok,t174127_ok,t174128_ok]
  decide +kernel
def t139392 : CertTree := (.branch false t174121 [(2,t174122),(6,t174123),(7,t174124)])
theorem t139392_ok : checkTreeNode 11 72 11 [7,1,0,9,4,6,0,0,2,3] [] [] t139392 = true := by
  dsimp only [t139392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174121_ok,t174122_ok,t174123_ok,t174124_ok]
  decide +kernel
def t139391 : CertTree := (.branch false t174117 [(2,t174118),(5,t174119),(7,t174120)])
theorem t139391_ok : checkTreeNode 11 72 11 [8,1,0,6,4,0,7,0,2,3] [] [] t139391 = true := by
  dsimp only [t139391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174117_ok,t174118_ok,t174119_ok,t174120_ok]
  decide +kernel
def t139390 : CertTree := (.advance 4 6 t174116)
theorem t139390_ok : checkTreeNode 11 72 11 [8,1,0,6,4,7,0,0,2,3] [] [] t139390 = true := by
  dsimp only [t139390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174116_ok]
  decide +kernel
def t139389 : CertTree := (.branch false t174112 [(2,t174113),(5,t174114),(7,t174115)])
theorem t139389_ok : checkTreeNode 11 72 11 [7,1,0,6,4,0,9,0,2,3] [] [] t139389 = true := by
  dsimp only [t139389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174112_ok,t174113_ok,t174114_ok,t174115_ok]
  decide +kernel
def t139388 : CertTree := (.branch false t174108 [(2,t174109),(6,t174110),(7,t174111)])
theorem t139388_ok : checkTreeNode 11 72 11 [7,1,0,6,4,9,0,0,2,3] [] [] t139388 = true := by
  dsimp only [t139388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174108_ok,t174109_ok,t174110_ok,t174111_ok]
  decide +kernel
def t139387 : CertTree := (.dual 30 [(1,p 0xf18830a410b),(2,p 0xd1483084109),(2,p 0xa4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t139387_ok : checkTreeNode 11 72 11 [0,1,6,0,4,9,8,10,2,3] [] [] t139387 = true := by
  decide +kernel
def t139386 : CertTree := (.conflictDup 1 4 5 7)
theorem t139386_ok : checkTreeNode 11 72 11 [0,1,6,10,4,9,8,0,2,3] [] [] t139386 = true := by
  decide +kernel
def t139385 : CertTree := (.conflictDup 0 3 5 7)
theorem t139385_ok : checkTreeNode 11 72 11 [10,1,6,0,4,9,8,0,2,3] [] [] t139385 = true := by
  decide +kernel
def t139384 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t139384_ok : checkTreeNode 11 72 11 [0,1,6,0,4,9,8,0,2,3] [10] [] t139384 = true := by
  decide +kernel
def t139383 : CertTree := (.conflictDup 4 6 7 9)
theorem t139383_ok : checkTreeNode 11 72 11 [0,1,6,0,4,8,9,10,2,3] [] [] t139383 = true := by
  decide +kernel
def t139382 : CertTree := (.conflictDup 1 4 5 7)
theorem t139382_ok : checkTreeNode 11 72 11 [0,1,6,10,4,8,9,0,2,3] [] [] t139382 = true := by
  decide +kernel
def t139381 : CertTree := (.conflictDup 0 3 5 7)
theorem t139381_ok : checkTreeNode 11 72 11 [10,1,6,0,4,8,9,0,2,3] [] [] t139381 = true := by
  decide +kernel
def t139380 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t139380_ok : checkTreeNode 11 72 11 [0,1,6,0,4,8,9,0,2,3] [10] [] t139380 = true := by
  decide +kernel
def t139379 : CertTree := (.branch false t174104 [(3,t174105),(6,t174106),(7,t174107)])
theorem t139379_ok : checkTreeNode 11 72 11 [9,1,6,0,4,8,0,0,2,3] [] [] t139379 = true := by
  dsimp only [t139379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174104_ok,t174105_ok,t174106_ok,t174107_ok]
  decide +kernel
def t139378 : CertTree := (.conflictDup 0 3 7 10)
theorem t139378_ok : checkTreeNode 11 72 11 [8,1,6,0,4,0,0,10,2,3] [] [] t139378 = true := by
  decide +kernel
def t139377 : CertTree := (.branch false t174100 [(3,t174101),(5,t174102),(7,t174103)])
theorem t139377_ok : checkTreeNode 11 72 11 [8,1,6,0,4,0,10,0,2,3] [] [] t139377 = true := by
  dsimp only [t139377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174100_ok,t174101_ok,t174102_ok,t174103_ok]
  decide +kernel
def t139376 : CertTree := (.branch false t174096 [(3,t174097),(6,t174098),(7,t174099)])
theorem t139376_ok : checkTreeNode 11 72 11 [8,1,6,0,4,10,0,0,2,3] [] [] t139376 = true := by
  dsimp only [t139376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174096_ok,t174097_ok,t174098_ok,t174099_ok]
  decide +kernel
def t139375 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t139375_ok : checkTreeNode 11 72 11 [8,1,6,10,4,0,0,0,2,3] [] [] t139375 = true := by
  decide +kernel
def t139374 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t139374_ok : checkTreeNode 11 72 11 [8,1,6,0,4,0,0,0,2,3] [10] [] t139374 = true := by
  decide +kernel
def t100326 : CertTree := (.advance 4 6 t139395)
theorem t100326_ok : checkTreeNode 11 72 10 [8,1,0,0,4,6,7,0,2,3] [] [] t100326 = true := by
  dsimp only [t100326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139395_ok]
  decide +kernel
def t100325 : CertTree := (.advance 4 6 t139394)
theorem t100325_ok : checkTreeNode 11 72 10 [8,1,0,7,4,6,0,0,2,3] [] [] t100325 = true := by
  dsimp only [t100325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139394_ok]
  decide +kernel
def t100324 : CertTree := (.dual 5000 [(294,p 0x1528e610728f18830a410b),(1765,p 0x1ce7084205)] [])
theorem t100324_ok : checkTreeNode 11 72 10 [0,1,7,0,4,6,0,9,2,3] [] [] t100324 = true := by
  decide +kernel
def t100323 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(5834,p 0x3)] [])
theorem t100323_ok : checkTreeNode 11 72 10 [0,1,7,0,4,6,9,0,2,3] [] [] t100323 = true := by
  decide +kernel
def t100322 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t100322_ok : checkTreeNode 11 72 10 [0,1,7,9,4,6,0,0,2,3] [] [] t100322 = true := by
  decide +kernel
def t100321 : CertTree := (.conflictDup 0 2 4 6)
theorem t100321_ok : checkTreeNode 11 72 10 [9,1,7,0,4,6,0,0,2,3] [] [] t100321 = true := by
  decide +kernel
def t100320 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t100320_ok : checkTreeNode 11 72 10 [0,1,7,0,4,6,0,0,2,3] [9] [] t100320 = true := by
  decide +kernel
def t100319 : CertTree := (.dual 2 [(1,p 0x739c58e18c4),(1,p 0x39ce)] [])
theorem t100319_ok : checkTreeNode 11 72 10 [7,1,0,0,4,6,0,9,2,3] [] [] t100319 = true := by
  decide +kernel
def t100318 : CertTree := (.advance 4 6 t139393)
theorem t100318_ok : checkTreeNode 11 72 10 [7,1,0,0,4,6,9,0,2,3] [] [] t100318 = true := by
  dsimp only [t100318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139393_ok]
  decide +kernel
def t100317 : CertTree := (.advance 4 6 t139392)
theorem t100317_ok : checkTreeNode 11 72 10 [7,1,0,9,4,6,0,0,2,3] [] [] t100317 = true := by
  dsimp only [t100317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139392_ok]
  decide +kernel
def t100316 : CertTree := (.conflictDup 1 3 4 6)
theorem t100316_ok : checkTreeNode 11 72 10 [7,1,9,0,4,6,0,0,2,3] [] [] t100316 = true := by
  decide +kernel
def t100315 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100315_ok : checkTreeNode 11 72 10 [7,1,0,0,4,6,0,0,2,3] [9] [] t100315 = true := by
  decide +kernel
def t100314 : CertTree := (.advance 3 5 t139391)
theorem t100314_ok : checkTreeNode 11 72 10 [8,1,0,6,4,0,7,0,2,3] [] [] t100314 = true := by
  dsimp only [t100314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139391_ok]
  decide +kernel
def t100313 : CertTree := (.advance 3 5 t139390)
theorem t100313_ok : checkTreeNode 11 72 10 [8,1,0,6,4,7,0,0,2,3] [] [] t100313 = true := by
  dsimp only [t100313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139390_ok]
  decide +kernel
def t100312 : CertTree := (.dual 2 [(1,p 0xf18c60e18c4),(1,p 0x1e318c)] [])
theorem t100312_ok : checkTreeNode 11 72 10 [7,1,0,6,4,0,0,9,2,3] [] [] t100312 = true := by
  decide +kernel
def t100311 : CertTree := (.advance 3 5 t139389)
theorem t100311_ok : checkTreeNode 11 72 10 [7,1,0,6,4,0,9,0,2,3] [] [] t100311 = true := by
  dsimp only [t100311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139389_ok]
  decide +kernel
def t100310 : CertTree := (.advance 3 5 t139388)
theorem t100310_ok : checkTreeNode 11 72 10 [7,1,0,6,4,9,0,0,2,3] [] [] t100310 = true := by
  dsimp only [t100310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139388_ok]
  decide +kernel
def t100309 : CertTree := (.conflictDup 1 3 3 5)
theorem t100309_ok : checkTreeNode 11 72 10 [7,1,9,6,4,0,0,0,2,3] [] [] t100309 = true := by
  decide +kernel
def t100308 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100308_ok : checkTreeNode 11 72 10 [7,1,0,6,4,0,0,0,2,3] [9] [] t100308 = true := by
  decide +kernel
def t100307 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t100307_ok : checkTreeNode 11 72 10 [0,1,6,0,4,0,8,9,2,3] [] [] t100307 = true := by
  decide +kernel
def t100306 : CertTree := (.branch false t139384 [(0,t139385),(3,t139386),(7,t139387)])
theorem t100306_ok : checkTreeNode 11 72 10 [0,1,6,0,4,9,8,0,2,3] [] [] t100306 = true := by
  dsimp only [t100306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139384_ok,t139385_ok,t139386_ok,t139387_ok]
  decide +kernel
def t100305 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t100305_ok : checkTreeNode 11 72 10 [0,1,6,9,4,0,8,0,2,3] [] [] t100305 = true := by
  decide +kernel
def t100304 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a2c520c2904),(3333,p 0x318c)] [])
theorem t100304_ok : checkTreeNode 11 72 10 [9,1,6,0,4,0,8,0,2,3] [] [] t100304 = true := by
  decide +kernel
def t100303 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t100303_ok : checkTreeNode 11 72 10 [0,1,6,0,4,0,8,0,2,3] [9] [] t100303 = true := by
  decide +kernel
def t100302 : CertTree := (.dual 5000 [(294,p 0x1528e610728f18830a410b),(1765,p 0x1ce7084205)] [])
theorem t100302_ok : checkTreeNode 11 72 10 [0,1,6,0,4,8,0,9,2,3] [] [] t100302 = true := by
  decide +kernel
def t100301 : CertTree := (.branch false t139380 [(0,t139381),(3,t139382),(7,t139383)])
theorem t100301_ok : checkTreeNode 11 72 10 [0,1,6,0,4,8,9,0,2,3] [] [] t100301 = true := by
  dsimp only [t100301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139380_ok,t139381_ok,t139382_ok,t139383_ok]
  decide +kernel
def t100300 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t100300_ok : checkTreeNode 11 72 10 [0,1,6,9,4,8,0,0,2,3] [] [] t100300 = true := by
  decide +kernel
def t100299 : CertTree := (.advance 0 2 t139379)
theorem t100299_ok : checkTreeNode 11 72 10 [9,1,6,0,4,8,0,0,2,3] [] [] t100299 = true := by
  dsimp only [t100299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139379_ok]
  decide +kernel
def t100298 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t100298_ok : checkTreeNode 11 72 10 [0,1,6,0,4,8,0,0,2,3] [9] [] t100298 = true := by
  decide +kernel
def t100297 : CertTree := (.branch false t139374 [(3,t139375),(5,t139376),(6,t139377),(7,t139378)])
theorem t100297_ok : checkTreeNode 11 72 10 [8,1,6,0,4,0,0,0,2,3] [] [] t100297 = true := by
  dsimp only [t100297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139374_ok,t139375_ok,t139376_ok,t139377_ok,t139378_ok]
  decide +kernel
def t61946 : CertTree := (.conflictDup 5 7 7 10)
theorem t61946_ok : checkTreeNode 11 72 9 [0,1,0,0,4,6,7,8,2,3] [] [] t61946 = true := by
  decide +kernel
def t61945 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61945_ok : checkTreeNode 11 72 9 [0,1,0,8,4,6,7,0,2,3] [] [] t61945 = true := by
  decide +kernel
def t61944 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t61944_ok : checkTreeNode 11 72 9 [0,1,8,0,4,6,7,0,2,3] [] [] t61944 = true := by
  decide +kernel
def t61943 : CertTree := (.advance 0 2 t100326)
theorem t61943_ok : checkTreeNode 11 72 9 [8,1,0,0,4,6,7,0,2,3] [] [] t61943 = true := by
  dsimp only [t61943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100326_ok]
  decide +kernel
def t61942 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t61942_ok : checkTreeNode 11 72 9 [0,1,0,0,4,6,7,0,2,3] [8] [] t61942 = true := by
  decide +kernel
def t61941 : CertTree := (.conflictDup 4 6 7 9)
theorem t61941_ok : checkTreeNode 11 72 9 [0,1,0,7,4,6,0,8,2,3] [] [] t61941 = true := by
  decide +kernel
def t61940 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61940_ok : checkTreeNode 11 72 9 [0,1,0,7,4,6,8,0,2,3] [] [] t61940 = true := by
  decide +kernel
def t61939 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61939_ok : checkTreeNode 11 72 9 [0,1,8,7,4,6,0,0,2,3] [] [] t61939 = true := by
  decide +kernel
def t61938 : CertTree := (.advance 0 2 t100325)
theorem t61938_ok : checkTreeNode 11 72 9 [8,1,0,7,4,6,0,0,2,3] [] [] t61938 = true := by
  dsimp only [t61938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100325_ok]
  decide +kernel
def t61937 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61937_ok : checkTreeNode 11 72 9 [0,1,0,7,4,6,0,0,2,3] [8] [] t61937 = true := by
  decide +kernel
def t61936 : CertTree := (.branch false t100320 [(0,t100321),(3,t100322),(6,t100323),(7,t100324)])
theorem t61936_ok : checkTreeNode 11 72 9 [0,1,7,0,4,6,0,0,2,3] [] [] t61936 = true := by
  dsimp only [t61936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100320_ok,t100321_ok,t100322_ok,t100323_ok,t100324_ok]
  decide +kernel
def t61935 : CertTree := (.branch false t100315 [(2,t100316),(3,t100317),(6,t100318),(7,t100319)])
theorem t61935_ok : checkTreeNode 11 72 9 [7,1,0,0,4,6,0,0,2,3] [] [] t61935 = true := by
  dsimp only [t61935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100315_ok,t100316_ok,t100317_ok,t100318_ok,t100319_ok]
  decide +kernel
def t61934 : CertTree := (.conflictDup 3 5 7 9)
theorem t61934_ok : checkTreeNode 11 72 9 [0,1,0,6,4,0,7,8,2,3] [] [] t61934 = true := by
  decide +kernel
def t61933 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61933_ok : checkTreeNode 11 72 9 [0,1,0,6,4,8,7,0,2,3] [] [] t61933 = true := by
  decide +kernel
def t61932 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61932_ok : checkTreeNode 11 72 9 [0,1,8,6,4,0,7,0,2,3] [] [] t61932 = true := by
  decide +kernel
def t61931 : CertTree := (.advance 0 2 t100314)
theorem t61931_ok : checkTreeNode 11 72 9 [8,1,0,6,4,0,7,0,2,3] [] [] t61931 = true := by
  dsimp only [t61931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100314_ok]
  decide +kernel
def t61930 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61930_ok : checkTreeNode 11 72 9 [0,1,0,6,4,0,7,0,2,3] [8] [] t61930 = true := by
  decide +kernel
def t61929 : CertTree := (.conflictDup 3 5 7 9)
theorem t61929_ok : checkTreeNode 11 72 9 [0,1,0,6,4,7,0,8,2,3] [] [] t61929 = true := by
  decide +kernel
def t61928 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61928_ok : checkTreeNode 11 72 9 [0,1,0,6,4,7,8,0,2,3] [] [] t61928 = true := by
  decide +kernel
def t61927 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61927_ok : checkTreeNode 11 72 9 [0,1,8,6,4,7,0,0,2,3] [] [] t61927 = true := by
  decide +kernel
def t61926 : CertTree := (.advance 0 2 t100313)
theorem t61926_ok : checkTreeNode 11 72 9 [8,1,0,6,4,7,0,0,2,3] [] [] t61926 = true := by
  dsimp only [t61926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100313_ok]
  decide +kernel
def t61925 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61925_ok : checkTreeNode 11 72 9 [0,1,0,6,4,7,0,0,2,3] [8] [] t61925 = true := by
  decide +kernel
def t61924 : CertTree := (.branch false t100308 [(2,t100309),(5,t100310),(6,t100311),(7,t100312)])
theorem t61924_ok : checkTreeNode 11 72 9 [7,1,0,6,4,0,0,0,2,3] [] [] t61924 = true := by
  dsimp only [t61924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100308_ok,t100309_ok,t100310_ok,t100311_ok,t100312_ok]
  decide +kernel
def t61923 : CertTree := (.dual 5000 [(294,p 0x2aa90628f18830a410b),(1765,p 0xf18c6084205)] [])
theorem t61923_ok : checkTreeNode 11 72 9 [0,1,6,0,4,0,0,8,2,3] [] [] t61923 = true := by
  decide +kernel
def t61922 : CertTree := (.branch false t100303 [(0,t100304),(3,t100305),(5,t100306),(7,t100307)])
theorem t61922_ok : checkTreeNode 11 72 9 [0,1,6,0,4,0,8,0,2,3] [] [] t61922 = true := by
  dsimp only [t61922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100303_ok,t100304_ok,t100305_ok,t100306_ok,t100307_ok]
  decide +kernel
def t61921 : CertTree := (.branch false t100298 [(0,t100299),(3,t100300),(6,t100301),(7,t100302)])
theorem t61921_ok : checkTreeNode 11 72 9 [0,1,6,0,4,8,0,0,2,3] [] [] t61921 = true := by
  dsimp only [t61921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100298_ok,t100299_ok,t100300_ok,t100301_ok,t100302_ok]
  decide +kernel
def t61920 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t61920_ok : checkTreeNode 11 72 9 [0,1,6,8,4,0,0,0,2,3] [] [] t61920 = true := by
  decide +kernel
def t61919 : CertTree := (.advance 0 2 t100297)
theorem t61919_ok : checkTreeNode 11 72 9 [8,1,6,0,4,0,0,0,2,3] [] [] t61919 = true := by
  dsimp only [t61919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100297_ok]
  decide +kernel
def t61918 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t61918_ok : checkTreeNode 11 72 9 [0,1,6,0,4,0,0,0,2,3] [8] [] t61918 = true := by
  decide +kernel
def t31701 : CertTree := (.dual 10004 [(667,p 0x2a51cc28e51e68c3109),(1333,p 0x1ce7163863105),(333,p 0x3863105)] [])
theorem t31701_ok : checkTreeNode 11 72 8 [0,1,0,0,4,6,0,7,2,3] [] [] t31701 = true := by
  decide +kernel
def t31700 : CertTree := (.branch false t61942 [(0,t61943),(2,t61944),(3,t61945),(7,t61946)])
theorem t31700_ok : checkTreeNode 11 72 8 [0,1,0,0,4,6,7,0,2,3] [] [] t31700 = true := by
  dsimp only [t31700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61942_ok,t61943_ok,t61944_ok,t61945_ok,t61946_ok]
  decide +kernel
def t31699 : CertTree := (.branch false t61937 [(0,t61938),(2,t61939),(6,t61940),(7,t61941)])
theorem t31699_ok : checkTreeNode 11 72 8 [0,1,0,7,4,6,0,0,2,3] [] [] t31699 = true := by
  dsimp only [t31699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61937_ok,t61938_ok,t61939_ok,t61940_ok,t61941_ok]
  decide +kernel
def t31698 : CertTree := (.advance 1 3 t61936)
theorem t31698_ok : checkTreeNode 11 72 8 [0,1,7,0,4,6,0,0,2,3] [] [] t31698 = true := by
  dsimp only [t31698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61936_ok]
  decide +kernel
def t31697 : CertTree := (.advance 0 2 t61935)
theorem t31697_ok : checkTreeNode 11 72 8 [7,1,0,0,4,6,0,0,2,3] [] [] t31697 = true := by
  dsimp only [t31697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61935_ok]
  decide +kernel
def t31696 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t31696_ok : checkTreeNode 11 72 8 [0,1,0,0,4,6,0,0,2,3] [7] [] t31696 = true := by
  decide +kernel
def t31695 : CertTree := (.dual 5000 [(145,p 0x2aa90628731068a310b),(507,p 0x2678c628631058a3107),(1377,p 0x78c6305)] [])
theorem t31695_ok : checkTreeNode 11 72 8 [0,1,0,6,4,0,0,7,2,3] [] [] t31695 = true := by
  decide +kernel
def t31694 : CertTree := (.branch false t61930 [(0,t61931),(2,t61932),(5,t61933),(7,t61934)])
theorem t31694_ok : checkTreeNode 11 72 8 [0,1,0,6,4,0,7,0,2,3] [] [] t31694 = true := by
  dsimp only [t31694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61930_ok,t61931_ok,t61932_ok,t61933_ok,t61934_ok]
  decide +kernel
def t31693 : CertTree := (.branch false t61925 [(0,t61926),(2,t61927),(6,t61928),(7,t61929)])
theorem t31693_ok : checkTreeNode 11 72 8 [0,1,0,6,4,7,0,0,2,3] [] [] t31693 = true := by
  dsimp only [t31693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61925_ok,t61926_ok,t61927_ok,t61928_ok,t61929_ok]
  decide +kernel
def t31692 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t31692_ok : checkTreeNode 11 72 8 [0,1,7,6,4,0,0,0,2,3] [] [] t31692 = true := by
  decide +kernel
def t31691 : CertTree := (.advance 0 2 t61924)
theorem t31691_ok : checkTreeNode 11 72 8 [7,1,0,6,4,0,0,0,2,3] [] [] t31691 = true := by
  dsimp only [t31691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61924_ok]
  decide +kernel
def t31690 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t31690_ok : checkTreeNode 11 72 8 [0,1,0,6,4,0,0,0,2,3] [7] [] t31690 = true := by
  decide +kernel
def t31689 : CertTree := (.branch false t61918 [(0,t61919),(3,t61920),(5,t61921),(6,t61922),(7,t61923)])
theorem t31689_ok : checkTreeNode 11 72 8 [0,1,6,0,4,0,0,0,2,3] [] [] t31689 = true := by
  dsimp only [t31689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61918_ok,t61919_ok,t61920_ok,t61921_ok,t61922_ok,t61923_ok]
  decide +kernel
def t13299 : CertTree := (.branch false t31696 [(0,t31697),(2,t31698),(3,t31699),(6,t31700),(7,t31701)])
theorem t13299_ok : checkTreeNode 11 72 7 [0,1,0,0,4,6,0,0,2,3] [] [] t13299 = true := by
  dsimp only [t13299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31696_ok,t31697_ok,t31698_ok,t31699_ok,t31700_ok,t31701_ok]
  decide +kernel
def t13298 : CertTree := (.branch false t31690 [(0,t31691),(2,t31692),(5,t31693),(6,t31694),(7,t31695)])
theorem t13298_ok : checkTreeNode 11 72 7 [0,1,0,6,4,0,0,0,2,3] [] [] t13298 = true := by
  dsimp only [t13298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31690_ok,t31691_ok,t31692_ok,t31693_ok,t31694_ok,t31695_ok]
  decide +kernel
def t13297 : CertTree := (.advance 1 3 t31689)
theorem t13297_ok : checkTreeNode 11 72 7 [0,1,6,0,4,0,0,0,2,3] [] [] t13297 = true := by
  dsimp only [t13297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31689_ok]
  decide +kernel
end Pure11L72
