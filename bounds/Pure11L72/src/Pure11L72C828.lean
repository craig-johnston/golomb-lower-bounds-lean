import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227571 : CertTree := (.conflictDup 0 3 7 10)
theorem t227571_ok : checkTreeNode 11 72 16 [3,1,15,7,2,12,10,8,5,6] [] [] t227571 = true := by
  decide +kernel
def t227570 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227570_ok : checkTreeNode 11 72 16 [3,1,0,7,2,12,10,8,5,6] [15] [] t227570 = true := by
  decide +kernel
def t224081 : CertTree := (.conflictDup 0 3 7 10)
theorem t224081_ok : checkTreeNode 11 72 15 [3,1,14,13,2,8,9,7,5,6] [] [] t224081 = true := by
  decide +kernel
def t224080 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224080_ok : checkTreeNode 11 72 15 [3,1,0,13,2,8,9,7,5,6] [14] [] t224080 = true := by
  decide +kernel
def t224079 : CertTree := (.conflictDup 0 3 7 10)
theorem t224079_ok : checkTreeNode 11 72 15 [3,1,14,8,2,13,9,7,5,6] [] [] t224079 = true := by
  decide +kernel
def t224078 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224078_ok : checkTreeNode 11 72 15 [3,1,0,8,2,13,9,7,5,6] [14] [] t224078 = true := by
  decide +kernel
def t224077 : CertTree := (.conflictDup 2 4 7 10)
theorem t224077_ok : checkTreeNode 11 72 15 [3,1,14,10,2,7,8,13,5,6] [] [] t224077 = true := by
  decide +kernel
def t224076 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224076_ok : checkTreeNode 11 72 15 [3,1,0,10,2,7,8,13,5,6] [14] [] t224076 = true := by
  decide +kernel
def t224075 : CertTree := (.conflictDup 2 5 7 10)
theorem t224075_ok : checkTreeNode 11 72 15 [3,1,14,8,2,7,12,13,5,6] [] [] t224075 = true := by
  decide +kernel
def t224074 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224074_ok : checkTreeNode 11 72 15 [3,1,0,8,2,7,12,13,5,6] [14] [] t224074 = true := by
  decide +kernel
def t224073 : CertTree := (.branch false t227570 [(2,t227571)])
theorem t224073_ok : checkTreeNode 11 72 15 [3,1,0,7,2,12,10,8,5,6] [] [] t224073 = true := by
  dsimp only [t224073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227570_ok,t227571_ok]
  decide +kernel
def t224072 : CertTree := (.conflictDup 1 5 7 10)
theorem t224072_ok : checkTreeNode 11 72 15 [3,1,14,7,2,8,12,13,5,6] [] [] t224072 = true := by
  decide +kernel
def t224071 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224071_ok : checkTreeNode 11 72 15 [3,1,0,7,2,8,12,13,5,6] [14] [] t224071 = true := by
  decide +kernel
def t215812 : CertTree := (.branch false t224080 [(2,t224081)])
theorem t215812_ok : checkTreeNode 11 72 14 [3,1,0,13,2,8,9,7,5,6] [] [] t215812 = true := by
  dsimp only [t215812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224080_ok,t224081_ok]
  decide +kernel
def t215811 : CertTree := (.conflictDup 0 3 5 7)
theorem t215811_ok : checkTreeNode 11 72 14 [3,1,13,0,2,8,9,7,5,6] [] [] t215811 = true := by
  decide +kernel
def t215810 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t215810_ok : checkTreeNode 11 72 14 [3,1,0,0,2,8,9,7,5,6] [13] [] t215810 = true := by
  decide +kernel
def t215809 : CertTree := (.branch false t224078 [(2,t224079)])
theorem t215809_ok : checkTreeNode 11 72 14 [3,1,0,8,2,13,9,7,5,6] [] [] t215809 = true := by
  dsimp only [t215809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224078_ok,t224079_ok]
  decide +kernel
def t215808 : CertTree := (.conflictDup 0 5 6 10)
theorem t215808_ok : checkTreeNode 11 72 14 [3,1,13,8,2,0,9,7,5,6] [] [] t215808 = true := by
  decide +kernel
def t215807 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215807_ok : checkTreeNode 11 72 14 [3,1,0,8,2,0,9,7,5,6] [13] [] t215807 = true := by
  decide +kernel
def t215806 : CertTree := (.conflictDup 4 6 7 9)
theorem t215806_ok : checkTreeNode 11 72 14 [3,1,8,0,2,13,7,10,5,6] [] [] t215806 = true := by
  decide +kernel
def t215805 : CertTree := (.conflictDup 2 4 7 10)
theorem t215805_ok : checkTreeNode 11 72 14 [3,1,8,13,2,0,7,10,5,6] [] [] t215805 = true := by
  decide +kernel
def t215804 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215804_ok : checkTreeNode 11 72 14 [3,1,8,0,2,0,7,10,5,6] [13] [] t215804 = true := by
  decide +kernel
def t215803 : CertTree := (.branch false t224076 [(2,t224077)])
theorem t215803_ok : checkTreeNode 11 72 14 [3,1,0,10,2,7,8,13,5,6] [] [] t215803 = true := by
  dsimp only [t215803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224076_ok,t224077_ok]
  decide +kernel
def t215802 : CertTree := (.conflictDup 0 3 4 7)
theorem t215802_ok : checkTreeNode 11 72 14 [3,1,13,10,2,7,8,0,5,6] [] [] t215802 = true := by
  decide +kernel
def t215801 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215801_ok : checkTreeNode 11 72 14 [3,1,0,10,2,7,8,0,5,6] [13] [] t215801 = true := by
  decide +kernel
def t215800 : CertTree := (.branch false t224074 [(2,t224075)])
theorem t215800_ok : checkTreeNode 11 72 14 [3,1,0,8,2,7,12,13,5,6] [] [] t215800 = true := by
  dsimp only [t215800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224074_ok,t224075_ok]
  decide +kernel
def t215799 : CertTree := (.conflictDup 2 4 4 7)
theorem t215799_ok : checkTreeNode 11 72 14 [3,1,13,8,2,7,12,0,5,6] [] [] t215799 = true := by
  decide +kernel
def t215798 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215798_ok : checkTreeNode 11 72 14 [3,1,0,8,2,7,12,0,5,6] [13] [] t215798 = true := by
  decide +kernel
def t215797 : CertTree := (.advance 4 6 t224073)
theorem t215797_ok : checkTreeNode 11 72 14 [3,1,0,7,2,12,10,8,5,6] [] [] t215797 = true := by
  dsimp only [t215797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224073_ok]
  decide +kernel
def t215796 : CertTree := (.conflictDup 5 7 7 9)
theorem t215796_ok : checkTreeNode 11 72 14 [3,1,0,7,2,10,8,13,5,6] [] [] t215796 = true := by
  decide +kernel
def t215795 : CertTree := (.conflictDup 2 4 4 7)
theorem t215795_ok : checkTreeNode 11 72 14 [3,1,13,7,2,10,8,0,5,6] [] [] t215795 = true := by
  decide +kernel
def t215794 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215794_ok : checkTreeNode 11 72 14 [3,1,0,7,2,10,8,0,5,6] [13] [] t215794 = true := by
  decide +kernel
def t215793 : CertTree := (.branch false t224071 [(2,t224072)])
theorem t215793_ok : checkTreeNode 11 72 14 [3,1,0,7,2,8,12,13,5,6] [] [] t215793 = true := by
  dsimp only [t215793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224071_ok,t224072_ok]
  decide +kernel
def t215792 : CertTree := (.conflictDup 2 4 5 7)
theorem t215792_ok : checkTreeNode 11 72 14 [3,1,13,7,2,8,12,0,5,6] [] [] t215792 = true := by
  decide +kernel
def t215791 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215791_ok : checkTreeNode 11 72 14 [3,1,0,7,2,8,12,0,5,6] [13] [] t215791 = true := by
  decide +kernel
def t215790 : CertTree := (.conflictDup 4 6 6 8)
theorem t215790_ok : checkTreeNode 11 72 14 [3,1,0,8,2,13,9,6,5,7] [] [] t215790 = true := by
  decide +kernel
def t215789 : CertTree := (.conflictDup 0 5 6 10)
theorem t215789_ok : checkTreeNode 11 72 14 [3,1,13,8,2,0,9,6,5,7] [] [] t215789 = true := by
  decide +kernel
def t215788 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215788_ok : checkTreeNode 11 72 14 [3,1,0,8,2,0,9,6,5,7] [13] [] t215788 = true := by
  decide +kernel
def t215787 : CertTree := (.conflictDup 3 7 7 10)
theorem t215787_ok : checkTreeNode 11 72 14 [3,1,0,9,2,8,6,13,5,7] [] [] t215787 = true := by
  decide +kernel
def t215786 : CertTree := (.conflictDup 1 3 5 7)
theorem t215786_ok : checkTreeNode 11 72 14 [3,1,13,9,2,8,6,0,5,7] [] [] t215786 = true := by
  decide +kernel
def t215785 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215785_ok : checkTreeNode 11 72 14 [3,1,0,9,2,8,6,0,5,7] [13] [] t215785 = true := by
  decide +kernel
def t215784 : CertTree := (.conflictDup 3 7 7 10)
theorem t215784_ok : checkTreeNode 11 72 14 [3,1,0,8,2,9,6,13,5,7] [] [] t215784 = true := by
  decide +kernel
def t215783 : CertTree := (.conflictDup 0 3 4 7)
theorem t215783_ok : checkTreeNode 11 72 14 [3,1,13,8,2,9,6,0,5,7] [] [] t215783 = true := by
  decide +kernel
def t215782 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215782_ok : checkTreeNode 11 72 14 [3,1,0,8,2,9,6,0,5,7] [13] [] t215782 = true := by
  decide +kernel
def t199147 : CertTree := (.branch false t215810 [(2,t215811),(3,t215812)])
theorem t199147_ok : checkTreeNode 11 72 13 [3,1,0,0,2,8,9,7,5,6] [] [] t199147 = true := by
  dsimp only [t199147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215810_ok,t215811_ok,t215812_ok]
  decide +kernel
def t199146 : CertTree := (.branch false t215807 [(2,t215808),(5,t215809)])
theorem t199146_ok : checkTreeNode 11 72 13 [3,1,0,8,2,0,9,7,5,6] [] [] t199146 = true := by
  dsimp only [t199146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215807_ok,t215808_ok,t215809_ok]
  decide +kernel
def t199145 : CertTree := (.conflictDup 3 5 7 9)
theorem t199145_ok : checkTreeNode 11 72 13 [3,1,0,12,2,8,7,9,5,6] [] [] t199145 = true := by
  decide +kernel
def t199144 : CertTree := (.conflictDup 0 3 6 8)
theorem t199144_ok : checkTreeNode 11 72 13 [3,1,12,0,2,8,7,9,5,6] [] [] t199144 = true := by
  decide +kernel
def t199143 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199143_ok : checkTreeNode 11 72 13 [3,1,0,0,2,8,7,9,5,6] [12] [] t199143 = true := by
  decide +kernel
def t199142 : CertTree := (.conflictDup 4 6 7 9)
theorem t199142_ok : checkTreeNode 11 72 13 [3,1,0,8,2,12,7,9,5,6] [] [] t199142 = true := by
  decide +kernel
def t199141 : CertTree := (.conflictDup 2 4 7 10)
theorem t199141_ok : checkTreeNode 11 72 13 [3,1,12,8,2,0,7,9,5,6] [] [] t199141 = true := by
  decide +kernel
def t199140 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199140_ok : checkTreeNode 11 72 13 [3,1,0,8,2,0,7,9,5,6] [12] [] t199140 = true := by
  decide +kernel
def t199139 : CertTree := (.branch false t215804 [(3,t215805),(5,t215806)])
theorem t199139_ok : checkTreeNode 11 72 13 [3,1,8,0,2,0,7,10,5,6] [] [] t199139 = true := by
  dsimp only [t199139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215804_ok,t215805_ok,t215806_ok]
  decide +kernel
def t199138 : CertTree := (.branch false t215801 [(2,t215802),(7,t215803)])
theorem t199138_ok : checkTreeNode 11 72 13 [3,1,0,10,2,7,8,0,5,6] [] [] t199138 = true := by
  dsimp only [t199138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215801_ok,t215802_ok,t215803_ok]
  decide +kernel
def t199137 : CertTree := (.conflictDup 3 6 7 9)
theorem t199137_ok : checkTreeNode 11 72 13 [3,1,0,8,2,7,0,12,5,6] [] [] t199137 = true := by
  decide +kernel
def t199136 : CertTree := (.branch false t215798 [(2,t215799),(7,t215800)])
theorem t199136_ok : checkTreeNode 11 72 13 [3,1,0,8,2,7,12,0,5,6] [] [] t199136 = true := by
  dsimp only [t199136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215798_ok,t215799_ok,t215800_ok]
  decide +kernel
def t199135 : CertTree := (.dual 2 [(1,p 0x2639ce)] [])
theorem t199135_ok : checkTreeNode 11 72 13 [3,1,12,8,2,7,0,0,5,6] [] [] t199135 = true := by
  decide +kernel
def t199134 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199134_ok : checkTreeNode 11 72 13 [3,1,0,8,2,7,0,0,5,6] [12] [] t199134 = true := by
  decide +kernel
def t199133 : CertTree := (.advance 7 9 t215797)
theorem t199133_ok : checkTreeNode 11 72 13 [3,1,0,7,2,12,10,8,5,6] [] [] t199133 = true := by
  dsimp only [t199133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215797_ok]
  decide +kernel
def t199132 : CertTree := (.conflictDup 2 4 7 10)
theorem t199132_ok : checkTreeNode 11 72 13 [3,1,12,7,2,0,10,8,5,6] [] [] t199132 = true := by
  decide +kernel
def t199131 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199131_ok : checkTreeNode 11 72 13 [3,1,0,7,2,0,10,8,5,6] [12] [] t199131 = true := by
  decide +kernel
def t199130 : CertTree := (.conflictDup 3 6 7 10)
theorem t199130_ok : checkTreeNode 11 72 13 [3,1,0,7,2,12,8,10,5,6] [] [] t199130 = true := by
  decide +kernel
def t199129 : CertTree := (.conflictDup 2 5 7 10)
theorem t199129_ok : checkTreeNode 11 72 13 [3,1,12,7,2,0,8,10,5,6] [] [] t199129 = true := by
  decide +kernel
def t199128 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199128_ok : checkTreeNode 11 72 13 [3,1,0,7,2,0,8,10,5,6] [12] [] t199128 = true := by
  decide +kernel
def t199127 : CertTree := (.branch false t215794 [(2,t215795),(7,t215796)])
theorem t199127_ok : checkTreeNode 11 72 13 [3,1,0,7,2,10,8,0,5,6] [] [] t199127 = true := by
  dsimp only [t199127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215794_ok,t215795_ok,t215796_ok]
  decide +kernel
def t199126 : CertTree := (.conflictDup 3 6 7 9)
theorem t199126_ok : checkTreeNode 11 72 13 [3,1,0,7,2,8,0,12,5,6] [] [] t199126 = true := by
  decide +kernel
def t199125 : CertTree := (.branch false t215791 [(2,t215792),(7,t215793)])
theorem t199125_ok : checkTreeNode 11 72 13 [3,1,0,7,2,8,12,0,5,6] [] [] t199125 = true := by
  dsimp only [t199125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215791_ok,t215792_ok,t215793_ok]
  decide +kernel
def t199124 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t199124_ok : checkTreeNode 11 72 13 [3,1,12,7,2,8,0,0,5,6] [] [] t199124 = true := by
  decide +kernel
def t199123 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199123_ok : checkTreeNode 11 72 13 [3,1,0,7,2,8,0,0,5,6] [12] [] t199123 = true := by
  decide +kernel
def t199122 : CertTree := (.branch false t215788 [(2,t215789),(5,t215790)])
theorem t199122_ok : checkTreeNode 11 72 13 [3,1,0,8,2,0,9,6,5,7] [] [] t199122 = true := by
  dsimp only [t199122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215788_ok,t215789_ok,t215790_ok]
  decide +kernel
def t199121 : CertTree := (.conflictDup 3 6 6 9)
theorem t199121_ok : checkTreeNode 11 72 13 [3,1,0,7,2,12,10,6,5,8] [] [] t199121 = true := by
  decide +kernel
def t199120 : CertTree := (.conflictDup 1 3 8 10)
theorem t199120_ok : checkTreeNode 11 72 13 [3,1,12,7,2,0,10,6,5,8] [] [] t199120 = true := by
  decide +kernel
def t199119 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199119_ok : checkTreeNode 11 72 13 [3,1,0,7,2,0,10,6,5,8] [12] [] t199119 = true := by
  decide +kernel
def t199118 : CertTree := (.branch false t215785 [(2,t215786),(7,t215787)])
theorem t199118_ok : checkTreeNode 11 72 13 [3,1,0,9,2,8,6,0,5,7] [] [] t199118 = true := by
  dsimp only [t199118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215785_ok,t215786_ok,t215787_ok]
  decide +kernel
def t199117 : CertTree := (.branch false t215782 [(2,t215783),(7,t215784)])
theorem t199117_ok : checkTreeNode 11 72 13 [3,1,0,8,2,9,6,0,5,7] [] [] t199117 = true := by
  dsimp only [t199117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215782_ok,t215783_ok,t215784_ok]
  decide +kernel
def t171844 : CertTree := (.advance 7 9 t199147)
theorem t171844_ok : checkTreeNode 11 72 12 [3,1,0,0,2,8,9,7,5,6] [] [] t171844 = true := by
  dsimp only [t171844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199147_ok]
  decide +kernel
def t171843 : CertTree := (.advance 7 9 t199146)
theorem t171843_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,9,7,5,6] [] [] t171843 = true := by
  dsimp only [t171843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199146_ok]
  decide +kernel
def t171842 : CertTree := (.branch false t199143 [(2,t199144),(3,t199145)])
theorem t171842_ok : checkTreeNode 11 72 12 [3,1,0,0,2,8,7,9,5,6] [] [] t171842 = true := by
  dsimp only [t171842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199143_ok,t199144_ok,t199145_ok]
  decide +kernel
def t171841 : CertTree := (.branch false t199140 [(2,t199141),(5,t199142)])
theorem t171841_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,7,9,5,6] [] [] t171841 = true := by
  dsimp only [t171841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199140_ok,t199141_ok,t199142_ok]
  decide +kernel
def t171840 : CertTree := (.advance 0 3 t199139)
theorem t171840_ok : checkTreeNode 11 72 12 [3,1,8,0,2,0,7,10,5,6] [] [] t171840 = true := by
  dsimp only [t171840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199139_ok]
  decide +kernel
def t171839 : CertTree := (.advance 3 5 t199138)
theorem t171839_ok : checkTreeNode 11 72 12 [3,1,0,10,2,7,8,0,5,6] [] [] t171839 = true := by
  dsimp only [t171839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199138_ok]
  decide +kernel
def t171838 : CertTree := (.branch false t199134 [(2,t199135),(6,t199136),(7,t199137)])
theorem t171838_ok : checkTreeNode 11 72 12 [3,1,0,8,2,7,0,0,5,6] [] [] t171838 = true := by
  dsimp only [t171838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199134_ok,t199135_ok,t199136_ok,t199137_ok]
  decide +kernel
def t171837 : CertTree := (.branch false t199131 [(2,t199132),(5,t199133)])
theorem t171837_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,10,8,5,6] [] [] t171837 = true := by
  dsimp only [t171837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199131_ok,t199132_ok,t199133_ok]
  decide +kernel
def t171836 : CertTree := (.branch false t199128 [(2,t199129),(5,t199130)])
theorem t171836_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,8,10,5,6] [] [] t171836 = true := by
  dsimp only [t171836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199128_ok,t199129_ok,t199130_ok]
  decide +kernel
def t171835 : CertTree := (.advance 4 6 t199127)
theorem t171835_ok : checkTreeNode 11 72 12 [3,1,0,7,2,10,8,0,5,6] [] [] t171835 = true := by
  dsimp only [t171835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199127_ok]
  decide +kernel
def t171834 : CertTree := (.branch false t199123 [(2,t199124),(6,t199125),(7,t199126)])
theorem t171834_ok : checkTreeNode 11 72 12 [3,1,0,7,2,8,0,0,5,6] [] [] t171834 = true := by
  dsimp only [t171834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199123_ok,t199124_ok,t199125_ok,t199126_ok]
  decide +kernel
def t171833 : CertTree := (.advance 8 10 t199122)
theorem t171833_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,9,6,5,7] [] [] t171833 = true := by
  dsimp only [t171833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199122_ok]
  decide +kernel
def t171832 : CertTree := (.branch false t199119 [(2,t199120),(5,t199121)])
theorem t171832_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,10,6,5,8] [] [] t171832 = true := by
  dsimp only [t171832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199119_ok,t199120_ok,t199121_ok]
  decide +kernel
def t171831 : CertTree := (.advance 8 10 t199118)
theorem t171831_ok : checkTreeNode 11 72 12 [3,1,0,9,2,8,6,0,5,7] [] [] t171831 = true := by
  dsimp only [t171831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199118_ok]
  decide +kernel
def t171830 : CertTree := (.conflictDup 3 6 7 10)
theorem t171830_ok : checkTreeNode 11 72 12 [3,1,0,8,2,11,6,9,5,7] [] [] t171830 = true := by
  decide +kernel
def t171829 : CertTree := (.conflictDup 1 3 8 10)
theorem t171829_ok : checkTreeNode 11 72 12 [3,1,11,8,2,0,6,9,5,7] [] [] t171829 = true := by
  decide +kernel
def t171828 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171828_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,6,9,5,7] [11] [] t171828 = true := by
  decide +kernel
def t171827 : CertTree := (.advance 8 10 t199117)
theorem t171827_ok : checkTreeNode 11 72 12 [3,1,0,8,2,9,6,0,5,7] [] [] t171827 = true := by
  dsimp only [t171827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199117_ok]
  decide +kernel
def t136481 : CertTree := (.advance 8 10 t171844)
theorem t136481_ok : checkTreeNode 11 72 11 [3,1,0,0,2,8,9,7,5,6] [] [] t136481 = true := by
  dsimp only [t136481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171844_ok]
  decide +kernel
def t136480 : CertTree := (.advance 8 10 t171843)
theorem t136480_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,9,7,5,6] [] [] t136480 = true := by
  dsimp only [t136480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171843_ok]
  decide +kernel
def t136479 : CertTree := (.advance 8 10 t171842)
theorem t136479_ok : checkTreeNode 11 72 11 [3,1,0,0,2,8,7,9,5,6] [] [] t136479 = true := by
  dsimp only [t136479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171842_ok]
  decide +kernel
def t136478 : CertTree := (.advance 8 10 t171841)
theorem t136478_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,7,9,5,6] [] [] t136478 = true := by
  dsimp only [t136478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171841_ok]
  decide +kernel
def t136477 : CertTree := (.advance 8 10 t171840)
theorem t136477_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,7,10,5,6] [] [] t136477 = true := by
  dsimp only [t136477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171840_ok]
  decide +kernel
def t136476 : CertTree := (.conflictDup 0 3 4 6)
theorem t136476_ok : checkTreeNode 11 72 11 [3,1,8,0,2,10,7,0,5,6] [] [] t136476 = true := by
  decide +kernel
def t136475 : CertTree := (.conflictDup 0 3 3 5)
theorem t136475_ok : checkTreeNode 11 72 11 [3,1,8,10,2,0,7,0,5,6] [] [] t136475 = true := by
  decide +kernel
def t136474 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136474_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,7,0,5,6] [10] [] t136474 = true := by
  decide +kernel
def t136473 : CertTree := (.conflictDup 4 7 7 10)
theorem t136473_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,10,8,5,6] [] [] t136473 = true := by
  decide +kernel
def t136472 : CertTree := (.conflictDup 3 6 7 10)
theorem t136472_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,0,8,5,6] [] [] t136472 = true := by
  decide +kernel
def t136471 : CertTree := (.conflictDup 1 3 8 10)
theorem t136471_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,0,8,5,6] [] [] t136471 = true := by
  decide +kernel
def t136470 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136470_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,0,8,5,6] [10] [] t136470 = true := by
  decide +kernel
def t136469 : CertTree := (.conflictDup 5 7 7 9)
theorem t136469_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,8,10,5,6] [] [] t136469 = true := by
  decide +kernel
def t136468 : CertTree := (.advance 8 10 t171839)
theorem t136468_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,8,0,5,6] [] [] t136468 = true := by
  dsimp only [t136468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171839_ok]
  decide +kernel
def t136467 : CertTree := (.conflictDup 1 3 8 10)
theorem t136467_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,8,0,5,6] [] [] t136467 = true := by
  decide +kernel
def t136466 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136466_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,8,0,5,6] [10] [] t136466 = true := by
  decide +kernel
def t136465 : CertTree := (.advance 8 10 t171838)
theorem t136465_ok : checkTreeNode 11 72 11 [3,1,0,8,2,7,0,0,5,6] [] [] t136465 = true := by
  dsimp only [t136465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171838_ok]
  decide +kernel
def t136464 : CertTree := (.advance 8 10 t171837)
theorem t136464_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,10,8,5,6] [] [] t136464 = true := by
  dsimp only [t136464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171837_ok]
  decide +kernel
def t136463 : CertTree := (.conflictDup 3 6 7 10)
theorem t136463_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,0,8,5,6] [] [] t136463 = true := by
  decide +kernel
def t136462 : CertTree := (.conflictDup 1 3 8 10)
theorem t136462_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,0,8,5,6] [] [] t136462 = true := by
  decide +kernel
def t136461 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136461_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,0,8,5,6] [10] [] t136461 = true := by
  decide +kernel
def t136460 : CertTree := (.advance 8 10 t171836)
theorem t136460_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,8,10,5,6] [] [] t136460 = true := by
  dsimp only [t136460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171836_ok]
  decide +kernel
def t136459 : CertTree := (.advance 8 10 t171835)
theorem t136459_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,8,0,5,6] [] [] t136459 = true := by
  dsimp only [t136459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171835_ok]
  decide +kernel
def t136458 : CertTree := (.conflictDup 1 3 8 10)
theorem t136458_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,8,0,5,6] [] [] t136458 = true := by
  decide +kernel
def t136457 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136457_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,8,0,5,6] [10] [] t136457 = true := by
  decide +kernel
def t136456 : CertTree := (.advance 8 10 t171834)
theorem t136456_ok : checkTreeNode 11 72 11 [3,1,0,7,2,8,0,0,5,6] [] [] t136456 = true := by
  dsimp only [t136456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171834_ok]
  decide +kernel
def t136455 : CertTree := (.advance 7 9 t171833)
theorem t136455_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,9,6,5,7] [] [] t136455 = true := by
  dsimp only [t136455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171833_ok]
  decide +kernel
def t136454 : CertTree := (.conflictDup 4 7 7 10)
theorem t136454_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,10,6,5,8] [] [] t136454 = true := by
  decide +kernel
def t136453 : CertTree := (.conflictDup 3 6 7 10)
theorem t136453_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,0,6,5,8] [] [] t136453 = true := by
  decide +kernel
def t136452 : CertTree := (.conflictDup 1 3 7 9)
theorem t136452_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,0,6,5,8] [] [] t136452 = true := by
  decide +kernel
def t136451 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136451_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,0,6,5,8] [10] [] t136451 = true := by
  decide +kernel
def t136450 : CertTree := (.advance 7 9 t171832)
theorem t136450_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,10,6,5,8] [] [] t136450 = true := by
  dsimp only [t136450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171832_ok]
  decide +kernel
def t136449 : CertTree := (.conflictDup 3 6 7 10)
theorem t136449_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,0,6,5,8] [] [] t136449 = true := by
  decide +kernel
def t136448 : CertTree := (.conflictDup 2 5 7 10)
theorem t136448_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,0,6,5,8] [] [] t136448 = true := by
  decide +kernel
def t136447 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136447_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,0,6,5,8] [10] [] t136447 = true := by
  decide +kernel
def t136446 : CertTree := (.conflictDup 4 6 8 10)
theorem t136446_ok : checkTreeNode 11 72 11 [3,1,0,9,2,10,6,8,5,7] [] [] t136446 = true := by
  decide +kernel
def t136445 : CertTree := (.conflictDup 1 4 7 10)
theorem t136445_ok : checkTreeNode 11 72 11 [3,1,10,9,2,0,6,8,5,7] [] [] t136445 = true := by
  decide +kernel
def t136444 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t136444_ok : checkTreeNode 11 72 11 [3,1,0,9,2,0,6,8,5,7] [10] [] t136444 = true := by
  decide +kernel
def t136443 : CertTree := (.advance 3 5 t171831)
theorem t136443_ok : checkTreeNode 11 72 11 [3,1,0,9,2,8,6,0,5,7] [] [] t136443 = true := by
  dsimp only [t136443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171831_ok]
  decide +kernel
def t136442 : CertTree := (.branch false t171828 [(2,t171829),(5,t171830)])
theorem t136442_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,6,9,5,7] [] [] t136442 = true := by
  dsimp only [t136442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171828_ok,t171829_ok,t171830_ok]
  decide +kernel
def t136441 : CertTree := (.advance 4 6 t171827)
theorem t136441_ok : checkTreeNode 11 72 11 [3,1,0,8,2,9,6,0,5,7] [] [] t136441 = true := by
  dsimp only [t136441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171827_ok]
  decide +kernel
def t97640 : CertTree := (.conflictDup 4 6 8 10)
theorem t97640_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,8,7,5,6] [] [] t97640 = true := by
  decide +kernel
def t97639 : CertTree := (.conflictDup 3 5 8 10)
theorem t97639_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,8,7,5,6] [] [] t97639 = true := by
  decide +kernel
def t97638 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t97638_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,8,7,5,6] [] [] t97638 = true := by
  decide +kernel
def t97637 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97637_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,8,7,5,6] [9] [] t97637 = true := by
  decide +kernel
def t97636 : CertTree := (.advance 4 6 t136481)
theorem t97636_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,9,7,5,6] [] [] t97636 = true := by
  dsimp only [t97636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136481_ok]
  decide +kernel
def t97635 : CertTree := (.conflictDup 3 5 8 10)
theorem t97635_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,0,7,5,6] [] [] t97635 = true := by
  decide +kernel
def t97634 : CertTree := (.conflictDup 1 3 4 6)
theorem t97634_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,0,7,5,6] [] [] t97634 = true := by
  decide +kernel
def t97633 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97633_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,0,7,5,6] [9] [] t97633 = true := by
  decide +kernel
def t97632 : CertTree := (.advance 3 5 t136480)
theorem t97632_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,9,7,5,6] [] [] t97632 = true := by
  dsimp only [t97632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136480_ok]
  decide +kernel
def t97631 : CertTree := (.conflictDup 4 6 8 10)
theorem t97631_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,0,7,5,6] [] [] t97631 = true := by
  decide +kernel
def t97630 : CertTree := (.conflictDup 1 4 7 10)
theorem t97630_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,0,7,5,6] [] [] t97630 = true := by
  decide +kernel
def t97629 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97629_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,0,7,5,6] [9] [] t97629 = true := by
  decide +kernel
def t97628 : CertTree := (.conflictDup 4 6 8 10)
theorem t97628_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,7,8,5,6] [] [] t97628 = true := by
  decide +kernel
def t97627 : CertTree := (.conflictDup 3 5 8 10)
theorem t97627_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,7,8,5,6] [] [] t97627 = true := by
  decide +kernel
def t97626 : CertTree := (.conflictDup 0 3 7 9)
theorem t97626_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,7,8,5,6] [] [] t97626 = true := by
  decide +kernel
def t97625 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97625_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,7,8,5,6] [9] [] t97625 = true := by
  decide +kernel
def t97624 : CertTree := (.advance 4 6 t136479)
theorem t97624_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,7,9,5,6] [] [] t97624 = true := by
  dsimp only [t97624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136479_ok]
  decide +kernel
def t97623 : CertTree := (.conflictDup 3 5 8 10)
theorem t97623_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,7,0,5,6] [] [] t97623 = true := by
  decide +kernel
def t97622 : CertTree := (.conflictDup 1 3 4 6)
theorem t97622_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,7,0,5,6] [] [] t97622 = true := by
  decide +kernel
def t97621 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t97621_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,7,0,5,6] [9] [] t97621 = true := by
  decide +kernel
def t97620 : CertTree := (.advance 3 5 t136478)
theorem t97620_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,7,9,5,6] [] [] t97620 = true := by
  dsimp only [t97620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136478_ok]
  decide +kernel
def t97619 : CertTree := (.conflictDup 4 6 8 10)
theorem t97619_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,7,0,5,6] [] [] t97619 = true := by
  decide +kernel
def t97618 : CertTree := (.conflictDup 1 3 3 5)
theorem t97618_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,7,0,5,6] [] [] t97618 = true := by
  decide +kernel
def t97617 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97617_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,7,0,5,6] [9] [] t97617 = true := by
  decide +kernel
def t97616 : CertTree := (.branch false t136474 [(3,t136475),(5,t136476),(7,t136477)])
theorem t97616_ok : checkTreeNode 11 72 10 [3,1,8,0,2,0,7,0,5,6] [] [] t97616 = true := by
  dsimp only [t97616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136474_ok,t136475_ok,t136476_ok,t136477_ok]
  decide +kernel
def t97615 : CertTree := (.branch false t136470 [(2,t136471),(3,t136472),(6,t136473)])
theorem t97615_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,0,8,5,6] [] [] t97615 = true := by
  dsimp only [t97615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136470_ok,t136471_ok,t136472_ok,t136473_ok]
  decide +kernel
def t97614 : CertTree := (.branch false t136466 [(2,t136467),(3,t136468),(7,t136469)])
theorem t97614_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,8,0,5,6] [] [] t97614 = true := by
  dsimp only [t97614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136466_ok,t136467_ok,t136468_ok,t136469_ok]
  decide +kernel
def t97613 : CertTree := (.advance 3 5 t136465)
theorem t97613_ok : checkTreeNode 11 72 10 [3,1,0,8,2,7,0,0,5,6] [] [] t97613 = true := by
  dsimp only [t97613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136465_ok]
  decide +kernel
def t97612 : CertTree := (.branch false t136461 [(2,t136462),(5,t136463),(6,t136464)])
theorem t97612_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,0,8,5,6] [] [] t97612 = true := by
  dsimp only [t97612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136461_ok,t136462_ok,t136463_ok,t136464_ok]
  decide +kernel
def t97611 : CertTree := (.branch false t136457 [(2,t136458),(5,t136459),(7,t136460)])
theorem t97611_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,8,0,5,6] [] [] t97611 = true := by
  dsimp only [t97611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136457_ok,t136458_ok,t136459_ok,t136460_ok]
  decide +kernel
def t97610 : CertTree := (.advance 4 6 t136456)
theorem t97610_ok : checkTreeNode 11 72 10 [3,1,0,7,2,8,0,0,5,6] [] [] t97610 = true := by
  dsimp only [t97610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136456_ok]
  decide +kernel
def t97609 : CertTree := (.conflictDup 4 6 7 9)
theorem t97609_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,8,6,5,7] [] [] t97609 = true := by
  decide +kernel
def t97608 : CertTree := (.conflictDup 3 5 7 9)
theorem t97608_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,8,6,5,7] [] [] t97608 = true := by
  decide +kernel
def t97607 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t97607_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,8,6,5,7] [] [] t97607 = true := by
  decide +kernel
def t97606 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97606_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,8,6,5,7] [9] [] t97606 = true := by
  decide +kernel
def t97605 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t97605_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,9,6,5,7] [] [] t97605 = true := by
  decide +kernel
def t97604 : CertTree := (.conflictDup 3 5 7 9)
theorem t97604_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,0,6,5,7] [] [] t97604 = true := by
  decide +kernel
def t97603 : CertTree := (.conflictDup 1 3 4 6)
theorem t97603_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,0,6,5,7] [] [] t97603 = true := by
  decide +kernel
def t97602 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97602_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,0,6,5,7] [9] [] t97602 = true := by
  decide +kernel
def t97601 : CertTree := (.advance 3 5 t136455)
theorem t97601_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,9,6,5,7] [] [] t97601 = true := by
  dsimp only [t97601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136455_ok]
  decide +kernel
def t97600 : CertTree := (.conflictDup 4 6 7 9)
theorem t97600_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,0,6,5,7] [] [] t97600 = true := by
  decide +kernel
def t97599 : CertTree := (.conflictDup 1 4 7 10)
theorem t97599_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,0,6,5,7] [] [] t97599 = true := by
  decide +kernel
def t97598 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97598_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,0,6,5,7] [9] [] t97598 = true := by
  decide +kernel
def t97597 : CertTree := (.branch false t136451 [(2,t136452),(3,t136453),(6,t136454)])
theorem t97597_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,0,6,5,8] [] [] t97597 = true := by
  dsimp only [t97597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136451_ok,t136452_ok,t136453_ok,t136454_ok]
  decide +kernel
def t97596 : CertTree := (.branch false t136447 [(2,t136448),(5,t136449),(6,t136450)])
theorem t97596_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,0,6,5,8] [] [] t97596 = true := by
  dsimp only [t97596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136447_ok,t136448_ok,t136449_ok,t136450_ok]
  decide +kernel
def t97595 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t97595_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,6,8,5,7] [] [] t97595 = true := by
  decide +kernel
def t97594 : CertTree := (.branch false t136444 [(2,t136445),(5,t136446)])
theorem t97594_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,6,8,5,7] [] [] t97594 = true := by
  dsimp only [t97594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136444_ok,t136445_ok,t136446_ok]
  decide +kernel
def t97593 : CertTree := (.conflictDup 0 3 7 9)
theorem t97593_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,6,8,5,7] [] [] t97593 = true := by
  decide +kernel
def t97592 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97592_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,6,8,5,7] [9] [] t97592 = true := by
  decide +kernel
def t97591 : CertTree := (.conflictDup 5 7 7 9)
theorem t97591_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,6,9,5,7] [] [] t97591 = true := by
  decide +kernel
def t97590 : CertTree := (.advance 4 6 t136443)
theorem t97590_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,6,0,5,7] [] [] t97590 = true := by
  dsimp only [t97590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136443_ok]
  decide +kernel
def t97589 : CertTree := (.conflictDup 1 3 4 6)
theorem t97589_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,6,0,5,7] [] [] t97589 = true := by
  decide +kernel
def t97588 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t97588_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,6,0,5,7] [9] [] t97588 = true := by
  decide +kernel
def t97587 : CertTree := (.advance 3 5 t136442)
theorem t97587_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,6,9,5,7] [] [] t97587 = true := by
  dsimp only [t97587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136442_ok]
  decide +kernel
def t97586 : CertTree := (.advance 3 5 t136441)
theorem t97586_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,6,0,5,7] [] [] t97586 = true := by
  dsimp only [t97586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136441_ok]
  decide +kernel
def t97585 : CertTree := (.conflictDup 1 3 3 5)
theorem t97585_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,6,0,5,7] [] [] t97585 = true := by
  decide +kernel
def t97584 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97584_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,6,0,5,7] [9] [] t97584 = true := by
  decide +kernel
def t59852 : CertTree := (.branch false t97637 [(2,t97638),(3,t97639),(5,t97640)])
theorem t59852_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,8,7,5,6] [] [] t59852 = true := by
  dsimp only [t59852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97637_ok,t97638_ok,t97639_ok,t97640_ok]
  decide +kernel
def t59851 : CertTree := (.branch false t97633 [(2,t97634),(3,t97635),(6,t97636)])
theorem t59851_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,0,7,5,6] [] [] t59851 = true := by
  dsimp only [t59851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97633_ok,t97634_ok,t97635_ok,t97636_ok]
  decide +kernel
def t59850 : CertTree := (.branch false t97629 [(2,t97630),(5,t97631),(6,t97632)])
theorem t59850_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,0,7,5,6] [] [] t59850 = true := by
  dsimp only [t59850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97629_ok,t97630_ok,t97631_ok,t97632_ok]
  decide +kernel
def t59849 : CertTree := (.conflictDup 0 3 7 9)
theorem t59849_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,0,7,5,6] [] [] t59849 = true := by
  decide +kernel
def t59848 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59848_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,0,7,5,6] [8] [] t59848 = true := by
  decide +kernel
def t59847 : CertTree := (.branch false t97625 [(2,t97626),(3,t97627),(5,t97628)])
theorem t59847_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,8,5,6] [] [] t59847 = true := by
  dsimp only [t59847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97625_ok,t97626_ok,t97627_ok,t97628_ok]
  decide +kernel
def t59846 : CertTree := (.branch false t97621 [(2,t97622),(3,t97623),(7,t97624)])
theorem t59846_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,7,0,5,6] [] [] t59846 = true := by
  dsimp only [t59846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97621_ok,t97622_ok,t97623_ok,t97624_ok]
  decide +kernel
def t59845 : CertTree := (.branch false t97617 [(2,t97618),(5,t97619),(7,t97620)])
theorem t59845_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,7,0,5,6] [] [] t59845 = true := by
  dsimp only [t59845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97617_ok,t97618_ok,t97619_ok,t97620_ok]
  decide +kernel
def t59844 : CertTree := (.advance 1 3 t97616)
theorem t59844_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,7,0,5,6] [] [] t59844 = true := by
  dsimp only [t59844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97616_ok]
  decide +kernel
def t59843 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59843_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,0,5,6] [8] [] t59843 = true := by
  decide +kernel
def t59842 : CertTree := (.advance 4 6 t97615)
theorem t59842_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,8,5,6] [] [] t59842 = true := by
  dsimp only [t59842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97615_ok]
  decide +kernel
def t59841 : CertTree := (.advance 4 6 t97614)
theorem t59841_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,8,0,5,6] [] [] t59841 = true := by
  dsimp only [t59841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97614_ok]
  decide +kernel
def t59840 : CertTree := (.advance 4 6 t97613)
theorem t59840_ok : checkTreeNode 11 72 9 [3,1,0,8,2,7,0,0,5,6] [] [] t59840 = true := by
  dsimp only [t59840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97613_ok]
  decide +kernel
def t59839 : CertTree := (.conflictDup 1 3 4 6)
theorem t59839_ok : checkTreeNode 11 72 9 [3,1,8,0,2,7,0,0,5,6] [] [] t59839 = true := by
  decide +kernel
def t59838 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t59838_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,0,5,6] [8] [] t59838 = true := by
  decide +kernel
def t59837 : CertTree := (.advance 3 5 t97612)
theorem t59837_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,8,5,6] [] [] t59837 = true := by
  dsimp only [t59837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97612_ok]
  decide +kernel
def t59836 : CertTree := (.advance 3 5 t97611)
theorem t59836_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,8,0,5,6] [] [] t59836 = true := by
  dsimp only [t59836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97611_ok]
  decide +kernel
def t59835 : CertTree := (.advance 3 5 t97610)
theorem t59835_ok : checkTreeNode 11 72 9 [3,1,0,7,2,8,0,0,5,6] [] [] t59835 = true := by
  dsimp only [t59835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97610_ok]
  decide +kernel
def t59834 : CertTree := (.conflictDup 1 3 3 5)
theorem t59834_ok : checkTreeNode 11 72 9 [3,1,8,7,2,0,0,0,5,6] [] [] t59834 = true := by
  decide +kernel
def t59833 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t59833_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,0,5,6] [8] [] t59833 = true := by
  decide +kernel
def t59832 : CertTree := (.branch false t97606 [(2,t97607),(3,t97608),(5,t97609)])
theorem t59832_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,8,6,5,7] [] [] t59832 = true := by
  dsimp only [t59832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97606_ok,t97607_ok,t97608_ok,t97609_ok]
  decide +kernel
def t59831 : CertTree := (.branch false t97602 [(2,t97603),(3,t97604),(6,t97605)])
theorem t59831_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,0,6,5,7] [] [] t59831 = true := by
  dsimp only [t59831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97602_ok,t97603_ok,t97604_ok,t97605_ok]
  decide +kernel
def t59830 : CertTree := (.branch false t97598 [(2,t97599),(5,t97600),(6,t97601)])
theorem t59830_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,0,6,5,7] [] [] t59830 = true := by
  dsimp only [t59830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97598_ok,t97599_ok,t97600_ok,t97601_ok]
  decide +kernel
def t59829 : CertTree := (.conflictDup 0 3 8 10)
theorem t59829_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,0,6,5,7] [] [] t59829 = true := by
  decide +kernel
def t59828 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59828_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,0,6,5,7] [8] [] t59828 = true := by
  decide +kernel
def t59827 : CertTree := (.conflictDup 6 8 8 10)
theorem t59827_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,6,5,8] [] [] t59827 = true := by
  decide +kernel
def t59826 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t59826_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,7,6,5,0] [] [] t59826 = true := by
  decide +kernel
def t59825 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931439882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2),(8,p 0x5294)] [])
theorem t59825_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,7,6,5,0] [] [] t59825 = true := by
  decide +kernel
def t59824 : CertTree := (.dual 11 [(1,p 0xa94a48a520528e44731468a41842082102),(1,p 0x54a52452903c63142908),(2,p 0xa94a4863182108)] [])
theorem t59824_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,7,6,5,0] [] [] t59824 = true := by
  decide +kernel
def t59823 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t59823_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,6,5,0] [8] [] t59823 = true := by
  decide +kernel
def t59822 : CertTree := (.advance 4 6 t97597)
theorem t59822_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,6,5,8] [] [] t59822 = true := by
  dsimp only [t59822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97597_ok]
  decide +kernel
def t59821 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t59821_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,8,6,5,0] [] [] t59821 = true := by
  decide +kernel
def t59820 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59820_ok : checkTreeNode 11 72 9 [3,1,0,8,2,7,0,6,5,0] [] [] t59820 = true := by
  decide +kernel
def t59819 : CertTree := (.conflictDup 1 3 4 6)
theorem t59819_ok : checkTreeNode 11 72 9 [3,1,8,0,2,7,0,6,5,0] [] [] t59819 = true := by
  decide +kernel
def t59818 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t59818_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,6,5,0] [8] [] t59818 = true := by
  decide +kernel
def t59817 : CertTree := (.advance 3 5 t97596)
theorem t59817_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,6,5,8] [] [] t59817 = true := by
  dsimp only [t59817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97596_ok]
  decide +kernel
def t59816 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931439882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2),(8,p 0x5294)] [])
theorem t59816_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,8,6,5,0] [] [] t59816 = true := by
  decide +kernel
def t59815 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59815_ok : checkTreeNode 11 72 9 [3,1,0,7,2,8,0,6,5,0] [] [] t59815 = true := by
  decide +kernel
def t59814 : CertTree := (.conflictDup 1 3 3 5)
theorem t59814_ok : checkTreeNode 11 72 9 [3,1,8,7,2,0,0,6,5,0] [] [] t59814 = true := by
  decide +kernel
def t59813 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t59813_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,6,5,0] [8] [] t59813 = true := by
  decide +kernel
def t59812 : CertTree := (.branch false t97592 [(2,t97593),(3,t97594),(5,t97595)])
theorem t59812_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,8,5,7] [] [] t59812 = true := by
  dsimp only [t59812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97592_ok,t97593_ok,t97594_ok,t97595_ok]
  decide +kernel
def t59811 : CertTree := (.branch false t97588 [(2,t97589),(3,t97590),(7,t97591)])
theorem t59811_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,6,0,5,7] [] [] t59811 = true := by
  dsimp only [t59811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97588_ok,t97589_ok,t97590_ok,t97591_ok]
  decide +kernel
def t59810 : CertTree := (.branch false t97584 [(2,t97585),(5,t97586),(7,t97587)])
theorem t59810_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,6,0,5,7] [] [] t59810 = true := by
  dsimp only [t59810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97584_ok,t97585_ok,t97586_ok,t97587_ok]
  decide +kernel
def t59809 : CertTree := (.conflictDup 0 3 8 10)
theorem t59809_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,6,0,5,7] [] [] t59809 = true := by
  decide +kernel
def t59808 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59808_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,0,5,7] [8] [] t59808 = true := by
  decide +kernel
def t59807 : CertTree := (.conflictDup 6 8 8 10)
theorem t59807_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,7,5,8] [] [] t59807 = true := by
  decide +kernel
def t59806 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t59806_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,6,7,5,0] [] [] t59806 = true := by
  decide +kernel
def t59805 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931439882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2),(8,p 0x5294)] [])
theorem t59805_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,6,7,5,0] [] [] t59805 = true := by
  decide +kernel
def t59804 : CertTree := (.conflictDup 0 3 7 9)
theorem t59804_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,6,7,5,0] [] [] t59804 = true := by
  decide +kernel
def t59803 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t59803_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,7,5,0] [8] [] t59803 = true := by
  decide +kernel
def t30459 : CertTree := (.branch false t59848 [(2,t59849),(3,t59850),(5,t59851),(6,t59852)])
theorem t30459_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,7,5,6] [] [] t30459 = true := by
  dsimp only [t30459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59848_ok,t59849_ok,t59850_ok,t59851_ok,t59852_ok]
  decide +kernel
def t30458 : CertTree := (.branch false t59843 [(2,t59844),(3,t59845),(5,t59846),(7,t59847)])
theorem t30458_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,7,0,5,6] [] [] t30458 = true := by
  dsimp only [t30458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59843_ok,t59844_ok,t59845_ok,t59846_ok,t59847_ok]
  decide +kernel
def t30457 : CertTree := (.branch false t59838 [(2,t59839),(3,t59840),(6,t59841),(7,t59842)])
theorem t30457_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,0,0,5,6] [] [] t30457 = true := by
  dsimp only [t30457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59838_ok,t59839_ok,t59840_ok,t59841_ok,t59842_ok]
  decide +kernel
def t30456 : CertTree := (.branch false t59833 [(2,t59834),(5,t59835),(6,t59836),(7,t59837)])
theorem t30456_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,0,0,5,6] [] [] t30456 = true := by
  dsimp only [t30456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59833_ok,t59834_ok,t59835_ok,t59836_ok,t59837_ok]
  decide +kernel
def t30455 : CertTree := (.conflictDup 0 3 8 10)
theorem t30455_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,0,0,5,6] [] [] t30455 = true := by
  decide +kernel
def t30454 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t30454_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,0,5,6] [7] [] t30454 = true := by
  decide +kernel
def t30453 : CertTree := (.branch false t59828 [(2,t59829),(3,t59830),(5,t59831),(6,t59832)])
theorem t30453_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,6,5,7] [] [] t30453 = true := by
  dsimp only [t30453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59828_ok,t59829_ok,t59830_ok,t59831_ok,t59832_ok]
  decide +kernel
def t30452 : CertTree := (.branch false t59823 [(2,t59824),(3,t59825),(5,t59826),(9,t59827)])
theorem t30452_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,7,6,5,0] [] [] t30452 = true := by
  dsimp only [t30452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59823_ok,t59824_ok,t59825_ok,t59826_ok,t59827_ok]
  decide +kernel
def t30451 : CertTree := (.branch false t59818 [(2,t59819),(3,t59820),(6,t59821),(9,t59822)])
theorem t30451_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,0,6,5,0] [] [] t30451 = true := by
  dsimp only [t30451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59818_ok,t59819_ok,t59820_ok,t59821_ok,t59822_ok]
  decide +kernel
def t30450 : CertTree := (.branch false t59813 [(2,t59814),(5,t59815),(6,t59816),(9,t59817)])
theorem t30450_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,0,6,5,0] [] [] t30450 = true := by
  dsimp only [t30450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59813_ok,t59814_ok,t59815_ok,t59816_ok,t59817_ok]
  decide +kernel
def t30449 : CertTree := (.conflictDup 0 3 7 9)
theorem t30449_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,0,6,5,0] [] [] t30449 = true := by
  decide +kernel
def t30448 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t30448_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,6,5,0] [7] [] t30448 = true := by
  decide +kernel
def t30447 : CertTree := (.branch false t59808 [(2,t59809),(3,t59810),(5,t59811),(7,t59812)])
theorem t30447_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,0,5,7] [] [] t30447 = true := by
  dsimp only [t30447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59808_ok,t59809_ok,t59810_ok,t59811_ok,t59812_ok]
  decide +kernel
def t30446 : CertTree := (.branch false t59803 [(2,t59804),(3,t59805),(5,t59806),(9,t59807)])
theorem t30446_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,7,5,0] [] [] t30446 = true := by
  dsimp only [t30446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59803_ok,t59804_ok,t59805_ok,t59806_ok,t59807_ok]
  decide +kernel
def t30445 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30445_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,6,0,5,0] [] [] t30445 = true := by
  decide +kernel
def t30444 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t30444_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,6,0,5,0] [] [] t30444 = true := by
  decide +kernel
def t30443 : CertTree := (.dual 10000 [(909,p 0x1529492a520e44831468a41852082902),(909,p 0x15294926420e3c73142908),(4546,p 0x5294)] [])
theorem t30443_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,6,0,5,0] [] [] t30443 = true := by
  decide +kernel
def t30442 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t30442_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,0,5,0] [7] [] t30442 = true := by
  decide +kernel
def t12604 : CertTree := (.dual 10000 [(1111,p 0x155533c731468a41852082902),(4445,p 0x2689e318c)] [])
theorem t12604_ok : checkTreeNode 11 72 7 [3,1,6,0,2,0,0,0,0,5] [] [] t12604 = true := by
  decide +kernel
def t12603 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t12603_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,0,0,5] [6] [] t12603 = true := by
  decide +kernel
def t12602 : CertTree := (.branch false t30454 [(2,t30455),(3,t30456),(5,t30457),(6,t30458),(7,t30459)])
theorem t12602_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,0,5,6] [] [] t12602 = true := by
  dsimp only [t12602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30454_ok,t30455_ok,t30456_ok,t30457_ok,t30458_ok,t30459_ok]
  decide +kernel
def t12601 : CertTree := (.branch false t30448 [(2,t30449),(3,t30450),(5,t30451),(6,t30452),(9,t30453)])
theorem t12601_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,6,5,0] [] [] t12601 = true := by
  dsimp only [t12601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30448_ok,t30449_ok,t30450_ok,t30451_ok,t30452_ok,t30453_ok]
  decide +kernel
def t12600 : CertTree := (.branch false t30442 [(2,t30443),(3,t30444),(5,t30445),(7,t30446),(9,t30447)])
theorem t12600_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,6,0,5,0] [] [] t12600 = true := by
  dsimp only [t12600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30442_ok,t30443_ok,t30444_ok,t30445_ok,t30446_ok,t30447_ok]
  decide +kernel
end Pure11L72
