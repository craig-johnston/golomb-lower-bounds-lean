import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228616 : CertTree := (.conflictDup 2 6 6 10)
theorem t228616_ok : checkTreeNode 11 72 17 [1,8,16,3,2,10,14,4,7,6] [] [] t228616 = true := by
  decide +kernel
def t228615 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228615_ok : checkTreeNode 11 72 17 [1,8,0,3,2,10,14,4,7,6] [16] [] t228615 = true := by
  decide +kernel
def t226086 : CertTree := (.conflictDup 2 5 6 8)
theorem t226086_ok : checkTreeNode 11 72 16 [1,7,15,3,2,12,11,9,4,6] [] [] t226086 = true := by
  decide +kernel
def t226085 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226085_ok : checkTreeNode 11 72 16 [1,7,0,3,2,12,11,9,4,6] [15] [] t226085 = true := by
  decide +kernel
def t226084 : CertTree := (.branch false t228615 [(2,t228616)])
theorem t226084_ok : checkTreeNode 11 72 16 [1,8,0,3,2,10,14,4,7,6] [] [] t226084 = true := by
  dsimp only [t226084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228615_ok,t228616_ok]
  decide +kernel
def t220869 : CertTree := (.conflictDup 2 4 7 10)
theorem t220869_ok : checkTreeNode 11 72 15 [1,8,14,3,2,13,12,7,4,6] [] [] t220869 = true := by
  decide +kernel
def t220868 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220868_ok : checkTreeNode 11 72 15 [1,8,0,3,2,13,12,7,4,6] [14] [] t220868 = true := by
  decide +kernel
def t220867 : CertTree := (.conflictDup 3 6 6 8)
theorem t220867_ok : checkTreeNode 11 72 15 [1,8,13,3,2,14,12,7,4,6] [] [] t220867 = true := by
  decide +kernel
def t220866 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t220866_ok : checkTreeNode 11 72 15 [1,8,13,3,2,0,12,7,4,6] [14] [] t220866 = true := by
  decide +kernel
def t220865 : CertTree := (.branch false t226085 [(2,t226086)])
theorem t220865_ok : checkTreeNode 11 72 15 [1,7,0,3,2,12,11,9,4,6] [] [] t220865 = true := by
  dsimp only [t220865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226085_ok,t226086_ok]
  decide +kernel
def t220864 : CertTree := (.advance 3 6 t226084)
theorem t220864_ok : checkTreeNode 11 72 15 [1,8,0,3,2,10,14,4,7,6] [] [] t220864 = true := by
  dsimp only [t220864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226084_ok]
  decide +kernel
def t220863 : CertTree := (.conflictDup 2 4 7 10)
theorem t220863_ok : checkTreeNode 11 72 15 [1,8,14,3,2,10,0,4,7,6] [] [] t220863 = true := by
  decide +kernel
def t220862 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t220862_ok : checkTreeNode 11 72 15 [1,8,0,3,2,10,0,4,7,6] [14] [] t220862 = true := by
  decide +kernel
def t208942 : CertTree := (.branch false t220868 [(2,t220869)])
theorem t208942_ok : checkTreeNode 11 72 14 [1,8,0,3,2,13,12,7,4,6] [] [] t208942 = true := by
  dsimp only [t208942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220868_ok,t220869_ok]
  decide +kernel
def t208941 : CertTree := (.branch false t220866 [(5,t220867)])
theorem t208941_ok : checkTreeNode 11 72 14 [1,8,13,3,2,0,12,7,4,6] [] [] t208941 = true := by
  dsimp only [t208941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220866_ok,t220867_ok]
  decide +kernel
def t208940 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208940_ok : checkTreeNode 11 72 14 [1,8,0,3,2,0,12,7,4,6] [13] [] t208940 = true := by
  decide +kernel
def t208939 : CertTree := (.advance 4 6 t220865)
theorem t208939_ok : checkTreeNode 11 72 14 [1,7,0,3,2,12,11,9,4,6] [] [] t208939 = true := by
  dsimp only [t208939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220865_ok]
  decide +kernel
def t208938 : CertTree := (.conflictDup 3 6 6 8)
theorem t208938_ok : checkTreeNode 11 72 14 [1,8,0,3,2,13,12,6,4,7] [] [] t208938 = true := by
  decide +kernel
def t208937 : CertTree := (.conflictDup 0 3 6 9)
theorem t208937_ok : checkTreeNode 11 72 14 [1,8,13,3,2,0,12,6,4,7] [] [] t208937 = true := by
  decide +kernel
def t208936 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208936_ok : checkTreeNode 11 72 14 [1,8,0,3,2,0,12,6,4,7] [13] [] t208936 = true := by
  decide +kernel
def t208935 : CertTree := (.branch false t220862 [(2,t220863),(6,t220864)])
theorem t208935_ok : checkTreeNode 11 72 14 [1,8,0,3,2,10,0,4,7,6] [] [] t208935 = true := by
  dsimp only [t208935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220862_ok,t220863_ok,t220864_ok]
  decide +kernel
def t186196 : CertTree := (.branch false t208940 [(2,t208941),(5,t208942)])
theorem t186196_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,12,7,4,6] [] [] t186196 = true := by
  dsimp only [t186196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208940_ok,t208941_ok,t208942_ok]
  decide +kernel
def t186195 : CertTree := (.conflictDup 3 6 7 10)
theorem t186195_ok : checkTreeNode 11 72 13 [1,8,0,3,2,12,0,7,4,6] [] [] t186195 = true := by
  decide +kernel
def t186194 : CertTree := (.conflictDup 2 5 7 10)
theorem t186194_ok : checkTreeNode 11 72 13 [1,8,12,3,2,0,0,7,4,6] [] [] t186194 = true := by
  decide +kernel
def t186193 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t186193_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,0,7,4,6] [12] [] t186193 = true := by
  decide +kernel
def t186192 : CertTree := (.conflictDup 4 7 7 10)
theorem t186192_ok : checkTreeNode 11 72 13 [1,8,0,3,2,12,7,11,4,6] [] [] t186192 = true := by
  decide +kernel
def t186191 : CertTree := (.conflictDup 0 3 7 10)
theorem t186191_ok : checkTreeNode 11 72 13 [1,8,12,3,2,0,7,11,4,6] [] [] t186191 = true := by
  decide +kernel
def t186190 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186190_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,7,11,4,6] [12] [] t186190 = true := by
  decide +kernel
def t186189 : CertTree := (.conflictDup 3 6 7 9)
theorem t186189_ok : checkTreeNode 11 72 13 [1,8,0,3,2,11,7,12,4,6] [] [] t186189 = true := by
  decide +kernel
def t186188 : CertTree := (.conflictDup 1 3 4 7)
theorem t186188_ok : checkTreeNode 11 72 13 [1,8,12,3,2,11,7,0,4,6] [] [] t186188 = true := by
  decide +kernel
def t186187 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186187_ok : checkTreeNode 11 72 13 [1,8,0,3,2,11,7,0,4,6] [12] [] t186187 = true := by
  decide +kernel
def t186186 : CertTree := (.advance 7 9 t208939)
theorem t186186_ok : checkTreeNode 11 72 13 [1,7,0,3,2,12,11,9,4,6] [] [] t186186 = true := by
  dsimp only [t186186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208939_ok]
  decide +kernel
def t186185 : CertTree := (.conflictDup 1 3 7 10)
theorem t186185_ok : checkTreeNode 11 72 13 [1,7,12,3,2,0,11,9,4,6] [] [] t186185 = true := by
  decide +kernel
def t186184 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t186184_ok : checkTreeNode 11 72 13 [1,7,0,3,2,0,11,9,4,6] [12] [] t186184 = true := by
  decide +kernel
def t186183 : CertTree := (.conflictDup 5 7 7 10)
theorem t186183_ok : checkTreeNode 11 72 13 [1,7,0,3,2,12,9,11,4,6] [] [] t186183 = true := by
  decide +kernel
def t186182 : CertTree := (.conflictDup 2 4 7 9)
theorem t186182_ok : checkTreeNode 11 72 13 [1,7,12,3,2,0,9,11,4,6] [] [] t186182 = true := by
  decide +kernel
def t186181 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t186181_ok : checkTreeNode 11 72 13 [1,7,0,3,2,0,9,11,4,6] [12] [] t186181 = true := by
  decide +kernel
def t186180 : CertTree := (.conflictDup 4 7 7 10)
theorem t186180_ok : checkTreeNode 11 72 13 [1,7,0,3,2,11,9,12,4,6] [] [] t186180 = true := by
  decide +kernel
def t186179 : CertTree := (.conflictDup 0 3 5 7)
theorem t186179_ok : checkTreeNode 11 72 13 [1,7,12,3,2,11,9,0,4,6] [] [] t186179 = true := by
  decide +kernel
def t186178 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186178_ok : checkTreeNode 11 72 13 [1,7,0,3,2,11,9,0,4,6] [12] [] t186178 = true := by
  decide +kernel
def t186177 : CertTree := (.branch false t208936 [(2,t208937),(5,t208938)])
theorem t186177_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,12,6,4,7] [] [] t186177 = true := by
  dsimp only [t186177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208936_ok,t208937_ok,t208938_ok]
  decide +kernel
def t186176 : CertTree := (.conflictDup 3 6 7 10)
theorem t186176_ok : checkTreeNode 11 72 13 [1,8,0,3,2,12,0,6,4,7] [] [] t186176 = true := by
  decide +kernel
def t186175 : CertTree := (.conflictDup 2 5 7 10)
theorem t186175_ok : checkTreeNode 11 72 13 [1,8,12,3,2,0,0,6,4,7] [] [] t186175 = true := by
  decide +kernel
def t186174 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t186174_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,0,6,4,7] [12] [] t186174 = true := by
  decide +kernel
def t186173 : CertTree := (.conflictDup 3 6 7 10)
theorem t186173_ok : checkTreeNode 11 72 13 [1,8,0,3,2,12,10,4,7,6] [] [] t186173 = true := by
  decide +kernel
def t186172 : CertTree := (.conflictDup 2 5 7 10)
theorem t186172_ok : checkTreeNode 11 72 13 [1,8,12,3,2,0,10,4,7,6] [] [] t186172 = true := by
  decide +kernel
def t186171 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186171_ok : checkTreeNode 11 72 13 [1,8,0,3,2,0,10,4,7,6] [12] [] t186171 = true := by
  decide +kernel
def t186170 : CertTree := (.advance 8 10 t208935)
theorem t186170_ok : checkTreeNode 11 72 13 [1,8,0,3,2,10,0,4,7,6] [] [] t186170 = true := by
  dsimp only [t186170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208935_ok]
  decide +kernel
def t154796 : CertTree := (.branch false t186193 [(2,t186194),(5,t186195),(6,t186196)])
theorem t154796_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,0,7,4,6] [] [] t154796 = true := by
  dsimp only [t154796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186193_ok,t186194_ok,t186195_ok,t186196_ok]
  decide +kernel
def t154795 : CertTree := (.branch false t186190 [(2,t186191),(5,t186192)])
theorem t154795_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,7,11,4,6] [] [] t154795 = true := by
  dsimp only [t154795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186190_ok,t186191_ok,t186192_ok]
  decide +kernel
def t154794 : CertTree := (.branch false t186187 [(2,t186188),(7,t186189)])
theorem t154794_ok : checkTreeNode 11 72 12 [1,8,0,3,2,11,7,0,4,6] [] [] t154794 = true := by
  dsimp only [t154794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186187_ok,t186188_ok,t186189_ok]
  decide +kernel
def t154793 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154793_ok : checkTreeNode 11 72 12 [1,8,11,3,2,0,7,0,4,6] [] [] t154793 = true := by
  decide +kernel
def t154792 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t154792_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,7,0,4,6] [11] [] t154792 = true := by
  decide +kernel
def t154791 : CertTree := (.branch false t186184 [(2,t186185),(5,t186186)])
theorem t154791_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,11,9,4,6] [] [] t154791 = true := by
  dsimp only [t154791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186184_ok,t186185_ok,t186186_ok]
  decide +kernel
def t154790 : CertTree := (.conflictDup 4 6 7 9)
theorem t154790_ok : checkTreeNode 11 72 12 [1,7,0,3,2,11,0,9,4,6] [] [] t154790 = true := by
  decide +kernel
def t154789 : CertTree := (.conflictDup 0 3 7 10)
theorem t154789_ok : checkTreeNode 11 72 12 [1,7,11,3,2,0,0,9,4,6] [] [] t154789 = true := by
  decide +kernel
def t154788 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t154788_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,0,9,4,6] [11] [] t154788 = true := by
  decide +kernel
def t154787 : CertTree := (.branch false t186181 [(2,t186182),(5,t186183)])
theorem t154787_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,9,11,4,6] [] [] t154787 = true := by
  dsimp only [t154787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186181_ok,t186182_ok,t186183_ok]
  decide +kernel
def t154786 : CertTree := (.branch false t186178 [(2,t186179),(7,t186180)])
theorem t154786_ok : checkTreeNode 11 72 12 [1,7,0,3,2,11,9,0,4,6] [] [] t154786 = true := by
  dsimp only [t154786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186178_ok,t186179_ok,t186180_ok]
  decide +kernel
def t154785 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154785_ok : checkTreeNode 11 72 12 [1,7,11,3,2,0,9,0,4,6] [] [] t154785 = true := by
  decide +kernel
def t154784 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t154784_ok : checkTreeNode 11 72 12 [1,7,0,3,2,0,9,0,4,6] [11] [] t154784 = true := by
  decide +kernel
def t154783 : CertTree := (.branch false t186174 [(2,t186175),(5,t186176),(6,t186177)])
theorem t154783_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,0,6,4,7] [] [] t154783 = true := by
  dsimp only [t154783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186174_ok,t186175_ok,t186176_ok,t186177_ok]
  decide +kernel
def t154782 : CertTree := (.branch false t186171 [(2,t186172),(5,t186173)])
theorem t154782_ok : checkTreeNode 11 72 12 [1,8,0,3,2,0,10,4,7,6] [] [] t154782 = true := by
  dsimp only [t154782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186171_ok,t186172_ok,t186173_ok]
  decide +kernel
def t154781 : CertTree := (.advance 4 6 t186170)
theorem t154781_ok : checkTreeNode 11 72 12 [1,8,0,3,2,10,0,4,7,6] [] [] t154781 = true := by
  dsimp only [t154781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186170_ok]
  decide +kernel
def t117171 : CertTree := (.advance 7 9 t154796)
theorem t117171_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,0,7,4,6] [] [] t117171 = true := by
  dsimp only [t117171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154796_ok]
  decide +kernel
def t117170 : CertTree := (.branch false t154792 [(2,t154793),(5,t154794),(7,t154795)])
theorem t117170_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,7,0,4,6] [] [] t117170 = true := by
  dsimp only [t117170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154792_ok,t154793_ok,t154794_ok,t154795_ok]
  decide +kernel
def t117169 : CertTree := (.branch false t154788 [(2,t154789),(5,t154790),(6,t154791)])
theorem t117169_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,0,9,4,6] [] [] t117169 = true := by
  dsimp only [t117169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154788_ok,t154789_ok,t154790_ok,t154791_ok]
  decide +kernel
def t117168 : CertTree := (.branch false t154784 [(2,t154785),(5,t154786),(7,t154787)])
theorem t117168_ok : checkTreeNode 11 72 11 [1,7,0,3,2,0,9,0,4,6] [] [] t117168 = true := by
  dsimp only [t117168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154784_ok,t154785_ok,t154786_ok,t154787_ok]
  decide +kernel
def t117167 : CertTree := (.advance 8 10 t154783)
theorem t117167_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,0,6,4,7] [] [] t117167 = true := by
  dsimp only [t117167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154783_ok]
  decide +kernel
def t117166 : CertTree := (.advance 7 9 t154782)
theorem t117166_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,10,4,7,6] [] [] t117166 = true := by
  dsimp only [t117166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154782_ok]
  decide +kernel
def t117165 : CertTree := (.advance 7 9 t154781)
theorem t117165_ok : checkTreeNode 11 72 11 [1,8,0,3,2,10,0,4,7,6] [] [] t117165 = true := by
  dsimp only [t117165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154781_ok]
  decide +kernel
def t117164 : CertTree := (.conflictDup 2 4 8 10)
theorem t117164_ok : checkTreeNode 11 72 11 [1,8,10,3,2,0,0,4,7,6] [] [] t117164 = true := by
  decide +kernel
def t117163 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t117163_ok : checkTreeNode 11 72 11 [1,8,0,3,2,0,0,4,7,6] [10] [] t117163 = true := by
  decide +kernel
def t78733 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t78733_ok : checkTreeNode 11 72 10 [1,0,4,0,2,3,9,8,7,6] [] [] t78733 = true := by
  decide +kernel
def t78732 : CertTree := (.conflictDup 2 4 8 10)
theorem t78732_ok : checkTreeNode 11 72 10 [1,0,4,9,2,3,0,8,7,6] [] [] t78732 = true := by
  decide +kernel
def t78731 : CertTree := (.conflictDup 1 3 8 10)
theorem t78731_ok : checkTreeNode 11 72 10 [1,9,4,0,2,3,0,8,7,6] [] [] t78731 = true := by
  decide +kernel
def t78730 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78730_ok : checkTreeNode 11 72 10 [1,0,4,0,2,3,0,8,7,6] [9] [] t78730 = true := by
  decide +kernel
def t78729 : CertTree := (.conflictDup 4 7 8 10)
theorem t78729_ok : checkTreeNode 11 72 10 [1,0,4,0,2,3,9,7,8,6] [] [] t78729 = true := by
  decide +kernel
def t78728 : CertTree := (.conflictDup 3 6 8 10)
theorem t78728_ok : checkTreeNode 11 72 10 [1,0,4,9,2,3,0,7,8,6] [] [] t78728 = true := by
  decide +kernel
def t78727 : CertTree := (.conflictDup 0 3 8 10)
theorem t78727_ok : checkTreeNode 11 72 10 [1,9,4,0,2,3,0,7,8,6] [] [] t78727 = true := by
  decide +kernel
def t78726 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78726_ok : checkTreeNode 11 72 10 [1,0,4,0,2,3,0,7,8,6] [9] [] t78726 = true := by
  decide +kernel
def t78667 : CertTree := (.conflictDup 5 7 7 10)
theorem t78667_ok : checkTreeNode 11 72 10 [1,0,0,3,2,9,8,7,4,6] [] [] t78667 = true := by
  decide +kernel
def t78666 : CertTree := (.dual 8 [(1,p 0x447314398818c3162882)] [])
theorem t78666_ok : checkTreeNode 11 72 10 [1,0,9,3,2,0,8,7,4,6] [] [] t78666 = true := by
  decide +kernel
def t78665 : CertTree := (.conflictDup 0 2 8 10)
theorem t78665_ok : checkTreeNode 11 72 10 [1,9,0,3,2,0,8,7,4,6] [] [] t78665 = true := by
  decide +kernel
def t78664 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78664_ok : checkTreeNode 11 72 10 [1,0,0,3,2,0,8,7,4,6] [9] [] t78664 = true := by
  decide +kernel
def t78663 : CertTree := (.advance 8 10 t117171)
theorem t78663_ok : checkTreeNode 11 72 10 [1,8,0,3,2,0,0,7,4,6] [] [] t78663 = true := by
  dsimp only [t78663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117171_ok]
  decide +kernel
def t78662 : CertTree := (.conflictDup 4 7 7 10)
theorem t78662_ok : checkTreeNode 11 72 10 [1,0,0,3,2,9,7,8,4,6] [] [] t78662 = true := by
  decide +kernel
def t78661 : CertTree := (.conflictDup 2 4 7 9)
theorem t78661_ok : checkTreeNode 11 72 10 [1,0,9,3,2,0,7,8,4,6] [] [] t78661 = true := by
  decide +kernel
def t78660 : CertTree := (.conflictDup 0 2 8 10)
theorem t78660_ok : checkTreeNode 11 72 10 [1,9,0,3,2,0,7,8,4,6] [] [] t78660 = true := by
  decide +kernel
def t78659 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78659_ok : checkTreeNode 11 72 10 [1,0,0,3,2,0,7,8,4,6] [9] [] t78659 = true := by
  decide +kernel
def t78658 : CertTree := (.advance 8 10 t117170)
theorem t78658_ok : checkTreeNode 11 72 10 [1,8,0,3,2,0,7,0,4,6] [] [] t78658 = true := by
  dsimp only [t78658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117170_ok]
  decide +kernel
def t78657 : CertTree := (.advance 8 10 t117169)
theorem t78657_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,0,9,4,6] [] [] t78657 = true := by
  dsimp only [t78657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117169_ok]
  decide +kernel
def t78656 : CertTree := (.advance 8 10 t117168)
theorem t78656_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,9,0,4,6] [] [] t78656 = true := by
  dsimp only [t78656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117168_ok]
  decide +kernel
def t78655 : CertTree := (.dual 10003 [(667,p 0x2a98e730739439c834518828c2),(3333,p 0x4c739c18c6),(2667,p 0x39ce)] [])
theorem t78655_ok : checkTreeNode 11 72 10 [1,7,0,3,2,9,0,0,4,6] [] [] t78655 = true := by
  decide +kernel
def t78654 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t78654_ok : checkTreeNode 11 72 10 [1,7,9,3,2,0,0,0,4,6] [] [] t78654 = true := by
  decide +kernel
def t78653 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t78653_ok : checkTreeNode 11 72 10 [1,7,0,3,2,0,0,0,4,6] [9] [] t78653 = true := by
  decide +kernel
def t78652 : CertTree := (.advance 7 9 t117167)
theorem t78652_ok : checkTreeNode 11 72 10 [1,8,0,3,2,0,0,6,4,7] [] [] t78652 = true := by
  dsimp only [t78652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117167_ok]
  decide +kernel
def t78651 : CertTree := (.branch false t117163 [(2,t117164),(5,t117165),(6,t117166)])
theorem t78651_ok : checkTreeNode 11 72 10 [1,8,0,3,2,0,0,4,7,6] [] [] t78651 = true := by
  dsimp only [t78651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117163_ok,t117164_ok,t117165_ok,t117166_ok]
  decide +kernel
def t45308 : CertTree := (.branch false t78730 [(1,t78731),(3,t78732),(6,t78733)])
theorem t45308_ok : checkTreeNode 11 72 9 [1,0,4,0,2,3,0,8,7,6] [] [] t45308 = true := by
  dsimp only [t45308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78730_ok,t78731_ok,t78732_ok,t78733_ok]
  decide +kernel
def t45307 : CertTree := (.conflictDup 4 7 8 10)
theorem t45307_ok : checkTreeNode 11 72 9 [1,0,4,0,2,3,8,0,7,6] [] [] t45307 = true := by
  decide +kernel
def t45306 : CertTree := (.conflictDup 3 6 8 10)
theorem t45306_ok : checkTreeNode 11 72 9 [1,0,4,8,2,3,0,0,7,6] [] [] t45306 = true := by
  decide +kernel
def t45305 : CertTree := (.conflictDup 0 3 8 10)
theorem t45305_ok : checkTreeNode 11 72 9 [1,8,4,0,2,3,0,0,7,6] [] [] t45305 = true := by
  decide +kernel
def t45304 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45304_ok : checkTreeNode 11 72 9 [1,0,4,0,2,3,0,0,7,6] [8] [] t45304 = true := by
  decide +kernel
def t45303 : CertTree := (.branch false t78726 [(1,t78727),(3,t78728),(6,t78729)])
theorem t45303_ok : checkTreeNode 11 72 9 [1,0,4,0,2,3,0,7,8,6] [] [] t45303 = true := by
  dsimp only [t45303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78726_ok,t78727_ok,t78728_ok,t78729_ok]
  decide +kernel
def t45302 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t45302_ok : checkTreeNode 11 72 9 [1,0,4,0,2,3,8,7,0,6] [] [] t45302 = true := by
  decide +kernel
def t45301 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t45301_ok : checkTreeNode 11 72 9 [1,0,4,8,2,3,0,7,0,6] [] [] t45301 = true := by
  decide +kernel
def t45300 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t45300_ok : checkTreeNode 11 72 9 [1,8,4,0,2,3,0,7,0,6] [] [] t45300 = true := by
  decide +kernel
def t45299 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45299_ok : checkTreeNode 11 72 9 [1,0,4,0,2,3,0,7,0,6] [8] [] t45299 = true := by
  decide +kernel
def t45259 : CertTree := (.branch false t78664 [(1,t78665),(2,t78666),(5,t78667)])
theorem t45259_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,8,7,4,6] [] [] t45259 = true := by
  dsimp only [t45259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78664_ok,t78665_ok,t78666_ok,t78667_ok]
  decide +kernel
def t45258 : CertTree := (.conflictDup 4 6 8 10)
theorem t45258_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,0,7,4,6] [] [] t45258 = true := by
  decide +kernel
def t45257 : CertTree := (.conflictDup 2 4 7 9)
theorem t45257_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,0,7,4,6] [] [] t45257 = true := by
  decide +kernel
def t45256 : CertTree := (.advance 0 2 t78663)
theorem t45256_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,0,7,4,6] [] [] t45256 = true := by
  dsimp only [t45256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78663_ok]
  decide +kernel
def t45255 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t45255_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,0,7,4,6] [8] [] t45255 = true := by
  decide +kernel
def t45254 : CertTree := (.branch false t78659 [(1,t78660),(2,t78661),(5,t78662)])
theorem t45254_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,7,8,4,6] [] [] t45254 = true := by
  dsimp only [t45254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78659_ok,t78660_ok,t78661_ok,t78662_ok]
  decide +kernel
def t45253 : CertTree := (.conflictDup 4 6 8 10)
theorem t45253_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,7,0,4,6] [] [] t45253 = true := by
  decide +kernel
def t45252 : CertTree := (.dual 10002 [(313,p 0x2a520e548314398818c3162882),(937,p 0x2a520e3c7314398818c3162882)] [])
theorem t45252_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,7,0,4,6] [] [] t45252 = true := by
  decide +kernel
def t45251 : CertTree := (.advance 0 2 t78658)
theorem t45251_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,7,0,4,6] [] [] t45251 = true := by
  dsimp only [t45251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78658_ok]
  decide +kernel
def t45250 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t45250_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,7,0,4,6] [8] [] t45250 = true := by
  decide +kernel
def t45249 : CertTree := (.branch false t78653 [(2,t78654),(5,t78655),(6,t78656),(7,t78657)])
theorem t45249_ok : checkTreeNode 11 72 9 [1,7,0,3,2,0,0,0,4,6] [] [] t45249 = true := by
  dsimp only [t45249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78653_ok,t78654_ok,t78655_ok,t78656_ok,t78657_ok]
  decide +kernel
def t45248 : CertTree := (.dual 9998 [(690,p 0x99062883106962882),(344,p 0x88e62873105962882),(863,p 0xa1082)] [])
theorem t45248_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,8,6,4,7] [] [] t45248 = true := by
  decide +kernel
def t45247 : CertTree := (.conflictDup 4 6 7 9)
theorem t45247_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,0,6,4,7] [] [] t45247 = true := by
  decide +kernel
def t45246 : CertTree := (.conflictDup 2 4 8 10)
theorem t45246_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,0,6,4,7] [] [] t45246 = true := by
  decide +kernel
def t45245 : CertTree := (.advance 0 2 t78652)
theorem t45245_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,0,6,4,7] [] [] t45245 = true := by
  dsimp only [t45245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78652_ok]
  decide +kernel
def t45244 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t45244_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,0,6,4,7] [8] [] t45244 = true := by
  decide +kernel
def t45243 : CertTree := (.dual 9998 [(690,p 0x99062883106962882),(344,p 0x88e62873105962882),(863,p 0xa1082)] [])
theorem t45243_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,8,4,7,6] [] [] t45243 = true := by
  decide +kernel
def t45242 : CertTree := (.conflictDup 3 6 8 10)
theorem t45242_ok : checkTreeNode 11 72 9 [1,0,0,3,2,8,0,4,7,6] [] [] t45242 = true := by
  decide +kernel
def t45241 : CertTree := (.conflictDup 2 5 8 10)
theorem t45241_ok : checkTreeNode 11 72 9 [1,0,8,3,2,0,0,4,7,6] [] [] t45241 = true := by
  decide +kernel
def t45240 : CertTree := (.advance 0 2 t78651)
theorem t45240_ok : checkTreeNode 11 72 9 [1,8,0,3,2,0,0,4,7,6] [] [] t45240 = true := by
  dsimp only [t45240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78651_ok]
  decide +kernel
def t45239 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t45239_ok : checkTreeNode 11 72 9 [1,0,0,3,2,0,0,4,7,6] [8] [] t45239 = true := by
  decide +kernel
def t22331 : CertTree := (.branch false t45304 [(1,t45305),(3,t45306),(6,t45307),(7,t45308)])
theorem t22331_ok : checkTreeNode 11 72 8 [1,0,4,0,2,3,0,0,7,6] [] [] t22331 = true := by
  dsimp only [t22331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45304_ok,t45305_ok,t45306_ok,t45307_ok,t45308_ok]
  decide +kernel
def t22330 : CertTree := (.branch false t45299 [(1,t45300),(3,t45301),(6,t45302),(8,t45303)])
theorem t22330_ok : checkTreeNode 11 72 8 [1,0,4,0,2,3,0,7,0,6] [] [] t22330 = true := by
  dsimp only [t22330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45299_ok,t45300_ok,t45301_ok,t45302_ok,t45303_ok]
  decide +kernel
def t22329 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t22329_ok : checkTreeNode 11 72 8 [1,0,4,0,2,3,7,0,0,6] [] [] t22329 = true := by
  decide +kernel
def t22328 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t22328_ok : checkTreeNode 11 72 8 [1,0,4,7,2,3,0,0,0,6] [] [] t22328 = true := by
  decide +kernel
def t22327 : CertTree := (.dual 9998 [(714,p 0xaaaa92730939478e41862083102),(1429,p 0xaa239ce),(1428,p 0x264210)] [])
theorem t22327_ok : checkTreeNode 11 72 8 [1,7,4,0,2,3,0,0,0,6] [] [] t22327 = true := by
  decide +kernel
def t22326 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22326_ok : checkTreeNode 11 72 8 [1,0,4,0,2,3,0,0,0,6] [7] [] t22326 = true := by
  decide +kernel
def t22306 : CertTree := (.branch false t45255 [(1,t45256),(2,t45257),(5,t45258),(6,t45259)])
theorem t22306_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,7,4,6] [] [] t22306 = true := by
  dsimp only [t22306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45255_ok,t45256_ok,t45257_ok,t45258_ok,t45259_ok]
  decide +kernel
def t22305 : CertTree := (.branch false t45250 [(1,t45251),(2,t45252),(5,t45253),(7,t45254)])
theorem t22305_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,7,0,4,6] [] [] t22305 = true := by
  dsimp only [t22305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45250_ok,t45251_ok,t45252_ok,t45253_ok,t45254_ok]
  decide +kernel
def t22304 : CertTree := (.dual 10005 [(417,p 0x55528e614728a39079a3082),(833,p 0x4c739c48a1082),(833,p 0x44739c48a1082),(1250,p 0x44739c38a1082)] [])
theorem t22304_ok : checkTreeNode 11 72 8 [1,0,0,3,2,7,0,0,4,6] [] [] t22304 = true := by
  decide +kernel
def t22303 : CertTree := (.conflictDup 2 4 8 10)
theorem t22303_ok : checkTreeNode 11 72 8 [1,0,7,3,2,0,0,0,4,6] [] [] t22303 = true := by
  decide +kernel
def t22302 : CertTree := (.advance 0 2 t45249)
theorem t22302_ok : checkTreeNode 11 72 8 [1,7,0,3,2,0,0,0,4,6] [] [] t22302 = true := by
  dsimp only [t22302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45249_ok]
  decide +kernel
def t22301 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t22301_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,0,4,6] [7] [] t22301 = true := by
  decide +kernel
def t22300 : CertTree := (.branch false t45244 [(1,t45245),(2,t45246),(5,t45247),(6,t45248)])
theorem t22300_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,6,4,7] [] [] t22300 = true := by
  dsimp only [t22300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45244_ok,t45245_ok,t45246_ok,t45247_ok,t45248_ok]
  decide +kernel
def t22299 : CertTree := (.dual 9998 [(690,p 0x15294914a40a51ca9062873106962882),(344,p 0x15294914a40a51c88e62873105962882),(863,p 0x294a0a1082)] [])
theorem t22299_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,7,6,4,0] [] [] t22299 = true := by
  decide +kernel
def t22298 : CertTree := (.dual 50 [(2,p 0x15294914a41528e612728939069a2882),(1,p 0x15294914a41520e60e72873906962882),(2,p 0x15294914a4151ce60e72873905962882),(3,p 0x54a5241084),(5,p 0xa5281084),(17,p 0x5294)] [])
theorem t22298_ok : checkTreeNode 11 72 8 [1,0,0,3,2,7,0,6,4,0] [] [] t22298 = true := by
  decide +kernel
def t22297 : CertTree := (.conflictDup 2 4 7 9)
theorem t22297_ok : checkTreeNode 11 72 8 [1,0,7,3,2,0,0,6,4,0] [] [] t22297 = true := by
  decide +kernel
def t22296 : CertTree := (.dual 10000 [(282,p 0x15294914a4154c8314418834618830c2),(565,p 0x15294914a4154c831441882c518828c2),(170,p 0x15294914a4133c631431882c518828c2),(6102,p 0x5294)] [])
theorem t22296_ok : checkTreeNode 11 72 8 [1,7,0,3,2,0,0,6,4,0] [] [] t22296 = true := by
  decide +kernel
def t22295 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t22295_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,6,4,0] [7] [] t22295 = true := by
  decide +kernel
def t22294 : CertTree := (.branch false t45239 [(1,t45240),(2,t45241),(5,t45242),(6,t45243)])
theorem t22294_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,4,7,6] [] [] t22294 = true := by
  dsimp only [t22294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45239_ok,t45240_ok,t45241_ok,t45242_ok,t45243_ok]
  decide +kernel
def t22293 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c89062883105962882),(556,p 0x1325280a1082)] [])
theorem t22293_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,7,4,0,6] [] [] t22293 = true := by
  decide +kernel
def t22292 : CertTree := (.dual 9998 [(833,p 0xa94941524e610728839069a3082),(834,p 0x52521ce70a1082)] [])
theorem t22292_ok : checkTreeNode 11 72 8 [1,0,0,3,2,7,0,4,0,6] [] [] t22292 = true := by
  decide +kernel
def t22291 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882)] [])
theorem t22291_ok : checkTreeNode 11 72 8 [1,0,7,3,2,0,0,4,0,6] [] [] t22291 = true := by
  decide +kernel
def t22290 : CertTree := (.dual 50 [(1,p 0xa949415549314498834518828c2),(4,p 0xa949415448314398834518828c2),(16,p 0x4a52)] [])
theorem t22290_ok : checkTreeNode 11 72 8 [1,7,0,3,2,0,0,4,0,6] [] [] t22290 = true := by
  decide +kernel
def t22289 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t22289_ok : checkTreeNode 11 72 8 [1,0,0,3,2,0,0,4,0,6] [7] [] t22289 = true := by
  decide +kernel
def t8509 : CertTree := (.branch false t22326 [(1,t22327),(3,t22328),(6,t22329),(7,t22330),(8,t22331)])
theorem t8509_ok : checkTreeNode 11 72 7 [1,0,4,0,2,3,0,0,0,6] [] [] t8509 = true := by
  dsimp only [t8509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22326_ok,t22327_ok,t22328_ok,t22329_ok,t22330_ok,t22331_ok]
  decide +kernel
def t8508 : CertTree := (.dual 9998 [(714,p 0x2a529255528e614728f1c831a3082),(1429,p 0x529421080a1082)] [])
theorem t8508_ok : checkTreeNode 11 72 7 [1,0,4,0,2,3,0,0,6,0] [] [] t8508 = true := by
  decide +kernel
def t8507 : CertTree := (.dual 9998 [(714,p 0x2aa94941528e614729118831a3082),(1429,p 0x1525290a1082)] [])
theorem t8507_ok : checkTreeNode 11 72 7 [1,0,4,0,2,3,0,6,0,0] [] [] t8507 = true := by
  decide +kernel
def t8506 : CertTree := (.dual 9998 [(714,p 0x2aaaa520e290614828f1c831a3082),(1429,p 0x55321080a1082)] [])
theorem t8506_ok : checkTreeNode 11 72 7 [1,0,4,0,2,3,6,0,0,0] [] [] t8506 = true := by
  decide +kernel
def t8505 : CertTree := (.dual 30 [(1,p 0x1555554a39841ca1ce4162882),(2,p 0xaaaaaa41cc1ce5122082),(2,p 0x55554f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t8505_ok : checkTreeNode 11 72 7 [1,0,4,6,2,3,0,0,0,0] [] [] t8505 = true := by
  decide +kernel
def t8504 : CertTree := (.dual 9997 [(714,p 0x2aaaaa94730a39478e41862083102),(1429,p 0xaa64210)] [])
theorem t8504_ok : checkTreeNode 11 72 7 [1,6,4,0,2,3,0,0,0,0] [] [] t8504 = true := by
  decide +kernel
def t8503 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t8503_ok : checkTreeNode 11 72 7 [1,0,4,0,2,3,0,0,0,0] [6] [] t8503 = true := by
  decide +kernel
def t8495 : CertTree := (.branch false t22301 [(1,t22302),(2,t22303),(5,t22304),(6,t22305),(7,t22306)])
theorem t8495_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,0,4,6] [] [] t8495 = true := by
  dsimp only [t8495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22301_ok,t22302_ok,t22303_ok,t22304_ok,t22305_ok,t22306_ok]
  decide +kernel
def t8494 : CertTree := (.branch false t22295 [(1,t22296),(2,t22297),(5,t22298),(6,t22299),(9,t22300)])
theorem t8494_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,6,4,0] [] [] t8494 = true := by
  dsimp only [t8494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22295_ok,t22296_ok,t22297_ok,t22298_ok,t22299_ok,t22300_ok]
  decide +kernel
def t8493 : CertTree := (.dual 9998 [(690,p 0x2a529254a41c99062883106962882),(344,p 0x2a529254a41c88e62873105962882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8493_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,6,0,4,0] [] [] t8493 = true := by
  decide +kernel
def t8492 : CertTree := (.dual 9996 [(789,p 0x2a529255524e612728839069a3082),(527,p 0x2a52924c739c38a1082),(526,p 0x1529490a1082)] [])
theorem t8492_ok : checkTreeNode 11 72 7 [1,0,0,3,2,6,0,0,4,0] [] [] t8492 = true := by
  decide +kernel
def t8491 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882),(2344,p 0x5294)] [])
theorem t8491_ok : checkTreeNode 11 72 7 [1,0,6,3,2,0,0,0,4,0] [] [] t8491 = true := by
  decide +kernel
def t8490 : CertTree := (.dual 10000 [(725,p 0x2a52925554c8314418834518828c2),(145,p 0x2a5292555447314398834518828c2),(144,p 0x2a52925533c731439882c518828c2),(1015,p 0xa5284210),(5072,p 0x5294)] [])
theorem t8490_ok : checkTreeNode 11 72 7 [1,6,0,3,2,0,0,0,4,0] [] [] t8490 = true := by
  decide +kernel
def t8489 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t8489_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,0,4,0] [6] [] t8489 = true := by
  decide +kernel
def t8488 : CertTree := (.branch false t22289 [(1,t22290),(2,t22291),(5,t22292),(6,t22293),(8,t22294)])
theorem t8488_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,4,0,6] [] [] t8488 = true := by
  dsimp only [t8488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22289_ok,t22290_ok,t22291_ok,t22292_ok,t22293_ok,t22294_ok]
  decide +kernel
def t8487 : CertTree := (.dual 20 [(1,p 0x2a529229482a99062883106962882),(1,p 0x2a529229482a89062873106962882),(2,p 0x294a0a1082)] [])
theorem t8487_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,4,6,0] [] [] t8487 = true := by
  decide +kernel
def t8486 : CertTree := (.dual 10000 [(1111,p 0x2aa94940a49c89062883105962882),(556,p 0x55325280a1082)] [])
theorem t8486_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,6,4,0,0] [] [] t8486 = true := by
  decide +kernel
def t8485 : CertTree := (.dual 9998 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x5494a438a1082)] [])
theorem t8485_ok : checkTreeNode 11 72 7 [1,0,0,3,2,6,0,4,0,0] [] [] t8485 = true := by
  decide +kernel
def t8484 : CertTree := (.dual 10000 [(263,p 0x2aa9494154c731439881cc3162882),(921,p 0x2aa949415446314318818c3122082),(132,p 0x2aa9494133c6314318818c3122082),(263,p 0x2aa9294111cc6122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t8484_ok : checkTreeNode 11 72 7 [1,0,6,3,2,0,0,4,0,0] [] [] t8484 = true := by
  decide +kernel
def t8483 : CertTree := (.dual 10000 [(1111,p 0x2aa94941544831439882c518828c2),(3333,p 0x2a4a52),(2223,p 0x5294)] [])
theorem t8483_ok : checkTreeNode 11 72 7 [1,6,0,3,2,0,0,4,0,0] [] [] t8483 = true := by
  decide +kernel
def t8482 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873106962882),(2,p 0x55529282a88e62863105922082),(2,p 0x2aa94940f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t8482_ok : checkTreeNode 11 72 7 [1,0,0,3,2,0,0,4,0,0] [6] [] t8482 = true := by
  decide +kernel
def t2515 : CertTree := (.branch false t8503 [(1,t8504),(3,t8505),(6,t8506),(7,t8507),(8,t8508),(9,t8509)])
theorem t2515_ok : checkTreeNode 11 72 6 [1,0,4,0,2,3,0,0,0,0] [] [] t2515 = true := by
  dsimp only [t2515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8503_ok,t8504_ok,t8505_ok,t8506_ok,t8507_ok,t8508_ok,t8509_ok]
  decide +kernel
def t2513 : CertTree := (.branch false t8489 [(1,t8490),(2,t8491),(5,t8492),(6,t8493),(7,t8494),(9,t8495)])
theorem t2513_ok : checkTreeNode 11 72 6 [1,0,0,3,2,0,0,0,4,0] [] [] t2513 = true := by
  dsimp only [t2513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8489_ok,t8490_ok,t8491_ok,t8492_ok,t8493_ok,t8494_ok,t8495_ok]
  decide +kernel
def t2512 : CertTree := (.branch false t8482 [(1,t8483),(2,t8484),(5,t8485),(6,t8486),(8,t8487),(9,t8488)])
theorem t2512_ok : checkTreeNode 11 72 6 [1,0,0,3,2,0,0,4,0,0] [] [] t2512 = true := by
  dsimp only [t2512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8482_ok,t8483_ok,t8484_ok,t8485_ok,t8486_ok,t8487_ok,t8488_ok]
  decide +kernel
def t526 : CertTree := (.dual 10000 [(476,p 0x55554a41c520c29051e79a3082),(238,p 0x55554a41c4a0c25051e68e1882),(238,p 0x5554c941c420c21051a48e1882),(477,p 0x55521081238e1882),(238,p 0x2a525210840a1082),(476,p 0x1529290a1082),(3333,p 0x5294)] [])
theorem t526_ok : checkTreeNode 11 72 5 [1,0,0,0,2,3,4,0,0,0] [] [] t526 = true := by
  decide +kernel
def t525 : CertTree := (.dual 10004 [(650,p 0x55555528e612728939069a3082),(73,p 0x55554f1ce60e728739069a3082),(606,p 0x5554c739c48a1082),(58,p 0x1554942048a1082),(607,p 0x1529290a1082)] [])
theorem t525_ok : checkTreeNode 11 72 5 [1,0,0,4,2,3,0,0,0,0] [] [] t525 = true := by
  decide +kernel
def t524 : CertTree := (.advance 4 6 t2515)
theorem t524_ok : checkTreeNode 11 72 5 [1,0,4,0,2,3,0,0,0,0] [] [] t524 = true := by
  dsimp only [t524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2515_ok]
  decide +kernel
def t523 : CertTree := (.conflictDup 0 2 4 6)
theorem t523_ok : checkTreeNode 11 72 5 [1,4,0,0,2,3,0,0,0,0] [] [] t523 = true := by
  decide +kernel
def t522 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc20e51e6962882),(2,p 0xaaaaaa41cc1ce51a5922082),(2,p 0x55554f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t522_ok : checkTreeNode 11 72 5 [1,0,0,0,2,3,0,0,0,0] [4] [] t522 = true := by
  decide +kernel
def t520 : CertTree := (.advance 3 5 t2513)
theorem t520_ok : checkTreeNode 11 72 5 [1,0,0,3,2,0,0,0,4,0] [] [] t520 = true := by
  dsimp only [t520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2513_ok]
  decide +kernel
def t519 : CertTree := (.advance 3 5 t2512)
theorem t519_ok : checkTreeNode 11 72 5 [1,0,0,3,2,0,0,4,0,0] [] [] t519 = true := by
  dsimp only [t519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2512_ok]
  decide +kernel
def t518 : CertTree := (.dual 10003 [(526,p 0x55554a41c99062883106962882),(527,p 0x55554a41c89062873105962882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t518_ok : checkTreeNode 11 72 5 [1,0,0,3,2,0,4,0,0,0] [] [] t518 = true := by
  decide +kernel
def t517 : CertTree := (.dual 10004 [(650,p 0x55555528e612728939069a3082),(73,p 0x55554f1ce60e728739069a3082),(606,p 0x5554c739c48a1082),(58,p 0x1554942048a1082),(607,p 0x1529290a1082)] [])
theorem t517_ok : checkTreeNode 11 72 5 [1,0,0,3,2,4,0,0,0,0] [] [] t517 = true := by
  decide +kernel
def t516 : CertTree := (.dual 8 [(1,p 0x5555553c7314398818c3162882),(1,p 0x2aaa239ce)] [])
theorem t516_ok : checkTreeNode 11 72 5 [1,0,4,3,2,0,0,0,0,0] [] [] t516 = true := by
  decide +kernel
def t515 : CertTree := (.conflictDup 0 2 3 5)
theorem t515_ok : checkTreeNode 11 72 5 [1,4,0,3,2,0,0,0,0,0] [] [] t515 = true := by
  decide +kernel
def t514 : CertTree := (.dual 30 [(1,p 0xaaaaaaa9062873106962882),(2,p 0xaaaaaa88e62863105922082),(2,p 0x55554f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t514_ok : checkTreeNode 11 72 5 [1,0,0,3,2,0,0,0,0,0] [4] [] t514 = true := by
  decide +kernel
end Pure11L72
