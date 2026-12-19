import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229563 : CertTree := (.conflictDup 3 6 7 9)
theorem t229563_ok : checkTreeNode 11 72 17 [9,1,14,8,4,7,6,16,3,2] [] [] t229563 = true := by
  decide +kernel
def t229562 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229562_ok : checkTreeNode 11 72 17 [9,1,14,8,4,7,6,0,3,2] [16] [] t229562 = true := by
  decide +kernel
def t227914 : CertTree := (.branch false t229562 [(7,t229563)])
theorem t227914_ok : checkTreeNode 11 72 16 [9,1,14,8,4,7,6,0,3,2] [] [] t227914 = true := by
  dsimp only [t227914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229562_ok,t229563_ok]
  decide +kernel
def t227913 : CertTree := (.conflictDup 0 3 7 10)
theorem t227913_ok : checkTreeNode 11 72 16 [8,1,11,14,4,6,7,15,3,2] [] [] t227913 = true := by
  decide +kernel
def t227912 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227912_ok : checkTreeNode 11 72 16 [8,1,11,14,4,6,7,0,3,2] [15] [] t227912 = true := by
  decide +kernel
def t227911 : CertTree := (.conflictDup 1 3 7 10)
theorem t227911_ok : checkTreeNode 11 72 16 [7,1,15,9,4,6,12,11,3,2] [] [] t227911 = true := by
  decide +kernel
def t227910 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t227910_ok : checkTreeNode 11 72 16 [7,1,0,9,4,6,12,11,3,2] [15] [] t227910 = true := by
  decide +kernel
def t224742 : CertTree := (.conflictDup 3 6 7 10)
theorem t224742_ok : checkTreeNode 11 72 15 [9,1,0,8,4,7,6,14,3,2] [] [] t224742 = true := by
  decide +kernel
def t224741 : CertTree := (.advance 1 3 t227914)
theorem t224741_ok : checkTreeNode 11 72 15 [9,1,14,8,4,7,6,0,3,2] [] [] t224741 = true := by
  dsimp only [t224741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227914_ok]
  decide +kernel
def t224740 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224740_ok : checkTreeNode 11 72 15 [9,1,0,8,4,7,6,0,3,2] [14] [] t224740 = true := by
  decide +kernel
def t224739 : CertTree := (.conflictDup 4 7 7 10)
theorem t224739_ok : checkTreeNode 11 72 15 [7,1,10,12,4,9,6,14,3,2] [] [] t224739 = true := by
  decide +kernel
def t224738 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224738_ok : checkTreeNode 11 72 15 [7,1,10,12,4,9,6,0,3,2] [14] [] t224738 = true := by
  decide +kernel
def t224737 : CertTree := (.conflictDup 4 7 7 9)
theorem t224737_ok : checkTreeNode 11 72 15 [8,1,11,0,4,6,7,14,3,2] [] [] t224737 = true := by
  decide +kernel
def t224736 : CertTree := (.branch false t227912 [(7,t227913)])
theorem t224736_ok : checkTreeNode 11 72 15 [8,1,11,14,4,6,7,0,3,2] [] [] t224736 = true := by
  dsimp only [t224736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227912_ok,t227913_ok]
  decide +kernel
def t224735 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t224735_ok : checkTreeNode 11 72 15 [8,1,11,0,4,6,7,0,3,2] [14] [] t224735 = true := by
  decide +kernel
def t224734 : CertTree := (.branch false t227910 [(2,t227911)])
theorem t224734_ok : checkTreeNode 11 72 15 [7,1,0,9,4,6,12,11,3,2] [] [] t224734 = true := by
  dsimp only [t224734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227910_ok,t227911_ok]
  decide +kernel
def t217551 : CertTree := (.branch false t224740 [(2,t224741),(7,t224742)])
theorem t217551_ok : checkTreeNode 11 72 14 [9,1,0,8,4,7,6,0,3,2] [] [] t217551 = true := by
  dsimp only [t217551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224740_ok,t224741_ok,t224742_ok]
  decide +kernel
def t217550 : CertTree := (.conflictDup 4 7 7 10)
theorem t217550_ok : checkTreeNode 11 72 14 [9,1,0,7,4,8,6,13,3,2] [] [] t217550 = true := by
  decide +kernel
def t217549 : CertTree := (.conflictDup 1 3 5 7)
theorem t217549_ok : checkTreeNode 11 72 14 [9,1,13,7,4,8,6,0,3,2] [] [] t217549 = true := by
  decide +kernel
def t217548 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217548_ok : checkTreeNode 11 72 14 [9,1,0,7,4,8,6,0,3,2] [13] [] t217548 = true := by
  decide +kernel
def t217547 : CertTree := (.branch false t224738 [(7,t224739)])
theorem t217547_ok : checkTreeNode 11 72 14 [7,1,10,12,4,9,6,0,3,2] [] [] t217547 = true := by
  dsimp only [t217547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224738_ok,t224739_ok]
  decide +kernel
def t217546 : CertTree := (.conflictDup 5 7 7 10)
theorem t217546_ok : checkTreeNode 11 72 14 [7,1,9,11,4,12,6,13,3,2] [] [] t217546 = true := by
  decide +kernel
def t217545 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t217545_ok : checkTreeNode 11 72 14 [7,1,9,11,4,12,6,0,3,2] [13] [] t217545 = true := by
  decide +kernel
def t217544 : CertTree := (.branch false t224735 [(3,t224736),(7,t224737)])
theorem t217544_ok : checkTreeNode 11 72 14 [8,1,11,0,4,6,7,0,3,2] [] [] t217544 = true := by
  dsimp only [t217544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224735_ok,t224736_ok,t224737_ok]
  decide +kernel
def t217543 : CertTree := (.conflictDup 5 7 7 10)
theorem t217543_ok : checkTreeNode 11 72 14 [8,1,0,7,4,6,12,13,3,2] [] [] t217543 = true := by
  decide +kernel
def t217542 : CertTree := (.conflictDup 0 3 4 7)
theorem t217542_ok : checkTreeNode 11 72 14 [8,1,13,7,4,6,12,0,3,2] [] [] t217542 = true := by
  decide +kernel
def t217541 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217541_ok : checkTreeNode 11 72 14 [8,1,0,7,4,6,12,0,3,2] [13] [] t217541 = true := by
  decide +kernel
def t217540 : CertTree := (.advance 7 9 t224734)
theorem t217540_ok : checkTreeNode 11 72 14 [7,1,0,9,4,6,12,11,3,2] [] [] t217540 = true := by
  dsimp only [t217540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224734_ok]
  decide +kernel
def t202984 : CertTree := (.advance 5 7 t217551)
theorem t202984_ok : checkTreeNode 11 72 13 [9,1,0,8,4,7,6,0,3,2] [] [] t202984 = true := by
  dsimp only [t202984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217551_ok]
  decide +kernel
def t202983 : CertTree := (.conflictDup 4 7 7 10)
theorem t202983_ok : checkTreeNode 11 72 13 [8,1,0,10,4,7,6,12,3,2] [] [] t202983 = true := by
  decide +kernel
def t202982 : CertTree := (.conflictDup 1 3 5 7)
theorem t202982_ok : checkTreeNode 11 72 13 [8,1,12,10,4,7,6,0,3,2] [] [] t202982 = true := by
  decide +kernel
def t202981 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202981_ok : checkTreeNode 11 72 13 [8,1,0,10,4,7,6,0,3,2] [12] [] t202981 = true := by
  decide +kernel
def t202980 : CertTree := (.branch false t217548 [(2,t217549),(7,t217550)])
theorem t202980_ok : checkTreeNode 11 72 13 [9,1,0,7,4,8,6,0,3,2] [] [] t202980 = true := by
  dsimp only [t202980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217548_ok,t217549_ok,t217550_ok]
  decide +kernel
def t202979 : CertTree := (.conflictDup 4 6 6 8)
theorem t202979_ok : checkTreeNode 11 72 13 [8,1,0,7,4,12,6,10,3,2] [] [] t202979 = true := by
  decide +kernel
def t202978 : CertTree := (.conflictDup 1 3 7 9)
theorem t202978_ok : checkTreeNode 11 72 13 [8,1,12,7,4,0,6,10,3,2] [] [] t202978 = true := by
  decide +kernel
def t202977 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202977_ok : checkTreeNode 11 72 13 [8,1,0,7,4,0,6,10,3,2] [12] [] t202977 = true := by
  decide +kernel
def t202976 : CertTree := (.conflictDup 3 6 6 9)
theorem t202976_ok : checkTreeNode 11 72 13 [8,1,0,7,4,10,6,12,3,2] [] [] t202976 = true := by
  decide +kernel
def t202975 : CertTree := (.conflictDup 1 4 4 7)
theorem t202975_ok : checkTreeNode 11 72 13 [8,1,12,7,4,10,6,0,3,2] [] [] t202975 = true := by
  decide +kernel
def t202974 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202974_ok : checkTreeNode 11 72 13 [8,1,0,7,4,10,6,0,3,2] [12] [] t202974 = true := by
  decide +kernel
def t202973 : CertTree := (.conflictDup 5 7 7 9)
theorem t202973_ok : checkTreeNode 11 72 13 [10,1,7,0,4,9,6,12,3,2] [] [] t202973 = true := by
  decide +kernel
def t202972 : CertTree := (.conflictDup 2 4 4 7)
theorem t202972_ok : checkTreeNode 11 72 13 [10,1,7,12,4,9,6,0,3,2] [] [] t202972 = true := by
  decide +kernel
def t202971 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t202971_ok : checkTreeNode 11 72 13 [10,1,7,0,4,9,6,0,3,2] [12] [] t202971 = true := by
  decide +kernel
def t202970 : CertTree := (.conflictDup 5 7 7 9)
theorem t202970_ok : checkTreeNode 11 72 13 [7,1,10,0,4,9,6,12,3,2] [] [] t202970 = true := by
  decide +kernel
def t202969 : CertTree := (.advance 4 6 t217547)
theorem t202969_ok : checkTreeNode 11 72 13 [7,1,10,12,4,9,6,0,3,2] [] [] t202969 = true := by
  dsimp only [t202969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217547_ok]
  decide +kernel
def t202968 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t202968_ok : checkTreeNode 11 72 13 [7,1,10,0,4,9,6,0,3,2] [12] [] t202968 = true := by
  decide +kernel
def t202967 : CertTree := (.conflictDup 2 5 6 10)
theorem t202967_ok : checkTreeNode 11 72 13 [7,1,10,9,4,0,6,12,3,2] [] [] t202967 = true := by
  decide +kernel
def t202966 : CertTree := (.conflictDup 0 3 5 7)
theorem t202966_ok : checkTreeNode 11 72 13 [7,1,10,9,4,12,6,0,3,2] [] [] t202966 = true := by
  decide +kernel
def t202965 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202965_ok : checkTreeNode 11 72 13 [7,1,10,9,4,0,6,0,3,2] [12] [] t202965 = true := by
  decide +kernel
def t202964 : CertTree := (.conflictDup 0 3 7 10)
theorem t202964_ok : checkTreeNode 11 72 13 [7,1,9,11,4,0,6,12,3,2] [] [] t202964 = true := by
  decide +kernel
def t202963 : CertTree := (.branch false t217545 [(7,t217546)])
theorem t202963_ok : checkTreeNode 11 72 13 [7,1,9,11,4,12,6,0,3,2] [] [] t202963 = true := by
  dsimp only [t202963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217545_ok,t217546_ok]
  decide +kernel
def t202962 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202962_ok : checkTreeNode 11 72 13 [7,1,9,11,4,0,6,0,3,2] [12] [] t202962 = true := by
  decide +kernel
def t202961 : CertTree := (.conflictDup 4 7 7 10)
theorem t202961_ok : checkTreeNode 11 72 13 [8,1,0,11,4,6,7,12,3,2] [] [] t202961 = true := by
  decide +kernel
def t202960 : CertTree := (.conflictDup 1 3 5 7)
theorem t202960_ok : checkTreeNode 11 72 13 [8,1,12,11,4,6,7,0,3,2] [] [] t202960 = true := by
  decide +kernel
def t202959 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202959_ok : checkTreeNode 11 72 13 [8,1,0,11,4,6,7,0,3,2] [12] [] t202959 = true := by
  decide +kernel
def t202958 : CertTree := (.advance 5 7 t217544)
theorem t202958_ok : checkTreeNode 11 72 13 [8,1,11,0,4,6,7,0,3,2] [] [] t202958 = true := by
  dsimp only [t202958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217544_ok]
  decide +kernel
def t202957 : CertTree := (.conflictDup 3 6 7 10)
theorem t202957_ok : checkTreeNode 11 72 13 [8,1,0,7,4,6,0,12,3,2] [] [] t202957 = true := by
  decide +kernel
def t202956 : CertTree := (.branch false t217541 [(2,t217542),(7,t217543)])
theorem t202956_ok : checkTreeNode 11 72 13 [8,1,0,7,4,6,12,0,3,2] [] [] t202956 = true := by
  dsimp only [t202956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217541_ok,t217542_ok,t217543_ok]
  decide +kernel
def t202955 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t202955_ok : checkTreeNode 11 72 13 [8,1,12,7,4,6,0,0,3,2] [] [] t202955 = true := by
  decide +kernel
def t202954 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t202954_ok : checkTreeNode 11 72 13 [8,1,0,7,4,6,0,0,3,2] [12] [] t202954 = true := by
  decide +kernel
def t202953 : CertTree := (.conflictDup 3 5 7 10)
theorem t202953_ok : checkTreeNode 11 72 13 [7,1,0,12,4,6,9,11,3,2] [] [] t202953 = true := by
  decide +kernel
def t202952 : CertTree := (.conflictDup 0 3 6 8)
theorem t202952_ok : checkTreeNode 11 72 13 [7,1,12,0,4,6,9,11,3,2] [] [] t202952 = true := by
  decide +kernel
def t202951 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202951_ok : checkTreeNode 11 72 13 [7,1,0,0,4,6,9,11,3,2] [12] [] t202951 = true := by
  decide +kernel
def t202950 : CertTree := (.advance 3 5 t217540)
theorem t202950_ok : checkTreeNode 11 72 13 [7,1,0,9,4,6,12,11,3,2] [] [] t202950 = true := by
  dsimp only [t202950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217540_ok]
  decide +kernel
def t202949 : CertTree := (.conflictDup 1 3 3 5)
theorem t202949_ok : checkTreeNode 11 72 13 [7,1,12,9,4,6,0,11,3,2] [] [] t202949 = true := by
  decide +kernel
def t202948 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t202948_ok : checkTreeNode 11 72 13 [7,1,0,9,4,6,0,11,3,2] [12] [] t202948 = true := by
  decide +kernel
def t202947 : CertTree := (.conflictDup 5 7 7 10)
theorem t202947_ok : checkTreeNode 11 72 13 [7,1,0,9,4,6,11,12,3,2] [] [] t202947 = true := by
  decide +kernel
def t202946 : CertTree := (.conflictDup 2 4 4 7)
theorem t202946_ok : checkTreeNode 11 72 13 [7,1,12,9,4,6,11,0,3,2] [] [] t202946 = true := by
  decide +kernel
def t202945 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202945_ok : checkTreeNode 11 72 13 [7,1,0,9,4,6,11,0,3,2] [12] [] t202945 = true := by
  decide +kernel
def t176797 : CertTree := (.advance 3 5 t202984)
theorem t176797_ok : checkTreeNode 11 72 12 [9,1,0,8,4,7,6,0,3,2] [] [] t176797 = true := by
  dsimp only [t176797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202984_ok]
  decide +kernel
def t176796 : CertTree := (.branch false t202981 [(2,t202982),(7,t202983)])
theorem t176796_ok : checkTreeNode 11 72 12 [8,1,0,10,4,7,6,0,3,2] [] [] t176796 = true := by
  dsimp only [t176796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202981_ok,t202982_ok,t202983_ok]
  decide +kernel
def t176795 : CertTree := (.advance 4 6 t202980)
theorem t176795_ok : checkTreeNode 11 72 12 [9,1,0,7,4,8,6,0,3,2] [] [] t176795 = true := by
  dsimp only [t176795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202980_ok]
  decide +kernel
def t176794 : CertTree := (.branch false t202977 [(2,t202978),(5,t202979)])
theorem t176794_ok : checkTreeNode 11 72 12 [8,1,0,7,4,0,6,10,3,2] [] [] t176794 = true := by
  dsimp only [t176794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202977_ok,t202978_ok,t202979_ok]
  decide +kernel
def t176793 : CertTree := (.branch false t202974 [(2,t202975),(7,t202976)])
theorem t176793_ok : checkTreeNode 11 72 12 [8,1,0,7,4,10,6,0,3,2] [] [] t176793 = true := by
  dsimp only [t176793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202974_ok,t202975_ok,t202976_ok]
  decide +kernel
def t176792 : CertTree := (.branch false t202971 [(3,t202972),(7,t202973)])
theorem t176792_ok : checkTreeNode 11 72 12 [10,1,7,0,4,9,6,0,3,2] [] [] t176792 = true := by
  dsimp only [t176792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202971_ok,t202972_ok,t202973_ok]
  decide +kernel
def t176791 : CertTree := (.conflictDup 0 3 6 8)
theorem t176791_ok : checkTreeNode 11 72 12 [9,1,7,0,4,0,6,11,3,2] [] [] t176791 = true := by
  decide +kernel
def t176790 : CertTree := (.conflictDup 0 3 5 7)
theorem t176790_ok : checkTreeNode 11 72 12 [9,1,7,0,4,11,6,0,3,2] [] [] t176790 = true := by
  decide +kernel
def t176789 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t176789_ok : checkTreeNode 11 72 12 [9,1,7,11,4,0,6,0,3,2] [] [] t176789 = true := by
  decide +kernel
def t176788 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176788_ok : checkTreeNode 11 72 12 [9,1,7,0,4,0,6,0,3,2] [11] [] t176788 = true := by
  decide +kernel
def t176787 : CertTree := (.conflictDup 3 5 7 9)
theorem t176787_ok : checkTreeNode 11 72 12 [7,1,0,10,4,9,6,11,3,2] [] [] t176787 = true := by
  decide +kernel
def t176786 : CertTree := (.conflictDup 0 3 4 7)
theorem t176786_ok : checkTreeNode 11 72 12 [7,1,11,10,4,9,6,0,3,2] [] [] t176786 = true := by
  decide +kernel
def t176785 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176785_ok : checkTreeNode 11 72 12 [7,1,0,10,4,9,6,0,3,2] [11] [] t176785 = true := by
  decide +kernel
def t176784 : CertTree := (.branch false t202968 [(3,t202969),(7,t202970)])
theorem t176784_ok : checkTreeNode 11 72 12 [7,1,10,0,4,9,6,0,3,2] [] [] t176784 = true := by
  dsimp only [t176784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202968_ok,t202969_ok,t202970_ok]
  decide +kernel
def t176783 : CertTree := (.conflictDup 5 7 7 10)
theorem t176783_ok : checkTreeNode 11 72 12 [7,1,0,9,4,10,6,11,3,2] [] [] t176783 = true := by
  decide +kernel
def t176782 : CertTree := (.conflictDup 2 4 4 7)
theorem t176782_ok : checkTreeNode 11 72 12 [7,1,11,9,4,10,6,0,3,2] [] [] t176782 = true := by
  decide +kernel
def t176781 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176781_ok : checkTreeNode 11 72 12 [7,1,0,9,4,10,6,0,3,2] [11] [] t176781 = true := by
  decide +kernel
def t176780 : CertTree := (.branch false t202965 [(5,t202966),(7,t202967)])
theorem t176780_ok : checkTreeNode 11 72 12 [7,1,10,9,4,0,6,0,3,2] [] [] t176780 = true := by
  dsimp only [t176780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202965_ok,t202966_ok,t202967_ok]
  decide +kernel
def t176779 : CertTree := (.conflictDup 0 3 6 8)
theorem t176779_ok : checkTreeNode 11 72 12 [7,1,9,0,4,0,6,11,3,2] [] [] t176779 = true := by
  decide +kernel
def t176778 : CertTree := (.conflictDup 0 3 5 7)
theorem t176778_ok : checkTreeNode 11 72 12 [7,1,9,0,4,11,6,0,3,2] [] [] t176778 = true := by
  decide +kernel
def t176777 : CertTree := (.branch false t202962 [(5,t202963),(7,t202964)])
theorem t176777_ok : checkTreeNode 11 72 12 [7,1,9,11,4,0,6,0,3,2] [] [] t176777 = true := by
  dsimp only [t176777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202962_ok,t202963_ok,t202964_ok]
  decide +kernel
def t176776 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176776_ok : checkTreeNode 11 72 12 [7,1,9,0,4,0,6,0,3,2] [11] [] t176776 = true := by
  decide +kernel
def t176775 : CertTree := (.dual 10002 [(1429,p 0xf24418818c2),(1428,p 0x48e18c4)] [])
theorem t176775_ok : checkTreeNode 11 72 12 [8,1,0,0,4,6,7,11,3,2] [] [] t176775 = true := by
  decide +kernel
def t176774 : CertTree := (.branch false t202959 [(2,t202960),(7,t202961)])
theorem t176774_ok : checkTreeNode 11 72 12 [8,1,0,11,4,6,7,0,3,2] [] [] t176774 = true := by
  dsimp only [t176774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202959_ok,t202960_ok,t202961_ok]
  decide +kernel
def t176773 : CertTree := (.advance 1 3 t202958)
theorem t176773_ok : checkTreeNode 11 72 12 [8,1,11,0,4,6,7,0,3,2] [] [] t176773 = true := by
  dsimp only [t176773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202958_ok]
  decide +kernel
def t176772 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t176772_ok : checkTreeNode 11 72 12 [8,1,0,0,4,6,7,0,3,2] [11] [] t176772 = true := by
  decide +kernel
def t176771 : CertTree := (.branch false t202954 [(2,t202955),(6,t202956),(7,t202957)])
theorem t176771_ok : checkTreeNode 11 72 12 [8,1,0,7,4,6,0,0,3,2] [] [] t176771 = true := by
  dsimp only [t176771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202954_ok,t202955_ok,t202956_ok,t202957_ok]
  decide +kernel
def t176770 : CertTree := (.branch false t202951 [(2,t202952),(3,t202953)])
theorem t176770_ok : checkTreeNode 11 72 12 [7,1,0,0,4,6,9,11,3,2] [] [] t176770 = true := by
  dsimp only [t176770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202951_ok,t202952_ok,t202953_ok]
  decide +kernel
def t176769 : CertTree := (.conflictDup 3 5 5 7)
theorem t176769_ok : checkTreeNode 11 72 12 [7,1,0,11,4,6,9,0,3,2] [] [] t176769 = true := by
  decide +kernel
def t176768 : CertTree := (.conflictDup 0 3 4 7)
theorem t176768_ok : checkTreeNode 11 72 12 [7,1,11,0,4,6,9,0,3,2] [] [] t176768 = true := by
  decide +kernel
def t176767 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t176767_ok : checkTreeNode 11 72 12 [7,1,0,0,4,6,9,0,3,2] [11] [] t176767 = true := by
  decide +kernel
def t176766 : CertTree := (.branch false t202948 [(2,t202949),(6,t202950)])
theorem t176766_ok : checkTreeNode 11 72 12 [7,1,0,9,4,6,0,11,3,2] [] [] t176766 = true := by
  dsimp only [t176766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202948_ok,t202949_ok,t202950_ok]
  decide +kernel
def t176765 : CertTree := (.branch false t202945 [(2,t202946),(7,t202947)])
theorem t176765_ok : checkTreeNode 11 72 12 [7,1,0,9,4,6,11,0,3,2] [] [] t176765 = true := by
  dsimp only [t176765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202945_ok,t202946_ok,t202947_ok]
  decide +kernel
def t176764 : CertTree := (.conflictDup 0 3 3 6)
theorem t176764_ok : checkTreeNode 11 72 12 [7,1,11,9,4,6,0,0,3,2] [] [] t176764 = true := by
  decide +kernel
def t176763 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176763_ok : checkTreeNode 11 72 12 [7,1,0,9,4,6,0,0,3,2] [11] [] t176763 = true := by
  decide +kernel
def t142387 : CertTree := (.advance 4 6 t176797)
theorem t142387_ok : checkTreeNode 11 72 11 [9,1,0,8,4,7,6,0,3,2] [] [] t142387 = true := by
  dsimp only [t142387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176797_ok]
  decide +kernel
def t142386 : CertTree := (.conflictDup 5 7 7 9)
theorem t142386_ok : checkTreeNode 11 72 11 [8,1,0,0,4,7,6,10,3,2] [] [] t142386 = true := by
  decide +kernel
def t142385 : CertTree := (.advance 4 6 t176796)
theorem t142385_ok : checkTreeNode 11 72 11 [8,1,0,10,4,7,6,0,3,2] [] [] t142385 = true := by
  dsimp only [t142385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176796_ok]
  decide +kernel
def t142384 : CertTree := (.conflictDup 1 3 4 6)
theorem t142384_ok : checkTreeNode 11 72 11 [8,1,10,0,4,7,6,0,3,2] [] [] t142384 = true := by
  decide +kernel
def t142383 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142383_ok : checkTreeNode 11 72 11 [8,1,0,0,4,7,6,0,3,2] [10] [] t142383 = true := by
  decide +kernel
def t142382 : CertTree := (.advance 3 5 t176795)
theorem t142382_ok : checkTreeNode 11 72 11 [9,1,0,7,4,8,6,0,3,2] [] [] t142382 = true := by
  dsimp only [t142382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176795_ok]
  decide +kernel
def t142381 : CertTree := (.advance 3 5 t176794)
theorem t142381_ok : checkTreeNode 11 72 11 [8,1,0,7,4,0,6,10,3,2] [] [] t142381 = true := by
  dsimp only [t142381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176794_ok]
  decide +kernel
def t142380 : CertTree := (.advance 3 5 t176793)
theorem t142380_ok : checkTreeNode 11 72 11 [8,1,0,7,4,10,6,0,3,2] [] [] t142380 = true := by
  dsimp only [t142380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176793_ok]
  decide +kernel
def t142379 : CertTree := (.conflictDup 1 3 3 5)
theorem t142379_ok : checkTreeNode 11 72 11 [8,1,10,7,4,0,6,0,3,2] [] [] t142379 = true := by
  decide +kernel
def t142378 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142378_ok : checkTreeNode 11 72 11 [8,1,0,7,4,0,6,0,3,2] [10] [] t142378 = true := by
  decide +kernel
def t142377 : CertTree := (.conflictDup 5 7 7 10)
theorem t142377_ok : checkTreeNode 11 72 11 [0,1,7,0,4,9,6,10,3,2] [] [] t142377 = true := by
  decide +kernel
def t142376 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t142376_ok : checkTreeNode 11 72 11 [0,1,7,10,4,9,6,0,3,2] [] [] t142376 = true := by
  decide +kernel
def t142375 : CertTree := (.advance 0 2 t176792)
theorem t142375_ok : checkTreeNode 11 72 11 [10,1,7,0,4,9,6,0,3,2] [] [] t142375 = true := by
  dsimp only [t142375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176792_ok]
  decide +kernel
def t142374 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t142374_ok : checkTreeNode 11 72 11 [0,1,7,0,4,9,6,0,3,2] [10] [] t142374 = true := by
  decide +kernel
def t142373 : CertTree := (.branch false t176788 [(3,t176789),(5,t176790),(7,t176791)])
theorem t142373_ok : checkTreeNode 11 72 11 [9,1,7,0,4,0,6,0,3,2] [] [] t142373 = true := by
  dsimp only [t142373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176788_ok,t176789_ok,t176790_ok,t176791_ok]
  decide +kernel
def t142372 : CertTree := (.conflictDup 4 6 7 10)
theorem t142372_ok : checkTreeNode 11 72 11 [7,1,0,0,4,10,6,9,3,2] [] [] t142372 = true := by
  decide +kernel
def t142371 : CertTree := (.conflictDup 3 5 7 10)
theorem t142371_ok : checkTreeNode 11 72 11 [7,1,0,10,4,0,6,9,3,2] [] [] t142371 = true := by
  decide +kernel
def t142370 : CertTree := (.conflictDup 0 3 6 9)
theorem t142370_ok : checkTreeNode 11 72 11 [7,1,10,0,4,0,6,9,3,2] [] [] t142370 = true := by
  decide +kernel
def t142369 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t142369_ok : checkTreeNode 11 72 11 [7,1,0,0,4,0,6,9,3,2] [10] [] t142369 = true := by
  decide +kernel
def t142368 : CertTree := (.conflictDup 5 7 7 10)
theorem t142368_ok : checkTreeNode 11 72 11 [7,1,0,0,4,9,6,10,3,2] [] [] t142368 = true := by
  decide +kernel
def t142367 : CertTree := (.branch false t176785 [(2,t176786),(7,t176787)])
theorem t142367_ok : checkTreeNode 11 72 11 [7,1,0,10,4,9,6,0,3,2] [] [] t142367 = true := by
  dsimp only [t142367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176785_ok,t176786_ok,t176787_ok]
  decide +kernel
def t142366 : CertTree := (.advance 1 3 t176784)
theorem t142366_ok : checkTreeNode 11 72 11 [7,1,10,0,4,9,6,0,3,2] [] [] t142366 = true := by
  dsimp only [t142366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176784_ok]
  decide +kernel
def t142365 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142365_ok : checkTreeNode 11 72 11 [7,1,0,0,4,9,6,0,3,2] [10] [] t142365 = true := by
  decide +kernel
def t142364 : CertTree := (.conflictDup 3 5 7 9)
theorem t142364_ok : checkTreeNode 11 72 11 [7,1,0,9,4,0,6,10,3,2] [] [] t142364 = true := by
  decide +kernel
def t142363 : CertTree := (.branch false t176781 [(2,t176782),(7,t176783)])
theorem t142363_ok : checkTreeNode 11 72 11 [7,1,0,9,4,10,6,0,3,2] [] [] t142363 = true := by
  dsimp only [t142363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176781_ok,t176782_ok,t176783_ok]
  decide +kernel
def t142362 : CertTree := (.advance 1 3 t176780)
theorem t142362_ok : checkTreeNode 11 72 11 [7,1,10,9,4,0,6,0,3,2] [] [] t142362 = true := by
  dsimp only [t142362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176780_ok]
  decide +kernel
def t142361 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142361_ok : checkTreeNode 11 72 11 [7,1,0,9,4,0,6,0,3,2] [10] [] t142361 = true := by
  decide +kernel
def t142360 : CertTree := (.branch false t176776 [(3,t176777),(5,t176778),(7,t176779)])
theorem t142360_ok : checkTreeNode 11 72 11 [7,1,9,0,4,0,6,0,3,2] [] [] t142360 = true := by
  dsimp only [t142360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176776_ok,t176777_ok,t176778_ok,t176779_ok]
  decide +kernel
def t142359 : CertTree := (.branch false t176772 [(2,t176773),(3,t176774),(7,t176775)])
theorem t142359_ok : checkTreeNode 11 72 11 [8,1,0,0,4,6,7,0,3,2] [] [] t142359 = true := by
  dsimp only [t142359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176772_ok,t176773_ok,t176774_ok,t176775_ok]
  decide +kernel
def t142358 : CertTree := (.advance 3 5 t176771)
theorem t142358_ok : checkTreeNode 11 72 11 [8,1,0,7,4,6,0,0,3,2] [] [] t142358 = true := by
  dsimp only [t142358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176771_ok]
  decide +kernel
def t142357 : CertTree := (.branch false t176767 [(2,t176768),(3,t176769),(7,t176770)])
theorem t142357_ok : checkTreeNode 11 72 11 [7,1,0,0,4,6,9,0,3,2] [] [] t142357 = true := by
  dsimp only [t142357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176767_ok,t176768_ok,t176769_ok,t176770_ok]
  decide +kernel
def t142356 : CertTree := (.branch false t176763 [(2,t176764),(6,t176765),(7,t176766)])
theorem t142356_ok : checkTreeNode 11 72 11 [7,1,0,9,4,6,0,0,3,2] [] [] t142356 = true := by
  dsimp only [t142356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176763_ok,t176764_ok,t176765_ok,t176766_ok]
  decide +kernel
def t102937 : CertTree := (.conflictDup 3 5 7 9)
theorem t102937_ok : checkTreeNode 11 72 10 [0,1,0,8,4,7,6,9,3,2] [] [] t102937 = true := by
  decide +kernel
def t102936 : CertTree := (.conflictDup 2 4 4 7)
theorem t102936_ok : checkTreeNode 11 72 10 [0,1,9,8,4,7,6,0,3,2] [] [] t102936 = true := by
  decide +kernel
def t102935 : CertTree := (.advance 0 2 t142387)
theorem t102935_ok : checkTreeNode 11 72 10 [9,1,0,8,4,7,6,0,3,2] [] [] t102935 = true := by
  dsimp only [t102935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142387_ok]
  decide +kernel
def t102934 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102934_ok : checkTreeNode 11 72 10 [0,1,0,8,4,7,6,0,3,2] [9] [] t102934 = true := by
  decide +kernel
def t102933 : CertTree := (.branch false t142383 [(2,t142384),(3,t142385),(7,t142386)])
theorem t102933_ok : checkTreeNode 11 72 10 [8,1,0,0,4,7,6,0,3,2] [] [] t102933 = true := by
  dsimp only [t102933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142383_ok,t142384_ok,t142385_ok,t142386_ok]
  decide +kernel
def t102932 : CertTree := (.conflictDup 5 7 7 10)
theorem t102932_ok : checkTreeNode 11 72 10 [0,1,0,7,4,8,6,9,3,2] [] [] t102932 = true := by
  decide +kernel
def t102931 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t102931_ok : checkTreeNode 11 72 10 [0,1,9,7,4,8,6,0,3,2] [] [] t102931 = true := by
  decide +kernel
def t102930 : CertTree := (.advance 0 2 t142382)
theorem t102930_ok : checkTreeNode 11 72 10 [9,1,0,7,4,8,6,0,3,2] [] [] t102930 = true := by
  dsimp only [t102930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142382_ok]
  decide +kernel
def t102929 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102929_ok : checkTreeNode 11 72 10 [0,1,0,7,4,8,6,0,3,2] [9] [] t102929 = true := by
  decide +kernel
def t102928 : CertTree := (.branch false t142378 [(2,t142379),(5,t142380),(7,t142381)])
theorem t102928_ok : checkTreeNode 11 72 10 [8,1,0,7,4,0,6,0,3,2] [] [] t102928 = true := by
  dsimp only [t102928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142378_ok,t142379_ok,t142380_ok,t142381_ok]
  decide +kernel
def t102927 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t102927_ok : checkTreeNode 11 72 10 [0,1,7,0,4,0,6,9,3,2] [] [] t102927 = true := by
  decide +kernel
def t102926 : CertTree := (.branch false t142374 [(0,t142375),(3,t142376),(7,t142377)])
theorem t102926_ok : checkTreeNode 11 72 10 [0,1,7,0,4,9,6,0,3,2] [] [] t102926 = true := by
  dsimp only [t102926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142374_ok,t142375_ok,t142376_ok,t142377_ok]
  decide +kernel
def t102925 : CertTree := (.dual 10000 [(294,p 0x54a41c78e6289),(1471,p 0x54841c78e6287),(588,p 0xa42078c6287),(294,p 0x25080c6307),(882,p 0xc6305)] [])
theorem t102925_ok : checkTreeNode 11 72 10 [0,1,7,9,4,0,6,0,3,2] [] [] t102925 = true := by
  decide +kernel
def t102924 : CertTree := (.advance 0 2 t142373)
theorem t102924_ok : checkTreeNode 11 72 10 [9,1,7,0,4,0,6,0,3,2] [] [] t102924 = true := by
  dsimp only [t102924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142373_ok]
  decide +kernel
def t102923 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t102923_ok : checkTreeNode 11 72 10 [0,1,7,0,4,0,6,0,3,2] [9] [] t102923 = true := by
  decide +kernel
def t102922 : CertTree := (.branch false t142369 [(2,t142370),(3,t142371),(5,t142372)])
theorem t102922_ok : checkTreeNode 11 72 10 [7,1,0,0,4,0,6,9,3,2] [] [] t102922 = true := by
  dsimp only [t102922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142369_ok,t142370_ok,t142371_ok,t142372_ok]
  decide +kernel
def t102921 : CertTree := (.branch false t142365 [(2,t142366),(3,t142367),(7,t142368)])
theorem t102921_ok : checkTreeNode 11 72 10 [7,1,0,0,4,9,6,0,3,2] [] [] t102921 = true := by
  dsimp only [t102921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142365_ok,t142366_ok,t142367_ok,t142368_ok]
  decide +kernel
def t102920 : CertTree := (.branch false t142361 [(2,t142362),(5,t142363),(7,t142364)])
theorem t102920_ok : checkTreeNode 11 72 10 [7,1,0,9,4,0,6,0,3,2] [] [] t102920 = true := by
  dsimp only [t102920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142361_ok,t142362_ok,t142363_ok,t142364_ok]
  decide +kernel
def t102919 : CertTree := (.advance 1 3 t142360)
theorem t102919_ok : checkTreeNode 11 72 10 [7,1,9,0,4,0,6,0,3,2] [] [] t102919 = true := by
  dsimp only [t102919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142360_ok]
  decide +kernel
def t102918 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102918_ok : checkTreeNode 11 72 10 [7,1,0,0,4,0,6,0,3,2] [9] [] t102918 = true := by
  decide +kernel
def t102917 : CertTree := (.advance 4 6 t142359)
theorem t102917_ok : checkTreeNode 11 72 10 [8,1,0,0,4,6,7,0,3,2] [] [] t102917 = true := by
  dsimp only [t102917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142359_ok]
  decide +kernel
def t102916 : CertTree := (.advance 4 6 t142358)
theorem t102916_ok : checkTreeNode 11 72 10 [8,1,0,7,4,6,0,0,3,2] [] [] t102916 = true := by
  dsimp only [t102916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142358_ok]
  decide +kernel
def t102915 : CertTree := (.dual 5000 [(294,p 0x1528e610728f18830a410b),(1765,p 0x1ce7084205)] [])
theorem t102915_ok : checkTreeNode 11 72 10 [0,1,7,0,4,6,0,9,3,2] [] [] t102915 = true := by
  decide +kernel
def t102914 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(5834,p 0x3)] [])
theorem t102914_ok : checkTreeNode 11 72 10 [0,1,7,0,4,6,9,0,3,2] [] [] t102914 = true := by
  decide +kernel
def t102913 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t102913_ok : checkTreeNode 11 72 10 [0,1,7,9,4,6,0,0,3,2] [] [] t102913 = true := by
  decide +kernel
def t102912 : CertTree := (.conflictDup 0 2 4 6)
theorem t102912_ok : checkTreeNode 11 72 10 [9,1,7,0,4,6,0,0,3,2] [] [] t102912 = true := by
  decide +kernel
def t102911 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t102911_ok : checkTreeNode 11 72 10 [0,1,7,0,4,6,0,0,3,2] [9] [] t102911 = true := by
  decide +kernel
def t102910 : CertTree := (.dual 2 [(1,p 0x3c739858e18c4)] [])
theorem t102910_ok : checkTreeNode 11 72 10 [7,1,0,0,4,6,0,9,3,2] [] [] t102910 = true := by
  decide +kernel
def t102909 : CertTree := (.advance 4 6 t142357)
theorem t102909_ok : checkTreeNode 11 72 10 [7,1,0,0,4,6,9,0,3,2] [] [] t102909 = true := by
  dsimp only [t102909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142357_ok]
  decide +kernel
def t102908 : CertTree := (.advance 4 6 t142356)
theorem t102908_ok : checkTreeNode 11 72 10 [7,1,0,9,4,6,0,0,3,2] [] [] t102908 = true := by
  dsimp only [t102908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142356_ok]
  decide +kernel
def t102907 : CertTree := (.conflictDup 1 3 4 6)
theorem t102907_ok : checkTreeNode 11 72 10 [7,1,9,0,4,6,0,0,3,2] [] [] t102907 = true := by
  decide +kernel
def t102906 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t102906_ok : checkTreeNode 11 72 10 [7,1,0,0,4,6,0,0,3,2] [9] [] t102906 = true := by
  decide +kernel
def t63699 : CertTree := (.conflictDup 5 7 7 10)
theorem t63699_ok : checkTreeNode 11 72 9 [0,1,0,0,4,7,6,8,3,2] [] [] t63699 = true := by
  decide +kernel
def t63698 : CertTree := (.branch false t102934 [(0,t102935),(2,t102936),(7,t102937)])
theorem t63698_ok : checkTreeNode 11 72 9 [0,1,0,8,4,7,6,0,3,2] [] [] t63698 = true := by
  dsimp only [t63698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102934_ok,t102935_ok,t102936_ok,t102937_ok]
  decide +kernel
def t63697 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(2917,p 0x5)] [])
theorem t63697_ok : checkTreeNode 11 72 9 [0,1,8,0,4,7,6,0,3,2] [] [] t63697 = true := by
  decide +kernel
def t63696 : CertTree := (.advance 0 2 t102933)
theorem t63696_ok : checkTreeNode 11 72 9 [8,1,0,0,4,7,6,0,3,2] [] [] t63696 = true := by
  dsimp only [t63696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102933_ok]
  decide +kernel
def t63695 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t63695_ok : checkTreeNode 11 72 9 [0,1,0,0,4,7,6,0,3,2] [8] [] t63695 = true := by
  decide +kernel
def t63694 : CertTree := (.conflictDup 3 5 7 9)
theorem t63694_ok : checkTreeNode 11 72 9 [0,1,0,7,4,0,6,8,3,2] [] [] t63694 = true := by
  decide +kernel
def t63693 : CertTree := (.branch false t102929 [(0,t102930),(2,t102931),(7,t102932)])
theorem t63693_ok : checkTreeNode 11 72 9 [0,1,0,7,4,8,6,0,3,2] [] [] t63693 = true := by
  dsimp only [t63693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102929_ok,t102930_ok,t102931_ok,t102932_ok]
  decide +kernel
def t63692 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63692_ok : checkTreeNode 11 72 9 [0,1,8,7,4,0,6,0,3,2] [] [] t63692 = true := by
  decide +kernel
def t63691 : CertTree := (.advance 0 2 t102928)
theorem t63691_ok : checkTreeNode 11 72 9 [8,1,0,7,4,0,6,0,3,2] [] [] t63691 = true := by
  dsimp only [t63691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102928_ok]
  decide +kernel
def t63690 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63690_ok : checkTreeNode 11 72 9 [0,1,0,7,4,0,6,0,3,2] [8] [] t63690 = true := by
  decide +kernel
def t63689 : CertTree := (.branch false t102923 [(0,t102924),(3,t102925),(5,t102926),(7,t102927)])
theorem t63689_ok : checkTreeNode 11 72 9 [0,1,7,0,4,0,6,0,3,2] [] [] t63689 = true := by
  dsimp only [t63689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102923_ok,t102924_ok,t102925_ok,t102926_ok,t102927_ok]
  decide +kernel
def t63688 : CertTree := (.branch false t102918 [(2,t102919),(3,t102920),(5,t102921),(7,t102922)])
theorem t63688_ok : checkTreeNode 11 72 9 [7,1,0,0,4,0,6,0,3,2] [] [] t63688 = true := by
  dsimp only [t63688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102918_ok,t102919_ok,t102920_ok,t102921_ok,t102922_ok]
  decide +kernel
def t63687 : CertTree := (.conflictDup 5 7 7 10)
theorem t63687_ok : checkTreeNode 11 72 9 [0,1,0,0,4,6,7,8,3,2] [] [] t63687 = true := by
  decide +kernel
def t63686 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63686_ok : checkTreeNode 11 72 9 [0,1,0,8,4,6,7,0,3,2] [] [] t63686 = true := by
  decide +kernel
def t63685 : CertTree := (.dual 9999 [(833,p 0x2a520e290614828f18830c410b),(2917,p 0x5)] [])
theorem t63685_ok : checkTreeNode 11 72 9 [0,1,8,0,4,6,7,0,3,2] [] [] t63685 = true := by
  decide +kernel
def t63684 : CertTree := (.advance 0 2 t102917)
theorem t63684_ok : checkTreeNode 11 72 9 [8,1,0,0,4,6,7,0,3,2] [] [] t63684 = true := by
  dsimp only [t63684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102917_ok]
  decide +kernel
def t63683 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t63683_ok : checkTreeNode 11 72 9 [0,1,0,0,4,6,7,0,3,2] [8] [] t63683 = true := by
  decide +kernel
def t63682 : CertTree := (.conflictDup 3 5 7 9)
theorem t63682_ok : checkTreeNode 11 72 9 [0,1,0,7,4,6,0,8,3,2] [] [] t63682 = true := by
  decide +kernel
def t63681 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t63681_ok : checkTreeNode 11 72 9 [0,1,0,7,4,6,8,0,3,2] [] [] t63681 = true := by
  decide +kernel
def t63680 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63680_ok : checkTreeNode 11 72 9 [0,1,8,7,4,6,0,0,3,2] [] [] t63680 = true := by
  decide +kernel
def t63679 : CertTree := (.advance 0 2 t102916)
theorem t63679_ok : checkTreeNode 11 72 9 [8,1,0,7,4,6,0,0,3,2] [] [] t63679 = true := by
  dsimp only [t63679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102916_ok]
  decide +kernel
def t63678 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63678_ok : checkTreeNode 11 72 9 [0,1,0,7,4,6,0,0,3,2] [8] [] t63678 = true := by
  decide +kernel
def t63677 : CertTree := (.branch false t102911 [(0,t102912),(3,t102913),(6,t102914),(7,t102915)])
theorem t63677_ok : checkTreeNode 11 72 9 [0,1,7,0,4,6,0,0,3,2] [] [] t63677 = true := by
  dsimp only [t63677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102911_ok,t102912_ok,t102913_ok,t102914_ok,t102915_ok]
  decide +kernel
def t63676 : CertTree := (.branch false t102906 [(2,t102907),(3,t102908),(6,t102909),(7,t102910)])
theorem t63676_ok : checkTreeNode 11 72 9 [7,1,0,0,4,6,0,0,3,2] [] [] t63676 = true := by
  dsimp only [t63676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102906_ok,t102907_ok,t102908_ok,t102909_ok,t102910_ok]
  decide +kernel
def t32495 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t32495_ok : checkTreeNode 11 72 8 [0,1,0,0,4,0,6,7,3,2] [] [] t32495 = true := by
  decide +kernel
def t32494 : CertTree := (.branch false t63695 [(0,t63696),(2,t63697),(3,t63698),(7,t63699)])
theorem t32494_ok : checkTreeNode 11 72 8 [0,1,0,0,4,7,6,0,3,2] [] [] t32494 = true := by
  dsimp only [t32494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63695_ok,t63696_ok,t63697_ok,t63698_ok,t63699_ok]
  decide +kernel
def t32493 : CertTree := (.branch false t63690 [(0,t63691),(2,t63692),(5,t63693),(7,t63694)])
theorem t32493_ok : checkTreeNode 11 72 8 [0,1,0,7,4,0,6,0,3,2] [] [] t32493 = true := by
  dsimp only [t32493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63690_ok,t63691_ok,t63692_ok,t63693_ok,t63694_ok]
  decide +kernel
def t32492 : CertTree := (.advance 1 3 t63689)
theorem t32492_ok : checkTreeNode 11 72 8 [0,1,7,0,4,0,6,0,3,2] [] [] t32492 = true := by
  dsimp only [t32492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63689_ok]
  decide +kernel
def t32491 : CertTree := (.advance 0 2 t63688)
theorem t32491_ok : checkTreeNode 11 72 8 [7,1,0,0,4,0,6,0,3,2] [] [] t32491 = true := by
  dsimp only [t32491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63688_ok]
  decide +kernel
def t32490 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t32490_ok : checkTreeNode 11 72 8 [0,1,0,0,4,0,6,0,3,2] [7] [] t32490 = true := by
  decide +kernel
def t32489 : CertTree := (.conflictDup 4 6 7 9)
theorem t32489_ok : checkTreeNode 11 72 8 [0,1,0,0,4,6,0,7,3,2] [] [] t32489 = true := by
  decide +kernel
def t32488 : CertTree := (.branch false t63683 [(0,t63684),(2,t63685),(3,t63686),(7,t63687)])
theorem t32488_ok : checkTreeNode 11 72 8 [0,1,0,0,4,6,7,0,3,2] [] [] t32488 = true := by
  dsimp only [t32488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63683_ok,t63684_ok,t63685_ok,t63686_ok,t63687_ok]
  decide +kernel
def t32487 : CertTree := (.branch false t63678 [(0,t63679),(2,t63680),(6,t63681),(7,t63682)])
theorem t32487_ok : checkTreeNode 11 72 8 [0,1,0,7,4,6,0,0,3,2] [] [] t32487 = true := by
  dsimp only [t32487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63678_ok,t63679_ok,t63680_ok,t63681_ok,t63682_ok]
  decide +kernel
def t32486 : CertTree := (.advance 1 3 t63677)
theorem t32486_ok : checkTreeNode 11 72 8 [0,1,7,0,4,6,0,0,3,2] [] [] t32486 = true := by
  dsimp only [t32486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63677_ok]
  decide +kernel
def t32485 : CertTree := (.advance 0 2 t63676)
theorem t32485_ok : checkTreeNode 11 72 8 [7,1,0,0,4,6,0,0,3,2] [] [] t32485 = true := by
  dsimp only [t32485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63676_ok]
  decide +kernel
def t32484 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t32484_ok : checkTreeNode 11 72 8 [0,1,0,0,4,6,0,0,3,2] [7] [] t32484 = true := by
  decide +kernel
def t13786 : CertTree := (.dual 30 [(1,p 0x1554a39889e68a310b),(2,p 0x1554839879a5883109),(2,p 0x153c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t13786_ok : checkTreeNode 11 72 7 [0,1,0,0,0,4,0,0,3,2] [6] [] t13786 = true := by
  decide +kernel
def t13785 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t13785_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,0,6,3,2] [] [] t13785 = true := by
  decide +kernel
def t13784 : CertTree := (.branch false t32490 [(0,t32491),(2,t32492),(3,t32493),(5,t32494),(7,t32495)])
theorem t13784_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,6,0,3,2] [] [] t13784 = true := by
  dsimp only [t13784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32490_ok,t32491_ok,t32492_ok,t32493_ok,t32494_ok,t32495_ok]
  decide +kernel
def t13783 : CertTree := (.branch false t32484 [(0,t32485),(2,t32486),(3,t32487),(6,t32488),(7,t32489)])
theorem t13783_ok : checkTreeNode 11 72 7 [0,1,0,0,4,6,0,0,3,2] [] [] t13783 = true := by
  dsimp only [t13783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32484_ok,t32485_ok,t32486_ok,t32487_ok,t32488_ok,t32489_ok]
  decide +kernel
end Pure11L72
