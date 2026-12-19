import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200044 : CertTree := (.conflictDup 3 6 7 10)
theorem t200044_ok : checkTreeNode 12 85 14 [3,1,0,9,11,7,5,13,6,8,2] [] [] t200044 = true := by
  decide +kernel
def t200043 : CertTree := (.conflictDup 1 3 8 10)
theorem t200043_ok : checkTreeNode 12 85 14 [3,1,13,9,11,7,5,0,6,8,2] [] [] t200043 = true := by
  decide +kernel
def t200042 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200042_ok : checkTreeNode 12 85 14 [3,1,0,9,11,7,5,0,6,8,2] [13] [] t200042 = true := by
  decide +kernel
def t182994 : CertTree := (.conflictDup 5 7 7 9)
theorem t182994_ok : checkTreeNode 12 85 13 [3,1,0,10,8,12,5,11,6,7,2] [] [] t182994 = true := by
  decide +kernel
def t182993 : CertTree := (.conflictDup 1 3 8 10)
theorem t182993_ok : checkTreeNode 12 85 13 [3,1,12,10,8,0,5,11,6,7,2] [] [] t182993 = true := by
  decide +kernel
def t182992 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182992_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,5,11,6,7,2] [12] [] t182992 = true := by
  decide +kernel
def t182991 : CertTree := (.conflictDup 3 5 7 9)
theorem t182991_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,5,12,6,7,2] [] [] t182991 = true := by
  decide +kernel
def t182990 : CertTree := (.conflictDup 1 3 8 10)
theorem t182990_ok : checkTreeNode 12 85 13 [3,1,12,10,8,11,5,0,6,7,2] [] [] t182990 = true := by
  decide +kernel
def t182989 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182989_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,5,0,6,7,2] [12] [] t182989 = true := by
  decide +kernel
def t182988 : CertTree := (.conflictDup 5 7 7 9)
theorem t182988_ok : checkTreeNode 12 85 13 [3,1,0,8,10,12,5,11,6,7,2] [] [] t182988 = true := by
  decide +kernel
def t182987 : CertTree := (.conflictDup 1 3 8 10)
theorem t182987_ok : checkTreeNode 12 85 13 [3,1,12,8,10,0,5,11,6,7,2] [] [] t182987 = true := by
  decide +kernel
def t182986 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182986_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,5,11,6,7,2] [12] [] t182986 = true := by
  decide +kernel
def t182985 : CertTree := (.conflictDup 3 5 7 9)
theorem t182985_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,5,12,6,7,2] [] [] t182985 = true := by
  decide +kernel
def t182984 : CertTree := (.conflictDup 1 3 8 10)
theorem t182984_ok : checkTreeNode 12 85 13 [3,1,12,8,10,11,5,0,6,7,2] [] [] t182984 = true := by
  decide +kernel
def t182983 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182983_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,5,0,6,7,2] [12] [] t182983 = true := by
  decide +kernel
def t182982 : CertTree := (.branch false t200042 [(2,t200043),(7,t200044)])
theorem t182982_ok : checkTreeNode 12 85 13 [3,1,0,9,11,7,5,0,6,8,2] [] [] t182982 = true := by
  dsimp only [t182982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200042_ok,t200043_ok,t200044_ok]
  decide +kernel
def t152826 : CertTree := (.branch false t182992 [(2,t182993),(5,t182994)])
theorem t152826_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,5,11,6,7,2] [] [] t152826 = true := by
  dsimp only [t152826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182992_ok,t182993_ok,t182994_ok]
  decide +kernel
def t152825 : CertTree := (.branch false t182989 [(2,t182990),(7,t182991)])
theorem t152825_ok : checkTreeNode 12 85 12 [3,1,0,10,8,11,5,0,6,7,2] [] [] t152825 = true := by
  dsimp only [t152825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182989_ok,t182990_ok,t182991_ok]
  decide +kernel
def t152824 : CertTree := (.conflictDup 0 3 8 11)
theorem t152824_ok : checkTreeNode 12 85 12 [3,1,11,10,8,0,5,0,6,7,2] [] [] t152824 = true := by
  decide +kernel
def t152823 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152823_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,5,0,6,7,2] [11] [] t152823 = true := by
  decide +kernel
def t152822 : CertTree := (.branch false t182986 [(2,t182987),(5,t182988)])
theorem t152822_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,5,11,6,7,2] [] [] t152822 = true := by
  dsimp only [t152822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182986_ok,t182987_ok,t182988_ok]
  decide +kernel
def t152821 : CertTree := (.branch false t182983 [(2,t182984),(7,t182985)])
theorem t152821_ok : checkTreeNode 12 85 12 [3,1,0,8,10,11,5,0,6,7,2] [] [] t152821 = true := by
  dsimp only [t152821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182983_ok,t182984_ok,t182985_ok]
  decide +kernel
def t152820 : CertTree := (.conflictDup 0 3 8 11)
theorem t152820_ok : checkTreeNode 12 85 12 [3,1,11,8,10,0,5,0,6,7,2] [] [] t152820 = true := by
  decide +kernel
def t152819 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152819_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,5,0,6,7,2] [11] [] t152819 = true := by
  decide +kernel
def t152818 : CertTree := (.conflictDup 6 8 8 11)
theorem t152818_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,11,6,8,2] [] [] t152818 = true := by
  decide +kernel
def t152817 : CertTree := (.advance 5 7 t182982)
theorem t152817_ok : checkTreeNode 12 85 12 [3,1,0,9,11,7,5,0,6,8,2] [] [] t152817 = true := by
  dsimp only [t152817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182982_ok]
  decide +kernel
def t152816 : CertTree := (.conflictDup 1 3 5 7)
theorem t152816_ok : checkTreeNode 12 85 12 [3,1,11,9,0,7,5,0,6,8,2] [] [] t152816 = true := by
  decide +kernel
def t152815 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152815_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,0,6,8,2] [11] [] t152815 = true := by
  decide +kernel
def t152814 : CertTree := (.conflictDup 0 3 9 11)
theorem t152814_ok : checkTreeNode 12 85 12 [3,1,9,0,8,7,5,0,6,11,2] [] [] t152814 = true := by
  decide +kernel
def t152813 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t152813_ok : checkTreeNode 12 85 12 [3,1,9,0,8,7,5,11,6,0,2] [] [] t152813 = true := by
  decide +kernel
def t152812 : CertTree := (.conflictDup 2 4 4 7)
theorem t152812_ok : checkTreeNode 12 85 12 [3,1,9,11,8,7,5,0,6,0,2] [] [] t152812 = true := by
  decide +kernel
def t152811 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t152811_ok : checkTreeNode 12 85 12 [3,1,9,0,8,7,5,0,6,0,2] [11] [] t152811 = true := by
  decide +kernel
def t152810 : CertTree := (.conflictDup 4 6 8 10)
theorem t152810_ok : checkTreeNode 12 85 12 [3,1,8,0,7,10,5,0,6,11,2] [] [] t152810 = true := by
  decide +kernel
def t152809 : CertTree := (.conflictDup 4 6 7 9)
theorem t152809_ok : checkTreeNode 12 85 12 [3,1,8,0,7,10,5,11,6,0,2] [] [] t152809 = true := by
  decide +kernel
def t152808 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t152808_ok : checkTreeNode 12 85 12 [3,1,8,11,7,10,5,0,6,0,2] [] [] t152808 = true := by
  decide +kernel
def t152807 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t152807_ok : checkTreeNode 12 85 12 [3,1,8,0,7,10,5,0,6,0,2] [11] [] t152807 = true := by
  decide +kernel
def t152806 : CertTree := (.conflictDup 6 8 8 10)
theorem t152806_ok : checkTreeNode 12 85 12 [3,1,0,7,8,9,5,11,6,10,2] [] [] t152806 = true := by
  decide +kernel
def t152805 : CertTree := (.conflictDup 1 3 9 11)
theorem t152805_ok : checkTreeNode 12 85 12 [3,1,11,7,8,9,5,0,6,10,2] [] [] t152805 = true := by
  decide +kernel
def t152804 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t152804_ok : checkTreeNode 12 85 12 [3,1,0,7,8,9,5,0,6,10,2] [11] [] t152804 = true := by
  decide +kernel
def t113208 : CertTree := (.conflictDup 6 8 8 11)
theorem t113208_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,5,10,6,7,2] [] [] t113208 = true := by
  decide +kernel
def t113207 : CertTree := (.conflictDup 5 7 8 11)
theorem t113207_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,5,0,6,7,2] [] [] t113207 = true := by
  decide +kernel
def t113206 : CertTree := (.branch false t152823 [(2,t152824),(5,t152825),(7,t152826)])
theorem t113206_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,5,0,6,7,2] [] [] t113206 = true := by
  dsimp only [t113206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152823_ok,t152824_ok,t152825_ok,t152826_ok]
  decide +kernel
def t113205 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t113205_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,5,0,6,7,2] [] [] t113205 = true := by
  decide +kernel
def t113204 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t113204_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,5,0,6,7,2] [10] [] t113204 = true := by
  decide +kernel
def t113203 : CertTree := (.conflictDup 6 8 8 11)
theorem t113203_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,5,10,6,7,2] [] [] t113203 = true := by
  decide +kernel
def t113202 : CertTree := (.conflictDup 5 7 8 11)
theorem t113202_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,5,0,6,7,2] [] [] t113202 = true := by
  decide +kernel
def t113201 : CertTree := (.branch false t152819 [(2,t152820),(5,t152821),(7,t152822)])
theorem t113201_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,5,0,6,7,2] [] [] t113201 = true := by
  dsimp only [t113201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152819_ok,t152820_ok,t152821_ok,t152822_ok]
  decide +kernel
def t113200 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t113200_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,5,0,6,7,2] [] [] t113200 = true := by
  decide +kernel
def t113199 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113199_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,5,0,6,7,2] [10] [] t113199 = true := by
  decide +kernel
def t113198 : CertTree := (.branch false t152815 [(2,t152816),(4,t152817),(7,t152818)])
theorem t113198_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,5,0,6,8,2] [] [] t113198 = true := by
  dsimp only [t113198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152815_ok,t152816_ok,t152817_ok,t152818_ok]
  decide +kernel
def t113197 : CertTree := (.conflictDup 5 7 9 11)
theorem t113197_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,5,0,6,10,2] [] [] t113197 = true := by
  decide +kernel
def t113196 : CertTree := (.conflictDup 4 6 6 8)
theorem t113196_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,5,10,6,0,2] [] [] t113196 = true := by
  decide +kernel
def t113195 : CertTree := (.conflictDup 1 4 4 7)
theorem t113195_ok : checkTreeNode 12 85 11 [3,1,10,9,8,7,5,0,6,0,2] [] [] t113195 = true := by
  decide +kernel
def t113194 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113194_ok : checkTreeNode 12 85 11 [3,1,0,9,8,7,5,0,6,0,2] [10] [] t113194 = true := by
  decide +kernel
def t113193 : CertTree := (.branch false t152811 [(3,t152812),(7,t152813),(9,t152814)])
theorem t113193_ok : checkTreeNode 12 85 11 [3,1,9,0,8,7,5,0,6,0,2] [] [] t113193 = true := by
  dsimp only [t113193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152811_ok,t152812_ok,t152813_ok,t152814_ok]
  decide +kernel
def t113192 : CertTree := (.conflictDup 6 8 8 10)
theorem t113192_ok : checkTreeNode 12 85 11 [3,1,0,8,0,7,5,10,6,9,2] [] [] t113192 = true := by
  decide +kernel
def t113191 : CertTree := (.conflictDup 4 6 8 11)
theorem t113191_ok : checkTreeNode 12 85 11 [3,1,0,8,10,7,5,0,6,9,2] [] [] t113191 = true := by
  decide +kernel
def t113190 : CertTree := (.conflictDup 1 3 9 11)
theorem t113190_ok : checkTreeNode 12 85 11 [3,1,10,8,0,7,5,0,6,9,2] [] [] t113190 = true := by
  decide +kernel
def t113189 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113189_ok : checkTreeNode 12 85 11 [3,1,0,8,0,7,5,0,6,9,2] [10] [] t113189 = true := by
  decide +kernel
def t113188 : CertTree := (.conflictDup 5 7 9 11)
theorem t113188_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,5,0,6,10,2] [] [] t113188 = true := by
  decide +kernel
def t113187 : CertTree := (.conflictDup 4 6 7 9)
theorem t113187_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,5,10,6,0,2] [] [] t113187 = true := by
  decide +kernel
def t113186 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t113186_ok : checkTreeNode 12 85 11 [3,1,10,8,9,7,5,0,6,0,2] [] [] t113186 = true := by
  decide +kernel
def t113185 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113185_ok : checkTreeNode 12 85 11 [3,1,0,8,9,7,5,0,6,0,2] [10] [] t113185 = true := by
  decide +kernel
def t113184 : CertTree := (.conflictDup 3 5 8 10)
theorem t113184_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,5,0,6,10,2] [] [] t113184 = true := by
  decide +kernel
def t113183 : CertTree := (.conflictDup 3 5 7 9)
theorem t113183_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,5,10,6,0,2] [] [] t113183 = true := by
  decide +kernel
def t113182 : CertTree := (.conflictDup 1 4 4 7)
theorem t113182_ok : checkTreeNode 12 85 11 [3,1,10,9,7,8,5,0,6,0,2] [] [] t113182 = true := by
  decide +kernel
def t113181 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113181_ok : checkTreeNode 12 85 11 [3,1,0,9,7,8,5,0,6,0,2] [10] [] t113181 = true := by
  decide +kernel
def t113180 : CertTree := (.conflictDup 4 6 8 10)
theorem t113180_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,5,0,6,10,2] [] [] t113180 = true := by
  decide +kernel
def t113179 : CertTree := (.conflictDup 4 6 7 9)
theorem t113179_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,5,10,6,0,2] [] [] t113179 = true := by
  decide +kernel
def t113178 : CertTree := (.conflictDup 0 3 5 7)
theorem t113178_ok : checkTreeNode 12 85 11 [3,1,10,8,7,9,5,0,6,0,2] [] [] t113178 = true := by
  decide +kernel
def t113177 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113177_ok : checkTreeNode 12 85 11 [3,1,0,8,7,9,5,0,6,0,2] [10] [] t113177 = true := by
  decide +kernel
def t113176 : CertTree := (.conflictDup 0 3 9 11)
theorem t113176_ok : checkTreeNode 12 85 11 [3,1,8,0,7,0,5,0,6,10,2] [] [] t113176 = true := by
  decide +kernel
def t113175 : CertTree := (.dual 10004 [(938,p 0xb96a48b5205a8e4c831468a41852082902),(312,p 0x172d4922398a2c420c2104),(313,p 0x2e5a923c63142108)] [])
theorem t113175_ok : checkTreeNode 12 85 11 [3,1,8,0,7,0,5,10,6,0,2] [] [] t113175 = true := by
  decide +kernel
def t113174 : CertTree := (.branch false t152807 [(3,t152808),(7,t152809),(9,t152810)])
theorem t113174_ok : checkTreeNode 12 85 11 [3,1,8,0,7,10,5,0,6,0,2] [] [] t113174 = true := by
  dsimp only [t113174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152807_ok,t152808_ok,t152809_ok,t152810_ok]
  decide +kernel
def t113173 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t113173_ok : checkTreeNode 12 85 11 [3,1,8,10,7,0,5,0,6,0,2] [] [] t113173 = true := by
  decide +kernel
def t113172 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t113172_ok : checkTreeNode 12 85 11 [3,1,8,0,7,0,5,0,6,0,2] [10] [] t113172 = true := by
  decide +kernel
def t113171 : CertTree := (.conflictDup 6 8 8 10)
theorem t113171_ok : checkTreeNode 12 85 11 [3,1,0,7,0,8,5,10,6,9,2] [] [] t113171 = true := by
  decide +kernel
def t113170 : CertTree := (.conflictDup 3 5 8 11)
theorem t113170_ok : checkTreeNode 12 85 11 [3,1,0,7,10,8,5,0,6,9,2] [] [] t113170 = true := by
  decide +kernel
def t113169 : CertTree := (.conflictDup 1 3 9 11)
theorem t113169_ok : checkTreeNode 12 85 11 [3,1,10,7,0,8,5,0,6,9,2] [] [] t113169 = true := by
  decide +kernel
def t113168 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113168_ok : checkTreeNode 12 85 11 [3,1,0,7,0,8,5,0,6,9,2] [10] [] t113168 = true := by
  decide +kernel
def t113167 : CertTree := (.conflictDup 3 5 8 10)
theorem t113167_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,5,0,6,10,2] [] [] t113167 = true := by
  decide +kernel
def t113166 : CertTree := (.conflictDup 3 5 7 9)
theorem t113166_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,5,10,6,0,2] [] [] t113166 = true := by
  decide +kernel
def t113165 : CertTree := (.conflictDup 2 4 4 6)
theorem t113165_ok : checkTreeNode 12 85 11 [3,1,10,7,9,8,5,0,6,0,2] [] [] t113165 = true := by
  decide +kernel
def t113164 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113164_ok : checkTreeNode 12 85 11 [3,1,0,7,9,8,5,0,6,0,2] [10] [] t113164 = true := by
  decide +kernel
def t113163 : CertTree := (.branch false t152804 [(2,t152805),(7,t152806)])
theorem t113163_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,5,0,6,10,2] [] [] t113163 = true := by
  dsimp only [t113163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152804_ok,t152805_ok,t152806_ok]
  decide +kernel
def t113162 : CertTree := (.conflictDup 3 5 6 8)
theorem t113162_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,5,10,6,0,2] [] [] t113162 = true := by
  decide +kernel
def t113161 : CertTree := (.conflictDup 0 3 5 7)
theorem t113161_ok : checkTreeNode 12 85 11 [3,1,10,7,8,9,5,0,6,0,2] [] [] t113161 = true := by
  decide +kernel
def t113160 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113160_ok : checkTreeNode 12 85 11 [3,1,0,7,8,9,5,0,6,0,2] [10] [] t113160 = true := by
  decide +kernel
def t74488 : CertTree := (.branch false t113204 [(2,t113205),(3,t113206),(5,t113207),(7,t113208)])
theorem t74488_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,5,0,6,7,2] [] [] t74488 = true := by
  dsimp only [t74488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113204_ok,t113205_ok,t113206_ok,t113207_ok,t113208_ok]
  decide +kernel
def t74487 : CertTree := (.branch false t113199 [(2,t113200),(4,t113201),(5,t113202),(7,t113203)])
theorem t74487_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,5,0,6,7,2] [] [] t74487 = true := by
  dsimp only [t74487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113199_ok,t113200_ok,t113201_ok,t113202_ok,t113203_ok]
  decide +kernel
def t74486 : CertTree := (.conflictDup 6 8 8 10)
theorem t74486_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,9,6,8,2] [] [] t74486 = true := by
  decide +kernel
def t74485 : CertTree := (.conflictDup 4 6 8 11)
theorem t74485_ok : checkTreeNode 12 85 10 [3,1,0,0,9,7,5,0,6,8,2] [] [] t74485 = true := by
  decide +kernel
def t74484 : CertTree := (.advance 9 11 t113198)
theorem t74484_ok : checkTreeNode 12 85 10 [3,1,0,9,0,7,5,0,6,8,2] [] [] t74484 = true := by
  dsimp only [t74484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113198_ok]
  decide +kernel
def t74483 : CertTree := (.conflictDup 1 3 9 11)
theorem t74483_ok : checkTreeNode 12 85 10 [3,1,9,0,0,7,5,0,6,8,2] [] [] t74483 = true := by
  decide +kernel
def t74482 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t74482_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,0,6,8,2] [9] [] t74482 = true := by
  decide +kernel
def t74481 : CertTree := (.conflictDup 4 6 8 10)
theorem t74481_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,5,0,6,9,2] [] [] t74481 = true := by
  decide +kernel
def t74480 : CertTree := (.conflictDup 4 6 7 9)
theorem t74480_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,5,9,6,0,2] [] [] t74480 = true := by
  decide +kernel
def t74479 : CertTree := (.branch false t113194 [(2,t113195),(7,t113196),(9,t113197)])
theorem t74479_ok : checkTreeNode 12 85 10 [3,1,0,9,8,7,5,0,6,0,2] [] [] t74479 = true := by
  dsimp only [t74479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113194_ok,t113195_ok,t113196_ok,t113197_ok]
  decide +kernel
def t74478 : CertTree := (.advance 1 3 t113193)
theorem t74478_ok : checkTreeNode 12 85 10 [3,1,9,0,8,7,5,0,6,0,2] [] [] t74478 = true := by
  dsimp only [t74478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113193_ok]
  decide +kernel
def t74477 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74477_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,5,0,6,0,2] [9] [] t74477 = true := by
  decide +kernel
def t74476 : CertTree := (.branch false t113189 [(2,t113190),(4,t113191),(7,t113192)])
theorem t74476_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,5,0,6,9,2] [] [] t74476 = true := by
  dsimp only [t74476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113189_ok,t113190_ok,t113191_ok,t113192_ok]
  decide +kernel
def t74475 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74475_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,5,9,6,0,2] [] [] t74475 = true := by
  decide +kernel
def t74474 : CertTree := (.branch false t113185 [(2,t113186),(7,t113187),(9,t113188)])
theorem t74474_ok : checkTreeNode 12 85 10 [3,1,0,8,9,7,5,0,6,0,2] [] [] t74474 = true := by
  dsimp only [t74474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113185_ok,t113186_ok,t113187_ok,t113188_ok]
  decide +kernel
def t74473 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74473_ok : checkTreeNode 12 85 10 [3,1,9,8,0,7,5,0,6,0,2] [] [] t74473 = true := by
  decide +kernel
def t74472 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74472_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,5,0,6,0,2] [9] [] t74472 = true := by
  decide +kernel
def t74471 : CertTree := (.conflictDup 6 8 8 10)
theorem t74471_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,9,6,8,2] [] [] t74471 = true := by
  decide +kernel
def t74470 : CertTree := (.conflictDup 4 6 8 11)
theorem t74470_ok : checkTreeNode 12 85 10 [3,1,0,0,7,9,5,0,6,8,2] [] [] t74470 = true := by
  decide +kernel
def t74469 : CertTree := (.conflictDup 3 5 8 11)
theorem t74469_ok : checkTreeNode 12 85 10 [3,1,0,9,7,0,5,0,6,8,2] [] [] t74469 = true := by
  decide +kernel
def t74468 : CertTree := (.conflictDup 1 3 9 11)
theorem t74468_ok : checkTreeNode 12 85 10 [3,1,9,0,7,0,5,0,6,8,2] [] [] t74468 = true := by
  decide +kernel
def t74467 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t74467_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,0,6,8,2] [9] [] t74467 = true := by
  decide +kernel
def t74466 : CertTree := (.conflictDup 4 6 8 10)
theorem t74466_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,5,0,6,9,2] [] [] t74466 = true := by
  decide +kernel
def t74465 : CertTree := (.conflictDup 4 6 7 9)
theorem t74465_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,5,9,6,0,2] [] [] t74465 = true := by
  decide +kernel
def t74464 : CertTree := (.branch false t113181 [(2,t113182),(7,t113183),(9,t113184)])
theorem t74464_ok : checkTreeNode 12 85 10 [3,1,0,9,7,8,5,0,6,0,2] [] [] t74464 = true := by
  dsimp only [t74464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113181_ok,t113182_ok,t113183_ok,t113184_ok]
  decide +kernel
def t74463 : CertTree := (.conflictDup 0 3 5 7)
theorem t74463_ok : checkTreeNode 12 85 10 [3,1,9,0,7,8,5,0,6,0,2] [] [] t74463 = true := by
  decide +kernel
def t74462 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74462_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,5,0,6,0,2] [9] [] t74462 = true := by
  decide +kernel
def t74461 : CertTree := (.conflictDup 3 5 8 10)
theorem t74461_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,5,0,6,9,2] [] [] t74461 = true := by
  decide +kernel
def t74460 : CertTree := (.conflictDup 3 5 7 9)
theorem t74460_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,5,9,6,0,2] [] [] t74460 = true := by
  decide +kernel
def t74459 : CertTree := (.branch false t113177 [(2,t113178),(7,t113179),(9,t113180)])
theorem t74459_ok : checkTreeNode 12 85 10 [3,1,0,8,7,9,5,0,6,0,2] [] [] t74459 = true := by
  dsimp only [t74459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113177_ok,t113178_ok,t113179_ok,t113180_ok]
  decide +kernel
def t74458 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t74458_ok : checkTreeNode 12 85 10 [3,1,9,8,7,0,5,0,6,0,2] [] [] t74458 = true := by
  decide +kernel
def t74457 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74457_ok : checkTreeNode 12 85 10 [3,1,0,8,7,0,5,0,6,0,2] [9] [] t74457 = true := by
  decide +kernel
def t74456 : CertTree := (.branch false t113172 [(3,t113173),(5,t113174),(7,t113175),(9,t113176)])
theorem t74456_ok : checkTreeNode 12 85 10 [3,1,8,0,7,0,5,0,6,0,2] [] [] t74456 = true := by
  dsimp only [t74456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113172_ok,t113173_ok,t113174_ok,t113175_ok,t113176_ok]
  decide +kernel
def t74455 : CertTree := (.conflictDup 6 8 8 10)
theorem t74455_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,9,6,8,2] [] [] t74455 = true := by
  decide +kernel
def t74454 : CertTree := (.conflictDup 5 7 8 10)
theorem t74454_ok : checkTreeNode 12 85 10 [3,1,0,7,0,9,5,0,6,8,2] [] [] t74454 = true := by
  decide +kernel
def t74453 : CertTree := (.conflictDup 3 5 8 11)
theorem t74453_ok : checkTreeNode 12 85 10 [3,1,0,7,9,0,5,0,6,8,2] [] [] t74453 = true := by
  decide +kernel
def t74452 : CertTree := (.conflictDup 1 3 9 11)
theorem t74452_ok : checkTreeNode 12 85 10 [3,1,9,7,0,0,5,0,6,8,2] [] [] t74452 = true := by
  decide +kernel
def t74451 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t74451_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,0,6,8,2] [9] [] t74451 = true := by
  decide +kernel
def t74450 : CertTree := (.branch false t113168 [(2,t113169),(4,t113170),(7,t113171)])
theorem t74450_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,5,0,6,9,2] [] [] t74450 = true := by
  dsimp only [t74450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113168_ok,t113169_ok,t113170_ok,t113171_ok]
  decide +kernel
def t74449 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74449_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,5,9,6,0,2] [] [] t74449 = true := by
  decide +kernel
def t74448 : CertTree := (.branch false t113164 [(2,t113165),(7,t113166),(9,t113167)])
theorem t74448_ok : checkTreeNode 12 85 10 [3,1,0,7,9,8,5,0,6,0,2] [] [] t74448 = true := by
  dsimp only [t74448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113164_ok,t113165_ok,t113166_ok,t113167_ok]
  decide +kernel
def t74447 : CertTree := (.conflictDup 0 3 5 7)
theorem t74447_ok : checkTreeNode 12 85 10 [3,1,9,7,0,8,5,0,6,0,2] [] [] t74447 = true := by
  decide +kernel
def t74446 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74446_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,5,0,6,0,2] [9] [] t74446 = true := by
  decide +kernel
def t74445 : CertTree := (.conflictDup 3 5 8 10)
theorem t74445_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,5,0,6,9,2] [] [] t74445 = true := by
  decide +kernel
def t74444 : CertTree := (.conflictDup 3 5 7 9)
theorem t74444_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,5,9,6,0,2] [] [] t74444 = true := by
  decide +kernel
def t74443 : CertTree := (.branch false t113160 [(2,t113161),(7,t113162),(9,t113163)])
theorem t74443_ok : checkTreeNode 12 85 10 [3,1,0,7,8,9,5,0,6,0,2] [] [] t74443 = true := by
  dsimp only [t74443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113160_ok,t113161_ok,t113162_ok,t113163_ok]
  decide +kernel
def t74442 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t74442_ok : checkTreeNode 12 85 10 [3,1,9,7,8,0,5,0,6,0,2] [] [] t74442 = true := by
  decide +kernel
def t74441 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74441_ok : checkTreeNode 12 85 10 [3,1,0,7,8,0,5,0,6,0,2] [9] [] t74441 = true := by
  decide +kernel
def t40096 : CertTree := (.conflictDup 6 8 8 10)
theorem t40096_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,5,8,6,7,2] [] [] t40096 = true := by
  decide +kernel
def t40095 : CertTree := (.conflictDup 5 7 8 10)
theorem t40095_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,5,0,6,7,2] [] [] t40095 = true := by
  decide +kernel
def t40094 : CertTree := (.advance 9 11 t74488)
theorem t40094_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,5,0,6,7,2] [] [] t40094 = true := by
  dsimp only [t40094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74488_ok]
  decide +kernel
def t40093 : CertTree := (.advance 9 11 t74487)
theorem t40093_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,5,0,6,7,2] [] [] t40093 = true := by
  dsimp only [t40093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74487_ok]
  decide +kernel
def t40092 : CertTree := (.conflictDup 1 3 9 11)
theorem t40092_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,5,0,6,7,2] [] [] t40092 = true := by
  decide +kernel
def t40091 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t40091_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,5,0,6,7,2] [8] [] t40091 = true := by
  decide +kernel
def t40090 : CertTree := (.branch false t74482 [(2,t74483),(3,t74484),(4,t74485),(7,t74486)])
theorem t40090_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,5,0,6,8,2] [] [] t40090 = true := by
  dsimp only [t40090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74482_ok,t74483_ok,t74484_ok,t74485_ok,t74486_ok]
  decide +kernel
def t40089 : CertTree := (.dual 6 [(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t40089_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,5,8,6,0,2] [] [] t40089 = true := by
  decide +kernel
def t40088 : CertTree := (.branch false t74477 [(2,t74478),(3,t74479),(7,t74480),(9,t74481)])
theorem t40088_ok : checkTreeNode 12 85 9 [3,1,0,0,8,7,5,0,6,0,2] [] [] t40088 = true := by
  dsimp only [t40088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74477_ok,t74478_ok,t74479_ok,t74480_ok,t74481_ok]
  decide +kernel
def t40087 : CertTree := (.branch false t74472 [(2,t74473),(4,t74474),(7,t74475),(9,t74476)])
theorem t40087_ok : checkTreeNode 12 85 9 [3,1,0,8,0,7,5,0,6,0,2] [] [] t40087 = true := by
  dsimp only [t40087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74472_ok,t74473_ok,t74474_ok,t74475_ok,t74476_ok]
  decide +kernel
def t40086 : CertTree := (.conflictDup 0 3 5 7)
theorem t40086_ok : checkTreeNode 12 85 9 [3,1,8,0,0,7,5,0,6,0,2] [] [] t40086 = true := by
  decide +kernel
def t40085 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40085_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,5,0,6,0,2] [8] [] t40085 = true := by
  decide +kernel
def t40084 : CertTree := (.branch false t74467 [(2,t74468),(3,t74469),(5,t74470),(7,t74471)])
theorem t40084_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,5,0,6,8,2] [] [] t40084 = true := by
  dsimp only [t40084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74467_ok,t74468_ok,t74469_ok,t74470_ok,t74471_ok]
  decide +kernel
def t40083 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40083_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,5,8,6,0,2] [] [] t40083 = true := by
  decide +kernel
def t40082 : CertTree := (.branch false t74462 [(2,t74463),(3,t74464),(7,t74465),(9,t74466)])
theorem t40082_ok : checkTreeNode 12 85 9 [3,1,0,0,7,8,5,0,6,0,2] [] [] t40082 = true := by
  dsimp only [t40082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74462_ok,t74463_ok,t74464_ok,t74465_ok,t74466_ok]
  decide +kernel
def t40081 : CertTree := (.branch false t74457 [(2,t74458),(5,t74459),(7,t74460),(9,t74461)])
theorem t40081_ok : checkTreeNode 12 85 9 [3,1,0,8,7,0,5,0,6,0,2] [] [] t40081 = true := by
  dsimp only [t40081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74457_ok,t74458_ok,t74459_ok,t74460_ok,t74461_ok]
  decide +kernel
def t40080 : CertTree := (.advance 1 3 t74456)
theorem t40080_ok : checkTreeNode 12 85 9 [3,1,8,0,7,0,5,0,6,0,2] [] [] t40080 = true := by
  dsimp only [t40080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74456_ok]
  decide +kernel
def t40079 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40079_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,5,0,6,0,2] [8] [] t40079 = true := by
  decide +kernel
def t40078 : CertTree := (.branch false t74451 [(2,t74452),(4,t74453),(5,t74454),(7,t74455)])
theorem t40078_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,5,0,6,8,2] [] [] t40078 = true := by
  dsimp only [t40078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74451_ok,t74452_ok,t74453_ok,t74454_ok,t74455_ok]
  decide +kernel
def t40077 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40077_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,5,8,6,0,2] [] [] t40077 = true := by
  decide +kernel
def t40076 : CertTree := (.branch false t74446 [(2,t74447),(4,t74448),(7,t74449),(9,t74450)])
theorem t40076_ok : checkTreeNode 12 85 9 [3,1,0,7,0,8,5,0,6,0,2] [] [] t40076 = true := by
  dsimp only [t40076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74446_ok,t74447_ok,t74448_ok,t74449_ok,t74450_ok]
  decide +kernel
def t40075 : CertTree := (.branch false t74441 [(2,t74442),(5,t74443),(7,t74444),(9,t74445)])
theorem t40075_ok : checkTreeNode 12 85 9 [3,1,0,7,8,0,5,0,6,0,2] [] [] t40075 = true := by
  dsimp only [t40075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74441_ok,t74442_ok,t74443_ok,t74444_ok,t74445_ok]
  decide +kernel
def t40074 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t40074_ok : checkTreeNode 12 85 9 [3,1,8,7,0,0,5,0,6,0,2] [] [] t40074 = true := by
  decide +kernel
def t40073 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t40073_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,5,0,6,0,2] [8] [] t40073 = true := by
  decide +kernel
def t19769 : CertTree := (.branch false t40091 [(2,t40092),(3,t40093),(4,t40094),(5,t40095),(7,t40096)])
theorem t19769_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,0,6,7,2] [] [] t19769 = true := by
  dsimp only [t19769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40091_ok,t40092_ok,t40093_ok,t40094_ok,t40095_ok,t40096_ok]
  decide +kernel
def t19768 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19768_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,7,6,0,2] [] [] t19768 = true := by
  decide +kernel
def t19767 : CertTree := (.branch false t40085 [(2,t40086),(3,t40087),(4,t40088),(7,t40089),(9,t40090)])
theorem t19767_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,5,0,6,0,2] [] [] t19767 = true := by
  dsimp only [t19767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40085_ok,t40086_ok,t40087_ok,t40088_ok,t40089_ok,t40090_ok]
  decide +kernel
def t19766 : CertTree := (.branch false t40079 [(2,t40080),(3,t40081),(5,t40082),(7,t40083),(9,t40084)])
theorem t19766_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,5,0,6,0,2] [] [] t19766 = true := by
  dsimp only [t19766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40079_ok,t40080_ok,t40081_ok,t40082_ok,t40083_ok,t40084_ok]
  decide +kernel
def t19765 : CertTree := (.branch false t40073 [(2,t40074),(4,t40075),(5,t40076),(7,t40077),(9,t40078)])
theorem t19765_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,5,0,6,0,2] [] [] t19765 = true := by
  dsimp only [t19765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40073_ok,t40074_ok,t40075_ok,t40076_ok,t40077_ok,t40078_ok]
  decide +kernel
def t19764 : CertTree := (.dual 16 [(1,p 0x2e5a924c941c89e58841842082102),(2,p 0x2e5a924c941c79e58841842082102),(1,p 0x2e5a924c841c79a2108),(2,p 0x294a)] [])
theorem t19764_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,5,0,6,0,2] [] [] t19764 = true := by
  decide +kernel
def t19763 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t19763_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,0,6,0,2] [7] [] t19763 = true := by
  decide +kernel
def t9082 : CertTree := (.dual 9999 [(526,p 0x5d72d282689e68a41852082902),(263,p 0x5d725282689a58841842082102),(527,p 0x2e99294113cd24420c2104),(1579,p 0x5d325282269a2108),(789,p 0x1725291e6962108),(263,p 0x318c)] [])
theorem t9082_ok : checkTreeNode 12 85 7 [3,1,6,0,0,0,0,5,0,0,2] [] [] t9082 = true := by
  decide +kernel
def t9081 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t9081_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,5,0,0,2] [6] [] t9081 = true := by
  decide +kernel
def t9079 : CertTree := (.branch false t19763 [(2,t19764),(3,t19765),(4,t19766),(5,t19767),(7,t19768),(9,t19769)])
theorem t9079_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,5,0,6,0,2] [] [] t9079 = true := by
  dsimp only [t9079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19763_ok,t19764_ok,t19765_ok,t19766_ok,t19767_ok,t19768_ok,t19769_ok]
  decide +kernel
end Pure12L85
