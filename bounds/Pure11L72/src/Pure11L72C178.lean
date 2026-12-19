import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230052 : CertTree := (.conflictDup 1 3 6 10)
theorem t230052_ok : checkTreeNode 11 72 18 [1,17,4,3,9,14,6,5,8,2] [] [] t230052 = true := by
  decide +kernel
def t230051 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t230051_ok : checkTreeNode 11 72 18 [1,0,4,3,9,14,6,5,8,2] [17] [] t230051 = true := by
  decide +kernel
def t229119 : CertTree := (.branch false t230051 [(1,t230052)])
theorem t229119_ok : checkTreeNode 11 72 17 [1,0,4,3,9,14,6,5,8,2] [] [] t229119 = true := by
  dsimp only [t229119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230051_ok,t230052_ok]
  decide +kernel
def t226967 : CertTree := (.advance 2 5 t229119)
theorem t226967_ok : checkTreeNode 11 72 16 [1,0,4,3,9,14,6,5,8,2] [] [] t226967 = true := by
  dsimp only [t226967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229119_ok]
  decide +kernel
def t222837 : CertTree := (.conflictDup 4 6 6 10)
theorem t222837_ok : checkTreeNode 11 72 15 [1,0,4,3,9,14,10,5,6,2] [] [] t222837 = true := by
  decide +kernel
def t222836 : CertTree := (.conflictDup 1 4 6 9)
theorem t222836_ok : checkTreeNode 11 72 15 [1,14,4,3,9,0,10,5,6,2] [] [] t222836 = true := by
  decide +kernel
def t222835 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t222835_ok : checkTreeNode 11 72 15 [1,0,4,3,9,0,10,5,6,2] [14] [] t222835 = true := by
  decide +kernel
def t222834 : CertTree := (.conflictDup 4 6 6 8)
theorem t222834_ok : checkTreeNode 11 72 15 [1,0,4,3,9,10,14,5,6,2] [] [] t222834 = true := by
  decide +kernel
def t222833 : CertTree := (.conflictDup 0 3 4 6)
theorem t222833_ok : checkTreeNode 11 72 15 [1,14,4,3,9,10,0,5,6,2] [] [] t222833 = true := by
  decide +kernel
def t222832 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t222832_ok : checkTreeNode 11 72 15 [1,0,4,3,9,10,0,5,6,2] [14] [] t222832 = true := by
  decide +kernel
def t222831 : CertTree := (.advance 7 10 t226967)
theorem t222831_ok : checkTreeNode 11 72 15 [1,0,4,3,9,14,6,5,8,2] [] [] t222831 = true := by
  dsimp only [t222831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226967_ok]
  decide +kernel
def t222830 : CertTree := (.conflictDup 0 2 7 10)
theorem t222830_ok : checkTreeNode 11 72 15 [1,14,4,3,9,0,6,5,8,2] [] [] t222830 = true := by
  decide +kernel
def t222829 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t222829_ok : checkTreeNode 11 72 15 [1,0,4,3,9,0,6,5,8,2] [14] [] t222829 = true := by
  decide +kernel
def t213162 : CertTree := (.branch false t222835 [(1,t222836),(5,t222837)])
theorem t213162_ok : checkTreeNode 11 72 14 [1,0,4,3,9,0,10,5,6,2] [] [] t213162 = true := by
  dsimp only [t213162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222835_ok,t222836_ok,t222837_ok]
  decide +kernel
def t213161 : CertTree := (.branch false t222832 [(1,t222833),(6,t222834)])
theorem t213161_ok : checkTreeNode 11 72 14 [1,0,4,3,9,10,0,5,6,2] [] [] t213161 = true := by
  dsimp only [t213161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222832_ok,t222833_ok,t222834_ok]
  decide +kernel
def t213160 : CertTree := (.branch false t222829 [(1,t222830),(5,t222831)])
theorem t213160_ok : checkTreeNode 11 72 14 [1,0,4,3,9,0,6,5,8,2] [] [] t213160 = true := by
  dsimp only [t213160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222829_ok,t222830_ok,t222831_ok]
  decide +kernel
def t194104 : CertTree := (.conflictDup 4 6 6 10)
theorem t194104_ok : checkTreeNode 11 72 13 [1,0,4,3,12,10,9,5,6,2] [] [] t194104 = true := by
  decide +kernel
def t194103 : CertTree := (.conflictDup 0 2 7 10)
theorem t194103_ok : checkTreeNode 11 72 13 [1,12,4,3,0,10,9,5,6,2] [] [] t194103 = true := by
  decide +kernel
def t194102 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194102_ok : checkTreeNode 11 72 13 [1,0,4,3,0,10,9,5,6,2] [12] [] t194102 = true := by
  decide +kernel
def t194101 : CertTree := (.conflictDup 4 6 6 9)
theorem t194101_ok : checkTreeNode 11 72 13 [1,0,4,3,12,9,10,5,6,2] [] [] t194101 = true := by
  decide +kernel
def t194100 : CertTree := (.conflictDup 0 2 7 10)
theorem t194100_ok : checkTreeNode 11 72 13 [1,12,4,3,0,9,10,5,6,2] [] [] t194100 = true := by
  decide +kernel
def t194099 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194099_ok : checkTreeNode 11 72 13 [1,0,4,3,0,9,10,5,6,2] [12] [] t194099 = true := by
  decide +kernel
def t194098 : CertTree := (.advance 7 10 t213162)
theorem t194098_ok : checkTreeNode 11 72 13 [1,0,4,3,9,0,10,5,6,2] [] [] t194098 = true := by
  dsimp only [t194098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213162_ok]
  decide +kernel
def t194097 : CertTree := (.advance 7 10 t213161)
theorem t194097_ok : checkTreeNode 11 72 13 [1,0,4,3,9,10,0,5,6,2] [] [] t194097 = true := by
  dsimp only [t194097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213161_ok]
  decide +kernel
def t194096 : CertTree := (.advance 7 9 t213160)
theorem t194096_ok : checkTreeNode 11 72 13 [1,0,4,3,9,0,6,5,8,2] [] [] t194096 = true := by
  dsimp only [t194096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213160_ok]
  decide +kernel
def t194095 : CertTree := (.conflictDup 2 5 7 10)
theorem t194095_ok : checkTreeNode 11 72 13 [1,0,4,3,12,6,5,9,8,2] [] [] t194095 = true := by
  decide +kernel
def t194094 : CertTree := (.conflictDup 1 4 7 10)
theorem t194094_ok : checkTreeNode 11 72 13 [1,12,4,3,0,6,5,9,8,2] [] [] t194094 = true := by
  decide +kernel
def t194093 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194093_ok : checkTreeNode 11 72 13 [1,0,4,3,0,6,5,9,8,2] [12] [] t194093 = true := by
  decide +kernel
def t194092 : CertTree := (.conflictDup 2 5 7 10)
theorem t194092_ok : checkTreeNode 11 72 13 [1,0,4,3,12,5,6,9,8,2] [] [] t194092 = true := by
  decide +kernel
def t194091 : CertTree := (.conflictDup 1 4 7 10)
theorem t194091_ok : checkTreeNode 11 72 13 [1,12,4,3,0,5,6,9,8,2] [] [] t194091 = true := by
  decide +kernel
def t194090 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194090_ok : checkTreeNode 11 72 13 [1,0,4,3,0,5,6,9,8,2] [12] [] t194090 = true := by
  decide +kernel
def t165185 : CertTree := (.branch false t194102 [(1,t194103),(4,t194104)])
theorem t165185_ok : checkTreeNode 11 72 12 [1,0,4,3,0,10,9,5,6,2] [] [] t165185 = true := by
  dsimp only [t165185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194102_ok,t194103_ok,t194104_ok]
  decide +kernel
def t165184 : CertTree := (.branch false t194099 [(1,t194100),(4,t194101)])
theorem t165184_ok : checkTreeNode 11 72 12 [1,0,4,3,0,9,10,5,6,2] [] [] t165184 = true := by
  dsimp only [t165184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194099_ok,t194100_ok,t194101_ok]
  decide +kernel
def t165183 : CertTree := (.advance 3 5 t194098)
theorem t165183_ok : checkTreeNode 11 72 12 [1,0,4,3,9,0,10,5,6,2] [] [] t165183 = true := by
  dsimp only [t165183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194098_ok]
  decide +kernel
def t165182 : CertTree := (.advance 3 5 t194097)
theorem t165182_ok : checkTreeNode 11 72 12 [1,0,4,3,9,10,0,5,6,2] [] [] t165182 = true := by
  dsimp only [t165182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194097_ok]
  decide +kernel
def t165181 : CertTree := (.advance 3 5 t194096)
theorem t165181_ok : checkTreeNode 11 72 12 [1,0,4,3,9,0,6,5,8,2] [] [] t165181 = true := by
  dsimp only [t165181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194096_ok]
  decide +kernel
def t165180 : CertTree := (.conflictDup 2 5 7 10)
theorem t165180_ok : checkTreeNode 11 72 12 [1,0,4,3,11,9,5,10,6,2] [] [] t165180 = true := by
  decide +kernel
def t165179 : CertTree := (.conflictDup 1 4 7 10)
theorem t165179_ok : checkTreeNode 11 72 12 [1,11,4,3,0,9,5,10,6,2] [] [] t165179 = true := by
  decide +kernel
def t165178 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165178_ok : checkTreeNode 11 72 12 [1,0,4,3,0,9,5,10,6,2] [11] [] t165178 = true := by
  decide +kernel
def t165177 : CertTree := (.conflictDup 4 6 7 10)
theorem t165177_ok : checkTreeNode 11 72 12 [1,0,4,3,10,9,5,11,6,2] [] [] t165177 = true := by
  decide +kernel
def t165176 : CertTree := (.conflictDup 0 4 4 6)
theorem t165176_ok : checkTreeNode 11 72 12 [1,11,4,3,10,9,5,0,6,2] [] [] t165176 = true := by
  decide +kernel
def t165175 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165175_ok : checkTreeNode 11 72 12 [1,0,4,3,10,9,5,0,6,2] [11] [] t165175 = true := by
  decide +kernel
def t165174 : CertTree := (.conflictDup 4 6 7 10)
theorem t165174_ok : checkTreeNode 11 72 12 [1,0,4,3,9,10,5,11,6,2] [] [] t165174 = true := by
  decide +kernel
def t165173 : CertTree := (.conflictDup 1 3 5 7)
theorem t165173_ok : checkTreeNode 11 72 12 [1,11,4,3,9,10,5,0,6,2] [] [] t165173 = true := by
  decide +kernel
def t165172 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165172_ok : checkTreeNode 11 72 12 [1,0,4,3,9,10,5,0,6,2] [11] [] t165172 = true := by
  decide +kernel
def t165171 : CertTree := (.conflictDup 0 4 7 9)
theorem t165171_ok : checkTreeNode 11 72 12 [1,9,4,3,0,0,5,11,6,2] [] [] t165171 = true := by
  decide +kernel
def t165170 : CertTree := (.conflictDup 1 4 5 7)
theorem t165170_ok : checkTreeNode 11 72 12 [1,9,4,3,0,11,5,0,6,2] [] [] t165170 = true := by
  decide +kernel
def t165169 : CertTree := (.conflictDup 0 3 3 5)
theorem t165169_ok : checkTreeNode 11 72 12 [1,9,4,3,11,0,5,0,6,2] [] [] t165169 = true := by
  decide +kernel
def t165168 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t165168_ok : checkTreeNode 11 72 12 [1,9,4,3,0,0,5,0,6,2] [11] [] t165168 = true := by
  decide +kernel
def t165167 : CertTree := (.branch false t194093 [(1,t194094),(4,t194095)])
theorem t165167_ok : checkTreeNode 11 72 12 [1,0,4,3,0,6,5,9,8,2] [] [] t165167 = true := by
  dsimp only [t165167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194093_ok,t194094_ok,t194095_ok]
  decide +kernel
def t165166 : CertTree := (.conflictDup 2 5 7 10)
theorem t165166_ok : checkTreeNode 11 72 12 [1,0,4,3,11,5,9,10,6,2] [] [] t165166 = true := by
  decide +kernel
def t165165 : CertTree := (.conflictDup 1 4 7 10)
theorem t165165_ok : checkTreeNode 11 72 12 [1,11,4,3,0,5,9,10,6,2] [] [] t165165 = true := by
  decide +kernel
def t165164 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165164_ok : checkTreeNode 11 72 12 [1,0,4,3,0,5,9,10,6,2] [11] [] t165164 = true := by
  decide +kernel
def t165163 : CertTree := (.conflictDup 2 5 7 9)
theorem t165163_ok : checkTreeNode 11 72 12 [1,0,4,3,10,5,9,11,6,2] [] [] t165163 = true := by
  decide +kernel
def t165162 : CertTree := (.conflictDup 1 3 4 6)
theorem t165162_ok : checkTreeNode 11 72 12 [1,11,4,3,10,5,9,0,6,2] [] [] t165162 = true := by
  decide +kernel
def t165161 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165161_ok : checkTreeNode 11 72 12 [1,0,4,3,10,5,9,0,6,2] [11] [] t165161 = true := by
  decide +kernel
def t165160 : CertTree := (.conflictDup 3 6 7 9)
theorem t165160_ok : checkTreeNode 11 72 12 [1,0,4,3,9,5,10,11,6,2] [] [] t165160 = true := by
  decide +kernel
def t165159 : CertTree := (.conflictDup 1 3 5 7)
theorem t165159_ok : checkTreeNode 11 72 12 [1,11,4,3,9,5,10,0,6,2] [] [] t165159 = true := by
  decide +kernel
def t165158 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165158_ok : checkTreeNode 11 72 12 [1,0,4,3,9,5,10,0,6,2] [11] [] t165158 = true := by
  decide +kernel
def t165157 : CertTree := (.conflictDup 0 4 7 9)
theorem t165157_ok : checkTreeNode 11 72 12 [1,9,4,3,0,5,0,11,6,2] [] [] t165157 = true := by
  decide +kernel
def t165156 : CertTree := (.conflictDup 1 4 5 7)
theorem t165156_ok : checkTreeNode 11 72 12 [1,9,4,3,0,5,11,0,6,2] [] [] t165156 = true := by
  decide +kernel
def t165155 : CertTree := (.conflictDup 1 4 4 6)
theorem t165155_ok : checkTreeNode 11 72 12 [1,9,4,3,11,5,0,0,6,2] [] [] t165155 = true := by
  decide +kernel
def t165154 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t165154_ok : checkTreeNode 11 72 12 [1,9,4,3,0,5,0,0,6,2] [11] [] t165154 = true := by
  decide +kernel
def t165153 : CertTree := (.branch false t194090 [(1,t194091),(4,t194092)])
theorem t165153_ok : checkTreeNode 11 72 12 [1,0,4,3,0,5,6,9,8,2] [] [] t165153 = true := by
  dsimp only [t165153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194090_ok,t194091_ok,t194092_ok]
  decide +kernel
def t128607 : CertTree := (.advance 7 9 t165185)
theorem t128607_ok : checkTreeNode 11 72 11 [1,0,4,3,0,10,9,5,6,2] [] [] t128607 = true := by
  dsimp only [t128607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165185_ok]
  decide +kernel
def t128606 : CertTree := (.conflictDup 3 5 7 10)
theorem t128606_ok : checkTreeNode 11 72 11 [1,0,4,3,10,0,9,5,6,2] [] [] t128606 = true := by
  decide +kernel
def t128605 : CertTree := (.conflictDup 0 2 7 9)
theorem t128605_ok : checkTreeNode 11 72 11 [1,10,4,3,0,0,9,5,6,2] [] [] t128605 = true := by
  decide +kernel
def t128604 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128604_ok : checkTreeNode 11 72 11 [1,0,4,3,0,0,9,5,6,2] [10] [] t128604 = true := by
  decide +kernel
def t128603 : CertTree := (.advance 7 9 t165184)
theorem t128603_ok : checkTreeNode 11 72 11 [1,0,4,3,0,9,10,5,6,2] [] [] t128603 = true := by
  dsimp only [t128603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165184_ok]
  decide +kernel
def t128602 : CertTree := (.conflictDup 3 5 7 10)
theorem t128602_ok : checkTreeNode 11 72 11 [1,0,4,3,10,9,0,5,6,2] [] [] t128602 = true := by
  decide +kernel
def t128601 : CertTree := (.conflictDup 0 2 7 9)
theorem t128601_ok : checkTreeNode 11 72 11 [1,10,4,3,0,9,0,5,6,2] [] [] t128601 = true := by
  decide +kernel
def t128600 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128600_ok : checkTreeNode 11 72 11 [1,0,4,3,0,9,0,5,6,2] [10] [] t128600 = true := by
  decide +kernel
def t128599 : CertTree := (.advance 7 9 t165183)
theorem t128599_ok : checkTreeNode 11 72 11 [1,0,4,3,9,0,10,5,6,2] [] [] t128599 = true := by
  dsimp only [t128599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165183_ok]
  decide +kernel
def t128598 : CertTree := (.advance 7 9 t165182)
theorem t128598_ok : checkTreeNode 11 72 11 [1,0,4,3,9,10,0,5,6,2] [] [] t128598 = true := by
  dsimp only [t128598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165182_ok]
  decide +kernel
def t128597 : CertTree := (.conflictDup 0 2 7 9)
theorem t128597_ok : checkTreeNode 11 72 11 [1,10,4,3,9,0,0,5,6,2] [] [] t128597 = true := by
  decide +kernel
def t128596 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t128596_ok : checkTreeNode 11 72 11 [1,0,4,3,9,0,0,5,6,2] [10] [] t128596 = true := by
  decide +kernel
def t128595 : CertTree := (.advance 6 8 t165181)
theorem t128595_ok : checkTreeNode 11 72 11 [1,0,4,3,9,0,6,5,8,2] [] [] t128595 = true := by
  dsimp only [t128595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165181_ok]
  decide +kernel
def t128594 : CertTree := (.conflictDup 5 7 7 9)
theorem t128594_ok : checkTreeNode 11 72 11 [1,0,4,3,0,10,5,9,6,2] [] [] t128594 = true := by
  decide +kernel
def t128593 : CertTree := (.conflictDup 2 5 7 10)
theorem t128593_ok : checkTreeNode 11 72 11 [1,0,4,3,10,0,5,9,6,2] [] [] t128593 = true := by
  decide +kernel
def t128592 : CertTree := (.conflictDup 1 4 7 10)
theorem t128592_ok : checkTreeNode 11 72 11 [1,10,4,3,0,0,5,9,6,2] [] [] t128592 = true := by
  decide +kernel
def t128591 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t128591_ok : checkTreeNode 11 72 11 [1,0,4,3,0,0,5,9,6,2] [10] [] t128591 = true := by
  decide +kernel
def t128590 : CertTree := (.branch false t165178 [(1,t165179),(4,t165180)])
theorem t128590_ok : checkTreeNode 11 72 11 [1,0,4,3,0,9,5,10,6,2] [] [] t128590 = true := by
  dsimp only [t128590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165178_ok,t165179_ok,t165180_ok]
  decide +kernel
def t128589 : CertTree := (.branch false t165175 [(1,t165176),(7,t165177)])
theorem t128589_ok : checkTreeNode 11 72 11 [1,0,4,3,10,9,5,0,6,2] [] [] t128589 = true := by
  dsimp only [t128589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165175_ok,t165176_ok,t165177_ok]
  decide +kernel
def t128588 : CertTree := (.conflictDup 1 3 5 7)
theorem t128588_ok : checkTreeNode 11 72 11 [1,10,4,3,0,9,5,0,6,2] [] [] t128588 = true := by
  decide +kernel
def t128587 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128587_ok : checkTreeNode 11 72 11 [1,0,4,3,0,9,5,0,6,2] [10] [] t128587 = true := by
  decide +kernel
def t128586 : CertTree := (.conflictDup 2 5 7 9)
theorem t128586_ok : checkTreeNode 11 72 11 [1,0,4,3,9,0,5,10,6,2] [] [] t128586 = true := by
  decide +kernel
def t128585 : CertTree := (.branch false t165172 [(1,t165173),(7,t165174)])
theorem t128585_ok : checkTreeNode 11 72 11 [1,0,4,3,9,10,5,0,6,2] [] [] t128585 = true := by
  dsimp only [t128585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165172_ok,t165173_ok,t165174_ok]
  decide +kernel
def t128584 : CertTree := (.dual 8 [(1,p 0x1521071e318a),(1,p 0x1121071e318a),(2,p 0x8420318c)] [])
theorem t128584_ok : checkTreeNode 11 72 11 [1,10,4,3,9,0,5,0,6,2] [] [] t128584 = true := by
  decide +kernel
def t128583 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t128583_ok : checkTreeNode 11 72 11 [1,0,4,3,9,0,5,0,6,2] [10] [] t128583 = true := by
  decide +kernel
def t128582 : CertTree := (.branch false t165168 [(4,t165169),(5,t165170),(7,t165171)])
theorem t128582_ok : checkTreeNode 11 72 11 [1,9,4,3,0,0,5,0,6,2] [] [] t128582 = true := by
  dsimp only [t128582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165168_ok,t165169_ok,t165170_ok,t165171_ok]
  decide +kernel
def t128581 : CertTree := (.advance 5 7 t165167)
theorem t128581_ok : checkTreeNode 11 72 11 [1,0,4,3,0,6,5,9,8,2] [] [] t128581 = true := by
  dsimp only [t128581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165167_ok]
  decide +kernel
def t128580 : CertTree := (.conflictDup 5 7 7 9)
theorem t128580_ok : checkTreeNode 11 72 11 [1,0,4,3,0,5,10,9,6,2] [] [] t128580 = true := by
  decide +kernel
def t128579 : CertTree := (.conflictDup 2 5 7 10)
theorem t128579_ok : checkTreeNode 11 72 11 [1,0,4,3,10,5,0,9,6,2] [] [] t128579 = true := by
  decide +kernel
def t128578 : CertTree := (.conflictDup 1 4 7 10)
theorem t128578_ok : checkTreeNode 11 72 11 [1,10,4,3,0,5,0,9,6,2] [] [] t128578 = true := by
  decide +kernel
def t128577 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128577_ok : checkTreeNode 11 72 11 [1,0,4,3,0,5,0,9,6,2] [10] [] t128577 = true := by
  decide +kernel
def t128576 : CertTree := (.branch false t165164 [(1,t165165),(4,t165166)])
theorem t128576_ok : checkTreeNode 11 72 11 [1,0,4,3,0,5,9,10,6,2] [] [] t128576 = true := by
  dsimp only [t128576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165164_ok,t165165_ok,t165166_ok]
  decide +kernel
def t128575 : CertTree := (.branch false t165161 [(1,t165162),(7,t165163)])
theorem t128575_ok : checkTreeNode 11 72 11 [1,0,4,3,10,5,9,0,6,2] [] [] t128575 = true := by
  dsimp only [t128575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165161_ok,t165162_ok,t165163_ok]
  decide +kernel
def t128574 : CertTree := (.conflictDup 1 3 5 7)
theorem t128574_ok : checkTreeNode 11 72 11 [1,10,4,3,0,5,9,0,6,2] [] [] t128574 = true := by
  decide +kernel
def t128573 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128573_ok : checkTreeNode 11 72 11 [1,0,4,3,0,5,9,0,6,2] [10] [] t128573 = true := by
  decide +kernel
def t128572 : CertTree := (.conflictDup 2 5 7 9)
theorem t128572_ok : checkTreeNode 11 72 11 [1,0,4,3,9,5,0,10,6,2] [] [] t128572 = true := by
  decide +kernel
def t128571 : CertTree := (.branch false t165158 [(1,t165159),(7,t165160)])
theorem t128571_ok : checkTreeNode 11 72 11 [1,0,4,3,9,5,10,0,6,2] [] [] t128571 = true := by
  dsimp only [t128571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165158_ok,t165159_ok,t165160_ok]
  decide +kernel
def t128570 : CertTree := (.conflictDup 1 3 4 6)
theorem t128570_ok : checkTreeNode 11 72 11 [1,10,4,3,9,5,0,0,6,2] [] [] t128570 = true := by
  decide +kernel
def t128569 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t128569_ok : checkTreeNode 11 72 11 [1,0,4,3,9,5,0,0,6,2] [10] [] t128569 = true := by
  decide +kernel
def t128568 : CertTree := (.branch false t165154 [(4,t165155),(6,t165156),(7,t165157)])
theorem t128568_ok : checkTreeNode 11 72 11 [1,9,4,3,0,5,0,0,6,2] [] [] t128568 = true := by
  dsimp only [t128568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165154_ok,t165155_ok,t165156_ok,t165157_ok]
  decide +kernel
def t128567 : CertTree := (.conflictDup 2 5 7 10)
theorem t128567_ok : checkTreeNode 11 72 11 [1,0,4,3,10,5,8,6,9,2] [] [] t128567 = true := by
  decide +kernel
def t128566 : CertTree := (.conflictDup 0 2 8 10)
theorem t128566_ok : checkTreeNode 11 72 11 [1,10,4,3,0,5,8,6,9,2] [] [] t128566 = true := by
  decide +kernel
def t128565 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128565_ok : checkTreeNode 11 72 11 [1,0,4,3,0,5,8,6,9,2] [10] [] t128565 = true := by
  decide +kernel
def t128564 : CertTree := (.advance 5 7 t165153)
theorem t128564_ok : checkTreeNode 11 72 11 [1,0,4,3,0,5,6,9,8,2] [] [] t128564 = true := by
  dsimp only [t128564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165153_ok]
  decide +kernel
def t89140 : CertTree := (.branch false t128604 [(1,t128605),(4,t128606),(5,t128607)])
theorem t89140_ok : checkTreeNode 11 72 10 [1,0,4,3,0,0,9,5,6,2] [] [] t89140 = true := by
  dsimp only [t89140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128604_ok,t128605_ok,t128606_ok,t128607_ok]
  decide +kernel
def t89139 : CertTree := (.branch false t128600 [(1,t128601),(4,t128602),(6,t128603)])
theorem t89139_ok : checkTreeNode 11 72 10 [1,0,4,3,0,9,0,5,6,2] [] [] t89139 = true := by
  dsimp only [t89139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128600_ok,t128601_ok,t128602_ok,t128603_ok]
  decide +kernel
def t89138 : CertTree := (.branch false t128596 [(1,t128597),(5,t128598),(6,t128599)])
theorem t89138_ok : checkTreeNode 11 72 10 [1,0,4,3,9,0,0,5,6,2] [] [] t89138 = true := by
  dsimp only [t89138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128596_ok,t128597_ok,t128598_ok,t128599_ok]
  decide +kernel
def t89137 : CertTree := (.conflictDup 1 3 7 10)
theorem t89137_ok : checkTreeNode 11 72 10 [1,9,4,3,0,0,0,5,6,2] [] [] t89137 = true := by
  decide +kernel
def t89136 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t89136_ok : checkTreeNode 11 72 10 [1,0,4,3,0,0,0,5,6,2] [9] [] t89136 = true := by
  decide +kernel
def t89135 : CertTree := (.conflictDup 5 7 7 10)
theorem t89135_ok : checkTreeNode 11 72 10 [1,0,4,3,0,9,6,5,8,2] [] [] t89135 = true := by
  decide +kernel
def t89134 : CertTree := (.advance 8 10 t128595)
theorem t89134_ok : checkTreeNode 11 72 10 [1,0,4,3,9,0,6,5,8,2] [] [] t89134 = true := by
  dsimp only [t89134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128595_ok]
  decide +kernel
def t89133 : CertTree := (.conflictDup 0 2 8 10)
theorem t89133_ok : checkTreeNode 11 72 10 [1,9,4,3,0,0,6,5,8,2] [] [] t89133 = true := by
  decide +kernel
def t89132 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t89132_ok : checkTreeNode 11 72 10 [1,0,4,3,0,0,6,5,8,2] [9] [] t89132 = true := by
  decide +kernel
def t89131 : CertTree := (.conflictDup 6 8 8 10)
theorem t89131_ok : checkTreeNode 11 72 10 [1,0,4,3,0,8,6,5,9,2] [] [] t89131 = true := by
  decide +kernel
def t89130 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t89130_ok : checkTreeNode 11 72 10 [1,0,4,3,9,8,6,5,0,2] [] [] t89130 = true := by
  decide +kernel
def t89129 : CertTree := (.conflictDup 0 3 5 7)
theorem t89129_ok : checkTreeNode 11 72 10 [1,9,4,3,0,8,6,5,0,2] [] [] t89129 = true := by
  decide +kernel
def t89128 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89128_ok : checkTreeNode 11 72 10 [1,0,4,3,0,8,6,5,0,2] [9] [] t89128 = true := by
  decide +kernel
def t89127 : CertTree := (.conflictDup 5 7 7 10)
theorem t89127_ok : checkTreeNode 11 72 10 [1,0,4,3,0,6,9,5,8,2] [] [] t89127 = true := by
  decide +kernel
def t89126 : CertTree := (.conflictDup 4 6 7 10)
theorem t89126_ok : checkTreeNode 11 72 10 [1,0,4,3,9,6,0,5,8,2] [] [] t89126 = true := by
  decide +kernel
def t89125 : CertTree := (.conflictDup 0 2 8 10)
theorem t89125_ok : checkTreeNode 11 72 10 [1,9,4,3,0,6,0,5,8,2] [] [] t89125 = true := by
  decide +kernel
def t89124 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t89124_ok : checkTreeNode 11 72 10 [1,0,4,3,0,6,0,5,8,2] [9] [] t89124 = true := by
  decide +kernel
def t89123 : CertTree := (.conflictDup 5 7 7 9)
theorem t89123_ok : checkTreeNode 11 72 10 [1,0,4,3,0,6,8,5,9,2] [] [] t89123 = true := by
  decide +kernel
def t89122 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t89122_ok : checkTreeNode 11 72 10 [1,0,4,3,9,6,8,5,0,2] [] [] t89122 = true := by
  decide +kernel
def t89121 : CertTree := (.conflictDup 1 3 6 8)
theorem t89121_ok : checkTreeNode 11 72 10 [1,9,4,3,0,6,8,5,0,2] [] [] t89121 = true := by
  decide +kernel
def t89120 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89120_ok : checkTreeNode 11 72 10 [1,0,4,3,0,6,8,5,0,2] [9] [] t89120 = true := by
  decide +kernel
def t89119 : CertTree := (.conflictDup 3 5 8 10)
theorem t89119_ok : checkTreeNode 11 72 10 [1,0,4,3,8,6,0,5,9,2] [] [] t89119 = true := by
  decide +kernel
def t89118 : CertTree := (.conflictDup 4 6 6 8)
theorem t89118_ok : checkTreeNode 11 72 10 [1,0,4,3,8,6,9,5,0,2] [] [] t89118 = true := by
  decide +kernel
def t89117 : CertTree := (.conflictDup 0 3 4 6)
theorem t89117_ok : checkTreeNode 11 72 10 [1,9,4,3,8,6,0,5,0,2] [] [] t89117 = true := by
  decide +kernel
def t89116 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t89116_ok : checkTreeNode 11 72 10 [1,0,4,3,8,6,0,5,0,2] [9] [] t89116 = true := by
  decide +kernel
def t89115 : CertTree := (.branch false t128591 [(1,t128592),(4,t128593),(5,t128594)])
theorem t89115_ok : checkTreeNode 11 72 10 [1,0,4,3,0,0,5,9,6,2] [] [] t89115 = true := by
  dsimp only [t89115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128591_ok,t128592_ok,t128593_ok,t128594_ok]
  decide +kernel
def t89114 : CertTree := (.branch false t128587 [(1,t128588),(4,t128589),(7,t128590)])
theorem t89114_ok : checkTreeNode 11 72 10 [1,0,4,3,0,9,5,0,6,2] [] [] t89114 = true := by
  dsimp only [t89114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128587_ok,t128588_ok,t128589_ok,t128590_ok]
  decide +kernel
def t89113 : CertTree := (.branch false t128583 [(1,t128584),(5,t128585),(7,t128586)])
theorem t89113_ok : checkTreeNode 11 72 10 [1,0,4,3,9,0,5,0,6,2] [] [] t89113 = true := by
  dsimp only [t89113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128583_ok,t128584_ok,t128585_ok,t128586_ok]
  decide +kernel
def t89112 : CertTree := (.advance 0 2 t128582)
theorem t89112_ok : checkTreeNode 11 72 10 [1,9,4,3,0,0,5,0,6,2] [] [] t89112 = true := by
  dsimp only [t89112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128582_ok]
  decide +kernel
def t89111 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t89111_ok : checkTreeNode 11 72 10 [1,0,4,3,0,0,5,0,6,2] [9] [] t89111 = true := by
  decide +kernel
def t89110 : CertTree := (.conflictDup 5 7 7 9)
theorem t89110_ok : checkTreeNode 11 72 10 [1,0,4,3,0,9,5,6,8,2] [] [] t89110 = true := by
  decide +kernel
def t89109 : CertTree := (.conflictDup 2 5 7 10)
theorem t89109_ok : checkTreeNode 11 72 10 [1,0,4,3,9,0,5,6,8,2] [] [] t89109 = true := by
  decide +kernel
def t89108 : CertTree := (.conflictDup 0 2 8 10)
theorem t89108_ok : checkTreeNode 11 72 10 [1,9,4,3,0,0,5,6,8,2] [] [] t89108 = true := by
  decide +kernel
def t89107 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t89107_ok : checkTreeNode 11 72 10 [1,0,4,3,0,0,5,6,8,2] [9] [] t89107 = true := by
  decide +kernel
def t89106 : CertTree := (.conflictDup 6 8 8 10)
theorem t89106_ok : checkTreeNode 11 72 10 [1,0,4,3,0,8,5,6,9,2] [] [] t89106 = true := by
  decide +kernel
def t89105 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t89105_ok : checkTreeNode 11 72 10 [1,0,4,3,9,8,5,6,0,2] [] [] t89105 = true := by
  decide +kernel
def t89104 : CertTree := (.conflictDup 1 3 5 7)
theorem t89104_ok : checkTreeNode 11 72 10 [1,9,4,3,0,8,5,6,0,2] [] [] t89104 = true := by
  decide +kernel
def t89103 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89103_ok : checkTreeNode 11 72 10 [1,0,4,3,0,8,5,6,0,2] [9] [] t89103 = true := by
  decide +kernel
def t89102 : CertTree := (.advance 8 10 t128581)
theorem t89102_ok : checkTreeNode 11 72 10 [1,0,4,3,0,6,5,9,8,2] [] [] t89102 = true := by
  dsimp only [t89102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128581_ok]
  decide +kernel
def t89101 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t89101_ok : checkTreeNode 11 72 10 [1,0,4,3,9,6,5,0,8,2] [] [] t89101 = true := by
  decide +kernel
def t89100 : CertTree := (.conflictDup 0 2 8 10)
theorem t89100_ok : checkTreeNode 11 72 10 [1,9,4,3,0,6,5,0,8,2] [] [] t89100 = true := by
  decide +kernel
def t89099 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t89099_ok : checkTreeNode 11 72 10 [1,0,4,3,0,6,5,0,8,2] [9] [] t89099 = true := by
  decide +kernel
def t89098 : CertTree := (.conflictDup 5 7 8 10)
theorem t89098_ok : checkTreeNode 11 72 10 [1,0,4,3,0,6,5,8,9,2] [] [] t89098 = true := by
  decide +kernel
def t89097 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t89097_ok : checkTreeNode 11 72 10 [1,0,4,3,9,6,5,8,0,2] [] [] t89097 = true := by
  decide +kernel
def t89096 : CertTree := (.conflictDup 1 3 6 8)
theorem t89096_ok : checkTreeNode 11 72 10 [1,9,4,3,0,6,5,8,0,2] [] [] t89096 = true := by
  decide +kernel
def t89095 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89095_ok : checkTreeNode 11 72 10 [1,0,4,3,0,6,5,8,0,2] [9] [] t89095 = true := by
  decide +kernel
def t89094 : CertTree := (.branch false t128577 [(1,t128578),(4,t128579),(6,t128580)])
theorem t89094_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,0,9,6,2] [] [] t89094 = true := by
  dsimp only [t89094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128577_ok,t128578_ok,t128579_ok,t128580_ok]
  decide +kernel
def t89093 : CertTree := (.branch false t128573 [(1,t128574),(4,t128575),(7,t128576)])
theorem t89093_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,9,0,6,2] [] [] t89093 = true := by
  dsimp only [t89093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128573_ok,t128574_ok,t128575_ok,t128576_ok]
  decide +kernel
def t89092 : CertTree := (.branch false t128569 [(1,t128570),(6,t128571),(7,t128572)])
theorem t89092_ok : checkTreeNode 11 72 10 [1,0,4,3,9,5,0,0,6,2] [] [] t89092 = true := by
  dsimp only [t89092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128569_ok,t128570_ok,t128571_ok,t128572_ok]
  decide +kernel
def t89091 : CertTree := (.advance 0 2 t128568)
theorem t89091_ok : checkTreeNode 11 72 10 [1,9,4,3,0,5,0,0,6,2] [] [] t89091 = true := by
  dsimp only [t89091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128568_ok]
  decide +kernel
def t89090 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t89090_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,0,0,6,2] [9] [] t89090 = true := by
  decide +kernel
def t89089 : CertTree := (.conflictDup 5 7 7 9)
theorem t89089_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,9,6,8,2] [] [] t89089 = true := by
  decide +kernel
def t89088 : CertTree := (.conflictDup 2 5 7 10)
theorem t89088_ok : checkTreeNode 11 72 10 [1,0,4,3,9,5,0,6,8,2] [] [] t89088 = true := by
  decide +kernel
def t89087 : CertTree := (.conflictDup 0 2 8 10)
theorem t89087_ok : checkTreeNode 11 72 10 [1,9,4,3,0,5,0,6,8,2] [] [] t89087 = true := by
  decide +kernel
def t89086 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t89086_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,0,6,8,2] [9] [] t89086 = true := by
  decide +kernel
def t89085 : CertTree := (.branch false t128565 [(1,t128566),(4,t128567)])
theorem t89085_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,8,6,9,2] [] [] t89085 = true := by
  dsimp only [t89085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128565_ok,t128566_ok,t128567_ok]
  decide +kernel
def t89084 : CertTree := (.conflictDup 4 6 6 8)
theorem t89084_ok : checkTreeNode 11 72 10 [1,0,4,3,9,5,8,6,0,2] [] [] t89084 = true := by
  decide +kernel
def t89083 : CertTree := (.conflictDup 0 3 6 8)
theorem t89083_ok : checkTreeNode 11 72 10 [1,9,4,3,0,5,8,6,0,2] [] [] t89083 = true := by
  decide +kernel
def t89082 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89082_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,8,6,0,2] [9] [] t89082 = true := by
  decide +kernel
def t89081 : CertTree := (.conflictDup 3 5 8 10)
theorem t89081_ok : checkTreeNode 11 72 10 [1,0,4,3,8,5,0,6,9,2] [] [] t89081 = true := by
  decide +kernel
def t89080 : CertTree := (.conflictDup 2 5 6 8)
theorem t89080_ok : checkTreeNode 11 72 10 [1,0,4,3,8,5,9,6,0,2] [] [] t89080 = true := by
  decide +kernel
def t89079 : CertTree := (.conflictDup 1 3 4 6)
theorem t89079_ok : checkTreeNode 11 72 10 [1,9,4,3,8,5,0,6,0,2] [] [] t89079 = true := by
  decide +kernel
def t89078 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t89078_ok : checkTreeNode 11 72 10 [1,0,4,3,8,5,0,6,0,2] [9] [] t89078 = true := by
  decide +kernel
def t89077 : CertTree := (.advance 8 10 t128564)
theorem t89077_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,6,9,8,2] [] [] t89077 = true := by
  dsimp only [t89077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128564_ok]
  decide +kernel
def t89076 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t89076_ok : checkTreeNode 11 72 10 [1,0,4,3,9,5,6,0,8,2] [] [] t89076 = true := by
  decide +kernel
def t89075 : CertTree := (.conflictDup 0 2 8 10)
theorem t89075_ok : checkTreeNode 11 72 10 [1,9,4,3,0,5,6,0,8,2] [] [] t89075 = true := by
  decide +kernel
def t89074 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t89074_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,6,0,8,2] [9] [] t89074 = true := by
  decide +kernel
def t89073 : CertTree := (.conflictDup 5 7 8 10)
theorem t89073_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,6,8,9,2] [] [] t89073 = true := by
  decide +kernel
def t89072 : CertTree := (.conflictDup 4 6 6 8)
theorem t89072_ok : checkTreeNode 11 72 10 [1,0,4,3,9,5,6,8,0,2] [] [] t89072 = true := by
  decide +kernel
def t89071 : CertTree := (.conflictDup 0 3 6 8)
theorem t89071_ok : checkTreeNode 11 72 10 [1,9,4,3,0,5,6,8,0,2] [] [] t89071 = true := by
  decide +kernel
def t89070 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89070_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,6,8,0,2] [9] [] t89070 = true := by
  decide +kernel
def t53551 : CertTree := (.branch false t89136 [(1,t89137),(4,t89138),(5,t89139),(6,t89140)])
theorem t53551_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,0,5,6,2] [] [] t53551 = true := by
  dsimp only [t53551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89136_ok,t89137_ok,t89138_ok,t89139_ok,t89140_ok]
  decide +kernel
def t53550 : CertTree := (.branch false t89132 [(1,t89133),(4,t89134),(5,t89135)])
theorem t53550_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,6,5,8,2] [] [] t53550 = true := by
  dsimp only [t53550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89132_ok,t89133_ok,t89134_ok,t89135_ok]
  decide +kernel
def t53549 : CertTree := (.branch false t89128 [(1,t89129),(4,t89130),(8,t89131)])
theorem t53549_ok : checkTreeNode 11 72 9 [1,0,4,3,0,8,6,5,0,2] [] [] t53549 = true := by
  dsimp only [t53549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89128_ok,t89129_ok,t89130_ok,t89131_ok]
  decide +kernel
def t53548 : CertTree := (.conflictDup 3 5 6 8)
theorem t53548_ok : checkTreeNode 11 72 9 [1,0,4,3,8,0,6,5,0,2] [] [] t53548 = true := by
  decide +kernel
def t53547 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t53547_ok : checkTreeNode 11 72 9 [1,8,4,3,0,0,6,5,0,2] [] [] t53547 = true := by
  decide +kernel
def t53546 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t53546_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,6,5,0,2] [8] [] t53546 = true := by
  decide +kernel
def t53545 : CertTree := (.branch false t89124 [(1,t89125),(4,t89126),(6,t89127)])
theorem t53545_ok : checkTreeNode 11 72 9 [1,0,4,3,0,6,0,5,8,2] [] [] t53545 = true := by
  dsimp only [t53545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89124_ok,t89125_ok,t89126_ok,t89127_ok]
  decide +kernel
def t53544 : CertTree := (.branch false t89120 [(1,t89121),(4,t89122),(8,t89123)])
theorem t53544_ok : checkTreeNode 11 72 9 [1,0,4,3,0,6,8,5,0,2] [] [] t53544 = true := by
  dsimp only [t53544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89120_ok,t89121_ok,t89122_ok,t89123_ok]
  decide +kernel
def t53543 : CertTree := (.branch false t89116 [(1,t89117),(6,t89118),(8,t89119)])
theorem t53543_ok : checkTreeNode 11 72 9 [1,0,4,3,8,6,0,5,0,2] [] [] t53543 = true := by
  dsimp only [t53543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89116_ok,t89117_ok,t89118_ok,t89119_ok]
  decide +kernel
def t53542 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t53542_ok : checkTreeNode 11 72 9 [1,8,4,3,0,6,0,5,0,2] [] [] t53542 = true := by
  decide +kernel
def t53541 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t53541_ok : checkTreeNode 11 72 9 [1,0,4,3,0,6,0,5,0,2] [8] [] t53541 = true := by
  decide +kernel
def t53540 : CertTree := (.conflictDup 2 5 7 9)
theorem t53540_ok : checkTreeNode 11 72 9 [1,0,4,3,6,0,0,5,8,2] [] [] t53540 = true := by
  decide +kernel
def t53539 : CertTree := (.conflictDup 2 5 6 8)
theorem t53539_ok : checkTreeNode 11 72 9 [1,0,4,3,6,0,8,5,0,2] [] [] t53539 = true := by
  decide +kernel
def t53538 : CertTree := (.dual 10000 [(833,p 0x54a4a0a90730839439c81ce3162882),(556,p 0xa9494111ce6122082),(2778,p 0x4a52)] [])
theorem t53538_ok : checkTreeNode 11 72 9 [1,0,4,3,6,8,0,5,0,2] [] [] t53538 = true := by
  decide +kernel
def t53537 : CertTree := (.conflictDup 0 2 3 5)
theorem t53537_ok : checkTreeNode 11 72 9 [1,8,4,3,6,0,0,5,0,2] [] [] t53537 = true := by
  decide +kernel
def t53536 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t53536_ok : checkTreeNode 11 72 9 [1,0,4,3,6,0,0,5,0,2] [8] [] t53536 = true := by
  decide +kernel
def t53535 : CertTree := (.branch false t89111 [(1,t89112),(4,t89113),(5,t89114),(7,t89115)])
theorem t53535_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,5,0,6,2] [] [] t53535 = true := by
  dsimp only [t53535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89111_ok,t89112_ok,t89113_ok,t89114_ok,t89115_ok]
  decide +kernel
def t53534 : CertTree := (.branch false t89107 [(1,t89108),(4,t89109),(5,t89110)])
theorem t53534_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,5,6,8,2] [] [] t53534 = true := by
  dsimp only [t53534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89107_ok,t89108_ok,t89109_ok,t89110_ok]
  decide +kernel
def t53533 : CertTree := (.branch false t89103 [(1,t89104),(4,t89105),(8,t89106)])
theorem t53533_ok : checkTreeNode 11 72 9 [1,0,4,3,0,8,5,6,0,2] [] [] t53533 = true := by
  dsimp only [t53533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89103_ok,t89104_ok,t89105_ok,t89106_ok]
  decide +kernel
def t53532 : CertTree := (.conflictDup 3 5 6 8)
theorem t53532_ok : checkTreeNode 11 72 9 [1,0,4,3,8,0,5,6,0,2] [] [] t53532 = true := by
  decide +kernel
def t53531 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t53531_ok : checkTreeNode 11 72 9 [1,8,4,3,0,0,5,6,0,2] [] [] t53531 = true := by
  decide +kernel
def t53530 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t53530_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,5,6,0,2] [8] [] t53530 = true := by
  decide +kernel
def t53529 : CertTree := (.branch false t89099 [(1,t89100),(4,t89101),(7,t89102)])
theorem t53529_ok : checkTreeNode 11 72 9 [1,0,4,3,0,6,5,0,8,2] [] [] t53529 = true := by
  dsimp only [t53529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89099_ok,t89100_ok,t89101_ok,t89102_ok]
  decide +kernel
def t53528 : CertTree := (.branch false t89095 [(1,t89096),(4,t89097),(8,t89098)])
theorem t53528_ok : checkTreeNode 11 72 9 [1,0,4,3,0,6,5,8,0,2] [] [] t53528 = true := by
  dsimp only [t53528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89095_ok,t89096_ok,t89097_ok,t89098_ok]
  decide +kernel
def t53527 : CertTree := (.conflictDup 3 5 5 7)
theorem t53527_ok : checkTreeNode 11 72 9 [1,0,4,3,8,6,5,0,0,2] [] [] t53527 = true := by
  decide +kernel
def t53526 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t53526_ok : checkTreeNode 11 72 9 [1,8,4,3,0,6,5,0,0,2] [] [] t53526 = true := by
  decide +kernel
def t53525 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53525_ok : checkTreeNode 11 72 9 [1,0,4,3,0,6,5,0,0,2] [8] [] t53525 = true := by
  decide +kernel
def t53524 : CertTree := (.branch false t89090 [(1,t89091),(4,t89092),(6,t89093),(7,t89094)])
theorem t53524_ok : checkTreeNode 11 72 9 [1,0,4,3,0,5,0,0,6,2] [] [] t53524 = true := by
  dsimp only [t53524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89090_ok,t89091_ok,t89092_ok,t89093_ok,t89094_ok]
  decide +kernel
def t53523 : CertTree := (.branch false t89086 [(1,t89087),(4,t89088),(6,t89089)])
theorem t53523_ok : checkTreeNode 11 72 9 [1,0,4,3,0,5,0,6,8,2] [] [] t53523 = true := by
  dsimp only [t53523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89086_ok,t89087_ok,t89088_ok,t89089_ok]
  decide +kernel
def t53522 : CertTree := (.branch false t89082 [(1,t89083),(4,t89084),(8,t89085)])
theorem t53522_ok : checkTreeNode 11 72 9 [1,0,4,3,0,5,8,6,0,2] [] [] t53522 = true := by
  dsimp only [t53522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89082_ok,t89083_ok,t89084_ok,t89085_ok]
  decide +kernel
def t53521 : CertTree := (.branch false t89078 [(1,t89079),(6,t89080),(8,t89081)])
theorem t53521_ok : checkTreeNode 11 72 9 [1,0,4,3,8,5,0,6,0,2] [] [] t53521 = true := by
  dsimp only [t53521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89078_ok,t89079_ok,t89080_ok,t89081_ok]
  decide +kernel
def t53520 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t53520_ok : checkTreeNode 11 72 9 [1,8,4,3,0,5,0,6,0,2] [] [] t53520 = true := by
  decide +kernel
def t53519 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t53519_ok : checkTreeNode 11 72 9 [1,0,4,3,0,5,0,6,0,2] [8] [] t53519 = true := by
  decide +kernel
def t53518 : CertTree := (.branch false t89074 [(1,t89075),(4,t89076),(7,t89077)])
theorem t53518_ok : checkTreeNode 11 72 9 [1,0,4,3,0,5,6,0,8,2] [] [] t53518 = true := by
  dsimp only [t53518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89074_ok,t89075_ok,t89076_ok,t89077_ok]
  decide +kernel
def t53517 : CertTree := (.branch false t89070 [(1,t89071),(4,t89072),(8,t89073)])
theorem t53517_ok : checkTreeNode 11 72 9 [1,0,4,3,0,5,6,8,0,2] [] [] t53517 = true := by
  dsimp only [t53517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89070_ok,t89071_ok,t89072_ok,t89073_ok]
  decide +kernel
def t53516 : CertTree := (.conflictDup 3 5 5 7)
theorem t53516_ok : checkTreeNode 11 72 9 [1,0,4,3,8,5,6,0,0,2] [] [] t53516 = true := by
  decide +kernel
def t53515 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t53515_ok : checkTreeNode 11 72 9 [1,8,4,3,0,5,6,0,0,2] [] [] t53515 = true := by
  decide +kernel
def t53514 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53514_ok : checkTreeNode 11 72 9 [1,0,4,3,0,5,6,0,0,2] [8] [] t53514 = true := by
  decide +kernel
def t27440 : CertTree := (.advance 8 10 t53551)
theorem t27440_ok : checkTreeNode 11 72 8 [1,0,4,3,0,0,0,5,6,2] [] [] t27440 = true := by
  dsimp only [t27440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53551_ok]
  decide +kernel
def t27439 : CertTree := (.branch false t53546 [(1,t53547),(4,t53548),(5,t53549),(8,t53550)])
theorem t27439_ok : checkTreeNode 11 72 8 [1,0,4,3,0,0,6,5,0,2] [] [] t27439 = true := by
  dsimp only [t27439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53546_ok,t53547_ok,t53548_ok,t53549_ok,t53550_ok]
  decide +kernel
def t27438 : CertTree := (.branch false t53541 [(1,t53542),(4,t53543),(6,t53544),(8,t53545)])
theorem t27438_ok : checkTreeNode 11 72 8 [1,0,4,3,0,6,0,5,0,2] [] [] t27438 = true := by
  dsimp only [t27438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53541_ok,t53542_ok,t53543_ok,t53544_ok,t53545_ok]
  decide +kernel
def t27437 : CertTree := (.branch false t53536 [(1,t53537),(5,t53538),(6,t53539),(8,t53540)])
theorem t27437_ok : checkTreeNode 11 72 8 [1,0,4,3,6,0,0,5,0,2] [] [] t27437 = true := by
  dsimp only [t27437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53536_ok,t53537_ok,t53538_ok,t53539_ok,t53540_ok]
  decide +kernel
def t27436 : CertTree := (.advance 8 10 t53535)
theorem t27436_ok : checkTreeNode 11 72 8 [1,0,4,3,0,0,5,0,6,2] [] [] t27436 = true := by
  dsimp only [t27436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53535_ok]
  decide +kernel
def t27435 : CertTree := (.branch false t53530 [(1,t53531),(4,t53532),(5,t53533),(8,t53534)])
theorem t27435_ok : checkTreeNode 11 72 8 [1,0,4,3,0,0,5,6,0,2] [] [] t27435 = true := by
  dsimp only [t27435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53530_ok,t53531_ok,t53532_ok,t53533_ok,t53534_ok]
  decide +kernel
def t27434 : CertTree := (.branch false t53525 [(1,t53526),(4,t53527),(7,t53528),(8,t53529)])
theorem t27434_ok : checkTreeNode 11 72 8 [1,0,4,3,0,6,5,0,0,2] [] [] t27434 = true := by
  dsimp only [t27434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53525_ok,t53526_ok,t53527_ok,t53528_ok,t53529_ok]
  decide +kernel
def t27433 : CertTree := (.advance 8 10 t53524)
theorem t27433_ok : checkTreeNode 11 72 8 [1,0,4,3,0,5,0,0,6,2] [] [] t27433 = true := by
  dsimp only [t27433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53524_ok]
  decide +kernel
def t27432 : CertTree := (.branch false t53519 [(1,t53520),(4,t53521),(6,t53522),(8,t53523)])
theorem t27432_ok : checkTreeNode 11 72 8 [1,0,4,3,0,5,0,6,0,2] [] [] t27432 = true := by
  dsimp only [t27432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53519_ok,t53520_ok,t53521_ok,t53522_ok,t53523_ok]
  decide +kernel
def t27431 : CertTree := (.branch false t53514 [(1,t53515),(4,t53516),(7,t53517),(8,t53518)])
theorem t27431_ok : checkTreeNode 11 72 8 [1,0,4,3,0,5,6,0,0,2] [] [] t27431 = true := by
  dsimp only [t27431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53514_ok,t53515_ok,t53516_ok,t53517_ok,t53518_ok]
  decide +kernel
def t11298 : CertTree := (.advance 2 4 t27440)
theorem t11298_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,0,5,6,2] [] [] t11298 = true := by
  dsimp only [t11298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27440_ok]
  decide +kernel
def t11297 : CertTree := (.advance 2 4 t27439)
theorem t11297_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,6,5,0,2] [] [] t11297 = true := by
  dsimp only [t11297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27439_ok]
  decide +kernel
def t11296 : CertTree := (.advance 2 4 t27438)
theorem t11296_ok : checkTreeNode 11 72 7 [1,0,4,3,0,6,0,5,0,2] [] [] t11296 = true := by
  dsimp only [t11296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27438_ok]
  decide +kernel
def t11295 : CertTree := (.advance 2 4 t27437)
theorem t11295_ok : checkTreeNode 11 72 7 [1,0,4,3,6,0,0,5,0,2] [] [] t11295 = true := by
  dsimp only [t11295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27437_ok]
  decide +kernel
def t11294 : CertTree := (.conflictDup 0 2 2 4)
theorem t11294_ok : checkTreeNode 11 72 7 [1,6,4,3,0,0,0,5,0,2] [] [] t11294 = true := by
  decide +kernel
def t11293 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t11293_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,0,5,0,2] [6] [] t11293 = true := by
  decide +kernel
def t11292 : CertTree := (.advance 2 4 t27436)
theorem t11292_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,5,0,6,2] [] [] t11292 = true := by
  dsimp only [t11292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27436_ok]
  decide +kernel
def t11291 : CertTree := (.advance 2 4 t27435)
theorem t11291_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,5,6,0,2] [] [] t11291 = true := by
  dsimp only [t11291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27435_ok]
  decide +kernel
def t11290 : CertTree := (.advance 2 4 t27434)
theorem t11290_ok : checkTreeNode 11 72 7 [1,0,4,3,0,6,5,0,0,2] [] [] t11290 = true := by
  dsimp only [t11290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27434_ok]
  decide +kernel
def t11289 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t11289_ok : checkTreeNode 11 72 7 [1,0,4,3,6,0,5,0,0,2] [] [] t11289 = true := by
  decide +kernel
def t11288 : CertTree := (.conflictDup 0 2 2 4)
theorem t11288_ok : checkTreeNode 11 72 7 [1,6,4,3,0,0,5,0,0,2] [] [] t11288 = true := by
  decide +kernel
def t11287 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11287_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,5,0,0,2] [6] [] t11287 = true := by
  decide +kernel
def t11286 : CertTree := (.advance 2 4 t27433)
theorem t11286_ok : checkTreeNode 11 72 7 [1,0,4,3,0,5,0,0,6,2] [] [] t11286 = true := by
  dsimp only [t11286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27433_ok]
  decide +kernel
def t11285 : CertTree := (.advance 2 4 t27432)
theorem t11285_ok : checkTreeNode 11 72 7 [1,0,4,3,0,5,0,6,0,2] [] [] t11285 = true := by
  dsimp only [t11285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27432_ok]
  decide +kernel
def t11284 : CertTree := (.advance 2 4 t27431)
theorem t11284_ok : checkTreeNode 11 72 7 [1,0,4,3,0,5,6,0,0,2] [] [] t11284 = true := by
  dsimp only [t11284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27431_ok]
  decide +kernel
def t11283 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11283_ok : checkTreeNode 11 72 7 [1,0,4,3,6,5,0,0,0,2] [] [] t11283 = true := by
  decide +kernel
def t11282 : CertTree := (.conflictDup 0 2 2 4)
theorem t11282_ok : checkTreeNode 11 72 7 [1,6,4,3,0,5,0,0,0,2] [] [] t11282 = true := by
  decide +kernel
def t11281 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t11281_ok : checkTreeNode 11 72 7 [1,0,4,3,0,5,0,0,0,2] [6] [] t11281 = true := by
  decide +kernel
def t11280 : CertTree := (.conflictDup 3 5 8 10)
theorem t11280_ok : checkTreeNode 11 72 7 [1,0,4,3,5,0,0,0,6,2] [] [] t11280 = true := by
  decide +kernel
def t11279 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t11279_ok : checkTreeNode 11 72 7 [1,0,4,3,5,0,0,6,0,2] [] [] t11279 = true := by
  decide +kernel
def t11278 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t11278_ok : checkTreeNode 11 72 7 [1,0,4,3,5,0,6,0,0,2] [] [] t11278 = true := by
  decide +kernel
def t11277 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11277_ok : checkTreeNode 11 72 7 [1,0,4,3,5,6,0,0,0,2] [] [] t11277 = true := by
  decide +kernel
def t11276 : CertTree := (.conflictDup 0 2 2 4)
theorem t11276_ok : checkTreeNode 11 72 7 [1,6,4,3,5,0,0,0,0,2] [] [] t11276 = true := by
  decide +kernel
def t11275 : CertTree := (.dual 30 [(1,p 0x15555548314398818c3162882),(2,p 0xaaaaa2398a18c4122082),(2,p 0x5553cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t11275_ok : checkTreeNode 11 72 7 [1,0,4,3,5,0,0,0,0,2] [6] [] t11275 = true := by
  decide +kernel
def t3588 : CertTree := (.conflictDup 2 4 8 10)
theorem t3588_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,0,0,5,2] [] [] t3588 = true := by
  decide +kernel
def t3587 : CertTree := (.branch false t11293 [(1,t11294),(4,t11295),(5,t11296),(6,t11297),(8,t11298)])
theorem t3587_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,0,5,0,2] [] [] t3587 = true := by
  dsimp only [t3587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11293_ok,t11294_ok,t11295_ok,t11296_ok,t11297_ok,t11298_ok]
  decide +kernel
def t3586 : CertTree := (.branch false t11287 [(1,t11288),(4,t11289),(5,t11290),(7,t11291),(8,t11292)])
theorem t3586_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,5,0,0,2] [] [] t3586 = true := by
  dsimp only [t3586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11287_ok,t11288_ok,t11289_ok,t11290_ok,t11291_ok,t11292_ok]
  decide +kernel
def t3585 : CertTree := (.branch false t11281 [(1,t11282),(4,t11283),(6,t11284),(7,t11285),(8,t11286)])
theorem t3585_ok : checkTreeNode 11 72 6 [1,0,4,3,0,5,0,0,0,2] [] [] t3585 = true := by
  dsimp only [t3585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11281_ok,t11282_ok,t11283_ok,t11284_ok,t11285_ok,t11286_ok]
  decide +kernel
def t3584 : CertTree := (.branch false t11275 [(1,t11276),(5,t11277),(6,t11278),(7,t11279),(8,t11280)])
theorem t3584_ok : checkTreeNode 11 72 6 [1,0,4,3,5,0,0,0,0,2] [] [] t3584 = true := by
  dsimp only [t3584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11275_ok,t11276_ok,t11277_ok,t11278_ok,t11279_ok,t11280_ok]
  decide +kernel
def t3583 : CertTree := (.dual 1 [(1,p 0x9a279a294a)] [])
theorem t3583_ok : checkTreeNode 11 72 6 [1,5,4,3,0,0,0,0,0,2] [] [] t3583 = true := by
  decide +kernel
def t3582 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t3582_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,0,0,0,2] [5] [] t3582 = true := by
  decide +kernel
def t831 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa89e6962882),(2,p 0x54a4a0aa279a5922082),(2,p 0x54a4a079e69638e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t831_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,3,0,2] [4] [] t831 = true := by
  decide +kernel
def t823 : CertTree := (.dual 10002 [(1364,p 0x55529072279a5922082),(454,p 0x1521081e69238a1082),(455,p 0x14948d14a50a1082)] [])
theorem t823_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,3,0,0,2] [4] [] t823 = true := by
  decide +kernel
def t815 : CertTree := (.dual 10001 [(893,p 0x55554839879a5922082),(357,p 0x55544839879a48e1882),(357,p 0x5553c739869a48e1882),(179,p 0x5553c739869638e1882),(357,p 0x5513c739869238a1082),(178,p 0x29290e738b10840a1082)] [])
theorem t815_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,0,0,0,2] [4] [] t815 = true := by
  decide +kernel
def t807 : CertTree := (.dual 10000 [(833,p 0x5555511cc51a5922082),(834,p 0x55544f1cc51648e1882),(833,p 0x5513cd18c51638a1082)] [])
theorem t807_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,0,0,0,2] [4] [] t807 = true := by
  decide +kernel
def t801 : CertTree := (.branch false t3582 [(1,t3583),(4,t3584),(5,t3585),(6,t3586),(7,t3587),(8,t3588)])
theorem t801_ok : checkTreeNode 11 72 5 [1,0,4,3,0,0,0,0,0,2] [] [] t801 = true := by
  dsimp only [t801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3582_ok,t3583_ok,t3584_ok,t3585_ok,t3586_ok,t3587_ok,t3588_ok]
  decide +kernel
end Pure11L72
