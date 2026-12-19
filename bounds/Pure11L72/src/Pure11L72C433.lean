import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228680 : CertTree := (.conflictDup 3 7 7 10)
theorem t228680_ok : checkTreeNode 11 72 17 [1,10,3,6,15,2,5,16,8,4] [] [] t228680 = true := by
  decide +kernel
def t228679 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228679_ok : checkTreeNode 11 72 17 [1,10,3,6,15,2,5,0,8,4] [16] [] t228679 = true := by
  decide +kernel
def t226185 : CertTree := (.conflictDup 2 4 6 8)
theorem t226185_ok : checkTreeNode 11 72 16 [1,8,3,15,14,2,5,13,6,4] [] [] t226185 = true := by
  decide +kernel
def t226184 : CertTree := (.dual 1 [] [])
theorem t226184_ok : checkTreeNode 11 72 16 [1,8,3,0,14,2,5,13,6,4] [15] [] t226184 = true := by
  decide +kernel
def t226183 : CertTree := (.conflictDup 0 4 6 8)
theorem t226183_ok : checkTreeNode 11 72 16 [1,10,3,6,0,2,5,15,8,4] [] [] t226183 = true := by
  decide +kernel
def t226182 : CertTree := (.branch false t228679 [(7,t228680)])
theorem t226182_ok : checkTreeNode 11 72 16 [1,10,3,6,15,2,5,0,8,4] [] [] t226182 = true := by
  dsimp only [t226182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228679_ok,t228680_ok]
  decide +kernel
def t226181 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t226181_ok : checkTreeNode 11 72 16 [1,10,3,6,0,2,5,0,8,4] [15] [] t226181 = true := by
  decide +kernel
def t226180 : CertTree := (.conflictDup 2 5 7 10)
theorem t226180_ok : checkTreeNode 11 72 16 [1,8,3,15,5,2,14,13,6,4] [] [] t226180 = true := by
  decide +kernel
def t226179 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226179_ok : checkTreeNode 11 72 16 [1,8,3,0,5,2,14,13,6,4] [15] [] t226179 = true := by
  decide +kernel
def t221159 : CertTree := (.branch false t226184 [(3,t226185)])
theorem t221159_ok : checkTreeNode 11 72 15 [1,8,3,0,14,2,5,13,6,4] [] [] t221159 = true := by
  dsimp only [t221159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226184_ok,t226185_ok]
  decide +kernel
def t221158 : CertTree := (.conflictDup 0 4 5 9)
theorem t221158_ok : checkTreeNode 11 72 15 [1,8,3,14,0,2,5,13,6,4] [] [] t221158 = true := by
  decide +kernel
def t221157 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221157_ok : checkTreeNode 11 72 15 [1,8,3,0,0,2,5,13,6,4] [14] [] t221157 = true := by
  decide +kernel
def t221156 : CertTree := (.conflictDup 1 4 7 10)
theorem t221156_ok : checkTreeNode 11 72 15 [1,8,3,13,0,2,5,14,6,4] [] [] t221156 = true := by
  decide +kernel
def t221155 : CertTree := (.conflictDup 2 4 4 6)
theorem t221155_ok : checkTreeNode 11 72 15 [1,8,3,13,14,2,5,0,6,4] [] [] t221155 = true := by
  decide +kernel
def t221154 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221154_ok : checkTreeNode 11 72 15 [1,8,3,13,0,2,5,0,6,4] [14] [] t221154 = true := by
  decide +kernel
def t221153 : CertTree := (.branch false t226181 [(4,t226182),(7,t226183)])
theorem t221153_ok : checkTreeNode 11 72 15 [1,10,3,6,0,2,5,0,8,4] [] [] t221153 = true := by
  dsimp only [t221153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226181_ok,t226182_ok,t226183_ok]
  decide +kernel
def t221152 : CertTree := (.branch false t226179 [(3,t226180)])
theorem t221152_ok : checkTreeNode 11 72 15 [1,8,3,0,5,2,14,13,6,4] [] [] t221152 = true := by
  dsimp only [t221152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226179_ok,t226180_ok]
  decide +kernel
def t221151 : CertTree := (.conflictDup 3 5 7 9)
theorem t221151_ok : checkTreeNode 11 72 15 [1,8,3,14,5,2,0,13,6,4] [] [] t221151 = true := by
  decide +kernel
def t221150 : CertTree := (.dual 1 [] [])
theorem t221150_ok : checkTreeNode 11 72 15 [1,8,3,0,5,2,0,13,6,4] [14] [] t221150 = true := by
  decide +kernel
def t209542 : CertTree := (.branch false t221157 [(3,t221158),(4,t221159)])
theorem t209542_ok : checkTreeNode 11 72 14 [1,8,3,0,0,2,5,13,6,4] [] [] t209542 = true := by
  dsimp only [t209542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221157_ok,t221158_ok,t221159_ok]
  decide +kernel
def t209541 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t209541_ok : checkTreeNode 11 72 14 [1,8,3,0,13,2,5,0,6,4] [] [] t209541 = true := by
  decide +kernel
def t209540 : CertTree := (.branch false t221154 [(4,t221155),(7,t221156)])
theorem t209540_ok : checkTreeNode 11 72 14 [1,8,3,13,0,2,5,0,6,4] [] [] t209540 = true := by
  dsimp only [t209540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221154_ok,t221155_ok,t221156_ok]
  decide +kernel
def t209539 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t209539_ok : checkTreeNode 11 72 14 [1,8,3,0,0,2,5,0,6,4] [13] [] t209539 = true := by
  decide +kernel
def t209538 : CertTree := (.advance 0 3 t221153)
theorem t209538_ok : checkTreeNode 11 72 14 [1,10,3,6,0,2,5,0,8,4] [] [] t209538 = true := by
  dsimp only [t209538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221153_ok]
  decide +kernel
def t209537 : CertTree := (.branch false t221150 [(3,t221151),(6,t221152)])
theorem t209537_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,0,13,6,4] [] [] t209537 = true := by
  dsimp only [t209537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221150_ok,t221151_ok,t221152_ok]
  decide +kernel
def t209536 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t209536_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,13,0,6,4] [] [] t209536 = true := by
  decide +kernel
def t209535 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t209535_ok : checkTreeNode 11 72 14 [1,8,3,13,5,2,0,0,6,4] [] [] t209535 = true := by
  decide +kernel
def t209534 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t209534_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,0,0,6,4] [13] [] t209534 = true := by
  decide +kernel
def t209533 : CertTree := (.conflictDup 4 7 7 10)
theorem t209533_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,13,6,10,4] [] [] t209533 = true := by
  decide +kernel
def t209532 : CertTree := (.conflictDup 3 6 7 10)
theorem t209532_ok : checkTreeNode 11 72 14 [1,8,3,13,5,2,0,6,10,4] [] [] t209532 = true := by
  decide +kernel
def t209531 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t209531_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,0,6,10,4] [13] [] t209531 = true := by
  decide +kernel
def t209530 : CertTree := (.conflictDup 1 4 7 9)
theorem t209530_ok : checkTreeNode 11 72 14 [1,11,3,5,0,2,7,13,6,4] [] [] t209530 = true := by
  decide +kernel
def t209529 : CertTree := (.conflictDup 0 3 4 6)
theorem t209529_ok : checkTreeNode 11 72 14 [1,11,3,5,13,2,7,0,6,4] [] [] t209529 = true := by
  decide +kernel
def t209528 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209528_ok : checkTreeNode 11 72 14 [1,11,3,5,0,2,7,0,6,4] [13] [] t209528 = true := by
  decide +kernel
def t209527 : CertTree := (.conflictDup 5 7 8 10)
theorem t209527_ok : checkTreeNode 11 72 14 [1,5,3,0,10,2,13,7,11,4] [] [] t209527 = true := by
  decide +kernel
def t209526 : CertTree := (.conflictDup 0 4 7 10)
theorem t209526_ok : checkTreeNode 11 72 14 [1,5,3,13,10,2,0,7,11,4] [] [] t209526 = true := by
  decide +kernel
def t209525 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t209525_ok : checkTreeNode 11 72 14 [1,5,3,0,10,2,0,7,11,4] [13] [] t209525 = true := by
  decide +kernel
def t187157 : CertTree := (.branch false t209539 [(3,t209540),(4,t209541),(7,t209542)])
theorem t187157_ok : checkTreeNode 11 72 13 [1,8,3,0,0,2,5,0,6,4] [] [] t187157 = true := by
  dsimp only [t187157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209539_ok,t209540_ok,t209541_ok,t209542_ok]
  decide +kernel
def t187156 : CertTree := (.advance 1 3 t209538)
theorem t187156_ok : checkTreeNode 11 72 13 [1,10,3,6,0,2,5,0,8,4] [] [] t187156 = true := by
  dsimp only [t187156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209538_ok]
  decide +kernel
def t187155 : CertTree := (.branch false t209534 [(3,t209535),(6,t209536),(7,t209537)])
theorem t187155_ok : checkTreeNode 11 72 13 [1,8,3,0,5,2,0,0,6,4] [] [] t187155 = true := by
  dsimp only [t187155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209534_ok,t209535_ok,t209536_ok,t209537_ok]
  decide +kernel
def t187154 : CertTree := (.branch false t209531 [(3,t209532),(6,t209533)])
theorem t187154_ok : checkTreeNode 11 72 13 [1,8,3,0,5,2,0,6,10,4] [] [] t187154 = true := by
  dsimp only [t187154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209531_ok,t209532_ok,t209533_ok]
  decide +kernel
def t187153 : CertTree := (.conflictDup 4 7 7 10)
theorem t187153_ok : checkTreeNode 11 72 13 [1,0,3,5,12,2,7,11,6,4] [] [] t187153 = true := by
  decide +kernel
def t187152 : CertTree := (.conflictDup 0 4 7 10)
theorem t187152_ok : checkTreeNode 11 72 13 [1,12,3,5,0,2,7,11,6,4] [] [] t187152 = true := by
  decide +kernel
def t187151 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t187151_ok : checkTreeNode 11 72 13 [1,0,3,5,0,2,7,11,6,4] [12] [] t187151 = true := by
  decide +kernel
def t187150 : CertTree := (.branch false t209528 [(4,t209529),(7,t209530)])
theorem t187150_ok : checkTreeNode 11 72 13 [1,11,3,5,0,2,7,0,6,4] [] [] t187150 = true := by
  dsimp only [t187150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209528_ok,t209529_ok,t209530_ok]
  decide +kernel
def t187149 : CertTree := (.conflictDup 5 7 8 10)
theorem t187149_ok : checkTreeNode 11 72 13 [1,5,3,0,11,2,12,7,10,4] [] [] t187149 = true := by
  decide +kernel
def t187148 : CertTree := (.conflictDup 0 4 7 10)
theorem t187148_ok : checkTreeNode 11 72 13 [1,5,3,12,11,2,0,7,10,4] [] [] t187148 = true := by
  decide +kernel
def t187147 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t187147_ok : checkTreeNode 11 72 13 [1,5,3,0,11,2,0,7,10,4] [12] [] t187147 = true := by
  decide +kernel
def t187146 : CertTree := (.branch false t209525 [(3,t209526),(6,t209527)])
theorem t187146_ok : checkTreeNode 11 72 13 [1,5,3,0,10,2,0,7,11,4] [] [] t187146 = true := by
  dsimp only [t187146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209525_ok,t209526_ok,t209527_ok]
  decide +kernel
def t156113 : CertTree := (.advance 0 3 t187157)
theorem t156113_ok : checkTreeNode 11 72 12 [1,8,3,0,0,2,5,0,6,4] [] [] t156113 = true := by
  dsimp only [t156113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187157_ok]
  decide +kernel
def t156112 : CertTree := (.advance 8 10 t187156)
theorem t156112_ok : checkTreeNode 11 72 12 [1,10,3,6,0,2,5,0,8,4] [] [] t156112 = true := by
  dsimp only [t156112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187156_ok]
  decide +kernel
def t156111 : CertTree := (.advance 0 3 t187155)
theorem t156111_ok : checkTreeNode 11 72 12 [1,8,3,0,5,2,0,0,6,4] [] [] t156111 = true := by
  dsimp only [t156111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187155_ok]
  decide +kernel
def t156110 : CertTree := (.advance 0 3 t187154)
theorem t156110_ok : checkTreeNode 11 72 12 [1,8,3,0,5,2,0,6,10,4] [] [] t156110 = true := by
  dsimp only [t156110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187154_ok]
  decide +kernel
def t156109 : CertTree := (.branch false t187151 [(1,t187152),(4,t187153)])
theorem t156109_ok : checkTreeNode 11 72 12 [1,0,3,5,0,2,7,11,6,4] [] [] t156109 = true := by
  dsimp only [t156109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187151_ok,t187152_ok,t187153_ok]
  decide +kernel
def t156108 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t156108_ok : checkTreeNode 11 72 12 [1,0,3,5,11,2,7,0,6,4] [] [] t156108 = true := by
  decide +kernel
def t156107 : CertTree := (.advance 0 2 t187150)
theorem t156107_ok : checkTreeNode 11 72 12 [1,11,3,5,0,2,7,0,6,4] [] [] t156107 = true := by
  dsimp only [t156107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187150_ok]
  decide +kernel
def t156106 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156106_ok : checkTreeNode 11 72 12 [1,0,3,5,0,2,7,0,6,4] [11] [] t156106 = true := by
  decide +kernel
def t156105 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t156105_ok : checkTreeNode 11 72 12 [1,5,3,0,0,2,11,7,10,4] [] [] t156105 = true := by
  decide +kernel
def t156104 : CertTree := (.branch false t187147 [(3,t187148),(6,t187149)])
theorem t156104_ok : checkTreeNode 11 72 12 [1,5,3,0,11,2,0,7,10,4] [] [] t156104 = true := by
  dsimp only [t156104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187147_ok,t187148_ok,t187149_ok]
  decide +kernel
def t156103 : CertTree := (.conflictDup 2 4 8 10)
theorem t156103_ok : checkTreeNode 11 72 12 [1,5,3,11,0,2,0,7,10,4] [] [] t156103 = true := by
  decide +kernel
def t156102 : CertTree := (.dual 10000 [(294,p 0x151ce61e58a41852082102),(1471,p 0x88e730f2c420c2104),(588,p 0x78e730d24420c2104),(294,p 0x1ce7162108),(882,p 0x739c294a)] [])
theorem t156102_ok : checkTreeNode 11 72 12 [1,5,3,0,0,2,0,7,10,4] [11] [] t156102 = true := by
  decide +kernel
def t156101 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t156101_ok : checkTreeNode 11 72 12 [1,5,3,0,0,2,10,7,11,4] [] [] t156101 = true := by
  decide +kernel
def t156100 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t156100_ok : checkTreeNode 11 72 12 [1,5,3,0,11,2,10,7,0,4] [] [] t156100 = true := by
  decide +kernel
def t156099 : CertTree := (.conflictDup 1 4 5 8)
theorem t156099_ok : checkTreeNode 11 72 12 [1,5,3,11,0,2,10,7,0,4] [] [] t156099 = true := by
  decide +kernel
def t156098 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t156098_ok : checkTreeNode 11 72 12 [1,5,3,0,0,2,10,7,0,4] [11] [] t156098 = true := by
  decide +kernel
def t156097 : CertTree := (.advance 4 6 t187146)
theorem t156097_ok : checkTreeNode 11 72 12 [1,5,3,0,10,2,0,7,11,4] [] [] t156097 = true := by
  dsimp only [t156097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187146_ok]
  decide +kernel
def t156096 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t156096_ok : checkTreeNode 11 72 12 [1,5,3,0,10,2,11,7,0,4] [] [] t156096 = true := by
  decide +kernel
def t156095 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(3333,p 0x4a52)] [])
theorem t156095_ok : checkTreeNode 11 72 12 [1,5,3,11,10,2,0,7,0,4] [] [] t156095 = true := by
  decide +kernel
def t156094 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t156094_ok : checkTreeNode 11 72 12 [1,5,3,0,10,2,0,7,0,4] [11] [] t156094 = true := by
  decide +kernel
def t156093 : CertTree := (.conflictDup 1 4 7 9)
theorem t156093_ok : checkTreeNode 11 72 12 [1,5,3,10,0,2,0,7,11,4] [] [] t156093 = true := by
  decide +kernel
def t156092 : CertTree := (.conflictDup 1 4 6 8)
theorem t156092_ok : checkTreeNode 11 72 12 [1,5,3,10,0,2,11,7,0,4] [] [] t156092 = true := by
  decide +kernel
def t156091 : CertTree := (.conflictDup 2 4 4 6)
theorem t156091_ok : checkTreeNode 11 72 12 [1,5,3,10,11,2,0,7,0,4] [] [] t156091 = true := by
  decide +kernel
def t156090 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t156090_ok : checkTreeNode 11 72 12 [1,5,3,10,0,2,0,7,0,4] [11] [] t156090 = true := by
  decide +kernel
def t118873 : CertTree := (.advance 1 3 t156113)
theorem t118873_ok : checkTreeNode 11 72 11 [1,8,3,0,0,2,5,0,6,4] [] [] t118873 = true := by
  dsimp only [t118873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156113_ok]
  decide +kernel
def t118872 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t118872_ok : checkTreeNode 11 72 11 [1,0,3,6,0,2,5,10,8,4] [] [] t118872 = true := by
  decide +kernel
def t118871 : CertTree := (.conflictDup 4 6 8 10)
theorem t118871_ok : checkTreeNode 11 72 11 [1,0,3,6,10,2,5,0,8,4] [] [] t118871 = true := by
  decide +kernel
def t118870 : CertTree := (.advance 0 2 t156112)
theorem t118870_ok : checkTreeNode 11 72 11 [1,10,3,6,0,2,5,0,8,4] [] [] t118870 = true := by
  dsimp only [t118870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156112_ok]
  decide +kernel
def t118869 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t118869_ok : checkTreeNode 11 72 11 [1,0,3,6,0,2,5,0,8,4] [10] [] t118869 = true := by
  decide +kernel
def t118868 : CertTree := (.advance 1 3 t156111)
theorem t118868_ok : checkTreeNode 11 72 11 [1,8,3,0,5,2,0,0,6,4] [] [] t118868 = true := by
  dsimp only [t118868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156111_ok]
  decide +kernel
def t118867 : CertTree := (.advance 1 3 t156110)
theorem t118867_ok : checkTreeNode 11 72 11 [1,8,3,0,5,2,0,6,10,4] [] [] t118867 = true := by
  dsimp only [t118867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156110_ok]
  decide +kernel
def t118866 : CertTree := (.conflictDup 0 3 5 7)
theorem t118866_ok : checkTreeNode 11 72 11 [1,8,3,0,5,2,10,6,0,4] [] [] t118866 = true := by
  decide +kernel
def t118865 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t118865_ok : checkTreeNode 11 72 11 [1,8,3,10,5,2,0,6,0,4] [] [] t118865 = true := by
  decide +kernel
def t118864 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118864_ok : checkTreeNode 11 72 11 [1,8,3,0,5,2,0,6,0,4] [10] [] t118864 = true := by
  decide +kernel
def t118863 : CertTree := (.branch false t156106 [(1,t156107),(4,t156108),(7,t156109)])
theorem t118863_ok : checkTreeNode 11 72 11 [1,0,3,5,0,2,7,0,6,4] [] [] t118863 = true := by
  dsimp only [t118863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156106_ok,t156107_ok,t156108_ok,t156109_ok]
  decide +kernel
def t118862 : CertTree := (.branch false t156102 [(3,t156103),(4,t156104),(6,t156105)])
theorem t118862_ok : checkTreeNode 11 72 11 [1,5,3,0,0,2,0,7,10,4] [] [] t118862 = true := by
  dsimp only [t118862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156102_ok,t156103_ok,t156104_ok,t156105_ok]
  decide +kernel
def t118861 : CertTree := (.branch false t156098 [(3,t156099),(4,t156100),(8,t156101)])
theorem t118861_ok : checkTreeNode 11 72 11 [1,5,3,0,0,2,10,7,0,4] [] [] t118861 = true := by
  dsimp only [t118861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156098_ok,t156099_ok,t156100_ok,t156101_ok]
  decide +kernel
def t118860 : CertTree := (.branch false t156094 [(3,t156095),(6,t156096),(8,t156097)])
theorem t118860_ok : checkTreeNode 11 72 11 [1,5,3,0,10,2,0,7,0,4] [] [] t118860 = true := by
  dsimp only [t118860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156094_ok,t156095_ok,t156096_ok,t156097_ok]
  decide +kernel
def t118859 : CertTree := (.branch false t156090 [(4,t156091),(6,t156092),(8,t156093)])
theorem t118859_ok : checkTreeNode 11 72 11 [1,5,3,10,0,2,0,7,0,4] [] [] t118859 = true := by
  dsimp only [t118859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156090_ok,t156091_ok,t156092_ok,t156093_ok]
  decide +kernel
def t118858 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t118858_ok : checkTreeNode 11 72 11 [1,5,3,0,0,2,0,7,0,4] [10] [] t118858 = true := by
  decide +kernel
def t80342 : CertTree := (.conflictDup 5 7 8 10)
theorem t80342_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,9,5,7,4] [] [] t80342 = true := by
  decide +kernel
def t80341 : CertTree := (.conflictDup 2 4 7 9)
theorem t80341_ok : checkTreeNode 11 72 10 [1,0,3,9,6,2,0,5,7,4] [] [] t80341 = true := by
  decide +kernel
def t80340 : CertTree := (.conflictDup 1 3 7 9)
theorem t80340_ok : checkTreeNode 11 72 10 [1,9,3,0,6,2,0,5,7,4] [] [] t80340 = true := by
  decide +kernel
def t80339 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80339_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,0,5,7,4] [9] [] t80339 = true := by
  decide +kernel
def t80338 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t80338_ok : checkTreeNode 11 72 10 [1,0,3,8,0,2,5,9,6,4] [] [] t80338 = true := by
  decide +kernel
def t80337 : CertTree := (.conflictDup 2 4 4 6)
theorem t80337_ok : checkTreeNode 11 72 10 [1,0,3,8,9,2,5,0,6,4] [] [] t80337 = true := by
  decide +kernel
def t80336 : CertTree := (.conflictDup 0 2 8 10)
theorem t80336_ok : checkTreeNode 11 72 10 [1,9,3,8,0,2,5,0,6,4] [] [] t80336 = true := by
  decide +kernel
def t80335 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80335_ok : checkTreeNode 11 72 10 [1,0,3,8,0,2,5,0,6,4] [9] [] t80335 = true := by
  decide +kernel
def t80334 : CertTree := (.advance 8 10 t118873)
theorem t80334_ok : checkTreeNode 11 72 10 [1,8,3,0,0,2,5,0,6,4] [] [] t80334 = true := by
  dsimp only [t80334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118873_ok]
  decide +kernel
def t80333 : CertTree := (.conflictDup 4 7 8 10)
theorem t80333_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,5,0,9,4] [] [] t80333 = true := by
  decide +kernel
def t80332 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t80332_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,5,9,0,4] [] [] t80332 = true := by
  decide +kernel
def t80331 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t80331_ok : checkTreeNode 11 72 10 [1,0,3,9,6,2,5,0,0,4] [] [] t80331 = true := by
  decide +kernel
def t80330 : CertTree := (.conflictDup 0 3 4 7)
theorem t80330_ok : checkTreeNode 11 72 10 [1,9,3,0,6,2,5,0,0,4] [] [] t80330 = true := by
  decide +kernel
def t80329 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t80329_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,5,0,0,4] [9] [] t80329 = true := by
  decide +kernel
def t80328 : CertTree := (.branch false t118869 [(1,t118870),(4,t118871),(7,t118872)])
theorem t80328_ok : checkTreeNode 11 72 10 [1,0,3,6,0,2,5,0,8,4] [] [] t80328 = true := by
  dsimp only [t80328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118869_ok,t118870_ok,t118871_ok,t118872_ok]
  decide +kernel
def t80327 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t80327_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,9,8,6,4] [] [] t80327 = true := by
  decide +kernel
def t80326 : CertTree := (.conflictDup 3 5 7 9)
theorem t80326_ok : checkTreeNode 11 72 10 [1,0,3,9,5,2,0,8,6,4] [] [] t80326 = true := by
  decide +kernel
def t80325 : CertTree := (.conflictDup 0 2 8 10)
theorem t80325_ok : checkTreeNode 11 72 10 [1,9,3,0,5,2,0,8,6,4] [] [] t80325 = true := by
  decide +kernel
def t80324 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80324_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,0,8,6,4] [9] [] t80324 = true := by
  decide +kernel
def t80323 : CertTree := (.advance 8 10 t118868)
theorem t80323_ok : checkTreeNode 11 72 10 [1,8,3,0,5,2,0,0,6,4] [] [] t80323 = true := by
  dsimp only [t80323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118868_ok]
  decide +kernel
def t80322 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t80322_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,9,6,8,4] [] [] t80322 = true := by
  decide +kernel
def t80321 : CertTree := (.conflictDup 2 4 8 10)
theorem t80321_ok : checkTreeNode 11 72 10 [1,0,3,9,5,2,0,6,8,4] [] [] t80321 = true := by
  decide +kernel
def t80320 : CertTree := (.conflictDup 1 3 8 10)
theorem t80320_ok : checkTreeNode 11 72 10 [1,9,3,0,5,2,0,6,8,4] [] [] t80320 = true := by
  decide +kernel
def t80319 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80319_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,0,6,8,4] [9] [] t80319 = true := by
  decide +kernel
def t80318 : CertTree := (.branch false t118864 [(3,t118865),(6,t118866),(8,t118867)])
theorem t80318_ok : checkTreeNode 11 72 10 [1,8,3,0,5,2,0,6,0,4] [] [] t80318 = true := by
  dsimp only [t80318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118864_ok,t118865_ok,t118866_ok,t118867_ok]
  decide +kernel
def t80317 : CertTree := (.conflictDup 4 7 8 10)
theorem t80317_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,6,0,9,4] [] [] t80317 = true := by
  decide +kernel
def t80316 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t80316_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,6,9,0,4] [] [] t80316 = true := by
  decide +kernel
def t80315 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t80315_ok : checkTreeNode 11 72 10 [1,0,3,9,5,2,6,0,0,4] [] [] t80315 = true := by
  decide +kernel
def t80314 : CertTree := (.conflictDup 0 3 4 7)
theorem t80314_ok : checkTreeNode 11 72 10 [1,9,3,0,5,2,6,0,0,4] [] [] t80314 = true := by
  decide +kernel
def t80313 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t80313_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,6,0,0,4] [9] [] t80313 = true := by
  decide +kernel
def t80312 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t80312_ok : checkTreeNode 11 72 10 [1,0,3,5,0,2,9,7,6,4] [] [] t80312 = true := by
  decide +kernel
def t80311 : CertTree := (.conflictDup 2 5 7 10)
theorem t80311_ok : checkTreeNode 11 72 10 [1,0,3,5,9,2,0,7,6,4] [] [] t80311 = true := by
  decide +kernel
def t80310 : CertTree := (.conflictDup 0 2 8 10)
theorem t80310_ok : checkTreeNode 11 72 10 [1,9,3,5,0,2,0,7,6,4] [] [] t80310 = true := by
  decide +kernel
def t80309 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t80309_ok : checkTreeNode 11 72 10 [1,0,3,5,0,2,0,7,6,4] [9] [] t80309 = true := by
  decide +kernel
def t80308 : CertTree := (.advance 8 10 t118863)
theorem t80308_ok : checkTreeNode 11 72 10 [1,0,3,5,0,2,7,0,6,4] [] [] t80308 = true := by
  dsimp only [t80308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118863_ok]
  decide +kernel
def t80307 : CertTree := (.conflictDup 5 7 8 10)
theorem t80307_ok : checkTreeNode 11 72 10 [1,0,3,5,0,2,9,6,7,4] [] [] t80307 = true := by
  decide +kernel
def t80306 : CertTree := (.conflictDup 4 6 8 10)
theorem t80306_ok : checkTreeNode 11 72 10 [1,0,3,5,9,2,0,6,7,4] [] [] t80306 = true := by
  decide +kernel
def t80305 : CertTree := (.conflictDup 1 4 7 10)
theorem t80305_ok : checkTreeNode 11 72 10 [1,9,3,5,0,2,0,6,7,4] [] [] t80305 = true := by
  decide +kernel
def t80304 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t80304_ok : checkTreeNode 11 72 10 [1,0,3,5,0,2,0,6,7,4] [9] [] t80304 = true := by
  decide +kernel
def t80303 : CertTree := (.branch false t118858 [(3,t118859),(4,t118860),(6,t118861),(8,t118862)])
theorem t80303_ok : checkTreeNode 11 72 10 [1,5,3,0,0,2,0,7,0,4] [] [] t80303 = true := by
  dsimp only [t80303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118858_ok,t118859_ok,t118860_ok,t118861_ok,t118862_ok]
  decide +kernel
def t46683 : CertTree := (.conflictDup 5 7 8 10)
theorem t46683_ok : checkTreeNode 11 72 9 [1,0,3,0,7,2,8,5,6,4] [] [] t46683 = true := by
  decide +kernel
def t46682 : CertTree := (.conflictDup 3 5 7 10)
theorem t46682_ok : checkTreeNode 11 72 9 [1,0,3,8,7,2,0,5,6,4] [] [] t46682 = true := by
  decide +kernel
def t46681 : CertTree := (.conflictDup 1 3 7 9)
theorem t46681_ok : checkTreeNode 11 72 9 [1,8,3,0,7,2,0,5,6,4] [] [] t46681 = true := by
  decide +kernel
def t46680 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46680_ok : checkTreeNode 11 72 9 [1,0,3,0,7,2,0,5,6,4] [8] [] t46680 = true := by
  decide +kernel
def t46679 : CertTree := (.branch false t80339 [(1,t80340),(3,t80341),(6,t80342)])
theorem t46679_ok : checkTreeNode 11 72 9 [1,0,3,0,6,2,0,5,7,4] [] [] t46679 = true := by
  dsimp only [t46679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80339_ok,t80340_ok,t80341_ok,t80342_ok]
  decide +kernel
def t46678 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t46678_ok : checkTreeNode 11 72 9 [1,0,3,6,0,2,8,5,7,4] [] [] t46678 = true := by
  decide +kernel
def t46677 : CertTree := (.conflictDup 3 6 7 10)
theorem t46677_ok : checkTreeNode 11 72 9 [1,0,3,6,8,2,0,5,7,4] [] [] t46677 = true := by
  decide +kernel
def t46676 : CertTree := (.conflictDup 1 3 8 10)
theorem t46676_ok : checkTreeNode 11 72 9 [1,8,3,6,0,2,0,5,7,4] [] [] t46676 = true := by
  decide +kernel
def t46675 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t46675_ok : checkTreeNode 11 72 9 [1,0,3,6,0,2,0,5,7,4] [8] [] t46675 = true := by
  decide +kernel
def t46674 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t46674_ok : checkTreeNode 11 72 9 [1,6,3,0,0,2,0,5,8,4] [] [] t46674 = true := by
  decide +kernel
def t46673 : CertTree := (.conflictDup 0 3 5 7)
theorem t46673_ok : checkTreeNode 11 72 9 [1,6,3,0,0,2,8,5,0,4] [] [] t46673 = true := by
  decide +kernel
def t46672 : CertTree := (.conflictDup 0 3 4 6)
theorem t46672_ok : checkTreeNode 11 72 9 [1,6,3,0,8,2,0,5,0,4] [] [] t46672 = true := by
  decide +kernel
def t46671 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0x2a5250448398314a)] [])
theorem t46671_ok : checkTreeNode 11 72 9 [1,6,3,8,0,2,0,5,0,4] [] [] t46671 = true := by
  decide +kernel
def t46670 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t46670_ok : checkTreeNode 11 72 9 [1,6,3,0,0,2,0,5,0,4] [8] [] t46670 = true := by
  decide +kernel
def t46669 : CertTree := (.dual 10 [(1,p 0x3cd1883122082),(1,p 0x3c910830e1882)] [])
theorem t46669_ok : checkTreeNode 11 72 9 [1,0,3,0,0,2,5,8,6,4] [] [] t46669 = true := by
  decide +kernel
def t46668 : CertTree := (.conflictDup 4 6 8 10)
theorem t46668_ok : checkTreeNode 11 72 9 [1,0,3,0,8,2,5,0,6,4] [] [] t46668 = true := by
  decide +kernel
def t46667 : CertTree := (.branch false t80335 [(1,t80336),(4,t80337),(7,t80338)])
theorem t46667_ok : checkTreeNode 11 72 9 [1,0,3,8,0,2,5,0,6,4] [] [] t46667 = true := by
  dsimp only [t46667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80335_ok,t80336_ok,t80337_ok,t80338_ok]
  decide +kernel
def t46666 : CertTree := (.advance 0 2 t80334)
theorem t46666_ok : checkTreeNode 11 72 9 [1,8,3,0,0,2,5,0,6,4] [] [] t46666 = true := by
  dsimp only [t46666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80334_ok]
  decide +kernel
def t46665 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t46665_ok : checkTreeNode 11 72 9 [1,0,3,0,0,2,5,0,6,4] [8] [] t46665 = true := by
  decide +kernel
def t46664 : CertTree := (.branch false t80329 [(1,t80330),(3,t80331),(7,t80332),(8,t80333)])
theorem t46664_ok : checkTreeNode 11 72 9 [1,0,3,0,6,2,5,0,0,4] [] [] t46664 = true := by
  dsimp only [t46664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80329_ok,t80330_ok,t80331_ok,t80332_ok,t80333_ok]
  decide +kernel
def t46663 : CertTree := (.advance 2 4 t80328)
theorem t46663_ok : checkTreeNode 11 72 9 [1,0,3,6,0,2,5,0,8,4] [] [] t46663 = true := by
  dsimp only [t46663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80328_ok]
  decide +kernel
def t46662 : CertTree := (.dual 10002 [(1167,p 0x54a4a0524e25261e314818a3122082),(166,p 0x2a525025271e314818a3122082),(334,p 0x2a4a5018a5122082)] [])
theorem t46662_ok : checkTreeNode 11 72 9 [1,0,3,6,0,2,5,8,0,4] [] [] t46662 = true := by
  decide +kernel
def t46661 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t46661_ok : checkTreeNode 11 72 9 [1,0,3,6,8,2,5,0,0,4] [] [] t46661 = true := by
  decide +kernel
def t46660 : CertTree := (.conflictDup 0 2 2 4)
theorem t46660_ok : checkTreeNode 11 72 9 [1,8,3,6,0,2,5,0,0,4] [] [] t46660 = true := by
  decide +kernel
def t46659 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t46659_ok : checkTreeNode 11 72 9 [1,0,3,6,0,2,5,0,0,4] [8] [] t46659 = true := by
  decide +kernel
def t46658 : CertTree := (.branch false t80324 [(1,t80325),(3,t80326),(6,t80327)])
theorem t46658_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,8,6,4] [] [] t46658 = true := by
  dsimp only [t46658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80324_ok,t80325_ok,t80326_ok,t80327_ok]
  decide +kernel
def t46657 : CertTree := (.conflictDup 5 7 8 10)
theorem t46657_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,8,0,6,4] [] [] t46657 = true := by
  decide +kernel
def t46656 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t46656_ok : checkTreeNode 11 72 9 [1,0,3,8,5,2,0,0,6,4] [] [] t46656 = true := by
  decide +kernel
def t46655 : CertTree := (.advance 0 2 t80323)
theorem t46655_ok : checkTreeNode 11 72 9 [1,8,3,0,5,2,0,0,6,4] [] [] t46655 = true := by
  dsimp only [t46655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80323_ok]
  decide +kernel
def t46654 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46654_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,0,6,4] [8] [] t46654 = true := by
  decide +kernel
def t46653 : CertTree := (.branch false t80319 [(1,t80320),(3,t80321),(6,t80322)])
theorem t46653_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,6,8,4] [] [] t46653 = true := by
  dsimp only [t46653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80319_ok,t80320_ok,t80321_ok,t80322_ok]
  decide +kernel
def t46652 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t46652_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,8,6,0,4] [] [] t46652 = true := by
  decide +kernel
def t46651 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t46651_ok : checkTreeNode 11 72 9 [1,0,3,8,5,2,0,6,0,4] [] [] t46651 = true := by
  decide +kernel
def t46650 : CertTree := (.advance 0 2 t80318)
theorem t46650_ok : checkTreeNode 11 72 9 [1,8,3,0,5,2,0,6,0,4] [] [] t46650 = true := by
  dsimp only [t46650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80318_ok]
  decide +kernel
def t46649 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t46649_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,6,0,4] [8] [] t46649 = true := by
  decide +kernel
def t46648 : CertTree := (.branch false t80313 [(1,t80314),(3,t80315),(7,t80316),(8,t80317)])
theorem t46648_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,6,0,0,4] [] [] t46648 = true := by
  dsimp only [t46648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80313_ok,t80314_ok,t80315_ok,t80316_ok,t80317_ok]
  decide +kernel
def t46647 : CertTree := (.branch false t80309 [(1,t80310),(4,t80311),(6,t80312)])
theorem t46647_ok : checkTreeNode 11 72 9 [1,0,3,5,0,2,0,7,6,4] [] [] t46647 = true := by
  dsimp only [t46647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80309_ok,t80310_ok,t80311_ok,t80312_ok]
  decide +kernel
def t46646 : CertTree := (.advance 5 7 t80308)
theorem t46646_ok : checkTreeNode 11 72 9 [1,0,3,5,0,2,7,0,6,4] [] [] t46646 = true := by
  dsimp only [t46646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80308_ok]
  decide +kernel
def t46645 : CertTree := (.branch false t80304 [(1,t80305),(4,t80306),(6,t80307)])
theorem t46645_ok : checkTreeNode 11 72 9 [1,0,3,5,0,2,0,6,7,4] [] [] t46645 = true := by
  dsimp only [t46645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80304_ok,t80305_ok,t80306_ok,t80307_ok]
  decide +kernel
def t46644 : CertTree := (.advance 0 3 t80303)
theorem t46644_ok : checkTreeNode 11 72 9 [1,5,3,0,0,2,0,7,0,4] [] [] t46644 = true := by
  dsimp only [t46644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80303_ok]
  decide +kernel
def t23271 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t23271_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,7,5,6,4] [] [] t23271 = true := by
  decide +kernel
def t23270 : CertTree := (.branch false t46680 [(1,t46681),(3,t46682),(6,t46683)])
theorem t23270_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,0,5,6,4] [] [] t23270 = true := by
  dsimp only [t23270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46680_ok,t46681_ok,t46682_ok,t46683_ok]
  decide +kernel
def t23269 : CertTree := (.conflictDup 2 4 8 10)
theorem t23269_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,0,5,6,4] [] [] t23269 = true := by
  decide +kernel
def t23268 : CertTree := (.conflictDup 1 3 8 10)
theorem t23268_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,0,5,6,4] [] [] t23268 = true := by
  decide +kernel
def t23267 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23267_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,0,5,6,4] [7] [] t23267 = true := by
  decide +kernel
def t23266 : CertTree := (.advance 4 6 t46679)
theorem t23266_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,5,7,4] [] [] t23266 = true := by
  dsimp only [t23266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46679_ok]
  decide +kernel
def t23265 : CertTree := (.dual 5002 [(80,p 0x54a4a0524e292614928f1c831e3882),(319,p 0x54a4a0524e292612928f1c83122082),(532,p 0x525210840e1882)] [])
theorem t23265_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,7,5,0,4] [] [] t23265 = true := by
  decide +kernel
def t23264 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23264_ok : checkTreeNode 11 72 8 [1,0,3,7,6,2,0,5,0,4] [] [] t23264 = true := by
  decide +kernel
def t23263 : CertTree := (.conflictDup 0 2 4 6)
theorem t23263_ok : checkTreeNode 11 72 8 [1,7,3,0,6,2,0,5,0,4] [] [] t23263 = true := by
  decide +kernel
def t23262 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23262_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,5,0,4] [7] [] t23262 = true := by
  decide +kernel
def t23261 : CertTree := (.branch false t46675 [(1,t46676),(4,t46677),(6,t46678)])
theorem t23261_ok : checkTreeNode 11 72 8 [1,0,3,6,0,2,0,5,7,4] [] [] t23261 = true := by
  dsimp only [t23261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46675_ok,t46676_ok,t46677_ok,t46678_ok]
  decide +kernel
def t23260 : CertTree := (.conflictDup 2 4 5 7)
theorem t23260_ok : checkTreeNode 11 72 8 [1,0,3,6,0,2,7,5,0,4] [] [] t23260 = true := by
  decide +kernel
def t23259 : CertTree := (.conflictDup 2 4 4 6)
theorem t23259_ok : checkTreeNode 11 72 8 [1,0,3,6,7,2,0,5,0,4] [] [] t23259 = true := by
  decide +kernel
def t23258 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23258_ok : checkTreeNode 11 72 8 [1,7,3,6,0,2,0,5,0,4] [] [] t23258 = true := by
  decide +kernel
def t23257 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23257_ok : checkTreeNode 11 72 8 [1,0,3,6,0,2,0,5,0,4] [7] [] t23257 = true := by
  decide +kernel
def t23256 : CertTree := (.branch false t46670 [(3,t46671),(4,t46672),(6,t46673),(8,t46674)])
theorem t23256_ok : checkTreeNode 11 72 8 [1,6,3,0,0,2,0,5,0,4] [] [] t23256 = true := by
  dsimp only [t23256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46670_ok,t46671_ok,t46672_ok,t46673_ok,t46674_ok]
  decide +kernel
def t23255 : CertTree := (.branch false t46665 [(1,t46666),(3,t46667),(4,t46668),(7,t46669)])
theorem t23255_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,5,0,6,4] [] [] t23255 = true := by
  dsimp only [t23255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46665_ok,t46666_ok,t46667_ok,t46668_ok,t46669_ok]
  decide +kernel
def t23254 : CertTree := (.advance 4 6 t46664)
theorem t23254_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,5,0,0,4] [] [] t23254 = true := by
  dsimp only [t23254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46664_ok]
  decide +kernel
def t23253 : CertTree := (.branch false t46659 [(1,t46660),(4,t46661),(7,t46662),(8,t46663)])
theorem t23253_ok : checkTreeNode 11 72 8 [1,0,3,6,0,2,5,0,0,4] [] [] t23253 = true := by
  dsimp only [t23253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46659_ok,t46660_ok,t46661_ok,t46662_ok,t46663_ok]
  decide +kernel
def t23252 : CertTree := (.branch false t46654 [(1,t46655),(3,t46656),(6,t46657),(7,t46658)])
theorem t23252_ok : checkTreeNode 11 72 8 [1,0,3,0,5,2,0,0,6,4] [] [] t23252 = true := by
  dsimp only [t23252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46654_ok,t46655_ok,t46656_ok,t46657_ok,t46658_ok]
  decide +kernel
def t23251 : CertTree := (.branch false t46649 [(1,t46650),(3,t46651),(6,t46652),(8,t46653)])
theorem t23251_ok : checkTreeNode 11 72 8 [1,0,3,0,5,2,0,6,0,4] [] [] t23251 = true := by
  dsimp only [t23251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46649_ok,t46650_ok,t46651_ok,t46652_ok,t46653_ok]
  decide +kernel
def t23250 : CertTree := (.advance 5 7 t46648)
theorem t23250_ok : checkTreeNode 11 72 8 [1,0,3,0,5,2,6,0,0,4] [] [] t23250 = true := by
  dsimp only [t23250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46648_ok]
  decide +kernel
def t23249 : CertTree := (.advance 2 4 t46647)
theorem t23249_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,0,7,6,4] [] [] t23249 = true := by
  dsimp only [t23249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46647_ok]
  decide +kernel
def t23248 : CertTree := (.advance 2 4 t46646)
theorem t23248_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,7,0,6,4] [] [] t23248 = true := by
  dsimp only [t23248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46646_ok]
  decide +kernel
def t23247 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t23247_ok : checkTreeNode 11 72 8 [1,0,3,5,7,2,0,0,6,4] [] [] t23247 = true := by
  decide +kernel
def t23246 : CertTree := (.conflictDup 1 3 8 10)
theorem t23246_ok : checkTreeNode 11 72 8 [1,7,3,5,0,2,0,0,6,4] [] [] t23246 = true := by
  decide +kernel
def t23245 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23245_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,0,0,6,4] [7] [] t23245 = true := by
  decide +kernel
def t23244 : CertTree := (.advance 2 4 t46645)
theorem t23244_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,0,6,7,4] [] [] t23244 = true := by
  dsimp only [t23244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46645_ok]
  decide +kernel
def t23243 : CertTree := (.dual 10000 [(135,p 0x54a4a0524e292622394818a3162882),(1216,p 0x54a4a0524e25261e314818a3122082),(406,p 0x25290e1882)] [])
theorem t23243_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,7,6,0,4] [] [] t23243 = true := by
  decide +kernel
def t23242 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t23242_ok : checkTreeNode 11 72 8 [1,0,3,5,7,2,0,6,0,4] [] [] t23242 = true := by
  decide +kernel
def t23241 : CertTree := (.conflictDup 0 2 2 4)
theorem t23241_ok : checkTreeNode 11 72 8 [1,7,3,5,0,2,0,6,0,4] [] [] t23241 = true := by
  decide +kernel
def t23240 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23240_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,0,6,0,4] [7] [] t23240 = true := by
  decide +kernel
def t23239 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t23239_ok : checkTreeNode 11 72 8 [1,5,3,0,0,2,0,0,7,4] [] [] t23239 = true := by
  decide +kernel
def t23238 : CertTree := (.advance 1 3 t46644)
theorem t23238_ok : checkTreeNode 11 72 8 [1,5,3,0,0,2,0,7,0,4] [] [] t23238 = true := by
  dsimp only [t23238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46644_ok]
  decide +kernel
def t23237 : CertTree := (.conflictDup 0 3 5 7)
theorem t23237_ok : checkTreeNode 11 72 8 [1,5,3,0,0,2,7,0,0,4] [] [] t23237 = true := by
  decide +kernel
def t23236 : CertTree := (.conflictDup 0 3 4 6)
theorem t23236_ok : checkTreeNode 11 72 8 [1,5,3,0,7,2,0,0,0,4] [] [] t23236 = true := by
  decide +kernel
def t23235 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t23235_ok : checkTreeNode 11 72 8 [1,5,3,7,0,2,0,0,0,4] [] [] t23235 = true := by
  decide +kernel
def t23234 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t23234_ok : checkTreeNode 11 72 8 [1,5,3,0,0,2,0,0,0,4] [7] [] t23234 = true := by
  decide +kernel
def t9024 : CertTree := (.branch false t23267 [(1,t23268),(3,t23269),(4,t23270),(6,t23271)])
theorem t9024_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,5,6,4] [] [] t9024 = true := by
  dsimp only [t9024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23267_ok,t23268_ok,t23269_ok,t23270_ok,t23271_ok]
  decide +kernel
def t9023 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t9023_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,6,5,0,4] [] [] t9023 = true := by
  decide +kernel
def t9022 : CertTree := (.branch false t23262 [(1,t23263),(3,t23264),(6,t23265),(8,t23266)])
theorem t9022_ok : checkTreeNode 11 72 7 [1,0,3,0,6,2,0,5,0,4] [] [] t9022 = true := by
  dsimp only [t9022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23262_ok,t23263_ok,t23264_ok,t23265_ok,t23266_ok]
  decide +kernel
def t9021 : CertTree := (.branch false t23257 [(1,t23258),(4,t23259),(6,t23260),(8,t23261)])
theorem t9021_ok : checkTreeNode 11 72 7 [1,0,3,6,0,2,0,5,0,4] [] [] t9021 = true := by
  dsimp only [t9021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23257_ok,t23258_ok,t23259_ok,t23260_ok,t23261_ok]
  decide +kernel
def t9020 : CertTree := (.advance 0 2 t23256)
theorem t9020_ok : checkTreeNode 11 72 7 [1,6,3,0,0,2,0,5,0,4] [] [] t9020 = true := by
  dsimp only [t9020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23256_ok]
  decide +kernel
def t9019 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t9019_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,5,0,4] [6] [] t9019 = true := by
  decide +kernel
def t9018 : CertTree := (.advance 5 7 t23255)
theorem t9018_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,5,0,6,4] [] [] t9018 = true := by
  dsimp only [t9018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23255_ok]
  decide +kernel
def t9017 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t9017_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,5,6,0,4] [] [] t9017 = true := by
  decide +kernel
def t9016 : CertTree := (.advance 5 7 t23254)
theorem t9016_ok : checkTreeNode 11 72 7 [1,0,3,0,6,2,5,0,0,4] [] [] t9016 = true := by
  dsimp only [t9016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23254_ok]
  decide +kernel
def t9015 : CertTree := (.advance 5 7 t23253)
theorem t9015_ok : checkTreeNode 11 72 7 [1,0,3,6,0,2,5,0,0,4] [] [] t9015 = true := by
  dsimp only [t9015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23253_ok]
  decide +kernel
def t9014 : CertTree := (.conflictDup 0 2 5 7)
theorem t9014_ok : checkTreeNode 11 72 7 [1,6,3,0,0,2,5,0,0,4] [] [] t9014 = true := by
  decide +kernel
def t9013 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t9013_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,5,0,0,4] [6] [] t9013 = true := by
  decide +kernel
def t9012 : CertTree := (.advance 4 6 t23252)
theorem t9012_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,0,6,4] [] [] t9012 = true := by
  dsimp only [t9012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23252_ok]
  decide +kernel
def t9011 : CertTree := (.advance 4 6 t23251)
theorem t9011_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,6,0,4] [] [] t9011 = true := by
  dsimp only [t9011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23251_ok]
  decide +kernel
def t9010 : CertTree := (.advance 4 6 t23250)
theorem t9010_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,6,0,0,4] [] [] t9010 = true := by
  dsimp only [t9010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23250_ok]
  decide +kernel
def t9009 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t9009_ok : checkTreeNode 11 72 7 [1,0,3,6,5,2,0,0,0,4] [] [] t9009 = true := by
  decide +kernel
def t9008 : CertTree := (.conflictDup 0 2 4 6)
theorem t9008_ok : checkTreeNode 11 72 7 [1,6,3,0,5,2,0,0,0,4] [] [] t9008 = true := by
  decide +kernel
def t9007 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t9007_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,0,0,4] [6] [] t9007 = true := by
  decide +kernel
def t9006 : CertTree := (.branch false t23245 [(1,t23246),(4,t23247),(6,t23248),(7,t23249)])
theorem t9006_ok : checkTreeNode 11 72 7 [1,0,3,5,0,2,0,0,6,4] [] [] t9006 = true := by
  dsimp only [t9006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23245_ok,t23246_ok,t23247_ok,t23248_ok,t23249_ok]
  decide +kernel
def t9005 : CertTree := (.branch false t23240 [(1,t23241),(4,t23242),(6,t23243),(8,t23244)])
theorem t9005_ok : checkTreeNode 11 72 7 [1,0,3,5,0,2,0,6,0,4] [] [] t9005 = true := by
  dsimp only [t9005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23240_ok,t23241_ok,t23242_ok,t23243_ok,t23244_ok]
  decide +kernel
def t9004 : CertTree := (.conflictDup 2 4 5 7)
theorem t9004_ok : checkTreeNode 11 72 7 [1,0,3,5,0,2,6,0,0,4] [] [] t9004 = true := by
  decide +kernel
def t9003 : CertTree := (.conflictDup 2 4 4 6)
theorem t9003_ok : checkTreeNode 11 72 7 [1,0,3,5,6,2,0,0,0,4] [] [] t9003 = true := by
  decide +kernel
def t9002 : CertTree := (.dual 8 [(1,p 0x2aaa239cc3452902946),(1,p 0x551447398314a),(2,p 0x1344739c294a)] [])
theorem t9002_ok : checkTreeNode 11 72 7 [1,6,3,5,0,2,0,0,0,4] [] [] t9002 = true := by
  decide +kernel
def t9001 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9001_ok : checkTreeNode 11 72 7 [1,0,3,5,0,2,0,0,0,4] [6] [] t9001 = true := by
  decide +kernel
def t9000 : CertTree := (.branch false t23234 [(3,t23235),(4,t23236),(6,t23237),(7,t23238),(8,t23239)])
theorem t9000_ok : checkTreeNode 11 72 7 [1,5,3,0,0,2,0,0,0,4] [] [] t9000 = true := by
  dsimp only [t9000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23234_ok,t23235_ok,t23236_ok,t23237_ok,t23238_ok,t23239_ok]
  decide +kernel
def t2732 : CertTree := (.branch false t9019 [(1,t9020),(3,t9021),(4,t9022),(6,t9023),(8,t9024)])
theorem t2732_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,5,0,4] [] [] t2732 = true := by
  dsimp only [t2732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9019_ok,t9020_ok,t9021_ok,t9022_ok,t9023_ok,t9024_ok]
  decide +kernel
def t2731 : CertTree := (.branch false t9013 [(1,t9014),(3,t9015),(4,t9016),(7,t9017),(8,t9018)])
theorem t2731_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,5,0,0,4] [] [] t2731 = true := by
  dsimp only [t2731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9013_ok,t9014_ok,t9015_ok,t9016_ok,t9017_ok,t9018_ok]
  decide +kernel
def t2730 : CertTree := (.branch false t9007 [(1,t9008),(3,t9009),(6,t9010),(7,t9011),(8,t9012)])
theorem t2730_ok : checkTreeNode 11 72 6 [1,0,3,0,5,2,0,0,0,4] [] [] t2730 = true := by
  dsimp only [t2730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9007_ok,t9008_ok,t9009_ok,t9010_ok,t9011_ok,t9012_ok]
  decide +kernel
def t2729 : CertTree := (.branch false t9001 [(1,t9002),(4,t9003),(6,t9004),(7,t9005),(8,t9006)])
theorem t2729_ok : checkTreeNode 11 72 6 [1,0,3,5,0,2,0,0,0,4] [] [] t2729 = true := by
  dsimp only [t2729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9001_ok,t9002_ok,t9003_ok,t9004_ok,t9005_ok,t9006_ok]
  decide +kernel
def t2728 : CertTree := (.advance 0 2 t9000)
theorem t2728_ok : checkTreeNode 11 72 6 [1,5,3,0,0,2,0,0,0,4] [] [] t2728 = true := by
  dsimp only [t2728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9000_ok]
  decide +kernel
end Pure11L72
