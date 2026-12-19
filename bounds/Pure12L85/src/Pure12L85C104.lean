import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t184769 : CertTree := (.conflictDup 3 5 6 8)
theorem t184769_ok : checkTreeNode 12 85 13 [5,1,0,9,7,0,4,12,3,8,2] [] [] t184769 = true := by
  decide +kernel
def t184768 : CertTree := (.conflictDup 3 5 5 7)
theorem t184768_ok : checkTreeNode 12 85 13 [5,1,0,9,7,12,4,0,3,8,2] [] [] t184768 = true := by
  decide +kernel
def t184767 : CertTree := (.conflictDup 1 3 8 11)
theorem t184767_ok : checkTreeNode 12 85 13 [5,1,12,9,7,0,4,0,3,8,2] [] [] t184767 = true := by
  decide +kernel
def t184766 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184766_ok : checkTreeNode 12 85 13 [5,1,0,9,7,0,4,0,3,8,2] [12] [] t184766 = true := by
  decide +kernel
def t155380 : CertTree := (.branch false t184766 [(2,t184767),(5,t184768),(7,t184769)])
theorem t155380_ok : checkTreeNode 12 85 12 [5,1,0,9,7,0,4,0,3,8,2] [] [] t155380 = true := by
  dsimp only [t155380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184766_ok,t184767_ok,t184768_ok,t184769_ok]
  decide +kernel
def t115386 : CertTree := (.advance 8 10 t155380)
theorem t115386_ok : checkTreeNode 12 85 11 [5,1,0,9,7,0,4,0,3,8,2] [] [] t115386 = true := by
  dsimp only [t115386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155380_ok]
  decide +kernel
def t115385 : CertTree := (.conflictDup 6 8 8 11)
theorem t115385_ok : checkTreeNode 12 85 11 [5,1,0,8,7,0,4,10,3,9,2] [] [] t115385 = true := by
  decide +kernel
def t115384 : CertTree := (.conflictDup 5 7 8 11)
theorem t115384_ok : checkTreeNode 12 85 11 [5,1,0,8,7,10,4,0,3,9,2] [] [] t115384 = true := by
  decide +kernel
def t115383 : CertTree := (.conflictDup 1 3 9 11)
theorem t115383_ok : checkTreeNode 12 85 11 [5,1,10,8,7,0,4,0,3,9,2] [] [] t115383 = true := by
  decide +kernel
def t115382 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115382_ok : checkTreeNode 12 85 11 [5,1,0,8,7,0,4,0,3,9,2] [10] [] t115382 = true := by
  decide +kernel
def t115381 : CertTree := (.conflictDup 6 8 8 11)
theorem t115381_ok : checkTreeNode 12 85 11 [5,1,0,7,8,0,4,10,3,9,2] [] [] t115381 = true := by
  decide +kernel
def t115380 : CertTree := (.conflictDup 5 7 8 11)
theorem t115380_ok : checkTreeNode 12 85 11 [5,1,0,7,8,10,4,0,3,9,2] [] [] t115380 = true := by
  decide +kernel
def t115379 : CertTree := (.conflictDup 1 3 9 11)
theorem t115379_ok : checkTreeNode 12 85 11 [5,1,10,7,8,0,4,0,3,9,2] [] [] t115379 = true := by
  decide +kernel
def t115378 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115378_ok : checkTreeNode 12 85 11 [5,1,0,7,8,0,4,0,3,9,2] [10] [] t115378 = true := by
  decide +kernel
def t76211 : CertTree := (.conflictDup 5 7 9 11)
theorem t76211_ok : checkTreeNode 12 85 10 [5,1,0,8,0,7,4,0,3,9,2] [] [] t76211 = true := by
  decide +kernel
def t76210 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t76210_ok : checkTreeNode 12 85 10 [5,1,0,8,0,7,4,9,3,0,2] [] [] t76210 = true := by
  decide +kernel
def t76209 : CertTree := (.dual 9999 [(526,p 0xb96a4972d0716830941442083c718830c2),(527,p 0x172d49264a0e24418818c2)] [])
theorem t76209_ok : checkTreeNode 12 85 10 [5,1,0,8,9,7,4,0,3,0,2] [] [] t76209 = true := by
  decide +kernel
def t76208 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t76208_ok : checkTreeNode 12 85 10 [5,1,9,8,0,7,4,0,3,0,2] [] [] t76208 = true := by
  decide +kernel
def t76207 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76207_ok : checkTreeNode 12 85 10 [5,1,0,8,0,7,4,0,3,0,2] [9] [] t76207 = true := by
  decide +kernel
def t76206 : CertTree := (.conflictDup 6 8 8 11)
theorem t76206_ok : checkTreeNode 12 85 10 [5,1,0,0,7,0,4,9,3,8,2] [] [] t76206 = true := by
  decide +kernel
def t76205 : CertTree := (.conflictDup 5 7 8 11)
theorem t76205_ok : checkTreeNode 12 85 10 [5,1,0,0,7,9,4,0,3,8,2] [] [] t76205 = true := by
  decide +kernel
def t76204 : CertTree := (.advance 9 11 t115386)
theorem t76204_ok : checkTreeNode 12 85 10 [5,1,0,9,7,0,4,0,3,8,2] [] [] t76204 = true := by
  dsimp only [t76204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115386_ok]
  decide +kernel
def t76203 : CertTree := (.conflictDup 1 3 9 11)
theorem t76203_ok : checkTreeNode 12 85 10 [5,1,9,0,7,0,4,0,3,8,2] [] [] t76203 = true := by
  decide +kernel
def t76202 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t76202_ok : checkTreeNode 12 85 10 [5,1,0,0,7,0,4,0,3,8,2] [9] [] t76202 = true := by
  decide +kernel
def t76201 : CertTree := (.branch false t115382 [(2,t115383),(5,t115384),(7,t115385)])
theorem t76201_ok : checkTreeNode 12 85 10 [5,1,0,8,7,0,4,0,3,9,2] [] [] t76201 = true := by
  dsimp only [t76201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115382_ok,t115383_ok,t115384_ok,t115385_ok]
  decide +kernel
def t76200 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t76200_ok : checkTreeNode 12 85 10 [5,1,0,8,7,0,4,9,3,0,2] [] [] t76200 = true := by
  decide +kernel
def t76199 : CertTree := (.dual 9999 [(526,p 0x5cb524b968389418420a2c518828c2),(1053,p 0x172d49264a0e24418818c2)] [])
theorem t76199_ok : checkTreeNode 12 85 10 [5,1,0,8,7,9,4,0,3,0,2] [] [] t76199 = true := by
  decide +kernel
def t76198 : CertTree := (.conflictDup 0 3 3 5)
theorem t76198_ok : checkTreeNode 12 85 10 [5,1,9,8,7,0,4,0,3,0,2] [] [] t76198 = true := by
  decide +kernel
def t76197 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t76197_ok : checkTreeNode 12 85 10 [5,1,0,8,7,0,4,0,3,0,2] [9] [] t76197 = true := by
  decide +kernel
def t76196 : CertTree := (.conflictDup 5 7 8 10)
theorem t76196_ok : checkTreeNode 12 85 10 [5,1,0,7,0,8,4,0,3,9,2] [] [] t76196 = true := by
  decide +kernel
def t76195 : CertTree := (.conflictDup 5 7 7 9)
theorem t76195_ok : checkTreeNode 12 85 10 [5,1,0,7,0,8,4,9,3,0,2] [] [] t76195 = true := by
  decide +kernel
def t76194 : CertTree := (.dual 10002 [(909,p 0x2e5a925ca41c4a0c2c518820c2),(455,p 0x172d49264a0e24418820c2)] [])
theorem t76194_ok : checkTreeNode 12 85 10 [5,1,0,7,9,8,4,0,3,0,2] [] [] t76194 = true := by
  decide +kernel
def t76193 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t76193_ok : checkTreeNode 12 85 10 [5,1,9,7,0,8,4,0,3,0,2] [] [] t76193 = true := by
  decide +kernel
def t76192 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76192_ok : checkTreeNode 12 85 10 [5,1,0,7,0,8,4,0,3,0,2] [9] [] t76192 = true := by
  decide +kernel
def t76191 : CertTree := (.branch false t115378 [(2,t115379),(5,t115380),(7,t115381)])
theorem t76191_ok : checkTreeNode 12 85 10 [5,1,0,7,8,0,4,0,3,9,2] [] [] t76191 = true := by
  dsimp only [t76191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115378_ok,t115379_ok,t115380_ok,t115381_ok]
  decide +kernel
def t76190 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t76190_ok : checkTreeNode 12 85 10 [5,1,0,7,8,0,4,9,3,0,2] [] [] t76190 = true := by
  decide +kernel
def t76189 : CertTree := (.dual 10002 [(909,p 0x2e5a925ca41c4a0c2c518820c2),(455,p 0x172d49264a0e24418820c2)] [])
theorem t76189_ok : checkTreeNode 12 85 10 [5,1,0,7,8,9,4,0,3,0,2] [] [] t76189 = true := by
  decide +kernel
def t76188 : CertTree := (.conflictDup 0 3 3 5)
theorem t76188_ok : checkTreeNode 12 85 10 [5,1,9,7,8,0,4,0,3,0,2] [] [] t76188 = true := by
  decide +kernel
def t76187 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t76187_ok : checkTreeNode 12 85 10 [5,1,0,7,8,0,4,0,3,0,2] [9] [] t76187 = true := by
  decide +kernel
def t76186 : CertTree := (.conflictDup 5 7 9 11)
theorem t76186_ok : checkTreeNode 12 85 10 [5,1,0,8,0,4,7,0,3,9,2] [] [] t76186 = true := by
  decide +kernel
def t76185 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t76185_ok : checkTreeNode 12 85 10 [5,1,0,8,0,4,7,9,3,0,2] [] [] t76185 = true := by
  decide +kernel
def t76184 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t76184_ok : checkTreeNode 12 85 10 [5,1,0,8,9,4,7,0,3,0,2] [] [] t76184 = true := by
  decide +kernel
def t76183 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t76183_ok : checkTreeNode 12 85 10 [5,1,9,8,0,4,7,0,3,0,2] [] [] t76183 = true := by
  decide +kernel
def t76182 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76182_ok : checkTreeNode 12 85 10 [5,1,0,8,0,4,7,0,3,0,2] [9] [] t76182 = true := by
  decide +kernel
def t76181 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2),(1,p 0x294a)] [])
theorem t76181_ok : checkTreeNode 12 85 10 [5,1,0,7,0,4,0,9,3,8,2] [] [] t76181 = true := by
  decide +kernel
def t76180 : CertTree := (.conflictDup 5 7 8 11)
theorem t76180_ok : checkTreeNode 12 85 10 [5,1,0,7,0,4,9,0,3,8,2] [] [] t76180 = true := by
  decide +kernel
def t76179 : CertTree := (.conflictDup 4 6 8 11)
theorem t76179_ok : checkTreeNode 12 85 10 [5,1,0,7,9,4,0,0,3,8,2] [] [] t76179 = true := by
  decide +kernel
def t76178 : CertTree := (.conflictDup 1 3 9 11)
theorem t76178_ok : checkTreeNode 12 85 10 [5,1,9,7,0,4,0,0,3,8,2] [] [] t76178 = true := by
  decide +kernel
def t76177 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76177_ok : checkTreeNode 12 85 10 [5,1,0,7,0,4,0,0,3,8,2] [9] [] t76177 = true := by
  decide +kernel
def t76176 : CertTree := (.conflictDup 5 7 8 10)
theorem t76176_ok : checkTreeNode 12 85 10 [5,1,0,7,0,4,8,0,3,9,2] [] [] t76176 = true := by
  decide +kernel
def t76175 : CertTree := (.conflictDup 5 7 7 9)
theorem t76175_ok : checkTreeNode 12 85 10 [5,1,0,7,0,4,8,9,3,0,2] [] [] t76175 = true := by
  decide +kernel
def t76174 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t76174_ok : checkTreeNode 12 85 10 [5,1,0,7,9,4,8,0,3,0,2] [] [] t76174 = true := by
  decide +kernel
def t76173 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t76173_ok : checkTreeNode 12 85 10 [5,1,9,7,0,4,8,0,3,0,2] [] [] t76173 = true := by
  decide +kernel
def t76172 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76172_ok : checkTreeNode 12 85 10 [5,1,0,7,0,4,8,0,3,0,2] [9] [] t76172 = true := by
  decide +kernel
def t41122 : CertTree := (.conflictDup 5 7 8 10)
theorem t41122_ok : checkTreeNode 12 85 9 [5,1,0,0,0,7,4,0,3,8,2] [] [] t41122 = true := by
  decide +kernel
def t41121 : CertTree := (.conflictDup 5 7 7 9)
theorem t41121_ok : checkTreeNode 12 85 9 [5,1,0,0,0,7,4,8,3,0,2] [] [] t41121 = true := by
  decide +kernel
def t41120 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t41120_ok : checkTreeNode 12 85 9 [5,1,0,0,8,7,4,0,3,0,2] [] [] t41120 = true := by
  decide +kernel
def t41119 : CertTree := (.branch false t76207 [(2,t76208),(4,t76209),(7,t76210),(9,t76211)])
theorem t41119_ok : checkTreeNode 12 85 9 [5,1,0,8,0,7,4,0,3,0,2] [] [] t41119 = true := by
  dsimp only [t41119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76207_ok,t76208_ok,t76209_ok,t76210_ok,t76211_ok]
  decide +kernel
def t41118 : CertTree := (.dual 16 [(1,p 0x172d49264a0e21061e58841842082102),(2,p 0xb96a49325071e58841842082102),(1,p 0xb96a49321071a2108),(2,p 0x294a)] [])
theorem t41118_ok : checkTreeNode 12 85 9 [5,1,8,0,0,7,4,0,3,0,2] [] [] t41118 = true := by
  decide +kernel
def t41117 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t41117_ok : checkTreeNode 12 85 9 [5,1,0,0,0,7,4,0,3,0,2] [8] [] t41117 = true := by
  decide +kernel
def t41116 : CertTree := (.branch false t76202 [(2,t76203),(3,t76204),(5,t76205),(7,t76206)])
theorem t41116_ok : checkTreeNode 12 85 9 [5,1,0,0,7,0,4,0,3,8,2] [] [] t41116 = true := by
  dsimp only [t41116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76202_ok,t76203_ok,t76204_ok,t76205_ok,t76206_ok]
  decide +kernel
def t41115 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t41115_ok : checkTreeNode 12 85 9 [5,1,0,0,7,0,4,8,3,0,2] [] [] t41115 = true := by
  decide +kernel
def t41114 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t41114_ok : checkTreeNode 12 85 9 [5,1,0,0,7,8,4,0,3,0,2] [] [] t41114 = true := by
  decide +kernel
def t41113 : CertTree := (.branch false t76197 [(2,t76198),(5,t76199),(7,t76200),(9,t76201)])
theorem t41113_ok : checkTreeNode 12 85 9 [5,1,0,8,7,0,4,0,3,0,2] [] [] t41113 = true := by
  dsimp only [t41113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76197_ok,t76198_ok,t76199_ok,t76200_ok,t76201_ok]
  decide +kernel
def t41112 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t41112_ok : checkTreeNode 12 85 9 [5,1,8,0,7,0,4,0,3,0,2] [] [] t41112 = true := by
  decide +kernel
def t41111 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t41111_ok : checkTreeNode 12 85 9 [5,1,0,0,7,0,4,0,3,0,2] [8] [] t41111 = true := by
  decide +kernel
def t41110 : CertTree := (.dual 10001 [(667,p 0x5cb41c99e39482c518828c2),(333,p 0x5cb41c99e39482c518820c2),(667,p 0xf14a50e18c4),(666,p 0x1a294a)] [])
theorem t41110_ok : checkTreeNode 12 85 9 [5,1,0,7,0,0,4,0,3,8,2] [] [] t41110 = true := by
  decide +kernel
def t41109 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t41109_ok : checkTreeNode 12 85 9 [5,1,0,7,0,0,4,8,3,0,2] [] [] t41109 = true := by
  decide +kernel
def t41108 : CertTree := (.branch false t76192 [(2,t76193),(4,t76194),(7,t76195),(9,t76196)])
theorem t41108_ok : checkTreeNode 12 85 9 [5,1,0,7,0,8,4,0,3,0,2] [] [] t41108 = true := by
  dsimp only [t41108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76192_ok,t76193_ok,t76194_ok,t76195_ok,t76196_ok]
  decide +kernel
def t41107 : CertTree := (.branch false t76187 [(2,t76188),(5,t76189),(7,t76190),(9,t76191)])
theorem t41107_ok : checkTreeNode 12 85 9 [5,1,0,7,8,0,4,0,3,0,2] [] [] t41107 = true := by
  dsimp only [t41107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76187_ok,t76188_ok,t76189_ok,t76190_ok,t76191_ok]
  decide +kernel
def t41106 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41106_ok : checkTreeNode 12 85 9 [5,1,8,7,0,0,4,0,3,0,2] [] [] t41106 = true := by
  decide +kernel
def t41105 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41105_ok : checkTreeNode 12 85 9 [5,1,0,7,0,0,4,0,3,0,2] [8] [] t41105 = true := by
  decide +kernel
def t41104 : CertTree := (.conflictDup 5 7 8 10)
theorem t41104_ok : checkTreeNode 12 85 9 [5,1,0,0,0,4,7,0,3,8,2] [] [] t41104 = true := by
  decide +kernel
def t41103 : CertTree := (.conflictDup 5 7 7 9)
theorem t41103_ok : checkTreeNode 12 85 9 [5,1,0,0,0,4,7,8,3,0,2] [] [] t41103 = true := by
  decide +kernel
def t41102 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t41102_ok : checkTreeNode 12 85 9 [5,1,0,0,8,4,7,0,3,0,2] [] [] t41102 = true := by
  decide +kernel
def t41101 : CertTree := (.branch false t76182 [(2,t76183),(4,t76184),(7,t76185),(9,t76186)])
theorem t41101_ok : checkTreeNode 12 85 9 [5,1,0,8,0,4,7,0,3,0,2] [] [] t41101 = true := by
  dsimp only [t41101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76182_ok,t76183_ok,t76184_ok,t76185_ok,t76186_ok]
  decide +kernel
def t41100 : CertTree := (.dual 10000 [(385,p 0x172d49264a0e25061e68841842082102),(769,p 0x172d49264a0e21061e68841842082102),(384,p 0xb96a493250710830f24420c2104),(1154,p 0x5a9421081a2108),(770,p 0x5a942108162108)] [])
theorem t41100_ok : checkTreeNode 12 85 9 [5,1,8,0,0,4,7,0,3,0,2] [] [] t41100 = true := by
  decide +kernel
def t41099 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t41099_ok : checkTreeNode 12 85 9 [5,1,0,0,0,4,7,0,3,0,2] [8] [] t41099 = true := by
  decide +kernel
def t41098 : CertTree := (.branch false t76177 [(2,t76178),(4,t76179),(6,t76180),(7,t76181)])
theorem t41098_ok : checkTreeNode 12 85 9 [5,1,0,7,0,4,0,0,3,8,2] [] [] t41098 = true := by
  dsimp only [t41098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76177_ok,t76178_ok,t76179_ok,t76180_ok,t76181_ok]
  decide +kernel
def t41097 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t41097_ok : checkTreeNode 12 85 9 [5,1,0,7,0,4,0,8,3,0,2] [] [] t41097 = true := by
  decide +kernel
def t41096 : CertTree := (.branch false t76172 [(2,t76173),(4,t76174),(7,t76175),(9,t76176)])
theorem t41096_ok : checkTreeNode 12 85 9 [5,1,0,7,0,4,8,0,3,0,2] [] [] t41096 = true := by
  dsimp only [t41096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76172_ok,t76173_ok,t76174_ok,t76175_ok,t76176_ok]
  decide +kernel
def t41095 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t41095_ok : checkTreeNode 12 85 9 [5,1,0,7,8,4,0,0,3,0,2] [] [] t41095 = true := by
  decide +kernel
def t41094 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41094_ok : checkTreeNode 12 85 9 [5,1,8,7,0,4,0,0,3,0,2] [] [] t41094 = true := by
  decide +kernel
def t41093 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41093_ok : checkTreeNode 12 85 9 [5,1,0,7,0,4,0,0,3,0,2] [8] [] t41093 = true := by
  decide +kernel
def t20194 : CertTree := (.dual 10002 [(1429,p 0xb92838f3cb24418818c2),(1428,p 0x842069648e18c4),(2857,p 0x6962108)] [])
theorem t20194_ok : checkTreeNode 12 85 8 [5,1,0,0,0,0,4,0,3,7,2] [] [] t20194 = true := by
  decide +kernel
def t20193 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t20193_ok : checkTreeNode 12 85 8 [5,1,0,0,0,0,4,7,3,0,2] [] [] t20193 = true := by
  decide +kernel
def t20192 : CertTree := (.branch false t41117 [(2,t41118),(3,t41119),(4,t41120),(7,t41121),(9,t41122)])
theorem t20192_ok : checkTreeNode 12 85 8 [5,1,0,0,0,7,4,0,3,0,2] [] [] t20192 = true := by
  dsimp only [t20192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41117_ok,t41118_ok,t41119_ok,t41120_ok,t41121_ok,t41122_ok]
  decide +kernel
def t20191 : CertTree := (.branch false t41111 [(2,t41112),(3,t41113),(5,t41114),(7,t41115),(9,t41116)])
theorem t20191_ok : checkTreeNode 12 85 8 [5,1,0,0,7,0,4,0,3,0,2] [] [] t20191 = true := by
  dsimp only [t20191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41111_ok,t41112_ok,t41113_ok,t41114_ok,t41115_ok,t41116_ok]
  decide +kernel
def t20190 : CertTree := (.branch false t41105 [(2,t41106),(4,t41107),(5,t41108),(7,t41109),(9,t41110)])
theorem t20190_ok : checkTreeNode 12 85 8 [5,1,0,7,0,0,4,0,3,0,2] [] [] t20190 = true := by
  dsimp only [t20190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41105_ok,t41106_ok,t41107_ok,t41108_ok,t41109_ok,t41110_ok]
  decide +kernel
def t20189 : CertTree := (.dual 16 [(1,p 0x2e5a924c941c89e58841842082102),(2,p 0x2e5a924c941c79e58841842082102),(1,p 0x2e5a924c841c79a2108),(2,p 0x294a)] [])
theorem t20189_ok : checkTreeNode 12 85 8 [5,1,7,0,0,0,4,0,3,0,2] [] [] t20189 = true := by
  decide +kernel
def t20188 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t20188_ok : checkTreeNode 12 85 8 [5,1,0,0,0,0,4,0,3,0,2] [7] [] t20188 = true := by
  decide +kernel
def t20187 : CertTree := (.dual 5 [(1,p 0x99e39cc34b1c318818c2),(1,p 0x4cf1ce61648e18c4),(1,p 0x111ce7162108)] [])
theorem t20187_ok : checkTreeNode 12 85 8 [5,1,0,0,0,4,0,0,3,7,2] [] [] t20187 = true := by
  decide +kernel
def t20186 : CertTree := (.dual 9998 [(333,p 0x2e5a922d482e59cc4cf34618830c2),(500,p 0x2e5a922d482241cc3cd24418820c2),(500,p 0x2e5a922d482241cc3cd24418818c2),(167,p 0x172d491e39cc3491c318818c2)] [])
theorem t20186_ok : checkTreeNode 12 85 8 [5,1,0,0,0,4,0,7,3,0,2] [] [] t20186 = true := by
  decide +kernel
def t20185 : CertTree := (.branch false t41099 [(2,t41100),(3,t41101),(4,t41102),(7,t41103),(9,t41104)])
theorem t20185_ok : checkTreeNode 12 85 8 [5,1,0,0,0,4,7,0,3,0,2] [] [] t20185 = true := by
  dsimp only [t20185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41099_ok,t41100_ok,t41101_ok,t41102_ok,t41103_ok,t41104_ok]
  decide +kernel
def t20184 : CertTree := (.dual 16 [(1,p 0x2e5a925d724e612728f34618828c2),(1,p 0x172d492678e730b1c318818c2),(1,p 0xb96a4933c739858e18c4)] [])
theorem t20184_ok : checkTreeNode 12 85 8 [5,1,0,0,7,4,0,0,3,0,2] [] [] t20184 = true := by
  decide +kernel
def t20183 : CertTree := (.branch false t41093 [(2,t41094),(4,t41095),(6,t41096),(7,t41097),(9,t41098)])
theorem t20183_ok : checkTreeNode 12 85 8 [5,1,0,7,0,4,0,0,3,0,2] [] [] t20183 = true := by
  dsimp only [t20183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41093_ok,t41094_ok,t41095_ok,t41096_ok,t41097_ok,t41098_ok]
  decide +kernel
def t20182 : CertTree := (.dual 10000 [(882,p 0x2e5a925d324e61e68a41852082102),(589,p 0x172d492688e730f2c420c2104),(588,p 0x2e5a924cf1ce61a2108),(294,p 0x739c294a)] [])
theorem t20182_ok : checkTreeNode 12 85 8 [5,1,7,0,0,4,0,0,3,0,2] [] [] t20182 = true := by
  decide +kernel
def t20181 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t20181_ok : checkTreeNode 12 85 8 [5,1,0,0,0,4,0,0,3,0,2] [7] [] t20181 = true := by
  decide +kernel
def t9170 : CertTree := (.branch false t20188 [(2,t20189),(3,t20190),(4,t20191),(5,t20192),(7,t20193),(9,t20194)])
theorem t9170_ok : checkTreeNode 12 85 7 [5,1,0,0,0,0,4,0,3,0,2] [] [] t9170 = true := by
  dsimp only [t9170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20188_ok,t20189_ok,t20190_ok,t20191_ok,t20192_ok,t20193_ok,t20194_ok]
  decide +kernel
def t9169 : CertTree := (.branch false t20181 [(2,t20182),(3,t20183),(4,t20184),(6,t20185),(7,t20186),(9,t20187)])
theorem t9169_ok : checkTreeNode 12 85 7 [5,1,0,0,0,4,0,0,3,0,2] [] [] t9169 = true := by
  dsimp only [t9169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20181_ok,t20182_ok,t20183_ok,t20184_ok,t20185_ok,t20186_ok,t20187_ok]
  decide +kernel
def t3616 : CertTree := (.dual 9999 [(769,p 0x172d072a79e58a3109),(769,p 0x1121071e6963863107),(770,p 0x1a5963863105)] [])
theorem t3616_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,4,0,3,5,2] [] [] t3616 = true := by
  decide +kernel
def t3615 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e68a310b),(1,p 0x2e5a922d482279a5883109),(2,p 0x2e5a922d482279a4883109),(3,p 0x172d491e6963863107),(1,p 0x2d4a1a5884205),(15,p 0x3)] [])
theorem t3615_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,4,5,3,0,2] [] [] t3615 = true := by
  decide +kernel
def t3614 : CertTree := (.dual 10003 [(355,p 0x5cb524b96838b4189a278e310d),(97,p 0x5cb524b96838b41889e68c3109),(419,p 0x5cb524b92838941879a4883109),(64,p 0xb96a4884206923863107),(678,p 0x5cb5245923863105)] [])
theorem t3614_ok : checkTreeNode 12 85 6 [0,1,0,0,0,5,4,0,3,0,2] [] [] t3614 = true := by
  decide +kernel
def t3613 : CertTree := (.dual 10003 [(252,p 0x5cb524b96839320c51e68a310b),(503,p 0x5cb524b9683911cc51e58a310b),(31,p 0x5cb524b92838f1cc51e58a310b),(786,p 0x5cb524990838f1cc5163863107),(158,p 0x172d4910840f1cc5163863105)] [])
theorem t3613_ok : checkTreeNode 12 85 6 [0,1,0,0,5,0,4,0,3,0,2] [] [] t3613 = true := by
  decide +kernel
def t3612 : CertTree := (.dual 9999 [(435,p 0x5cb524b9483933c729058a3109),(435,p 0x5cb524b9283913c729058a3109),(434,p 0x5cb524b9283913c62905883109),(435,p 0x5cb52478a5285)] [])
theorem t3612_ok : checkTreeNode 12 85 6 [0,1,0,5,0,0,4,0,3,0,2] [] [] t3612 = true := by
  decide +kernel
def t3611 : CertTree := (.dual 10003 [(311,p 0x5cb524b96839344f18830a410b),(75,p 0x5cb524b9483913cd1483084109),(634,p 0x5cb524b9283913cd1483084109),(75,p 0x5cb524b92838f3cb1483084109),(37,p 0x5cb524992838f3cb1483084109),(74,p 0x2e5a924c941c79e58a4187),(249,p 0xb96a48942079e4884187),(75,p 0xb96a48942079a4884187),(174,p 0x5cb52478c5287),(75,p 0x5cb52468c5287),(3221,p 0x3)] [])
theorem t3611_ok : checkTreeNode 12 85 6 [0,1,5,0,0,0,4,0,3,0,2] [] [] t3611 = true := by
  decide +kernel
def t3610 : CertTree := (.advance 0 2 t9170)
theorem t3610_ok : checkTreeNode 12 85 6 [5,1,0,0,0,0,4,0,3,0,2] [] [] t3610 = true := by
  dsimp only [t3610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9170_ok]
  decide +kernel
def t3609 : CertTree := (.dual 48 [(2,p 0xb96a4972d072689e68a310b),(1,p 0xb96a49725072279a5883109),(2,p 0xb96a49721072279a4883109),(3,p 0xb96a49121071e6963863107),(1,p 0x5a9421081a5884205),(15,p 0x3)] [])
theorem t3609_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,4,0,3,0,2] [5] [] t3609 = true := by
  decide +kernel
def t3608 : CertTree := (.dual 2 [(1,p 0x133c73986923863105)] [])
theorem t3608_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,0,0,3,5,2] [] [] t3608 = true := by
  decide +kernel
def t3607 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939889e68a310b),(1,p 0x5cb5245a904c839879a5883109),(2,p 0x5cb5245a9044839879a4883109),(3,p 0x2e5a924473986963863107),(1,p 0x16a50739c5884205),(15,p 0x3)] [])
theorem t3607_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,0,5,3,0,2] [] [] t3607 = true := by
  decide +kernel
def t3606 : CertTree := (.dual 10003 [(355,p 0x5cb524b96838b4189a278e310d),(97,p 0x5cb524b96838b41889e68c3109),(419,p 0x5cb524b92838941879a4883109),(64,p 0xb96a4884206923863107),(678,p 0x5cb5245923863105)] [])
theorem t3606_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,5,0,3,0,2] [] [] t3606 = true := by
  decide +kernel
def t3605 : CertTree := (.dual 10000 [(570,p 0x5cb524bae49cc24e51e68c310d),(302,p 0x5cb524ba239cc1ce51a3863107),(168,p 0x5cb52499e39cc1ce51a3863107),(269,p 0x5cb52499e39cc1ce5163863107),(168,p 0x2e5a924cf1ce6163863105),(134,p 0xb96a4931ce7123863105),(168,p 0xb96a4911ce7123863105)] [])
theorem t3605_ok : checkTreeNode 12 85 6 [0,1,0,0,5,4,0,0,3,0,2] [] [] t3605 = true := by
  decide +kernel
def t3604 : CertTree := (.dual 9999 [(345,p 0x5cb524ba649cc3c729068c310b),(1034,p 0x5cb524ba641cc3c72904883109),(1724,p 0x14a505)] [])
theorem t3604_ok : checkTreeNode 12 85 6 [0,1,0,5,0,4,0,0,3,0,2] [] [] t3604 = true := by
  decide +kernel
def t3603 : CertTree := (.dual 10003 [(311,p 0x5cb524bae49cc44f18830a410b),(75,p 0x5cb524baa41cc3cd1483084109),(634,p 0x5cb524ba641cc3cd1483084109),(75,p 0x5cb524ba639cc3cb1483084109),(37,p 0x5cb5249a639cc3cb1483084109),(74,p 0x2e5a924d31ce61e58a4187),(249,p 0x2e5a924cf1ce61e4884187),(75,p 0x2e5a924cf1ce61a4884187),(174,p 0xb96a48f1ce60c5287),(75,p 0x2e5a921ce70c5287),(3221,p 0x3)] [])
theorem t3603_ok : checkTreeNode 12 85 6 [0,1,5,0,0,4,0,0,3,0,2] [] [] t3603 = true := by
  decide +kernel
def t3602 : CertTree := (.advance 0 2 t9169)
theorem t3602_ok : checkTreeNode 12 85 6 [5,1,0,0,0,4,0,0,3,0,2] [] [] t3602 = true := by
  dsimp only [t3602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9169_ok]
  decide +kernel
def t3601 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e68a310b),(1,p 0xb96a4974c839879a5883109),(2,p 0xb96a49744839879a4883109),(3,p 0xb96a4914473986963863107),(1,p 0x5a9444739c5884205),(15,p 0x3)] [])
theorem t3601_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,0,0,3,0,2] [5] [] t3601 = true := by
  decide +kernel
def t1099 : CertTree := (.conflictDup 1 3 9 11)
theorem t1099_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,0,0,0,3,2] [] [] t1099 = true := by
  decide +kernel
def t1098 : CertTree := (.conflictDup 0 2 9 11)
theorem t1098_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,0,0,0,3,2] [] [] t1098 = true := by
  decide +kernel
def t1097 : CertTree := (.dual 48 [(2,p 0xbaeba689e68a310b),(1,p 0xbae9a279a5883109),(2,p 0xbae8a279a4883109),(3,p 0xba289e6963863107),(1,p 0x2279a5884205),(15,p 0x3)] [])
theorem t1097_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,0,0,3,2] [4] [] t1097 = true := by
  decide +kernel
def t1096 : CertTree := (.dual 10 [(1,p 0x2e9a279a5883109),(1,p 0x2289e6963863107),(1,p 0x2279a5884205),(1,p 0x3)] [])
theorem t1096_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,0,3,4,2] [] [] t1096 = true := by
  decide +kernel
def t1095 : CertTree := (.dual 10000 [(227,p 0xb96a48b520ba699a58a3109),(1023,p 0xb96a48b5209a279a5883109),(341,p 0x5cb52489e6963863107),(341,p 0xb52879a5884205),(454,p 0x68a5285)] [])
theorem t1095_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,4,3,0,2] [] [] t1095 = true := by
  decide +kernel
def t1094 : CertTree := (.branch false t3609 [(0,t3610),(2,t3611),(3,t3612),(4,t3613),(5,t3614),(7,t3615),(9,t3616)])
theorem t1094_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,4,0,3,0,2] [] [] t1094 = true := by
  dsimp only [t1094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3609_ok,t3610_ok,t3611_ok,t3612_ok,t3613_ok,t3614_ok,t3615_ok,t3616_ok]
  decide +kernel
def t1093 : CertTree := (.branch false t3601 [(0,t3602),(2,t3603),(3,t3604),(4,t3605),(6,t3606),(7,t3607),(9,t3608)])
theorem t1093_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,0,0,3,0,2] [] [] t1093 = true := by
  dsimp only [t1093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3601_ok,t3602_ok,t3603_ok,t3604_ok,t3605_ok,t3606_ok,t3607_ok,t3608_ok]
  decide +kernel
end Pure12L85
