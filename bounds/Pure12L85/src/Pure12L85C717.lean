import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210061 : CertTree := (.conflictDup 4 7 8 11)
theorem t210061_ok : checkTreeNode 12 85 16 [4,1,11,0,6,8,10,3,15,7,2] [] [] t210061 = true := by
  decide +kernel
def t210060 : CertTree := (.conflictDup 3 5 5 8)
theorem t210060_ok : checkTreeNode 12 85 16 [4,1,11,15,6,8,10,3,0,7,2] [] [] t210060 = true := by
  decide +kernel
def t210059 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210059_ok : checkTreeNode 12 85 16 [4,1,11,0,6,8,10,3,0,7,2] [15] [] t210059 = true := by
  decide +kernel
def t207597 : CertTree := (.conflictDup 5 8 8 10)
theorem t207597_ok : checkTreeNode 12 85 15 [4,1,12,0,6,10,8,3,14,7,2] [] [] t207597 = true := by
  decide +kernel
def t207596 : CertTree := (.conflictDup 1 4 4 8)
theorem t207596_ok : checkTreeNode 12 85 15 [4,1,12,14,6,10,8,3,0,7,2] [] [] t207596 = true := by
  decide +kernel
def t207595 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207595_ok : checkTreeNode 12 85 15 [4,1,12,0,6,10,8,3,0,7,2] [14] [] t207595 = true := by
  decide +kernel
def t207594 : CertTree := (.branch false t210059 [(3,t210060),(8,t210061)])
theorem t207594_ok : checkTreeNode 12 85 15 [4,1,11,0,6,8,10,3,0,7,2] [] [] t207594 = true := by
  dsimp only [t207594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210059_ok,t210060_ok,t210061_ok]
  decide +kernel
def t207593 : CertTree := (.conflictDup 5 7 7 10)
theorem t207593_ok : checkTreeNode 12 85 15 [4,1,0,9,6,7,14,3,8,10,2] [] [] t207593 = true := by
  decide +kernel
def t207592 : CertTree := (.conflictDup 2 4 7 11)
theorem t207592_ok : checkTreeNode 12 85 15 [4,1,14,9,6,7,0,3,8,10,2] [] [] t207592 = true := by
  decide +kernel
def t207591 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207591_ok : checkTreeNode 12 85 15 [4,1,0,9,6,7,0,3,8,10,2] [14] [] t207591 = true := by
  decide +kernel
def t200686 : CertTree := (.branch false t207595 [(3,t207596),(8,t207597)])
theorem t200686_ok : checkTreeNode 12 85 14 [4,1,12,0,6,10,8,3,0,7,2] [] [] t200686 = true := by
  dsimp only [t200686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207595_ok,t207596_ok,t207597_ok]
  decide +kernel
def t200685 : CertTree := (.advance 4 6 t207594)
theorem t200685_ok : checkTreeNode 12 85 14 [4,1,11,0,6,8,10,3,0,7,2] [] [] t200685 = true := by
  dsimp only [t200685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207594_ok]
  decide +kernel
def t200684 : CertTree := (.branch false t207591 [(2,t207592),(6,t207593)])
theorem t200684_ok : checkTreeNode 12 85 14 [4,1,0,9,6,7,0,3,8,10,2] [] [] t200684 = true := by
  dsimp only [t200684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207591_ok,t207592_ok,t207593_ok]
  decide +kernel
def t184612 : CertTree := (.conflictDup 5 8 8 11)
theorem t184612_ok : checkTreeNode 12 85 13 [4,1,0,0,6,10,8,3,12,7,2] [] [] t184612 = true := by
  decide +kernel
def t184611 : CertTree := (.conflictDup 3 5 5 7)
theorem t184611_ok : checkTreeNode 12 85 13 [4,1,0,12,6,10,8,3,0,7,2] [] [] t184611 = true := by
  decide +kernel
def t184610 : CertTree := (.advance 1 3 t200686)
theorem t184610_ok : checkTreeNode 12 85 13 [4,1,12,0,6,10,8,3,0,7,2] [] [] t184610 = true := by
  dsimp only [t184610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200686_ok]
  decide +kernel
def t184609 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184609_ok : checkTreeNode 12 85 13 [4,1,0,0,6,10,8,3,0,7,2] [12] [] t184609 = true := by
  decide +kernel
def t184608 : CertTree := (.conflictDup 5 8 8 11)
theorem t184608_ok : checkTreeNode 12 85 13 [4,1,0,11,6,8,10,3,12,7,2] [] [] t184608 = true := by
  decide +kernel
def t184607 : CertTree := (.conflictDup 1 3 6 8)
theorem t184607_ok : checkTreeNode 12 85 13 [4,1,12,11,6,8,10,3,0,7,2] [] [] t184607 = true := by
  decide +kernel
def t184606 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184606_ok : checkTreeNode 12 85 13 [4,1,0,11,6,8,10,3,0,7,2] [12] [] t184606 = true := by
  decide +kernel
def t184605 : CertTree := (.advance 6 8 t200685)
theorem t184605_ok : checkTreeNode 12 85 13 [4,1,11,0,6,8,10,3,0,7,2] [] [] t184605 = true := by
  dsimp only [t184605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200685_ok]
  decide +kernel
def t184604 : CertTree := (.conflictDup 0 3 7 9)
theorem t184604_ok : checkTreeNode 12 85 13 [4,1,10,0,6,8,0,3,12,7,2] [] [] t184604 = true := by
  decide +kernel
def t184603 : CertTree := (.conflictDup 0 3 6 8)
theorem t184603_ok : checkTreeNode 12 85 13 [4,1,10,0,6,8,12,3,0,7,2] [] [] t184603 = true := by
  decide +kernel
def t184602 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t184602_ok : checkTreeNode 12 85 13 [4,1,10,12,6,8,0,3,0,7,2] [] [] t184602 = true := by
  decide +kernel
def t184601 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t184601_ok : checkTreeNode 12 85 13 [4,1,10,0,6,8,0,3,0,7,2] [12] [] t184601 = true := by
  decide +kernel
def t184600 : CertTree := (.advance 4 6 t200684)
theorem t184600_ok : checkTreeNode 12 85 13 [4,1,0,9,6,7,0,3,8,10,2] [] [] t184600 = true := by
  dsimp only [t184600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200684_ok]
  decide +kernel
def t155207 : CertTree := (.branch false t184609 [(2,t184610),(3,t184611),(8,t184612)])
theorem t155207_ok : checkTreeNode 12 85 12 [4,1,0,0,6,10,8,3,0,7,2] [] [] t155207 = true := by
  dsimp only [t155207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184609_ok,t184610_ok,t184611_ok,t184612_ok]
  decide +kernel
def t155206 : CertTree := (.conflictDup 5 7 8 11)
theorem t155206_ok : checkTreeNode 12 85 12 [4,1,0,0,6,8,11,3,10,7,2] [] [] t155206 = true := by
  decide +kernel
def t155205 : CertTree := (.conflictDup 3 5 8 10)
theorem t155205_ok : checkTreeNode 12 85 12 [4,1,0,11,6,8,0,3,10,7,2] [] [] t155205 = true := by
  decide +kernel
def t155204 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t155204_ok : checkTreeNode 12 85 12 [4,1,11,0,6,8,0,3,10,7,2] [] [] t155204 = true := by
  decide +kernel
def t155203 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155203_ok : checkTreeNode 12 85 12 [4,1,0,0,6,8,0,3,10,7,2] [11] [] t155203 = true := by
  decide +kernel
def t155202 : CertTree := (.conflictDup 5 7 8 10)
theorem t155202_ok : checkTreeNode 12 85 12 [4,1,0,0,6,8,10,3,11,7,2] [] [] t155202 = true := by
  decide +kernel
def t155201 : CertTree := (.branch false t184606 [(2,t184607),(8,t184608)])
theorem t155201_ok : checkTreeNode 12 85 12 [4,1,0,11,6,8,10,3,0,7,2] [] [] t155201 = true := by
  dsimp only [t155201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184606_ok,t184607_ok,t184608_ok]
  decide +kernel
def t155200 : CertTree := (.advance 1 3 t184605)
theorem t155200_ok : checkTreeNode 12 85 12 [4,1,11,0,6,8,10,3,0,7,2] [] [] t155200 = true := by
  dsimp only [t155200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184605_ok]
  decide +kernel
def t155199 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155199_ok : checkTreeNode 12 85 12 [4,1,0,0,6,8,10,3,0,7,2] [11] [] t155199 = true := by
  decide +kernel
def t155198 : CertTree := (.conflictDup 4 6 7 9)
theorem t155198_ok : checkTreeNode 12 85 12 [4,1,0,10,6,8,0,3,11,7,2] [] [] t155198 = true := by
  decide +kernel
def t155197 : CertTree := (.conflictDup 4 6 6 8)
theorem t155197_ok : checkTreeNode 12 85 12 [4,1,0,10,6,8,11,3,0,7,2] [] [] t155197 = true := by
  decide +kernel
def t155196 : CertTree := (.conflictDup 0 3 3 5)
theorem t155196_ok : checkTreeNode 12 85 12 [4,1,11,10,6,8,0,3,0,7,2] [] [] t155196 = true := by
  decide +kernel
def t155195 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155195_ok : checkTreeNode 12 85 12 [4,1,0,10,6,8,0,3,0,7,2] [11] [] t155195 = true := by
  decide +kernel
def t155194 : CertTree := (.branch false t184601 [(3,t184602),(6,t184603),(8,t184604)])
theorem t155194_ok : checkTreeNode 12 85 12 [4,1,10,0,6,8,0,3,0,7,2] [] [] t155194 = true := by
  dsimp only [t155194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184601_ok,t184602_ok,t184603_ok,t184604_ok]
  decide +kernel
def t155193 : CertTree := (.conflictDup 3 5 6 8)
theorem t155193_ok : checkTreeNode 12 85 12 [4,1,0,8,6,0,11,3,10,7,2] [] [] t155193 = true := by
  decide +kernel
def t155192 : CertTree := (.conflictDup 4 6 8 10)
theorem t155192_ok : checkTreeNode 12 85 12 [4,1,0,8,6,11,0,3,10,7,2] [] [] t155192 = true := by
  decide +kernel
def t155191 : CertTree := (.conflictDup 2 4 8 11)
theorem t155191_ok : checkTreeNode 12 85 12 [4,1,11,8,6,0,0,3,10,7,2] [] [] t155191 = true := by
  decide +kernel
def t155190 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155190_ok : checkTreeNode 12 85 12 [4,1,0,8,6,0,0,3,10,7,2] [11] [] t155190 = true := by
  decide +kernel
def t155189 : CertTree := (.conflictDup 3 5 7 9)
theorem t155189_ok : checkTreeNode 12 85 12 [4,1,0,8,6,10,0,3,11,7,2] [] [] t155189 = true := by
  decide +kernel
def t155188 : CertTree := (.conflictDup 3 5 6 8)
theorem t155188_ok : checkTreeNode 12 85 12 [4,1,0,8,6,10,11,3,0,7,2] [] [] t155188 = true := by
  decide +kernel
def t155187 : CertTree := (.conflictDup 0 3 4 6)
theorem t155187_ok : checkTreeNode 12 85 12 [4,1,11,8,6,10,0,3,0,7,2] [] [] t155187 = true := by
  decide +kernel
def t155186 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155186_ok : checkTreeNode 12 85 12 [4,1,0,8,6,10,0,3,0,7,2] [11] [] t155186 = true := by
  decide +kernel
def t155185 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155185_ok : checkTreeNode 12 85 12 [4,1,0,0,6,7,11,3,9,8,2] [] [] t155185 = true := by
  decide +kernel
def t155184 : CertTree := (.conflictDup 3 5 8 10)
theorem t155184_ok : checkTreeNode 12 85 12 [4,1,0,11,6,7,0,3,9,8,2] [] [] t155184 = true := by
  decide +kernel
def t155183 : CertTree := (.conflictDup 1 3 7 9)
theorem t155183_ok : checkTreeNode 12 85 12 [4,1,11,0,6,7,0,3,9,8,2] [] [] t155183 = true := by
  decide +kernel
def t155182 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155182_ok : checkTreeNode 12 85 12 [4,1,0,0,6,7,0,3,9,8,2] [11] [] t155182 = true := by
  decide +kernel
def t155181 : CertTree := (.conflictDup 5 8 8 10)
theorem t155181_ok : checkTreeNode 12 85 12 [4,1,0,0,6,7,9,3,11,8,2] [] [] t155181 = true := by
  decide +kernel
def t155180 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155180_ok : checkTreeNode 12 85 12 [4,1,0,11,6,7,9,3,0,8,2] [] [] t155180 = true := by
  decide +kernel
def t155179 : CertTree := (.conflictDup 1 3 6 8)
theorem t155179_ok : checkTreeNode 12 85 12 [4,1,11,0,6,7,9,3,0,8,2] [] [] t155179 = true := by
  decide +kernel
def t155178 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155178_ok : checkTreeNode 12 85 12 [4,1,0,0,6,7,9,3,0,8,2] [11] [] t155178 = true := by
  decide +kernel
def t155177 : CertTree := (.conflictDup 3 6 7 10)
theorem t155177_ok : checkTreeNode 12 85 12 [4,1,0,9,6,7,0,3,11,8,2] [] [] t155177 = true := by
  decide +kernel
def t155176 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155176_ok : checkTreeNode 12 85 12 [4,1,0,9,6,7,11,3,0,8,2] [] [] t155176 = true := by
  decide +kernel
def t155175 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t155175_ok : checkTreeNode 12 85 12 [4,1,11,9,6,7,0,3,0,8,2] [] [] t155175 = true := by
  decide +kernel
def t155174 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155174_ok : checkTreeNode 12 85 12 [4,1,0,9,6,7,0,3,0,8,2] [11] [] t155174 = true := by
  decide +kernel
def t155173 : CertTree := (.advance 9 11 t184600)
theorem t155173_ok : checkTreeNode 12 85 12 [4,1,0,9,6,7,0,3,8,10,2] [] [] t155173 = true := by
  dsimp only [t155173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184600_ok]
  decide +kernel
def t155172 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155172_ok : checkTreeNode 12 85 12 [4,1,0,7,6,0,11,3,9,8,2] [] [] t155172 = true := by
  decide +kernel
def t155171 : CertTree := (.conflictDup 4 6 8 10)
theorem t155171_ok : checkTreeNode 12 85 12 [4,1,0,7,6,11,0,3,9,8,2] [] [] t155171 = true := by
  decide +kernel
def t155170 : CertTree := (.conflictDup 1 4 8 11)
theorem t155170_ok : checkTreeNode 12 85 12 [4,1,11,7,6,0,0,3,9,8,2] [] [] t155170 = true := by
  decide +kernel
def t155169 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155169_ok : checkTreeNode 12 85 12 [4,1,0,7,6,0,0,3,9,8,2] [11] [] t155169 = true := by
  decide +kernel
def t155168 : CertTree := (.conflictDup 3 6 7 10)
theorem t155168_ok : checkTreeNode 12 85 12 [4,1,0,7,6,9,0,3,11,8,2] [] [] t155168 = true := by
  decide +kernel
def t155167 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155167_ok : checkTreeNode 12 85 12 [4,1,0,7,6,9,11,3,0,8,2] [] [] t155167 = true := by
  decide +kernel
def t155166 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155166_ok : checkTreeNode 12 85 12 [4,1,11,7,6,9,0,3,0,8,2] [] [] t155166 = true := by
  decide +kernel
def t155165 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155165_ok : checkTreeNode 12 85 12 [4,1,0,7,6,9,0,3,0,8,2] [11] [] t155165 = true := by
  decide +kernel
def t115135 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t115135_ok : checkTreeNode 12 85 11 [4,1,0,0,6,0,8,3,10,7,2] [] [] t115135 = true := by
  decide +kernel
def t115134 : CertTree := (.advance 6 8 t155207)
theorem t115134_ok : checkTreeNode 12 85 11 [4,1,0,0,6,10,8,3,0,7,2] [] [] t115134 = true := by
  dsimp only [t115134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155207_ok]
  decide +kernel
def t115133 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t115133_ok : checkTreeNode 12 85 11 [4,1,0,10,6,0,8,3,0,7,2] [] [] t115133 = true := by
  decide +kernel
def t115132 : CertTree := (.conflictDup 1 3 6 8)
theorem t115132_ok : checkTreeNode 12 85 11 [4,1,10,0,6,0,8,3,0,7,2] [] [] t115132 = true := by
  decide +kernel
def t115131 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t115131_ok : checkTreeNode 12 85 11 [4,1,0,0,6,0,8,3,0,7,2] [10] [] t115131 = true := by
  decide +kernel
def t115130 : CertTree := (.branch false t155203 [(2,t155204),(3,t155205),(6,t155206)])
theorem t115130_ok : checkTreeNode 12 85 11 [4,1,0,0,6,8,0,3,10,7,2] [] [] t115130 = true := by
  dsimp only [t115130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155203_ok,t155204_ok,t155205_ok,t155206_ok]
  decide +kernel
def t115129 : CertTree := (.branch false t155199 [(2,t155200),(3,t155201),(8,t155202)])
theorem t115129_ok : checkTreeNode 12 85 11 [4,1,0,0,6,8,10,3,0,7,2] [] [] t115129 = true := by
  dsimp only [t115129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155199_ok,t155200_ok,t155201_ok,t155202_ok]
  decide +kernel
def t115128 : CertTree := (.branch false t155195 [(2,t155196),(6,t155197),(8,t155198)])
theorem t115128_ok : checkTreeNode 12 85 11 [4,1,0,10,6,8,0,3,0,7,2] [] [] t115128 = true := by
  dsimp only [t115128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155195_ok,t155196_ok,t155197_ok,t155198_ok]
  decide +kernel
def t115127 : CertTree := (.advance 1 3 t155194)
theorem t115127_ok : checkTreeNode 12 85 11 [4,1,10,0,6,8,0,3,0,7,2] [] [] t115127 = true := by
  dsimp only [t115127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155194_ok]
  decide +kernel
def t115126 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115126_ok : checkTreeNode 12 85 11 [4,1,0,0,6,8,0,3,0,7,2] [10] [] t115126 = true := by
  decide +kernel
def t115125 : CertTree := (.branch false t155190 [(2,t155191),(5,t155192),(6,t155193)])
theorem t115125_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,0,3,10,7,2] [] [] t115125 = true := by
  dsimp only [t115125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155190_ok,t155191_ok,t155192_ok,t155193_ok]
  decide +kernel
def t115124 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t115124_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,10,3,0,7,2] [] [] t115124 = true := by
  decide +kernel
def t115123 : CertTree := (.branch false t155186 [(2,t155187),(6,t155188),(8,t155189)])
theorem t115123_ok : checkTreeNode 12 85 11 [4,1,0,8,6,10,0,3,0,7,2] [] [] t115123 = true := by
  dsimp only [t115123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155186_ok,t155187_ok,t155188_ok,t155189_ok]
  decide +kernel
def t115122 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t115122_ok : checkTreeNode 12 85 11 [4,1,10,8,6,0,0,3,0,7,2] [] [] t115122 = true := by
  decide +kernel
def t115121 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115121_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,0,3,0,7,2] [10] [] t115121 = true := by
  decide +kernel
def t115120 : CertTree := (.branch false t155182 [(2,t155183),(3,t155184),(6,t155185)])
theorem t115120_ok : checkTreeNode 12 85 11 [4,1,0,0,6,7,0,3,9,8,2] [] [] t115120 = true := by
  dsimp only [t115120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155182_ok,t155183_ok,t155184_ok,t155185_ok]
  decide +kernel
def t115119 : CertTree := (.branch false t155178 [(2,t155179),(3,t155180),(8,t155181)])
theorem t115119_ok : checkTreeNode 12 85 11 [4,1,0,0,6,7,9,3,0,8,2] [] [] t115119 = true := by
  dsimp only [t115119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155178_ok,t155179_ok,t155180_ok,t155181_ok]
  decide +kernel
def t115118 : CertTree := (.branch false t155174 [(2,t155175),(6,t155176),(8,t155177)])
theorem t115118_ok : checkTreeNode 12 85 11 [4,1,0,9,6,7,0,3,0,8,2] [] [] t115118 = true := by
  dsimp only [t115118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155174_ok,t155175_ok,t155176_ok,t155177_ok]
  decide +kernel
def t115117 : CertTree := (.advance 7 9 t155173)
theorem t115117_ok : checkTreeNode 12 85 11 [4,1,0,9,6,7,0,3,8,10,2] [] [] t115117 = true := by
  dsimp only [t115117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155173_ok]
  decide +kernel
def t115116 : CertTree := (.conflictDup 4 6 6 8)
theorem t115116_ok : checkTreeNode 12 85 11 [4,1,0,9,6,7,10,3,8,0,2] [] [] t115116 = true := by
  decide +kernel
def t115115 : CertTree := (.conflictDup 1 3 7 9)
theorem t115115_ok : checkTreeNode 12 85 11 [4,1,10,9,6,7,0,3,8,0,2] [] [] t115115 = true := by
  decide +kernel
def t115114 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115114_ok : checkTreeNode 12 85 11 [4,1,0,9,6,7,0,3,8,0,2] [10] [] t115114 = true := by
  decide +kernel
def t115113 : CertTree := (.conflictDup 3 6 8 11)
theorem t115113_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,0,3,10,9,2] [] [] t115113 = true := by
  decide +kernel
def t115112 : CertTree := (.conflictDup 4 6 6 8)
theorem t115112_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,10,3,0,9,2] [] [] t115112 = true := by
  decide +kernel
def t115111 : CertTree := (.conflictDup 1 3 9 11)
theorem t115111_ok : checkTreeNode 12 85 11 [4,1,10,8,6,7,0,3,0,9,2] [] [] t115111 = true := by
  decide +kernel
def t115110 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t115110_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,0,3,0,9,2] [10] [] t115110 = true := by
  decide +kernel
def t115109 : CertTree := (.branch false t155169 [(2,t155170),(5,t155171),(6,t155172)])
theorem t115109_ok : checkTreeNode 12 85 11 [4,1,0,7,6,0,0,3,9,8,2] [] [] t115109 = true := by
  dsimp only [t115109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155169_ok,t155170_ok,t155171_ok,t155172_ok]
  decide +kernel
def t115108 : CertTree := (.branch false t155165 [(2,t155166),(6,t155167),(8,t155168)])
theorem t115108_ok : checkTreeNode 12 85 11 [4,1,0,7,6,9,0,3,0,8,2] [] [] t115108 = true := by
  dsimp only [t115108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155165_ok,t155166_ok,t155167_ok,t155168_ok]
  decide +kernel
def t75921 : CertTree := (.branch false t115131 [(2,t115132),(3,t115133),(5,t115134),(8,t115135)])
theorem t75921_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,8,3,0,7,2] [] [] t75921 = true := by
  dsimp only [t75921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115131_ok,t115132_ok,t115133_ok,t115134_ok,t115135_ok]
  decide +kernel
def t75920 : CertTree := (.branch false t115126 [(2,t115127),(3,t115128),(6,t115129),(8,t115130)])
theorem t75920_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,0,3,0,7,2] [] [] t75920 = true := by
  dsimp only [t75920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115126_ok,t115127_ok,t115128_ok,t115129_ok,t115130_ok]
  decide +kernel
def t75919 : CertTree := (.branch false t115121 [(2,t115122),(5,t115123),(6,t115124),(8,t115125)])
theorem t75919_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,0,3,0,7,2] [] [] t75919 = true := by
  dsimp only [t75919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115121_ok,t115122_ok,t115123_ok,t115124_ok,t115125_ok]
  decide +kernel
def t75918 : CertTree := (.advance 9 11 t115120)
theorem t75918_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,0,3,9,8,2] [] [] t75918 = true := by
  dsimp only [t75918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115120_ok]
  decide +kernel
def t75917 : CertTree := (.advance 9 11 t115119)
theorem t75917_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,9,3,0,8,2] [] [] t75917 = true := by
  dsimp only [t75917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115119_ok]
  decide +kernel
def t75916 : CertTree := (.advance 9 11 t115118)
theorem t75916_ok : checkTreeNode 12 85 10 [4,1,0,9,6,7,0,3,0,8,2] [] [] t75916 = true := by
  dsimp only [t75916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115118_ok]
  decide +kernel
def t75915 : CertTree := (.conflictDup 1 3 9 11)
theorem t75915_ok : checkTreeNode 12 85 10 [4,1,9,0,6,7,0,3,0,8,2] [] [] t75915 = true := by
  decide +kernel
def t75914 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t75914_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,0,3,0,8,2] [9] [] t75914 = true := by
  decide +kernel
def t75913 : CertTree := (.conflictDup 7 9 9 11)
theorem t75913_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,0,3,8,9,2] [] [] t75913 = true := by
  decide +kernel
def t75912 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75912_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,9,3,8,0,2] [] [] t75912 = true := by
  decide +kernel
def t75911 : CertTree := (.branch false t115114 [(2,t115115),(6,t115116),(9,t115117)])
theorem t75911_ok : checkTreeNode 12 85 10 [4,1,0,9,6,7,0,3,8,0,2] [] [] t75911 = true := by
  dsimp only [t75911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115114_ok,t115115_ok,t115116_ok,t115117_ok]
  decide +kernel
def t75910 : CertTree := (.dual 10001 [(625,p 0xb96a48b520992730839468c41862082902),(938,p 0x5a944473982108),(2187,p 0x16a50739c2108)] [])
theorem t75910_ok : checkTreeNode 12 85 10 [4,1,9,0,6,7,0,3,8,0,2] [] [] t75910 = true := by
  decide +kernel
def t75909 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75909_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,0,3,8,0,2] [9] [] t75909 = true := by
  decide +kernel
def t75908 : CertTree := (.branch false t115110 [(2,t115111),(6,t115112),(8,t115113)])
theorem t75908_ok : checkTreeNode 12 85 10 [4,1,0,8,6,7,0,3,0,9,2] [] [] t75908 = true := by
  dsimp only [t75908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115110_ok,t115111_ok,t115112_ok,t115113_ok]
  decide +kernel
def t75907 : CertTree := (.dual 23 [(1,p 0xb96a48b520b94730939441c834618830c2),(1,p 0xb96a48b520992730839439c834618828c2)] [])
theorem t75907_ok : checkTreeNode 12 85 10 [4,1,0,8,6,7,0,3,9,0,2] [] [] t75907 = true := by
  decide +kernel
def t75906 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t75906_ok : checkTreeNode 12 85 10 [4,1,0,8,6,7,9,3,0,0,2] [] [] t75906 = true := by
  decide +kernel
def t75905 : CertTree := (.conflictDup 0 3 3 5)
theorem t75905_ok : checkTreeNode 12 85 10 [4,1,9,8,6,7,0,3,0,0,2] [] [] t75905 = true := by
  decide +kernel
def t75904 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t75904_ok : checkTreeNode 12 85 10 [4,1,0,8,6,7,0,3,0,0,2] [9] [] t75904 = true := by
  decide +kernel
def t75903 : CertTree := (.advance 9 11 t115109)
theorem t75903_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,0,3,9,8,2] [] [] t75903 = true := by
  dsimp only [t75903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115109_ok]
  decide +kernel
def t75902 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t75902_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,9,3,0,8,2] [] [] t75902 = true := by
  decide +kernel
def t75901 : CertTree := (.advance 9 11 t115108)
theorem t75901_ok : checkTreeNode 12 85 10 [4,1,0,7,6,9,0,3,0,8,2] [] [] t75901 = true := by
  dsimp only [t75901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115108_ok]
  decide +kernel
def t75900 : CertTree := (.conflictDup 1 3 9 11)
theorem t75900_ok : checkTreeNode 12 85 10 [4,1,9,7,6,0,0,3,0,8,2] [] [] t75900 = true := by
  decide +kernel
def t75899 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t75899_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,0,3,0,8,2] [9] [] t75899 = true := by
  decide +kernel
def t40961 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t40961_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,0,3,8,7,2] [] [] t40961 = true := by
  decide +kernel
def t40960 : CertTree := (.advance 9 11 t75921)
theorem t40960_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,8,3,0,7,2] [] [] t40960 = true := by
  dsimp only [t40960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75921_ok]
  decide +kernel
def t40959 : CertTree := (.advance 9 11 t75920)
theorem t40959_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,0,3,0,7,2] [] [] t40959 = true := by
  dsimp only [t40959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75920_ok]
  decide +kernel
def t40958 : CertTree := (.advance 9 11 t75919)
theorem t40958_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,0,3,0,7,2] [] [] t40958 = true := by
  dsimp only [t40958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75919_ok]
  decide +kernel
def t40957 : CertTree := (.conflictDup 1 3 9 11)
theorem t40957_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,0,3,0,7,2] [] [] t40957 = true := by
  decide +kernel
def t40956 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40956_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,0,3,0,7,2] [8] [] t40956 = true := by
  decide +kernel
def t40955 : CertTree := (.conflictDup 6 8 9 11)
theorem t40955_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,3,0,8,2] [] [] t40955 = true := by
  decide +kernel
def t40954 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40954_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,3,8,0,2] [] [] t40954 = true := by
  decide +kernel
def t40953 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t40953_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,7,3,0,0,2] [] [] t40953 = true := by
  decide +kernel
def t40952 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40952_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,7,3,0,0,2] [] [] t40952 = true := by
  decide +kernel
def t40951 : CertTree := (.dual 10000 [(270,p 0x175cb4a0524e4c831468a41852082902),(811,p 0x175cb4a04a4e44831468a41852082902),(270,p 0xba64a503c63142108),(1352,p 0x5c94a4318c)] [])
theorem t40951_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,7,3,0,0,2] [] [] t40951 = true := by
  decide +kernel
def t40950 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40950_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,3,0,0,2] [8] [] t40950 = true := by
  decide +kernel
def t40949 : CertTree := (.branch false t75914 [(2,t75915),(3,t75916),(6,t75917),(8,t75918)])
theorem t40949_ok : checkTreeNode 12 85 9 [4,1,0,0,6,7,0,3,0,8,2] [] [] t40949 = true := by
  dsimp only [t40949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75914_ok,t75915_ok,t75916_ok,t75917_ok,t75918_ok]
  decide +kernel
def t40948 : CertTree := (.branch false t75909 [(2,t75910),(3,t75911),(6,t75912),(9,t75913)])
theorem t40948_ok : checkTreeNode 12 85 9 [4,1,0,0,6,7,0,3,8,0,2] [] [] t40948 = true := by
  dsimp only [t40948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75909_ok,t75910_ok,t75911_ok,t75912_ok,t75913_ok]
  decide +kernel
def t40947 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t40947_ok : checkTreeNode 12 85 9 [4,1,0,0,6,7,8,3,0,0,2] [] [] t40947 = true := by
  decide +kernel
def t40946 : CertTree := (.branch false t75904 [(2,t75905),(6,t75906),(8,t75907),(9,t75908)])
theorem t40946_ok : checkTreeNode 12 85 9 [4,1,0,8,6,7,0,3,0,0,2] [] [] t40946 = true := by
  dsimp only [t40946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75904_ok,t75905_ok,t75906_ok,t75907_ok,t75908_ok]
  decide +kernel
def t40945 : CertTree := (.conflictDup 0 3 4 6)
theorem t40945_ok : checkTreeNode 12 85 9 [4,1,8,0,6,7,0,3,0,0,2] [] [] t40945 = true := by
  decide +kernel
def t40944 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40944_ok : checkTreeNode 12 85 9 [4,1,0,0,6,7,0,3,0,0,2] [8] [] t40944 = true := by
  decide +kernel
def t40943 : CertTree := (.branch false t75899 [(2,t75900),(5,t75901),(6,t75902),(8,t75903)])
theorem t40943_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,3,0,8,2] [] [] t40943 = true := by
  dsimp only [t40943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75899_ok,t75900_ok,t75901_ok,t75902_ok,t75903_ok]
  decide +kernel
def t40942 : CertTree := (.dual 10003 [(71,p 0x172d4916a4174c9314418834618828c2),(358,p 0x172d4916a4174c831439882c518828c2),(857,p 0x172d4916a41344731431882c418820c2),(714,p 0xb528318c)] [])
theorem t40942_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,3,8,0,2] [] [] t40942 = true := by
  decide +kernel
def t40941 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40941_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,8,3,0,0,2] [] [] t40941 = true := by
  decide +kernel
def t40940 : CertTree := (.dual 10002 [(526,p 0x175cb4a0b92730839441c834618828c2),(527,p 0xbae5a504c839841ca2c518820c2),(1052,p 0x2a4a52)] [])
theorem t40940_ok : checkTreeNode 12 85 9 [4,1,0,7,6,8,0,3,0,0,2] [] [] t40940 = true := by
  decide +kernel
def t40939 : CertTree := (.conflictDup 0 3 3 5)
theorem t40939_ok : checkTreeNode 12 85 9 [4,1,8,7,6,0,0,3,0,0,2] [] [] t40939 = true := by
  decide +kernel
def t40938 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t40938_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,3,0,0,2] [8] [] t40938 = true := by
  decide +kernel
def t20110 : CertTree := (.branch false t40956 [(2,t40957),(3,t40958),(5,t40959),(6,t40960),(8,t40961)])
theorem t20110_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,3,0,7,2] [] [] t20110 = true := by
  dsimp only [t20110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40956_ok,t40957_ok,t40958_ok,t40959_ok,t40960_ok,t40961_ok]
  decide +kernel
def t20109 : CertTree := (.dual 25 [(1,p 0x2e5a922d482a990628d2c518820c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482688c628d24418818c2)] [])
theorem t20109_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,3,7,0,2] [] [] t20109 = true := by
  decide +kernel
def t20108 : CertTree := (.branch false t40950 [(2,t40951),(3,t40952),(5,t40953),(8,t40954),(9,t40955)])
theorem t20108_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,7,3,0,0,2] [] [] t20108 = true := by
  dsimp only [t20108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40950_ok,t40951_ok,t40952_ok,t40953_ok,t40954_ok,t40955_ok]
  decide +kernel
def t20107 : CertTree := (.branch false t40944 [(2,t40945),(3,t40946),(6,t40947),(8,t40948),(9,t40949)])
theorem t20107_ok : checkTreeNode 12 85 8 [4,1,0,0,6,7,0,3,0,0,2] [] [] t20107 = true := by
  dsimp only [t20107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40944_ok,t40945_ok,t40946_ok,t40947_ok,t40948_ok,t40949_ok]
  decide +kernel
def t20106 : CertTree := (.branch false t40938 [(2,t40939),(5,t40940),(6,t40941),(8,t40942),(9,t40943)])
theorem t20106_ok : checkTreeNode 12 85 8 [4,1,0,7,6,0,0,3,0,0,2] [] [] t20106 = true := by
  dsimp only [t20106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40938_ok,t40939_ok,t40940_ok,t40941_ok,t40942_ok,t40943_ok]
  decide +kernel
def t20105 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t20105_ok : checkTreeNode 12 85 8 [4,1,7,0,6,0,0,3,0,0,2] [] [] t20105 = true := by
  decide +kernel
def t20104 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t20104_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,3,0,0,2] [7] [] t20104 = true := by
  decide +kernel
def t9152 : CertTree := (.branch false t20104 [(2,t20105),(3,t20106),(5,t20107),(6,t20108),(8,t20109),(9,t20110)])
theorem t9152_ok : checkTreeNode 12 85 7 [4,1,0,0,6,0,0,3,0,0,2] [] [] t9152 = true := by
  dsimp only [t9152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20104_ok,t20105_ok,t20106_ok,t20107_ok,t20108_ok,t20109_ok,t20110_ok]
  decide +kernel
end Pure12L85
