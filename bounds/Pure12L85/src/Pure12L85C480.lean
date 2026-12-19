import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201817 : CertTree := (.conflictDup 5 7 7 10)
theorem t201817_ok : checkTreeNode 12 85 15 [1,2,0,10,9,6,14,8,5,7,4] [] [] t201817 = true := by
  decide +kernel
def t201816 : CertTree := (.conflictDup 1 3 8 11)
theorem t201816_ok : checkTreeNode 12 85 15 [1,2,14,10,9,6,0,8,5,7,4] [] [] t201816 = true := by
  decide +kernel
def t201815 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201815_ok : checkTreeNode 12 85 15 [1,2,0,10,9,6,0,8,5,7,4] [14] [] t201815 = true := by
  decide +kernel
def t187163 : CertTree := (.branch false t201815 [(2,t201816),(6,t201817)])
theorem t187163_ok : checkTreeNode 12 85 14 [1,2,0,10,9,6,0,8,5,7,4] [] [] t187163 = true := by
  dsimp only [t187163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201815_ok,t201816_ok,t201817_ok]
  decide +kernel
def t187162 : CertTree := (.conflictDup 3 6 7 10)
theorem t187162_ok : checkTreeNode 12 85 14 [1,2,0,10,9,6,8,13,5,7,4] [] [] t187162 = true := by
  decide +kernel
def t187161 : CertTree := (.conflictDup 0 3 8 11)
theorem t187161_ok : checkTreeNode 12 85 14 [1,2,13,10,9,6,8,0,5,7,4] [] [] t187161 = true := by
  decide +kernel
def t187160 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187160_ok : checkTreeNode 12 85 14 [1,2,0,10,9,6,8,0,5,7,4] [13] [] t187160 = true := by
  decide +kernel
def t187159 : CertTree := (.conflictDup 3 5 7 9)
theorem t187159_ok : checkTreeNode 12 85 14 [1,2,0,10,8,6,9,13,5,7,4] [] [] t187159 = true := by
  decide +kernel
def t187158 : CertTree := (.conflictDup 0 3 8 11)
theorem t187158_ok : checkTreeNode 12 85 14 [1,2,13,10,8,6,9,0,5,7,4] [] [] t187158 = true := by
  decide +kernel
def t187157 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187157_ok : checkTreeNode 12 85 14 [1,2,0,10,8,6,9,0,5,7,4] [13] [] t187157 = true := by
  decide +kernel
def t187156 : CertTree := (.conflictDup 3 6 6 8)
theorem t187156_ok : checkTreeNode 12 85 14 [1,2,0,9,8,6,13,10,5,7,4] [] [] t187156 = true := by
  decide +kernel
def t187155 : CertTree := (.conflictDup 0 3 8 11)
theorem t187155_ok : checkTreeNode 12 85 14 [1,2,13,9,8,6,0,10,5,7,4] [] [] t187155 = true := by
  decide +kernel
def t187154 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187154_ok : checkTreeNode 12 85 14 [1,2,0,9,8,6,0,10,5,7,4] [13] [] t187154 = true := by
  decide +kernel
def t159246 : CertTree := (.advance 7 9 t187163)
theorem t159246_ok : checkTreeNode 12 85 13 [1,2,0,10,9,6,0,8,5,7,4] [] [] t159246 = true := by
  dsimp only [t159246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187163_ok]
  decide +kernel
def t159245 : CertTree := (.branch false t187160 [(2,t187161),(7,t187162)])
theorem t159245_ok : checkTreeNode 12 85 13 [1,2,0,10,9,6,8,0,5,7,4] [] [] t159245 = true := by
  dsimp only [t159245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187160_ok,t187161_ok,t187162_ok]
  decide +kernel
def t159244 : CertTree := (.branch false t187157 [(2,t187158),(7,t187159)])
theorem t159244_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,9,0,5,7,4] [] [] t159244 = true := by
  dsimp only [t159244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187157_ok,t187158_ok,t187159_ok]
  decide +kernel
def t159243 : CertTree := (.branch false t187154 [(2,t187155),(6,t187156)])
theorem t159243_ok : checkTreeNode 12 85 13 [1,2,0,9,8,6,0,10,5,7,4] [] [] t159243 = true := by
  dsimp only [t159243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187154_ok,t187155_ok,t187156_ok]
  decide +kernel
def t159242 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t159242_ok : checkTreeNode 12 85 13 [1,2,8,0,9,6,7,0,5,12,4] [] [] t159242 = true := by
  decide +kernel
def t159241 : CertTree := (.dual 11 [(2,p 0x5cb52458841842082102),(1,p 0x5ca5242108)] [])
theorem t159241_ok : checkTreeNode 12 85 13 [1,2,8,0,9,6,7,12,5,0,4] [] [] t159241 = true := by
  decide +kernel
def t159240 : CertTree := (.conflictDup 1 4 4 7)
theorem t159240_ok : checkTreeNode 12 85 13 [1,2,8,12,9,6,7,0,5,0,4] [] [] t159240 = true := by
  decide +kernel
def t159239 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159239_ok : checkTreeNode 12 85 13 [1,2,8,0,9,6,7,0,5,0,4] [12] [] t159239 = true := by
  decide +kernel
def t159238 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t159238_ok : checkTreeNode 12 85 13 [1,2,8,0,7,6,9,0,5,12,4] [] [] t159238 = true := by
  decide +kernel
def t159237 : CertTree := (.dual 9999 [(769,p 0x172d4916a40a51c78c41862083102),(4616,p 0x5294)] [])
theorem t159237_ok : checkTreeNode 12 85 13 [1,2,8,0,7,6,9,12,5,0,4] [] [] t159237 = true := by
  decide +kernel
def t159236 : CertTree := (.conflictDup 1 4 4 7)
theorem t159236_ok : checkTreeNode 12 85 13 [1,2,8,12,7,6,9,0,5,0,4] [] [] t159236 = true := by
  decide +kernel
def t159235 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159235_ok : checkTreeNode 12 85 13 [1,2,8,0,7,6,9,0,5,0,4] [12] [] t159235 = true := by
  decide +kernel
def t120307 : CertTree := (.advance 8 10 t159246)
theorem t120307_ok : checkTreeNode 12 85 12 [1,2,0,10,9,6,0,8,5,7,4] [] [] t120307 = true := by
  dsimp only [t120307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159246_ok]
  decide +kernel
def t120306 : CertTree := (.advance 8 10 t159245)
theorem t120306_ok : checkTreeNode 12 85 12 [1,2,0,10,9,6,8,0,5,7,4] [] [] t120306 = true := by
  dsimp only [t120306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159245_ok]
  decide +kernel
def t120305 : CertTree := (.advance 8 10 t159244)
theorem t120305_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,9,0,5,7,4] [] [] t120305 = true := by
  dsimp only [t120305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159244_ok]
  decide +kernel
def t120304 : CertTree := (.advance 8 10 t159243)
theorem t120304_ok : checkTreeNode 12 85 12 [1,2,0,9,8,6,0,10,5,7,4] [] [] t120304 = true := by
  dsimp only [t120304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159243_ok]
  decide +kernel
def t120303 : CertTree := (.branch false t159239 [(3,t159240),(7,t159241),(9,t159242)])
theorem t120303_ok : checkTreeNode 12 85 12 [1,2,8,0,9,6,7,0,5,0,4] [] [] t120303 = true := by
  dsimp only [t120303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159239_ok,t159240_ok,t159241_ok,t159242_ok]
  decide +kernel
def t120302 : CertTree := (.branch false t159235 [(3,t159236),(7,t159237),(9,t159238)])
theorem t120302_ok : checkTreeNode 12 85 12 [1,2,8,0,7,6,9,0,5,0,4] [] [] t120302 = true := by
  dsimp only [t120302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159235_ok,t159236_ok,t159237_ok,t159238_ok]
  decide +kernel
def t83231 : CertTree := (.conflictDup 5 7 8 11)
theorem t83231_ok : checkTreeNode 12 85 11 [1,2,0,0,9,6,10,8,5,7,4] [] [] t83231 = true := by
  decide +kernel
def t83230 : CertTree := (.advance 9 11 t120307)
theorem t83230_ok : checkTreeNode 12 85 11 [1,2,0,10,9,6,0,8,5,7,4] [] [] t83230 = true := by
  dsimp only [t83230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120307_ok]
  decide +kernel
def t83229 : CertTree := (.conflictDup 1 3 8 10)
theorem t83229_ok : checkTreeNode 12 85 11 [1,2,10,0,9,6,0,8,5,7,4] [] [] t83229 = true := by
  decide +kernel
def t83228 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83228_ok : checkTreeNode 12 85 11 [1,2,0,0,9,6,0,8,5,7,4] [10] [] t83228 = true := by
  decide +kernel
def t83227 : CertTree := (.conflictDup 5 7 8 11)
theorem t83227_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,10,8,5,7,4] [] [] t83227 = true := by
  decide +kernel
def t83226 : CertTree := (.conflictDup 4 6 8 11)
theorem t83226_ok : checkTreeNode 12 85 11 [1,2,0,9,10,6,0,8,5,7,4] [] [] t83226 = true := by
  decide +kernel
def t83225 : CertTree := (.conflictDup 1 3 8 10)
theorem t83225_ok : checkTreeNode 12 85 11 [1,2,10,9,0,6,0,8,5,7,4] [] [] t83225 = true := by
  decide +kernel
def t83224 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83224_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,0,8,5,7,4] [10] [] t83224 = true := by
  decide +kernel
def t83223 : CertTree := (.conflictDup 4 6 7 9)
theorem t83223_ok : checkTreeNode 12 85 11 [1,2,0,0,9,6,8,10,5,7,4] [] [] t83223 = true := by
  decide +kernel
def t83222 : CertTree := (.advance 9 11 t120306)
theorem t83222_ok : checkTreeNode 12 85 11 [1,2,0,10,9,6,8,0,5,7,4] [] [] t83222 = true := by
  dsimp only [t83222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120306_ok]
  decide +kernel
def t83221 : CertTree := (.conflictDup 1 3 8 10)
theorem t83221_ok : checkTreeNode 12 85 11 [1,2,10,0,9,6,8,0,5,7,4] [] [] t83221 = true := by
  decide +kernel
def t83220 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83220_ok : checkTreeNode 12 85 11 [1,2,0,0,9,6,8,0,5,7,4] [10] [] t83220 = true := by
  decide +kernel
def t83219 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t83219_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,8,10,5,7,4] [] [] t83219 = true := by
  decide +kernel
def t83218 : CertTree := (.conflictDup 4 6 8 11)
theorem t83218_ok : checkTreeNode 12 85 11 [1,2,0,9,10,6,8,0,5,7,4] [] [] t83218 = true := by
  decide +kernel
def t83217 : CertTree := (.conflictDup 1 3 8 10)
theorem t83217_ok : checkTreeNode 12 85 11 [1,2,10,9,0,6,8,0,5,7,4] [] [] t83217 = true := by
  decide +kernel
def t83216 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83216_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,8,0,5,7,4] [10] [] t83216 = true := by
  decide +kernel
def t83215 : CertTree := (.conflictDup 5 7 7 9)
theorem t83215_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,9,10,5,7,4] [] [] t83215 = true := by
  decide +kernel
def t83214 : CertTree := (.advance 9 11 t120305)
theorem t83214_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,9,0,5,7,4] [] [] t83214 = true := by
  dsimp only [t83214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120305_ok]
  decide +kernel
def t83213 : CertTree := (.conflictDup 1 3 8 10)
theorem t83213_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,9,0,5,7,4] [] [] t83213 = true := by
  decide +kernel
def t83212 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83212_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,9,0,5,7,4] [10] [] t83212 = true := by
  decide +kernel
def t83211 : CertTree := (.advance 9 11 t120304)
theorem t83211_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,10,5,7,4] [] [] t83211 = true := by
  dsimp only [t83211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120304_ok]
  decide +kernel
def t83210 : CertTree := (.conflictDup 5 7 8 11)
theorem t83210_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,10,0,5,7,4] [] [] t83210 = true := by
  decide +kernel
def t83209 : CertTree := (.conflictDup 1 3 8 10)
theorem t83209_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,0,0,5,7,4] [] [] t83209 = true := by
  decide +kernel
def t83208 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83208_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,0,5,7,4] [10] [] t83208 = true := by
  decide +kernel
def t83207 : CertTree := (.conflictDup 5 7 8 11)
theorem t83207_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,10,9,5,7,4] [] [] t83207 = true := by
  decide +kernel
def t83206 : CertTree := (.conflictDup 4 6 8 11)
theorem t83206_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,0,9,5,7,4] [] [] t83206 = true := by
  decide +kernel
def t83205 : CertTree := (.conflictDup 1 3 8 10)
theorem t83205_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,0,9,5,7,4] [] [] t83205 = true := by
  decide +kernel
def t83204 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83204_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,9,5,7,4] [10] [] t83204 = true := by
  decide +kernel
def t83203 : CertTree := (.conflictDup 5 7 7 9)
theorem t83203_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,9,10,5,7,4] [] [] t83203 = true := by
  decide +kernel
def t83202 : CertTree := (.conflictDup 4 6 8 11)
theorem t83202_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,9,0,5,7,4] [] [] t83202 = true := by
  decide +kernel
def t83201 : CertTree := (.conflictDup 1 3 8 10)
theorem t83201_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,9,0,5,7,4] [] [] t83201 = true := by
  decide +kernel
def t83200 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83200_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,9,0,5,7,4] [10] [] t83200 = true := by
  decide +kernel
def t83199 : CertTree := (.conflictDup 4 6 7 9)
theorem t83199_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,10,5,7,4] [] [] t83199 = true := by
  decide +kernel
def t83198 : CertTree := (.conflictDup 5 7 8 11)
theorem t83198_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,10,0,5,7,4] [] [] t83198 = true := by
  decide +kernel
def t83197 : CertTree := (.conflictDup 1 3 8 10)
theorem t83197_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,0,0,5,7,4] [] [] t83197 = true := by
  decide +kernel
def t83196 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83196_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,0,5,7,4] [10] [] t83196 = true := by
  decide +kernel
def t83195 : CertTree := (.conflictDup 4 6 9 11)
theorem t83195_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,7,5,10,4] [] [] t83195 = true := by
  decide +kernel
def t83194 : CertTree := (.conflictDup 3 5 6 8)
theorem t83194_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,10,7,5,0,4] [] [] t83194 = true := by
  decide +kernel
def t83193 : CertTree := (.conflictDup 1 3 7 9)
theorem t83193_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,0,7,5,0,4] [] [] t83193 = true := by
  decide +kernel
def t83192 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83192_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,7,5,0,4] [10] [] t83192 = true := by
  decide +kernel
def t83191 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t83191_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,10,7,5,9,4] [] [] t83191 = true := by
  decide +kernel
def t83190 : CertTree := (.conflictDup 3 5 8 11)
theorem t83190_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,0,7,5,9,4] [] [] t83190 = true := by
  decide +kernel
def t83189 : CertTree := (.conflictDup 0 3 9 11)
theorem t83189_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,0,7,5,9,4] [] [] t83189 = true := by
  decide +kernel
def t83188 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83188_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,7,5,9,4] [10] [] t83188 = true := by
  decide +kernel
def t83187 : CertTree := (.conflictDup 4 6 8 10)
theorem t83187_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,7,5,10,4] [] [] t83187 = true := by
  decide +kernel
def t83186 : CertTree := (.conflictDup 3 5 6 8)
theorem t83186_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,10,7,5,0,4] [] [] t83186 = true := by
  decide +kernel
def t83185 : CertTree := (.conflictDup 1 3 7 9)
theorem t83185_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,0,7,5,0,4] [] [] t83185 = true := by
  decide +kernel
def t83184 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83184_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,7,5,0,4] [10] [] t83184 = true := by
  decide +kernel
def t83183 : CertTree := (.conflictDup 4 6 9 11)
theorem t83183_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,7,0,5,10,4] [] [] t83183 = true := by
  decide +kernel
def t83182 : CertTree := (.conflictDup 3 5 6 8)
theorem t83182_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,7,10,5,0,4] [] [] t83182 = true := by
  decide +kernel
def t83181 : CertTree := (.conflictDup 0 3 5 7)
theorem t83181_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,7,0,5,0,4] [] [] t83181 = true := by
  decide +kernel
def t83180 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83180_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,7,0,5,0,4] [10] [] t83180 = true := by
  decide +kernel
def t83179 : CertTree := (.conflictDup 4 6 9 11)
theorem t83179_ok : checkTreeNode 12 85 11 [1,2,9,0,8,6,7,0,5,10,4] [] [] t83179 = true := by
  decide +kernel
def t83178 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t83178_ok : checkTreeNode 12 85 11 [1,2,9,0,8,6,7,10,5,0,4] [] [] t83178 = true := by
  decide +kernel
def t83177 : CertTree := (.conflictDup 1 4 4 7)
theorem t83177_ok : checkTreeNode 12 85 11 [1,2,9,10,8,6,7,0,5,0,4] [] [] t83177 = true := by
  decide +kernel
def t83176 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t83176_ok : checkTreeNode 12 85 11 [1,2,9,0,8,6,7,0,5,0,4] [10] [] t83176 = true := by
  decide +kernel
def t83175 : CertTree := (.conflictDup 4 6 8 10)
theorem t83175_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,7,0,5,10,4] [] [] t83175 = true := by
  decide +kernel
def t83174 : CertTree := (.conflictDup 4 6 7 9)
theorem t83174_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,7,10,5,0,4] [] [] t83174 = true := by
  decide +kernel
def t83173 : CertTree := (.conflictDup 0 3 5 7)
theorem t83173_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,7,0,5,0,4] [] [] t83173 = true := by
  decide +kernel
def t83172 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83172_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,7,0,5,0,4] [10] [] t83172 = true := by
  decide +kernel
def t83171 : CertTree := (.advance 0 3 t120303)
theorem t83171_ok : checkTreeNode 12 85 11 [1,2,8,0,9,6,7,0,5,0,4] [] [] t83171 = true := by
  dsimp only [t83171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120303_ok]
  decide +kernel
def t83170 : CertTree := (.conflictDup 5 7 9 11)
theorem t83170_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,8,0,5,10,4] [] [] t83170 = true := by
  decide +kernel
def t83169 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t83169_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,8,10,5,0,4] [] [] t83169 = true := by
  decide +kernel
def t83168 : CertTree := (.conflictDup 1 4 4 7)
theorem t83168_ok : checkTreeNode 12 85 11 [1,2,10,9,7,6,8,0,5,0,4] [] [] t83168 = true := by
  decide +kernel
def t83167 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83167_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,8,0,5,0,4] [10] [] t83167 = true := by
  decide +kernel
def t83166 : CertTree := (.conflictDup 5 7 9 11)
theorem t83166_ok : checkTreeNode 12 85 11 [1,2,9,0,7,6,8,0,5,10,4] [] [] t83166 = true := by
  decide +kernel
def t83165 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t83165_ok : checkTreeNode 12 85 11 [1,2,9,0,7,6,8,10,5,0,4] [] [] t83165 = true := by
  decide +kernel
def t83164 : CertTree := (.conflictDup 1 4 4 7)
theorem t83164_ok : checkTreeNode 12 85 11 [1,2,9,10,7,6,8,0,5,0,4] [] [] t83164 = true := by
  decide +kernel
def t83163 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t83163_ok : checkTreeNode 12 85 11 [1,2,9,0,7,6,8,0,5,0,4] [10] [] t83163 = true := by
  decide +kernel
def t83162 : CertTree := (.conflictDup 7 9 9 11)
theorem t83162_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,9,5,10,4] [] [] t83162 = true := by
  decide +kernel
def t83161 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t83161_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,10,9,5,0,4] [] [] t83161 = true := by
  decide +kernel
def t83160 : CertTree := (.conflictDup 0 3 4 6)
theorem t83160_ok : checkTreeNode 12 85 11 [1,2,10,8,7,6,0,9,5,0,4] [] [] t83160 = true := by
  decide +kernel
def t83159 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83159_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,9,5,0,4] [10] [] t83159 = true := by
  decide +kernel
def t83158 : CertTree := (.advance 0 3 t120302)
theorem t83158_ok : checkTreeNode 12 85 11 [1,2,8,0,7,6,9,0,5,0,4] [] [] t83158 = true := by
  dsimp only [t83158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120302_ok]
  decide +kernel
def t83157 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t83157_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,10,9,5,8,4] [] [] t83157 = true := by
  decide +kernel
def t83156 : CertTree := (.conflictDup 3 5 8 11)
theorem t83156_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,0,9,5,8,4] [] [] t83156 = true := by
  decide +kernel
def t83155 : CertTree := (.conflictDup 1 3 9 11)
theorem t83155_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,0,9,5,8,4] [] [] t83155 = true := by
  decide +kernel
def t83154 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83154_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,9,5,8,4] [10] [] t83154 = true := by
  decide +kernel
def t83153 : CertTree := (.conflictDup 5 7 7 9)
theorem t83153_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,9,10,5,8,4] [] [] t83153 = true := by
  decide +kernel
def t83152 : CertTree := (.conflictDup 3 5 8 11)
theorem t83152_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,9,0,5,8,4] [] [] t83152 = true := by
  decide +kernel
def t83151 : CertTree := (.conflictDup 1 3 9 11)
theorem t83151_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,9,0,5,8,4] [] [] t83151 = true := by
  decide +kernel
def t83150 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83150_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,9,0,5,8,4] [10] [] t83150 = true := by
  decide +kernel
def t83149 : CertTree := (.conflictDup 4 6 7 9)
theorem t83149_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,10,5,8,4] [] [] t83149 = true := by
  decide +kernel
def t83148 : CertTree := (.conflictDup 3 5 5 7)
theorem t83148_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,10,0,5,8,4] [] [] t83148 = true := by
  decide +kernel
def t83147 : CertTree := (.conflictDup 1 3 9 11)
theorem t83147_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,0,0,5,8,4] [] [] t83147 = true := by
  decide +kernel
def t83146 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83146_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,0,5,8,4] [10] [] t83146 = true := by
  decide +kernel
def t83145 : CertTree := (.conflictDup 4 6 8 10)
theorem t83145_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,8,5,10,4] [] [] t83145 = true := by
  decide +kernel
def t83144 : CertTree := (.conflictDup 3 5 5 7)
theorem t83144_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,10,8,5,0,4] [] [] t83144 = true := by
  decide +kernel
def t83143 : CertTree := (.conflictDup 0 3 7 9)
theorem t83143_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,0,8,5,0,4] [] [] t83143 = true := by
  decide +kernel
def t83142 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83142_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,8,5,0,4] [10] [] t83142 = true := by
  decide +kernel
def t83141 : CertTree := (.conflictDup 5 7 9 11)
theorem t83141_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,8,0,5,10,4] [] [] t83141 = true := by
  decide +kernel
def t83140 : CertTree := (.conflictDup 4 6 7 9)
theorem t83140_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,8,10,5,0,4] [] [] t83140 = true := by
  decide +kernel
def t83139 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t83139_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,8,0,5,0,4] [] [] t83139 = true := by
  decide +kernel
def t83138 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83138_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,8,0,5,0,4] [10] [] t83138 = true := by
  decide +kernel
def t47528 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t47528_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,9,8,5,7,4] [] [] t47528 = true := by
  decide +kernel
def t47527 : CertTree := (.branch false t83228 [(2,t83229),(3,t83230),(6,t83231)])
theorem t47527_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,0,8,5,7,4] [] [] t47527 = true := by
  dsimp only [t47527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83228_ok,t83229_ok,t83230_ok,t83231_ok]
  decide +kernel
def t47526 : CertTree := (.branch false t83224 [(2,t83225),(4,t83226),(6,t83227)])
theorem t47526_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,0,8,5,7,4] [] [] t47526 = true := by
  dsimp only [t47526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83224_ok,t83225_ok,t83226_ok,t83227_ok]
  decide +kernel
def t47525 : CertTree := (.conflictDup 1 3 9 11)
theorem t47525_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,0,8,5,7,4] [] [] t47525 = true := by
  decide +kernel
def t47524 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t47524_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,0,8,5,7,4] [9] [] t47524 = true := by
  decide +kernel
def t47523 : CertTree := (.conflictDup 5 7 7 9)
theorem t47523_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,9,5,7,4] [] [] t47523 = true := by
  decide +kernel
def t47522 : CertTree := (.branch false t83220 [(2,t83221),(3,t83222),(7,t83223)])
theorem t47522_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,8,0,5,7,4] [] [] t47522 = true := by
  dsimp only [t47522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83220_ok,t83221_ok,t83222_ok,t83223_ok]
  decide +kernel
def t47521 : CertTree := (.branch false t83216 [(2,t83217),(4,t83218),(7,t83219)])
theorem t47521_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,8,0,5,7,4] [] [] t47521 = true := by
  dsimp only [t47521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83216_ok,t83217_ok,t83218_ok,t83219_ok]
  decide +kernel
def t47520 : CertTree := (.conflictDup 1 3 9 11)
theorem t47520_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,8,0,5,7,4] [] [] t47520 = true := by
  decide +kernel
def t47519 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t47519_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,0,5,7,4] [9] [] t47519 = true := by
  decide +kernel
def t47518 : CertTree := (.conflictDup 4 6 7 9)
theorem t47518_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,9,5,7,4] [] [] t47518 = true := by
  decide +kernel
def t47517 : CertTree := (.branch false t83212 [(2,t83213),(3,t83214),(7,t83215)])
theorem t47517_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,9,0,5,7,4] [] [] t47517 = true := by
  dsimp only [t47517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83212_ok,t83213_ok,t83214_ok,t83215_ok]
  decide +kernel
def t47516 : CertTree := (.branch false t83208 [(2,t83209),(6,t83210),(7,t83211)])
theorem t47516_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,0,0,5,7,4] [] [] t47516 = true := by
  dsimp only [t47516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83208_ok,t83209_ok,t83210_ok,t83211_ok]
  decide +kernel
def t47515 : CertTree := (.conflictDup 1 3 9 11)
theorem t47515_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,0,0,5,7,4] [] [] t47515 = true := by
  decide +kernel
def t47514 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t47514_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,0,5,7,4] [9] [] t47514 = true := by
  decide +kernel
def t47513 : CertTree := (.branch false t83204 [(2,t83205),(4,t83206),(6,t83207)])
theorem t47513_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,9,5,7,4] [] [] t47513 = true := by
  dsimp only [t47513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83204_ok,t83205_ok,t83206_ok,t83207_ok]
  decide +kernel
def t47512 : CertTree := (.branch false t83200 [(2,t83201),(4,t83202),(7,t83203)])
theorem t47512_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,9,0,5,7,4] [] [] t47512 = true := by
  dsimp only [t47512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83200_ok,t83201_ok,t83202_ok,t83203_ok]
  decide +kernel
def t47511 : CertTree := (.branch false t83196 [(2,t83197),(6,t83198),(7,t83199)])
theorem t47511_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,0,0,5,7,4] [] [] t47511 = true := by
  dsimp only [t47511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83196_ok,t83197_ok,t83198_ok,t83199_ok]
  decide +kernel
def t47510 : CertTree := (.conflictDup 1 3 9 11)
theorem t47510_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,0,0,5,7,4] [] [] t47510 = true := by
  decide +kernel
def t47509 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t47509_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,0,5,7,4] [9] [] t47509 = true := by
  decide +kernel
def t47508 : CertTree := (.conflictDup 4 6 8 10)
theorem t47508_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,7,5,9,4] [] [] t47508 = true := by
  decide +kernel
def t47507 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t47507_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,9,7,5,0,4] [] [] t47507 = true := by
  decide +kernel
def t47506 : CertTree := (.branch false t83192 [(2,t83193),(6,t83194),(9,t83195)])
theorem t47506_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,0,7,5,0,4] [] [] t47506 = true := by
  dsimp only [t47506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83192_ok,t83193_ok,t83194_ok,t83195_ok]
  decide +kernel
def t47505 : CertTree := (.conflictDup 0 3 7 9)
theorem t47505_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,0,7,5,0,4] [] [] t47505 = true := by
  decide +kernel
def t47504 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t47504_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,7,5,0,4] [9] [] t47504 = true := by
  decide +kernel
def t47503 : CertTree := (.branch false t83188 [(2,t83189),(4,t83190),(6,t83191)])
theorem t47503_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,7,5,9,4] [] [] t47503 = true := by
  dsimp only [t47503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83188_ok,t83189_ok,t83190_ok,t83191_ok]
  decide +kernel
def t47502 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47502_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,9,7,5,0,4] [] [] t47502 = true := by
  decide +kernel
def t47501 : CertTree := (.branch false t83184 [(2,t83185),(6,t83186),(9,t83187)])
theorem t47501_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,0,7,5,0,4] [] [] t47501 = true := by
  dsimp only [t47501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83184_ok,t83185_ok,t83186_ok,t83187_ok]
  decide +kernel
def t47500 : CertTree := (.conflictDup 0 3 7 9)
theorem t47500_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,0,7,5,0,4] [] [] t47500 = true := by
  decide +kernel
def t47499 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47499_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,7,5,0,4] [9] [] t47499 = true := by
  decide +kernel
def t47498 : CertTree := (.conflictDup 5 7 9 11)
theorem t47498_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,7,0,5,9,4] [] [] t47498 = true := by
  decide +kernel
def t47497 : CertTree := (.conflictDup 4 6 7 9)
theorem t47497_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,7,9,5,0,4] [] [] t47497 = true := by
  decide +kernel
def t47496 : CertTree := (.branch false t83180 [(2,t83181),(7,t83182),(9,t83183)])
theorem t47496_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,7,0,5,0,4] [] [] t47496 = true := by
  dsimp only [t47496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83180_ok,t83181_ok,t83182_ok,t83183_ok]
  decide +kernel
def t47495 : CertTree := (.branch false t83176 [(3,t83177),(7,t83178),(9,t83179)])
theorem t47495_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,7,0,5,0,4] [] [] t47495 = true := by
  dsimp only [t47495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83176_ok,t83177_ok,t83178_ok,t83179_ok]
  decide +kernel
def t47494 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t47494_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,7,0,5,0,4] [9] [] t47494 = true := by
  decide +kernel
def t47493 : CertTree := (.conflictDup 5 7 9 11)
theorem t47493_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,0,5,9,4] [] [] t47493 = true := by
  decide +kernel
def t47492 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47492_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,9,5,0,4] [] [] t47492 = true := by
  decide +kernel
def t47491 : CertTree := (.branch false t83172 [(2,t83173),(7,t83174),(9,t83175)])
theorem t47491_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,7,0,5,0,4] [] [] t47491 = true := by
  dsimp only [t47491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83172_ok,t83173_ok,t83174_ok,t83175_ok]
  decide +kernel
def t47490 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t47490_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,7,0,5,0,4] [] [] t47490 = true := by
  decide +kernel
def t47489 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t47489_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,0,5,0,4] [9] [] t47489 = true := by
  decide +kernel
def t47488 : CertTree := (.conflictDup 5 7 9 11)
theorem t47488_ok : checkTreeNode 12 85 10 [1,2,8,0,0,6,7,0,5,9,4] [] [] t47488 = true := by
  decide +kernel
def t47487 : CertTree := (.dual 10005 [(149,p 0xb96a48b5205a8e2d462678e41872083902),(544,p 0x172d491e68841842082102),(1386,p 0xb96a48f24420c2104),(198,p 0x172d491e2108)] [])
theorem t47487_ok : checkTreeNode 12 85 10 [1,2,8,0,0,6,7,9,5,0,4] [] [] t47487 = true := by
  decide +kernel
def t47486 : CertTree := (.advance 1 3 t83171)
theorem t47486_ok : checkTreeNode 12 85 10 [1,2,8,0,9,6,7,0,5,0,4] [] [] t47486 = true := by
  dsimp only [t47486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83171_ok]
  decide +kernel
def t47485 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t47485_ok : checkTreeNode 12 85 10 [1,2,8,9,0,6,7,0,5,0,4] [] [] t47485 = true := by
  decide +kernel
def t47484 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t47484_ok : checkTreeNode 12 85 10 [1,2,8,0,0,6,7,0,5,0,4] [9] [] t47484 = true := by
  decide +kernel
def t47483 : CertTree := (.conflictDup 4 6 9 11)
theorem t47483_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,8,0,5,9,4] [] [] t47483 = true := by
  decide +kernel
def t47482 : CertTree := (.conflictDup 5 7 7 9)
theorem t47482_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,8,9,5,0,4] [] [] t47482 = true := by
  decide +kernel
def t47481 : CertTree := (.branch false t83167 [(2,t83168),(7,t83169),(9,t83170)])
theorem t47481_ok : checkTreeNode 12 85 10 [1,2,0,9,7,6,8,0,5,0,4] [] [] t47481 = true := by
  dsimp only [t47481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83167_ok,t83168_ok,t83169_ok,t83170_ok]
  decide +kernel
def t47480 : CertTree := (.branch false t83163 [(3,t83164),(7,t83165),(9,t83166)])
theorem t47480_ok : checkTreeNode 12 85 10 [1,2,9,0,7,6,8,0,5,0,4] [] [] t47480 = true := by
  dsimp only [t47480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83163_ok,t83164_ok,t83165_ok,t83166_ok]
  decide +kernel
def t47479 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t47479_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,8,0,5,0,4] [9] [] t47479 = true := by
  decide +kernel
def t47478 : CertTree := (.conflictDup 4 6 9 11)
theorem t47478_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,0,5,9,4] [] [] t47478 = true := by
  decide +kernel
def t47477 : CertTree := (.branch false t83159 [(2,t83160),(6,t83161),(9,t83162)])
theorem t47477_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,9,5,0,4] [] [] t47477 = true := by
  dsimp only [t47477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83159_ok,t83160_ok,t83161_ok,t83162_ok]
  decide +kernel
def t47476 : CertTree := (.conflictDup 3 5 5 7)
theorem t47476_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,9,0,5,0,4] [] [] t47476 = true := by
  decide +kernel
def t47475 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t47475_ok : checkTreeNode 12 85 10 [1,2,9,8,7,6,0,0,5,0,4] [] [] t47475 = true := by
  decide +kernel
def t47474 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t47474_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,0,5,0,4] [9] [] t47474 = true := by
  decide +kernel
def t47473 : CertTree := (.conflictDup 4 6 9 11)
theorem t47473_ok : checkTreeNode 12 85 10 [1,2,8,0,7,6,0,0,5,9,4] [] [] t47473 = true := by
  decide +kernel
def t47472 : CertTree := (.dual 1 [(1,p 0x14a50739c2108)] [])
theorem t47472_ok : checkTreeNode 12 85 10 [1,2,8,0,7,6,0,9,5,0,4] [] [] t47472 = true := by
  decide +kernel
def t47471 : CertTree := (.advance 1 3 t83158)
theorem t47471_ok : checkTreeNode 12 85 10 [1,2,8,0,7,6,9,0,5,0,4] [] [] t47471 = true := by
  dsimp only [t47471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83158_ok]
  decide +kernel
def t47470 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t47470_ok : checkTreeNode 12 85 10 [1,2,8,9,7,6,0,0,5,0,4] [] [] t47470 = true := by
  decide +kernel
def t47469 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t47469_ok : checkTreeNode 12 85 10 [1,2,8,0,7,6,0,0,5,0,4] [9] [] t47469 = true := by
  decide +kernel
def t47468 : CertTree := (.branch false t83154 [(2,t83155),(4,t83156),(6,t83157)])
theorem t47468_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,9,5,8,4] [] [] t47468 = true := by
  dsimp only [t47468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83154_ok,t83155_ok,t83156_ok,t83157_ok]
  decide +kernel
def t47467 : CertTree := (.branch false t83150 [(2,t83151),(4,t83152),(7,t83153)])
theorem t47467_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,9,0,5,8,4] [] [] t47467 = true := by
  dsimp only [t47467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83150_ok,t83151_ok,t83152_ok,t83153_ok]
  decide +kernel
def t47466 : CertTree := (.branch false t83146 [(2,t83147),(6,t83148),(7,t83149)])
theorem t47466_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,0,0,5,8,4] [] [] t47466 = true := by
  dsimp only [t47466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83146_ok,t83147_ok,t83148_ok,t83149_ok]
  decide +kernel
def t47465 : CertTree := (.conflictDup 0 3 9 11)
theorem t47465_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,0,0,5,8,4] [] [] t47465 = true := by
  decide +kernel
def t47464 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t47464_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,0,5,8,4] [9] [] t47464 = true := by
  decide +kernel
def t47463 : CertTree := (.conflictDup 7 9 9 11)
theorem t47463_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,8,5,9,4] [] [] t47463 = true := by
  decide +kernel
def t47462 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47462_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,9,8,5,0,4] [] [] t47462 = true := by
  decide +kernel
def t47461 : CertTree := (.branch false t83142 [(2,t83143),(6,t83144),(9,t83145)])
theorem t47461_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,0,8,5,0,4] [] [] t47461 = true := by
  dsimp only [t47461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83142_ok,t83143_ok,t83144_ok,t83145_ok]
  decide +kernel
def t47460 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t47460_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,0,8,5,0,4] [] [] t47460 = true := by
  decide +kernel
def t47459 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47459_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,8,5,0,4] [9] [] t47459 = true := by
  decide +kernel
def t47458 : CertTree := (.conflictDup 5 7 8 10)
theorem t47458_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,0,5,9,4] [] [] t47458 = true := by
  decide +kernel
def t47457 : CertTree := (.conflictDup 5 7 7 9)
theorem t47457_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,9,5,0,4] [] [] t47457 = true := by
  decide +kernel
def t47456 : CertTree := (.branch false t83138 [(2,t83139),(7,t83140),(9,t83141)])
theorem t47456_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,8,0,5,0,4] [] [] t47456 = true := by
  dsimp only [t47456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83138_ok,t83139_ok,t83140_ok,t83141_ok]
  decide +kernel
def t47455 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t47455_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,8,0,5,0,4] [] [] t47455 = true := by
  decide +kernel
def t47454 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t47454_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,0,5,0,4] [9] [] t47454 = true := by
  decide +kernel
def t47453 : CertTree := (.conflictDup 4 6 8 10)
theorem t47453_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,0,5,9,4] [] [] t47453 = true := by
  decide +kernel
def t47452 : CertTree := (.conflictDup 4 6 7 9)
theorem t47452_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,9,5,0,4] [] [] t47452 = true := by
  decide +kernel
def t47451 : CertTree := (.conflictDup 3 5 5 7)
theorem t47451_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,9,0,5,0,4] [] [] t47451 = true := by
  decide +kernel
def t47450 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t47450_ok : checkTreeNode 12 85 10 [1,2,9,7,8,6,0,0,5,0,4] [] [] t47450 = true := by
  decide +kernel
def t47449 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t47449_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,0,5,0,4] [9] [] t47449 = true := by
  decide +kernel
def t24110 : CertTree := (.branch false t47524 [(2,t47525),(3,t47526),(4,t47527),(6,t47528)])
theorem t24110_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,8,5,7,4] [] [] t24110 = true := by
  dsimp only [t24110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47524_ok,t47525_ok,t47526_ok,t47527_ok,t47528_ok]
  decide +kernel
def t24109 : CertTree := (.branch false t47519 [(2,t47520),(3,t47521),(4,t47522),(7,t47523)])
theorem t24109_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,0,5,7,4] [] [] t24109 = true := by
  dsimp only [t24109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47519_ok,t47520_ok,t47521_ok,t47522_ok,t47523_ok]
  decide +kernel
def t24108 : CertTree := (.branch false t47514 [(2,t47515),(3,t47516),(6,t47517),(7,t47518)])
theorem t24108_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,0,5,7,4] [] [] t24108 = true := by
  dsimp only [t24108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47514_ok,t47515_ok,t47516_ok,t47517_ok,t47518_ok]
  decide +kernel
def t24107 : CertTree := (.branch false t47509 [(2,t47510),(4,t47511),(6,t47512),(7,t47513)])
theorem t24107_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,0,5,7,4] [] [] t24107 = true := by
  dsimp only [t24107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47509_ok,t47510_ok,t47511_ok,t47512_ok,t47513_ok]
  decide +kernel
def t24106 : CertTree := (.conflictDup 0 3 9 11)
theorem t24106_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,0,5,7,4] [] [] t24106 = true := by
  decide +kernel
def t24105 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t24105_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,0,5,7,4] [8] [] t24105 = true := by
  decide +kernel
def t24104 : CertTree := (.conflictDup 7 9 9 11)
theorem t24104_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,7,5,8,4] [] [] t24104 = true := by
  decide +kernel
def t24103 : CertTree := (.dual 10000 [(171,p 0x172d4916a40b51c5a8c4cf34618830c2),(342,p 0x5cb5245a9044d24418820c2),(940,p 0x5cb5245a903cd24418820c2),(85,p 0x2e52923491c318818c2),(342,p 0xa528314a)] [])
theorem t24103_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,7,5,0,4] [] [] t24103 = true := by
  decide +kernel
def t24102 : CertTree := (.branch false t47504 [(2,t47505),(3,t47506),(6,t47507),(9,t47508)])
theorem t24102_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,7,5,0,4] [] [] t24102 = true := by
  dsimp only [t24102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47504_ok,t47505_ok,t47506_ok,t47507_ok,t47508_ok]
  decide +kernel
def t24101 : CertTree := (.branch false t47499 [(2,t47500),(4,t47501),(6,t47502),(9,t47503)])
theorem t24101_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,7,5,0,4] [] [] t24101 = true := by
  dsimp only [t24101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47499_ok,t47500_ok,t47501_ok,t47502_ok,t47503_ok]
  decide +kernel
def t24100 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e61e68a41842082102),(1,p 0x5a941ce71a2108)] [])
theorem t24100_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,7,5,0,4] [] [] t24100 = true := by
  decide +kernel
def t24099 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t24099_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,7,5,0,4] [8] [] t24099 = true := by
  decide +kernel
def t24098 : CertTree := (.conflictDup 5 7 8 10)
theorem t24098_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,0,5,8,4] [] [] t24098 = true := by
  decide +kernel
def t24097 : CertTree := (.conflictDup 5 7 7 9)
theorem t24097_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,8,5,0,4] [] [] t24097 = true := by
  decide +kernel
def t24096 : CertTree := (.branch false t47494 [(2,t47495),(3,t47496),(7,t47497),(9,t47498)])
theorem t24096_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,7,0,5,0,4] [] [] t24096 = true := by
  dsimp only [t24096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47494_ok,t47495_ok,t47496_ok,t47497_ok,t47498_ok]
  decide +kernel
def t24095 : CertTree := (.branch false t47489 [(2,t47490),(4,t47491),(7,t47492),(9,t47493)])
theorem t24095_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,7,0,5,0,4] [] [] t24095 = true := by
  dsimp only [t24095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47489_ok,t47490_ok,t47491_ok,t47492_ok,t47493_ok]
  decide +kernel
def t24094 : CertTree := (.branch false t47484 [(3,t47485),(4,t47486),(7,t47487),(9,t47488)])
theorem t24094_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,7,0,5,0,4] [] [] t24094 = true := by
  dsimp only [t24094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47484_ok,t47485_ok,t47486_ok,t47487_ok,t47488_ok]
  decide +kernel
def t24093 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t24093_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,0,5,0,4] [8] [] t24093 = true := by
  decide +kernel
def t24092 : CertTree := (.conflictDup 4 6 8 10)
theorem t24092_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,0,5,8,4] [] [] t24092 = true := by
  decide +kernel
def t24091 : CertTree := (.conflictDup 4 6 7 9)
theorem t24091_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,8,5,0,4] [] [] t24091 = true := by
  decide +kernel
def t24090 : CertTree := (.branch false t47479 [(2,t47480),(3,t47481),(7,t47482),(9,t47483)])
theorem t24090_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,8,0,5,0,4] [] [] t24090 = true := by
  dsimp only [t24090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47479_ok,t47480_ok,t47481_ok,t47482_ok,t47483_ok]
  decide +kernel
def t24089 : CertTree := (.branch false t47474 [(2,t47475),(6,t47476),(7,t47477),(9,t47478)])
theorem t24089_ok : checkTreeNode 12 85 9 [1,2,0,8,7,6,0,0,5,0,4] [] [] t24089 = true := by
  dsimp only [t24089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47474_ok,t47475_ok,t47476_ok,t47477_ok,t47478_ok]
  decide +kernel
def t24088 : CertTree := (.branch false t47469 [(3,t47470),(6,t47471),(7,t47472),(9,t47473)])
theorem t24088_ok : checkTreeNode 12 85 9 [1,2,8,0,7,6,0,0,5,0,4] [] [] t24088 = true := by
  dsimp only [t24088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47469_ok,t47470_ok,t47471_ok,t47472_ok,t47473_ok]
  decide +kernel
def t24087 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t24087_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,0,5,0,4] [8] [] t24087 = true := by
  decide +kernel
def t24086 : CertTree := (.branch false t47464 [(2,t47465),(4,t47466),(6,t47467),(7,t47468)])
theorem t24086_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,0,5,8,4] [] [] t24086 = true := by
  dsimp only [t24086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47464_ok,t47465_ok,t47466_ok,t47467_ok,t47468_ok]
  decide +kernel
def t24085 : CertTree := (.branch false t47459 [(2,t47460),(4,t47461),(6,t47462),(9,t47463)])
theorem t24085_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,8,5,0,4] [] [] t24085 = true := by
  dsimp only [t24085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47459_ok,t47460_ok,t47461_ok,t47462_ok,t47463_ok]
  decide +kernel
def t24084 : CertTree := (.branch false t47454 [(2,t47455),(4,t47456),(7,t47457),(9,t47458)])
theorem t24084_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,8,0,5,0,4] [] [] t24084 = true := by
  dsimp only [t24084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47454_ok,t47455_ok,t47456_ok,t47457_ok,t47458_ok]
  decide +kernel
def t24083 : CertTree := (.branch false t47449 [(2,t47450),(6,t47451),(7,t47452),(9,t47453)])
theorem t24083_ok : checkTreeNode 12 85 9 [1,2,0,7,8,6,0,0,5,0,4] [] [] t24083 = true := by
  dsimp only [t24083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47449_ok,t47450_ok,t47451_ok,t47452_ok,t47453_ok]
  decide +kernel
def t24082 : CertTree := (.dual 10001 [(263,p 0x172d492eb9273111ca40c51852882942),(790,p 0x5cb524ba641cc3c62902946),(789,p 0x2e5a924511ce61a2948)] [])
theorem t24082_ok : checkTreeNode 12 85 9 [1,2,8,7,0,6,0,0,5,0,4] [] [] t24082 = true := by
  decide +kernel
def t24081 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24081_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,0,5,0,4] [8] [] t24081 = true := by
  decide +kernel
def t24080 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t24080_ok : checkTreeNode 12 85 9 [1,2,7,0,0,6,0,0,5,8,4] [] [] t24080 = true := by
  decide +kernel
def t24079 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e61e68a41842082102),(1,p 0x5a941ce71a2108)] [])
theorem t24079_ok : checkTreeNode 12 85 9 [1,2,7,0,0,6,0,8,5,0,4] [] [] t24079 = true := by
  decide +kernel
def t24078 : CertTree := (.dual 11 [(2,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e529221081a2108)] [])
theorem t24078_ok : checkTreeNode 12 85 9 [1,2,7,0,0,6,8,0,5,0,4] [] [] t24078 = true := by
  decide +kernel
def t24077 : CertTree := (.dual 16 [(1,p 0x172d492ea92730839478c41862083102),(3,p 0xb94a4933c73982108)] [])
theorem t24077_ok : checkTreeNode 12 85 9 [1,2,7,0,8,6,0,0,5,0,4] [] [] t24077 = true := by
  decide +kernel
def t24076 : CertTree := (.dual 10000 [(64,p 0x172d492e990730f18a40c51852882942),(1019,p 0x5cb524ba641cc3c62902946),(63,p 0x5cb5249a641cc3c62902946),(128,p 0x2e5a924d120e61e2948),(382,p 0x2e5a924511ce61a2948),(382,p 0x5a9444739c314a),(64,p 0x529444739c314a),(382,p 0x529444739c294a)] [])
theorem t24076_ok : checkTreeNode 12 85 9 [1,2,7,8,0,6,0,0,5,0,4] [] [] t24076 = true := by
  decide +kernel
def t24075 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t24075_ok : checkTreeNode 12 85 9 [1,2,7,0,0,6,0,0,5,0,4] [8] [] t24075 = true := by
  decide +kernel
def t11441 : CertTree := (.branch false t24105 [(2,t24106),(3,t24107),(4,t24108),(6,t24109),(7,t24110)])
theorem t11441_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,0,5,7,4] [] [] t11441 = true := by
  dsimp only [t11441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24105_ok,t24106_ok,t24107_ok,t24108_ok,t24109_ok,t24110_ok]
  decide +kernel
def t11440 : CertTree := (.branch false t24099 [(2,t24100),(3,t24101),(4,t24102),(6,t24103),(9,t24104)])
theorem t11440_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,7,5,0,4] [] [] t11440 = true := by
  dsimp only [t11440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24099_ok,t24100_ok,t24101_ok,t24102_ok,t24103_ok,t24104_ok]
  decide +kernel
def t11439 : CertTree := (.branch false t24093 [(2,t24094),(3,t24095),(4,t24096),(7,t24097),(9,t24098)])
theorem t11439_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,7,0,5,0,4] [] [] t11439 = true := by
  dsimp only [t11439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24093_ok,t24094_ok,t24095_ok,t24096_ok,t24097_ok,t24098_ok]
  decide +kernel
def t11438 : CertTree := (.branch false t24087 [(2,t24088),(3,t24089),(6,t24090),(7,t24091),(9,t24092)])
theorem t11438_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,0,0,5,0,4] [] [] t11438 = true := by
  dsimp only [t11438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24087_ok,t24088_ok,t24089_ok,t24090_ok,t24091_ok,t24092_ok]
  decide +kernel
def t11437 : CertTree := (.branch false t24081 [(2,t24082),(4,t24083),(6,t24084),(7,t24085),(9,t24086)])
theorem t11437_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,0,0,5,0,4] [] [] t11437 = true := by
  dsimp only [t11437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24081_ok,t24082_ok,t24083_ok,t24084_ok,t24085_ok,t24086_ok]
  decide +kernel
def t11436 : CertTree := (.branch false t24075 [(3,t24076),(4,t24077),(6,t24078),(7,t24079),(9,t24080)])
theorem t11436_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,0,0,5,0,4] [] [] t11436 = true := by
  dsimp only [t11436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24075_ok,t24076_ok,t24077_ok,t24078_ok,t24079_ok,t24080_ok]
  decide +kernel
def t11435 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t11435_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,0,5,0,4] [7] [] t11435 = true := by
  decide +kernel
def t4592 : CertTree := (.branch false t11435 [(2,t11436),(3,t11437),(4,t11438),(6,t11439),(7,t11440),(9,t11441)])
theorem t4592_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,0,0,5,0,4] [] [] t4592 = true := by
  dsimp only [t4592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11435_ok,t11436_ok,t11437_ok,t11438_ok,t11439_ok,t11440_ok,t11441_ok]
  decide +kernel
end Pure12L85
