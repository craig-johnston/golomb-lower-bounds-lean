import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228077 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t228077_ok : checkTreeNode 11 72 16 [2,6,0,1,10,3,15,4,5,7] [] [] t228077 = true := by
  decide +kernel
def t228076 : CertTree := (.conflictDup 2 4 7 10)
theorem t228076_ok : checkTreeNode 11 72 16 [2,6,15,1,10,3,0,4,5,7] [] [] t228076 = true := by
  decide +kernel
def t228075 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t228075_ok : checkTreeNode 11 72 16 [2,6,0,1,10,3,0,4,5,7] [15] [] t228075 = true := by
  decide +kernel
def t225026 : CertTree := (.branch false t228075 [(2,t228076),(6,t228077)])
theorem t225026_ok : checkTreeNode 11 72 15 [2,6,0,1,10,3,0,4,5,7] [] [] t225026 = true := by
  dsimp only [t225026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228075_ok,t228076_ok,t228077_ok]
  decide +kernel
def t218241 : CertTree := (.advance 3 6 t225026)
theorem t218241_ok : checkTreeNode 11 72 14 [2,6,0,1,10,3,0,4,5,7] [] [] t218241 = true := by
  dsimp only [t218241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225026_ok]
  decide +kernel
def t204043 : CertTree := (.advance 4 6 t218241)
theorem t204043_ok : checkTreeNode 11 72 13 [2,6,0,1,10,3,0,4,5,7] [] [] t204043 = true := by
  dsimp only [t204043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218241_ok]
  decide +kernel
def t178410 : CertTree := (.advance 8 10 t204043)
theorem t178410_ok : checkTreeNode 11 72 12 [2,6,0,1,10,3,0,4,5,7] [] [] t178410 = true := by
  dsimp only [t178410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204043_ok]
  decide +kernel
def t178409 : CertTree := (.conflictDup 3 7 7 10)
theorem t178409_ok : checkTreeNode 11 72 12 [2,4,0,1,11,3,7,9,8,5] [] [] t178409 = true := by
  decide +kernel
def t178408 : CertTree := (.conflictDup 0 3 7 9)
theorem t178408_ok : checkTreeNode 11 72 12 [2,4,11,1,0,3,7,9,8,5] [] [] t178408 = true := by
  decide +kernel
def t178407 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178407_ok : checkTreeNode 11 72 12 [2,4,0,1,0,3,7,9,8,5] [11] [] t178407 = true := by
  decide +kernel
def t178406 : CertTree := (.conflictDup 4 6 8 10)
theorem t178406_ok : checkTreeNode 11 72 12 [2,4,0,1,11,3,7,8,9,5] [] [] t178406 = true := by
  decide +kernel
def t178405 : CertTree := (.conflictDup 0 3 7 9)
theorem t178405_ok : checkTreeNode 11 72 12 [2,4,11,1,0,3,7,8,9,5] [] [] t178405 = true := by
  decide +kernel
def t178404 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178404_ok : checkTreeNode 11 72 12 [2,4,0,1,0,3,7,8,9,5] [11] [] t178404 = true := by
  decide +kernel
def t144513 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t144513_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,10,4,5,7] [] [] t144513 = true := by
  decide +kernel
def t144512 : CertTree := (.advance 3 5 t178410)
theorem t144512_ok : checkTreeNode 11 72 11 [2,6,0,1,10,3,0,4,5,7] [] [] t144512 = true := by
  dsimp only [t144512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178410_ok]
  decide +kernel
def t144511 : CertTree := (.conflictDup 1 3 7 10)
theorem t144511_ok : checkTreeNode 11 72 11 [2,6,10,1,0,3,0,4,5,7] [] [] t144511 = true := by
  decide +kernel
def t144510 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144510_ok : checkTreeNode 11 72 11 [2,6,0,1,0,3,0,4,5,7] [10] [] t144510 = true := by
  decide +kernel
def t144509 : CertTree := (.conflictDup 4 7 7 10)
theorem t144509_ok : checkTreeNode 11 72 11 [2,4,0,1,10,3,8,9,7,5] [] [] t144509 = true := by
  decide +kernel
def t144508 : CertTree := (.conflictDup 0 3 7 9)
theorem t144508_ok : checkTreeNode 11 72 11 [2,4,10,1,0,3,8,9,7,5] [] [] t144508 = true := by
  decide +kernel
def t144507 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144507_ok : checkTreeNode 11 72 11 [2,4,0,1,0,3,8,9,7,5] [10] [] t144507 = true := by
  decide +kernel
def t144506 : CertTree := (.conflictDup 4 6 8 10)
theorem t144506_ok : checkTreeNode 11 72 11 [2,4,0,1,10,3,9,7,8,5] [] [] t144506 = true := by
  decide +kernel
def t144505 : CertTree := (.conflictDup 1 4 7 9)
theorem t144505_ok : checkTreeNode 11 72 11 [2,4,10,1,0,3,9,7,8,5] [] [] t144505 = true := by
  decide +kernel
def t144504 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144504_ok : checkTreeNode 11 72 11 [2,4,0,1,0,3,9,7,8,5] [10] [] t144504 = true := by
  decide +kernel
def t144503 : CertTree := (.conflictDup 3 6 8 10)
theorem t144503_ok : checkTreeNode 11 72 11 [2,4,0,1,10,3,8,7,9,5] [] [] t144503 = true := by
  decide +kernel
def t144502 : CertTree := (.conflictDup 1 3 8 10)
theorem t144502_ok : checkTreeNode 11 72 11 [2,4,10,1,0,3,8,7,9,5] [] [] t144502 = true := by
  decide +kernel
def t144501 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144501_ok : checkTreeNode 11 72 11 [2,4,0,1,0,3,8,7,9,5] [10] [] t144501 = true := by
  decide +kernel
def t144500 : CertTree := (.branch false t178407 [(2,t178408),(4,t178409)])
theorem t144500_ok : checkTreeNode 11 72 11 [2,4,0,1,0,3,7,9,8,5] [] [] t144500 = true := by
  dsimp only [t144500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178407_ok,t178408_ok,t178409_ok]
  decide +kernel
def t144499 : CertTree := (.branch false t178404 [(2,t178405),(4,t178406)])
theorem t144499_ok : checkTreeNode 11 72 11 [2,4,0,1,0,3,7,8,9,5] [] [] t144499 = true := by
  dsimp only [t144499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178404_ok,t178405_ok,t178406_ok]
  decide +kernel
def t105255 : CertTree := (.conflictDup 5 7 8 10)
theorem t105255_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,9,4,7,5] [] [] t105255 = true := by
  decide +kernel
def t105254 : CertTree := (.conflictDup 4 6 8 10)
theorem t105254_ok : checkTreeNode 11 72 10 [2,6,0,1,9,3,0,4,7,5] [] [] t105254 = true := by
  decide +kernel
def t105253 : CertTree := (.conflictDup 1 4 7 10)
theorem t105253_ok : checkTreeNode 11 72 10 [2,6,9,1,0,3,0,4,7,5] [] [] t105253 = true := by
  decide +kernel
def t105252 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105252_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,0,4,7,5] [9] [] t105252 = true := by
  decide +kernel
def t105251 : CertTree := (.branch false t144510 [(2,t144511),(4,t144512),(6,t144513)])
theorem t105251_ok : checkTreeNode 11 72 10 [2,6,0,1,0,3,0,4,5,7] [] [] t105251 = true := by
  dsimp only [t105251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144510_ok,t144511_ok,t144512_ok,t144513_ok]
  decide +kernel
def t105250 : CertTree := (.conflictDup 5 7 7 9)
theorem t105250_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,9,4,8,6] [] [] t105250 = true := by
  decide +kernel
def t105249 : CertTree := (.conflictDup 4 6 7 9)
theorem t105249_ok : checkTreeNode 11 72 10 [2,5,0,1,9,3,0,4,8,6] [] [] t105249 = true := by
  decide +kernel
def t105248 : CertTree := (.conflictDup 1 3 8 10)
theorem t105248_ok : checkTreeNode 11 72 10 [2,5,9,1,0,3,0,4,8,6] [] [] t105248 = true := by
  decide +kernel
def t105247 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105247_ok : checkTreeNode 11 72 10 [2,5,0,1,0,3,0,4,8,6] [9] [] t105247 = true := by
  decide +kernel
def t105246 : CertTree := (.conflictDup 5 7 8 10)
theorem t105246_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,9,8,7,5] [] [] t105246 = true := by
  decide +kernel
def t105245 : CertTree := (.conflictDup 4 6 8 10)
theorem t105245_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,0,8,7,5] [] [] t105245 = true := by
  decide +kernel
def t105244 : CertTree := (.conflictDup 0 3 7 9)
theorem t105244_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,0,8,7,5] [] [] t105244 = true := by
  decide +kernel
def t105243 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105243_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,0,8,7,5] [9] [] t105243 = true := by
  decide +kernel
def t105242 : CertTree := (.branch false t144507 [(2,t144508),(4,t144509)])
theorem t105242_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,8,9,7,5] [] [] t105242 = true := by
  dsimp only [t105242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144507_ok,t144508_ok,t144509_ok]
  decide +kernel
def t105241 : CertTree := (.conflictDup 4 6 8 10)
theorem t105241_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,8,0,7,5] [] [] t105241 = true := by
  decide +kernel
def t105240 : CertTree := (.dual 5 [(1,p 0x1521071a2948),(1,p 0x8420294a),(1,p 0x294a)] [])
theorem t105240_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,8,0,7,5] [] [] t105240 = true := by
  decide +kernel
def t105239 : CertTree := (.dual 5 [(1,p 0x2a420e21061e314824418818c2)] [])
theorem t105239_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,8,0,7,5] [9] [] t105239 = true := by
  decide +kernel
def t105238 : CertTree := (.branch false t144504 [(2,t144505),(4,t144506)])
theorem t105238_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,9,7,8,5] [] [] t105238 = true := by
  dsimp only [t105238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144504_ok,t144505_ok,t144506_ok]
  decide +kernel
def t105237 : CertTree := (.conflictDup 3 6 8 10)
theorem t105237_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,0,7,8,5] [] [] t105237 = true := by
  decide +kernel
def t105236 : CertTree := (.conflictDup 1 3 8 10)
theorem t105236_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,0,7,8,5] [] [] t105236 = true := by
  decide +kernel
def t105235 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105235_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,0,7,8,5] [9] [] t105235 = true := by
  decide +kernel
def t105234 : CertTree := (.branch false t144501 [(2,t144502),(4,t144503)])
theorem t105234_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,8,7,9,5] [] [] t105234 = true := by
  dsimp only [t105234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144501_ok,t144502_ok,t144503_ok]
  decide +kernel
def t105233 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t105233_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,8,7,0,5] [] [] t105233 = true := by
  decide +kernel
def t105232 : CertTree := (.conflictDup 0 3 6 8)
theorem t105232_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,8,7,0,5] [] [] t105232 = true := by
  decide +kernel
def t105231 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105231_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,8,7,0,5] [9] [] t105231 = true := by
  decide +kernel
def t105230 : CertTree := (.advance 5 7 t144500)
theorem t105230_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,7,9,8,5] [] [] t105230 = true := by
  dsimp only [t105230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144500_ok]
  decide +kernel
def t105229 : CertTree := (.conflictDup 3 6 8 10)
theorem t105229_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,7,0,8,5] [] [] t105229 = true := by
  decide +kernel
def t105228 : CertTree := (.conflictDup 1 3 8 10)
theorem t105228_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,7,0,8,5] [] [] t105228 = true := by
  decide +kernel
def t105227 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105227_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,7,0,8,5] [9] [] t105227 = true := by
  decide +kernel
def t105226 : CertTree := (.advance 5 7 t144499)
theorem t105226_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,7,8,9,5] [] [] t105226 = true := by
  dsimp only [t105226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144499_ok]
  decide +kernel
def t105225 : CertTree := (.conflictDup 3 5 5 7)
theorem t105225_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,7,8,0,5] [] [] t105225 = true := by
  decide +kernel
def t105224 : CertTree := (.conflictDup 0 3 6 8)
theorem t105224_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,7,8,0,5] [] [] t105224 = true := by
  decide +kernel
def t105223 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105223_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,7,8,0,5] [9] [] t105223 = true := by
  decide +kernel
def t105222 : CertTree := (.conflictDup 5 7 8 10)
theorem t105222_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,9,8,5,7] [] [] t105222 = true := by
  decide +kernel
def t105221 : CertTree := (.conflictDup 4 6 8 10)
theorem t105221_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,0,8,5,7] [] [] t105221 = true := by
  decide +kernel
def t105220 : CertTree := (.conflictDup 1 3 7 9)
theorem t105220_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,0,8,5,7] [] [] t105220 = true := by
  decide +kernel
def t105219 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105219_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,0,8,5,7] [9] [] t105219 = true := by
  decide +kernel
def t105218 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105218_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,8,9,5,7] [] [] t105218 = true := by
  decide +kernel
def t105217 : CertTree := (.conflictDup 4 6 8 10)
theorem t105217_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,8,0,5,7] [] [] t105217 = true := by
  decide +kernel
def t105216 : CertTree := (.dual 10004 [(455,p 0xa94838a41878e520628c3144),(454,p 0xa420314a),(2273,p 0x9420314a)] [])
theorem t105216_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,8,0,5,7] [] [] t105216 = true := by
  decide +kernel
def t105215 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105215_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,8,0,5,7] [9] [] t105215 = true := by
  decide +kernel
def t105214 : CertTree := (.conflictDup 5 7 7 9)
theorem t105214_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,9,7,5,8] [] [] t105214 = true := by
  decide +kernel
def t105213 : CertTree := (.conflictDup 3 6 8 10)
theorem t105213_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,0,7,5,8] [] [] t105213 = true := by
  decide +kernel
def t105212 : CertTree := (.conflictDup 1 3 8 10)
theorem t105212_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,0,7,5,8] [] [] t105212 = true := by
  decide +kernel
def t105211 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105211_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,0,7,5,8] [9] [] t105211 = true := by
  decide +kernel
def t105210 : CertTree := (.dual 10001 [(263,p 0x2239482c518820c2),(790,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t105210_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,9,5,8,7] [] [] t105210 = true := by
  decide +kernel
def t105209 : CertTree := (.conflictDup 3 6 7 9)
theorem t105209_ok : checkTreeNode 11 72 10 [2,4,0,1,9,3,0,5,8,7] [] [] t105209 = true := by
  decide +kernel
def t105208 : CertTree := (.conflictDup 0 3 8 10)
theorem t105208_ok : checkTreeNode 11 72 10 [2,4,9,1,0,3,0,5,8,7] [] [] t105208 = true := by
  decide +kernel
def t105207 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105207_ok : checkTreeNode 11 72 10 [2,4,0,1,0,3,0,5,8,7] [9] [] t105207 = true := by
  decide +kernel
def t66194 : CertTree := (.conflictDup 5 7 8 10)
theorem t66194_ok : checkTreeNode 11 72 9 [2,7,0,1,0,3,8,4,6,5] [] [] t66194 = true := by
  decide +kernel
def t66193 : CertTree := (.conflictDup 4 6 8 10)
theorem t66193_ok : checkTreeNode 11 72 9 [2,7,0,1,8,3,0,4,6,5] [] [] t66193 = true := by
  decide +kernel
def t66192 : CertTree := (.conflictDup 1 3 7 10)
theorem t66192_ok : checkTreeNode 11 72 9 [2,7,8,1,0,3,0,4,6,5] [] [] t66192 = true := by
  decide +kernel
def t66191 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66191_ok : checkTreeNode 11 72 9 [2,7,0,1,0,3,0,4,6,5] [8] [] t66191 = true := by
  decide +kernel
def t66190 : CertTree := (.branch false t105252 [(2,t105253),(4,t105254),(6,t105255)])
theorem t66190_ok : checkTreeNode 11 72 9 [2,6,0,1,0,3,0,4,7,5] [] [] t66190 = true := by
  dsimp only [t66190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105252_ok,t105253_ok,t105254_ok,t105255_ok]
  decide +kernel
def t66189 : CertTree := (.advance 7 9 t105251)
theorem t66189_ok : checkTreeNode 11 72 9 [2,6,0,1,0,3,0,4,5,7] [] [] t66189 = true := by
  dsimp only [t66189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105251_ok]
  decide +kernel
def t66188 : CertTree := (.branch false t105247 [(2,t105248),(4,t105249),(6,t105250)])
theorem t66188_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,4,8,6] [] [] t66188 = true := by
  dsimp only [t66188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105247_ok,t105248_ok,t105249_ok,t105250_ok]
  decide +kernel
def t66187 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t66187_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,8,4,0,6] [] [] t66187 = true := by
  decide +kernel
def t66186 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t66186_ok : checkTreeNode 11 72 9 [2,5,0,1,8,3,0,4,0,6] [] [] t66186 = true := by
  decide +kernel
def t66185 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66185_ok : checkTreeNode 11 72 9 [2,5,8,1,0,3,0,4,0,6] [] [] t66185 = true := by
  decide +kernel
def t66184 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66184_ok : checkTreeNode 11 72 9 [2,5,0,1,0,3,0,4,0,6] [8] [] t66184 = true := by
  decide +kernel
def t66183 : CertTree := (.branch false t105243 [(2,t105244),(4,t105245),(6,t105246)])
theorem t66183_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,8,7,5] [] [] t66183 = true := by
  dsimp only [t66183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105243_ok,t105244_ok,t105245_ok,t105246_ok]
  decide +kernel
def t66182 : CertTree := (.branch false t105239 [(2,t105240),(4,t105241),(7,t105242)])
theorem t66182_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,8,0,7,5] [] [] t66182 = true := by
  dsimp only [t66182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105239_ok,t105240_ok,t105241_ok,t105242_ok]
  decide +kernel
def t66181 : CertTree := (.conflictDup 3 6 8 10)
theorem t66181_ok : checkTreeNode 11 72 9 [2,4,0,1,8,3,0,0,7,5] [] [] t66181 = true := by
  decide +kernel
def t66180 : CertTree := (.conflictDup 1 3 8 10)
theorem t66180_ok : checkTreeNode 11 72 9 [2,4,8,1,0,3,0,0,7,5] [] [] t66180 = true := by
  decide +kernel
def t66179 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66179_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,0,7,5] [8] [] t66179 = true := by
  decide +kernel
def t66178 : CertTree := (.branch false t105235 [(2,t105236),(4,t105237),(6,t105238)])
theorem t66178_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,7,8,5] [] [] t66178 = true := by
  dsimp only [t66178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105235_ok,t105236_ok,t105237_ok,t105238_ok]
  decide +kernel
def t66177 : CertTree := (.branch false t105231 [(2,t105232),(4,t105233),(8,t105234)])
theorem t66177_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,8,7,0,5] [] [] t66177 = true := by
  dsimp only [t66177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105231_ok,t105232_ok,t105233_ok,t105234_ok]
  decide +kernel
def t66176 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t66176_ok : checkTreeNode 11 72 9 [2,4,0,1,8,3,0,7,0,5] [] [] t66176 = true := by
  decide +kernel
def t66175 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66175_ok : checkTreeNode 11 72 9 [2,4,8,1,0,3,0,7,0,5] [] [] t66175 = true := by
  decide +kernel
def t66174 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66174_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,7,0,5] [8] [] t66174 = true := by
  decide +kernel
def t66173 : CertTree := (.branch false t105227 [(2,t105228),(4,t105229),(7,t105230)])
theorem t66173_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,7,0,8,5] [] [] t66173 = true := by
  dsimp only [t66173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105227_ok,t105228_ok,t105229_ok,t105230_ok]
  decide +kernel
def t66172 : CertTree := (.branch false t105223 [(2,t105224),(4,t105225),(8,t105226)])
theorem t66172_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,7,8,0,5] [] [] t66172 = true := by
  dsimp only [t66172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105223_ok,t105224_ok,t105225_ok,t105226_ok]
  decide +kernel
def t66171 : CertTree := (.dual 10 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x4a52)] [])
theorem t66171_ok : checkTreeNode 11 72 9 [2,4,0,1,8,3,7,0,0,5] [] [] t66171 = true := by
  decide +kernel
def t66170 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t66170_ok : checkTreeNode 11 72 9 [2,4,8,1,0,3,7,0,0,5] [] [] t66170 = true := by
  decide +kernel
def t66169 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t66169_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,7,0,0,5] [8] [] t66169 = true := by
  decide +kernel
def t66168 : CertTree := (.branch false t105219 [(2,t105220),(4,t105221),(6,t105222)])
theorem t66168_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,8,5,7] [] [] t66168 = true := by
  dsimp only [t66168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105219_ok,t105220_ok,t105221_ok,t105222_ok]
  decide +kernel
def t66167 : CertTree := (.branch false t105215 [(2,t105216),(4,t105217),(7,t105218)])
theorem t66167_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,8,0,5,7] [] [] t66167 = true := by
  dsimp only [t66167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105215_ok,t105216_ok,t105217_ok,t105218_ok]
  decide +kernel
def t66166 : CertTree := (.conflictDup 3 6 8 10)
theorem t66166_ok : checkTreeNode 11 72 9 [2,4,0,1,8,3,0,0,5,7] [] [] t66166 = true := by
  decide +kernel
def t66165 : CertTree := (.conflictDup 1 3 8 10)
theorem t66165_ok : checkTreeNode 11 72 9 [2,4,8,1,0,3,0,0,5,7] [] [] t66165 = true := by
  decide +kernel
def t66164 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66164_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,0,5,7] [8] [] t66164 = true := by
  decide +kernel
def t66163 : CertTree := (.branch false t105211 [(2,t105212),(4,t105213),(6,t105214)])
theorem t66163_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,7,5,8] [] [] t66163 = true := by
  dsimp only [t66163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105211_ok,t105212_ok,t105213_ok,t105214_ok]
  decide +kernel
def t66162 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66162_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,8,7,5,0] [] [] t66162 = true := by
  decide +kernel
def t66161 : CertTree := (.conflictDup 3 6 7 9)
theorem t66161_ok : checkTreeNode 11 72 9 [2,4,0,1,8,3,0,7,5,0] [] [] t66161 = true := by
  decide +kernel
def t66160 : CertTree := (.conflictDup 1 3 7 9)
theorem t66160_ok : checkTreeNode 11 72 9 [2,4,8,1,0,3,0,7,5,0] [] [] t66160 = true := by
  decide +kernel
def t66159 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66159_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,7,5,0] [8] [] t66159 = true := by
  decide +kernel
def t66158 : CertTree := (.branch false t105207 [(2,t105208),(4,t105209),(6,t105210)])
theorem t66158_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,5,8,7] [] [] t66158 = true := by
  dsimp only [t66158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105207_ok,t105208_ok,t105209_ok,t105210_ok]
  decide +kernel
def t66157 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t66157_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,8,5,0,7] [] [] t66157 = true := by
  decide +kernel
def t66156 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(1667,p 0x264a50)] [])
theorem t66156_ok : checkTreeNode 11 72 9 [2,4,0,1,8,3,0,5,0,7] [] [] t66156 = true := by
  decide +kernel
def t66155 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66155_ok : checkTreeNode 11 72 9 [2,4,8,1,0,3,0,5,0,7] [] [] t66155 = true := by
  decide +kernel
def t66154 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66154_ok : checkTreeNode 11 72 9 [2,4,0,1,0,3,0,5,0,7] [8] [] t66154 = true := by
  decide +kernel
def t35008 : CertTree := (.conflictDup 6 8 8 10)
theorem t35008_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,7,4,6,5] [] [] t35008 = true := by
  decide +kernel
def t35007 : CertTree := (.conflictDup 3 6 8 10)
theorem t35007_ok : checkTreeNode 11 72 8 [2,0,0,1,7,3,0,4,6,5] [] [] t35007 = true := by
  decide +kernel
def t35006 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35006_ok : checkTreeNode 11 72 8 [2,0,7,1,0,3,0,4,6,5] [] [] t35006 = true := by
  decide +kernel
def t35005 : CertTree := (.branch false t66191 [(2,t66192),(4,t66193),(6,t66194)])
theorem t35005_ok : checkTreeNode 11 72 8 [2,7,0,1,0,3,0,4,6,5] [] [] t35005 = true := by
  dsimp only [t35005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66191_ok,t66192_ok,t66193_ok,t66194_ok]
  decide +kernel
def t35004 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35004_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,0,4,6,5] [7] [] t35004 = true := by
  decide +kernel
def t35003 : CertTree := (.advance 0 2 t66190)
theorem t35003_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,4,7,5] [] [] t35003 = true := by
  dsimp only [t35003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66190_ok]
  decide +kernel
def t35002 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c418820c2),(1,p 0x2a525029271e31482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t35002_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,7,4,0,5] [] [] t35002 = true := by
  decide +kernel
def t35001 : CertTree := (.conflictDup 0 2 3 5)
theorem t35001_ok : checkTreeNode 11 72 8 [2,6,0,1,7,3,0,4,0,5] [] [] t35001 = true := by
  decide +kernel
def t35000 : CertTree := (.conflictDup 0 2 2 4)
theorem t35000_ok : checkTreeNode 11 72 8 [2,6,7,1,0,3,0,4,0,5] [] [] t35000 = true := by
  decide +kernel
def t34999 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t34999_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,4,0,5] [7] [] t34999 = true := by
  decide +kernel
def t34998 : CertTree := (.conflictDup 6 8 8 10)
theorem t34998_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,7,4,5,6] [] [] t34998 = true := by
  decide +kernel
def t34997 : CertTree := (.conflictDup 3 6 8 10)
theorem t34997_ok : checkTreeNode 11 72 8 [2,0,0,1,7,3,0,4,5,6] [] [] t34997 = true := by
  decide +kernel
def t34996 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t34996_ok : checkTreeNode 11 72 8 [2,0,7,1,0,3,0,4,5,6] [] [] t34996 = true := by
  decide +kernel
def t34995 : CertTree := (.conflictDup 0 2 7 9)
theorem t34995_ok : checkTreeNode 11 72 8 [2,7,0,1,0,3,0,4,5,6] [] [] t34995 = true := by
  decide +kernel
def t34994 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t34994_ok : checkTreeNode 11 72 8 [2,0,0,1,0,3,0,4,5,6] [7] [] t34994 = true := by
  decide +kernel
def t34993 : CertTree := (.advance 0 2 t66189)
theorem t34993_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,4,5,7] [] [] t34993 = true := by
  dsimp only [t34993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66189_ok]
  decide +kernel
def t34992 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t34992_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,7,4,5,0] [] [] t34992 = true := by
  decide +kernel
def t34991 : CertTree := (.conflictDup 0 2 3 5)
theorem t34991_ok : checkTreeNode 11 72 8 [2,6,0,1,7,3,0,4,5,0] [] [] t34991 = true := by
  decide +kernel
def t34990 : CertTree := (.conflictDup 0 2 2 4)
theorem t34990_ok : checkTreeNode 11 72 8 [2,6,7,1,0,3,0,4,5,0] [] [] t34990 = true := by
  decide +kernel
def t34989 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t34989_ok : checkTreeNode 11 72 8 [2,6,0,1,0,3,0,4,5,0] [7] [] t34989 = true := by
  decide +kernel
def t34988 : CertTree := (.branch false t66184 [(2,t66185),(4,t66186),(6,t66187),(8,t66188)])
theorem t34988_ok : checkTreeNode 11 72 8 [2,5,0,1,0,3,0,4,0,6] [] [] t34988 = true := by
  dsimp only [t34988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66184_ok,t66185_ok,t66186_ok,t66187_ok,t66188_ok]
  decide +kernel
def t34987 : CertTree := (.branch false t66179 [(2,t66180),(4,t66181),(6,t66182),(7,t66183)])
theorem t34987_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,0,7,5] [] [] t34987 = true := by
  dsimp only [t34987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66179_ok,t66180_ok,t66181_ok,t66182_ok,t66183_ok]
  decide +kernel
def t34986 : CertTree := (.branch false t66174 [(2,t66175),(4,t66176),(6,t66177),(8,t66178)])
theorem t34986_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,7,0,5] [] [] t34986 = true := by
  dsimp only [t34986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66174_ok,t66175_ok,t66176_ok,t66177_ok,t66178_ok]
  decide +kernel
def t34985 : CertTree := (.branch false t66169 [(2,t66170),(4,t66171),(7,t66172),(8,t66173)])
theorem t34985_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,7,0,0,5] [] [] t34985 = true := by
  dsimp only [t34985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66169_ok,t66170_ok,t66171_ok,t66172_ok,t66173_ok]
  decide +kernel
def t34984 : CertTree := (.dual 9997 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0xaa239ce),(833,p 0x264210),(833,p 0x4a52)] [])
theorem t34984_ok : checkTreeNode 11 72 8 [2,4,0,1,7,3,0,0,0,5] [] [] t34984 = true := by
  decide +kernel
def t34983 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t34983_ok : checkTreeNode 11 72 8 [2,4,7,1,0,3,0,0,0,5] [] [] t34983 = true := by
  decide +kernel
def t34982 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t34982_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,0,0,5] [7] [] t34982 = true := by
  decide +kernel
def t34981 : CertTree := (.branch false t66164 [(2,t66165),(4,t66166),(6,t66167),(7,t66168)])
theorem t34981_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,0,5,7] [] [] t34981 = true := by
  dsimp only [t34981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66164_ok,t66165_ok,t66166_ok,t66167_ok,t66168_ok]
  decide +kernel
def t34980 : CertTree := (.branch false t66159 [(2,t66160),(4,t66161),(6,t66162),(9,t66163)])
theorem t34980_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,7,5,0] [] [] t34980 = true := by
  dsimp only [t34980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66159_ok,t66160_ok,t66161_ok,t66162_ok,t66163_ok]
  decide +kernel
def t34979 : CertTree := (.dual 7 [(1,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t34979_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,7,0,5,0] [] [] t34979 = true := by
  decide +kernel
def t34978 : CertTree := (.dual 10002 [(455,p 0x1529492aa94730939449c834618830c2),(454,p 0x1529492a992730739439c834518828c2),(909,p 0xa5284210),(5455,p 0x5294)] [])
theorem t34978_ok : checkTreeNode 11 72 8 [2,4,0,1,7,3,0,0,5,0] [] [] t34978 = true := by
  decide +kernel
def t34977 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t34977_ok : checkTreeNode 11 72 8 [2,4,7,1,0,3,0,0,5,0] [] [] t34977 = true := by
  decide +kernel
def t34976 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t34976_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,0,5,0] [7] [] t34976 = true := by
  decide +kernel
def t34975 : CertTree := (.branch false t66154 [(2,t66155),(4,t66156),(6,t66157),(8,t66158)])
theorem t34975_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,5,0,7] [] [] t34975 = true := by
  dsimp only [t34975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66154_ok,t66155_ok,t66156_ok,t66157_ok,t66158_ok]
  decide +kernel
def t34974 : CertTree := (.dual 10002 [(577,p 0x15294914a41528e622414834618828c2),(192,p 0x15294914a41324e61a31482c418820c2),(193,p 0x15294914a41324e61a314824418820c2),(192,p 0x15294914a41120e61a314824418820c2)] [])
theorem t34974_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,5,7,0] [] [] t34974 = true := by
  decide +kernel
def t34973 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e25261e39482c518820c2),(666,p 0xaaa525029271e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t34973_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,7,5,0,0] [] [] t34973 = true := by
  decide +kernel
def t34972 : CertTree := (.dual 10002 [(370,p 0x1554a4a0a92730839441c834618830c2),(618,p 0x1554a4a0a90730739439c82c518828c2),(308,p 0x155494a039ce),(679,p 0x54a4a439ce),(62,p 0x2a5252),(1296,p 0x2a4a52)] [])
theorem t34972_ok : checkTreeNode 11 72 8 [2,4,0,1,7,3,0,5,0,0] [] [] t34972 = true := by
  decide +kernel
def t34971 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t34971_ok : checkTreeNode 11 72 8 [2,4,7,1,0,3,0,5,0,0] [] [] t34971 = true := by
  decide +kernel
def t34970 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t34970_ok : checkTreeNode 11 72 8 [2,4,0,1,0,3,0,5,0,0] [7] [] t34970 = true := by
  decide +kernel
def t15596 : CertTree := (.branch false t35004 [(1,t35005),(2,t35006),(4,t35007),(6,t35008)])
theorem t15596_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,4,6,5] [] [] t15596 = true := by
  dsimp only [t15596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35004_ok,t35005_ok,t35006_ok,t35007_ok,t35008_ok]
  decide +kernel
def t15595 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15595_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,6,4,0,5] [] [] t15595 = true := by
  decide +kernel
def t15594 : CertTree := (.dual 10001 [(667,p 0xa94941524e61072883906962882),(333,p 0xa94941520e60e72873906962882),(2000,p 0x94a41084)] [])
theorem t15594_ok : checkTreeNode 11 72 7 [2,0,0,1,6,3,0,4,0,5] [] [] t15594 = true := by
  decide +kernel
def t15593 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15593_ok : checkTreeNode 11 72 7 [2,0,6,1,0,3,0,4,0,5] [] [] t15593 = true := by
  decide +kernel
def t15592 : CertTree := (.branch false t34999 [(2,t35000),(4,t35001),(6,t35002),(8,t35003)])
theorem t15592_ok : checkTreeNode 11 72 7 [2,6,0,1,0,3,0,4,0,5] [] [] t15592 = true := by
  dsimp only [t15592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34999_ok,t35000_ok,t35001_ok,t35002_ok,t35003_ok]
  decide +kernel
def t15591 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t15591_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,4,0,5] [6] [] t15591 = true := by
  decide +kernel
def t15590 : CertTree := (.branch false t34994 [(1,t34995),(2,t34996),(4,t34997),(6,t34998)])
theorem t15590_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,4,5,6] [] [] t15590 = true := by
  dsimp only [t15590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34994_ok,t34995_ok,t34996_ok,t34997_ok,t34998_ok]
  decide +kernel
def t15589 : CertTree := (.conflictDup 5 7 7 9)
theorem t15589_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,6,4,5,0] [] [] t15589 = true := by
  decide +kernel
def t15588 : CertTree := (.conflictDup 4 6 7 9)
theorem t15588_ok : checkTreeNode 11 72 7 [2,0,0,1,6,3,0,4,5,0] [] [] t15588 = true := by
  decide +kernel
def t15587 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t15587_ok : checkTreeNode 11 72 7 [2,0,6,1,0,3,0,4,5,0] [] [] t15587 = true := by
  decide +kernel
def t15586 : CertTree := (.branch false t34989 [(2,t34990),(4,t34991),(6,t34992),(9,t34993)])
theorem t15586_ok : checkTreeNode 11 72 7 [2,6,0,1,0,3,0,4,5,0] [] [] t15586 = true := by
  dsimp only [t15586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34989_ok,t34990_ok,t34991_ok,t34992_ok,t34993_ok]
  decide +kernel
def t15585 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t15585_ok : checkTreeNode 11 72 7 [2,0,0,1,0,3,0,4,5,0] [6] [] t15585 = true := by
  decide +kernel
def t15584 : CertTree := (.advance 0 2 t34988)
theorem t15584_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,4,0,6] [] [] t15584 = true := by
  dsimp only [t15584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34988_ok]
  decide +kernel
def t15583 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t15583_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,4,6,0] [] [] t15583 = true := by
  decide +kernel
def t15582 : CertTree := (.dual 20 [(1,p 0x1554a4a0524e25261e39482c418820c2),(1,p 0xaaa525025271e39482c418820c2),(1,p 0xaaa525025271e394824418820c2),(3,p 0x2a4a52)] [])
theorem t15582_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,6,4,0,0] [] [] t15582 = true := by
  decide +kernel
def t15581 : CertTree := (.conflictDup 0 2 3 5)
theorem t15581_ok : checkTreeNode 11 72 7 [2,5,0,1,6,3,0,4,0,0] [] [] t15581 = true := by
  decide +kernel
def t15580 : CertTree := (.conflictDup 0 2 2 4)
theorem t15580_ok : checkTreeNode 11 72 7 [2,5,6,1,0,3,0,4,0,0] [] [] t15580 = true := by
  decide +kernel
def t15579 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t15579_ok : checkTreeNode 11 72 7 [2,5,0,1,0,3,0,4,0,0] [6] [] t15579 = true := by
  decide +kernel
def t15578 : CertTree := (.branch false t34982 [(2,t34983),(4,t34984),(6,t34985),(7,t34986),(8,t34987)])
theorem t15578_ok : checkTreeNode 11 72 7 [2,4,0,1,0,3,0,0,0,5] [] [] t15578 = true := by
  dsimp only [t15578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34982_ok,t34983_ok,t34984_ok,t34985_ok,t34986_ok,t34987_ok]
  decide +kernel
def t15577 : CertTree := (.branch false t34976 [(2,t34977),(4,t34978),(6,t34979),(7,t34980),(9,t34981)])
theorem t15577_ok : checkTreeNode 11 72 7 [2,4,0,1,0,3,0,0,5,0] [] [] t15577 = true := by
  dsimp only [t15577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34976_ok,t34977_ok,t34978_ok,t34979_ok,t34980_ok,t34981_ok]
  decide +kernel
def t15576 : CertTree := (.branch false t34970 [(2,t34971),(4,t34972),(6,t34973),(8,t34974),(9,t34975)])
theorem t15576_ok : checkTreeNode 11 72 7 [2,4,0,1,0,3,0,5,0,0] [] [] t15576 = true := by
  dsimp only [t15576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34970_ok,t34971_ok,t34972_ok,t34973_ok,t34974_ok,t34975_ok]
  decide +kernel
def t5333 : CertTree := (.branch false t15591 [(1,t15592),(2,t15593),(4,t15594),(6,t15595),(8,t15596)])
theorem t5333_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,4,0,5] [] [] t5333 = true := by
  dsimp only [t5333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15591_ok,t15592_ok,t15593_ok,t15594_ok,t15595_ok,t15596_ok]
  decide +kernel
def t5332 : CertTree := (.branch false t15585 [(1,t15586),(2,t15587),(4,t15588),(6,t15589),(9,t15590)])
theorem t5332_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,4,5,0] [] [] t5332 = true := by
  dsimp only [t5332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15585_ok,t15586_ok,t15587_ok,t15588_ok,t15589_ok,t15590_ok]
  decide +kernel
def t5331 : CertTree := (.dual 10001 [(159,p 0x2aa94940a49c524c3c729079e3882),(952,p 0x2aa94940a49c524c3c72906922082),(1111,p 0x1525290a1082),(2857,p 0x5294)] [])
theorem t5331_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,5,4,0,0] [] [] t5331 = true := by
  decide +kernel
def t5330 : CertTree := (.dual 9998 [(816,p 0x2aa94941524e61072883906962882),(102,p 0x2aa94941520e60e72873905962882),(102,p 0x2aa94940839c5962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t5330_ok : checkTreeNode 11 72 6 [2,0,0,1,5,3,0,4,0,0] [] [] t5330 = true := by
  decide +kernel
def t5329 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t5329_ok : checkTreeNode 11 72 6 [2,0,5,1,0,3,0,4,0,0] [] [] t5329 = true := by
  decide +kernel
def t5328 : CertTree := (.branch false t15579 [(2,t15580),(4,t15581),(6,t15582),(8,t15583),(9,t15584)])
theorem t5328_ok : checkTreeNode 11 72 6 [2,5,0,1,0,3,0,4,0,0] [] [] t5328 = true := by
  dsimp only [t5328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15579_ok,t15580_ok,t15581_ok,t15582_ok,t15583_ok,t15584_ok]
  decide +kernel
def t5327 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t5327_ok : checkTreeNode 11 72 6 [2,0,0,1,0,3,0,4,0,0] [5] [] t5327 = true := by
  decide +kernel
def t5326 : CertTree := (.advance 0 2 t15578)
theorem t5326_ok : checkTreeNode 11 72 6 [2,4,0,1,0,3,0,0,0,5] [] [] t5326 = true := by
  dsimp only [t5326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15578_ok]
  decide +kernel
def t5325 : CertTree := (.advance 0 2 t15577)
theorem t5325_ok : checkTreeNode 11 72 6 [2,4,0,1,0,3,0,0,5,0] [] [] t5325 = true := by
  dsimp only [t5325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15577_ok]
  decide +kernel
def t5324 : CertTree := (.advance 0 2 t15576)
theorem t5324_ok : checkTreeNode 11 72 6 [2,4,0,1,0,3,0,5,0,0] [] [] t5324 = true := by
  dsimp only [t5324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15576_ok]
  decide +kernel
def t5323 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e25061e39482c518820c2),(666,p 0x2aaaa520e21061e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t5323_ok : checkTreeNode 11 72 6 [2,4,0,1,0,3,5,0,0,0] [] [] t5323 = true := by
  decide +kernel
def t5322 : CertTree := (.conflictDup 0 2 3 5)
theorem t5322_ok : checkTreeNode 11 72 6 [2,4,0,1,5,3,0,0,0,0] [] [] t5322 = true := by
  decide +kernel
def t5321 : CertTree := (.conflictDup 0 2 2 4)
theorem t5321_ok : checkTreeNode 11 72 6 [2,4,5,1,0,3,0,0,0,0] [] [] t5321 = true := by
  decide +kernel
def t5320 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t5320_ok : checkTreeNode 11 72 6 [2,4,0,1,0,3,0,0,0,0] [5] [] t5320 = true := by
  decide +kernel
def t1423 : CertTree := (.branch false t5327 [(1,t5328),(2,t5329),(4,t5330),(6,t5331),(8,t5332),(9,t5333)])
theorem t1423_ok : checkTreeNode 11 72 5 [2,0,0,1,0,3,0,4,0,0] [] [] t1423 = true := by
  dsimp only [t1423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5327_ok,t5328_ok,t5329_ok,t5330_ok,t5331_ok,t5332_ok,t5333_ok]
  decide +kernel
def t1422 : CertTree := (.dual 8 [(1,p 0x55554a41c4a0c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t1422_ok : checkTreeNode 11 72 5 [2,0,0,1,0,3,4,0,0,0] [] [] t1422 = true := by
  decide +kernel
def t1421 : CertTree := (.dual 10004 [(650,p 0x55555528e612728939069a3082),(73,p 0x55554f1ce60e728739069a3082),(606,p 0x5554c739c48a1082),(58,p 0x1554942048a1082),(607,p 0x1529290a1082)] [])
theorem t1421_ok : checkTreeNode 11 72 5 [2,0,0,1,4,3,0,0,0,0] [] [] t1421 = true := by
  decide +kernel
def t1420 : CertTree := (.dual 10000 [(263,p 0x55555524e61e39481ca3162882),(921,p 0x55555520e61a314818a3122082),(132,p 0x5555531ce61a314818a3122082),(263,p 0x5554d11ce616294814a3122082),(526,p 0x5494a439ce),(658,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t1420_ok : checkTreeNode 11 72 5 [2,0,4,1,0,3,0,0,0,0] [] [] t1420 = true := by
  decide +kernel
def t1419 : CertTree := (.branch false t5320 [(2,t5321),(4,t5322),(6,t5323),(7,t5324),(8,t5325),(9,t5326)])
theorem t1419_ok : checkTreeNode 11 72 5 [2,4,0,1,0,3,0,0,0,0] [] [] t1419 = true := by
  dsimp only [t1419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5320_ok,t5321_ok,t5322_ok,t5323_ok,t5324_ok,t5325_ok,t5326_ok]
  decide +kernel
end Pure11L72
