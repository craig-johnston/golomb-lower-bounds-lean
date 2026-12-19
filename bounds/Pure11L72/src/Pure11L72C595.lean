import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228212 : CertTree := (.conflictDup 0 3 6 10)
theorem t228212_ok : checkTreeNode 11 72 16 [3,7,15,1,12,8,14,5,4,2] [] [] t228212 = true := by
  decide +kernel
def t228211 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228211_ok : checkTreeNode 11 72 16 [3,7,0,1,12,8,14,5,4,2] [15] [] t228211 = true := by
  decide +kernel
def t225235 : CertTree := (.branch false t228211 [(2,t228212)])
theorem t225235_ok : checkTreeNode 11 72 15 [3,7,0,1,12,8,14,5,4,2] [] [] t225235 = true := by
  dsimp only [t225235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228211_ok,t228212_ok]
  decide +kernel
def t225234 : CertTree := (.conflictDup 1 3 3 6)
theorem t225234_ok : checkTreeNode 11 72 15 [3,7,14,1,12,8,0,5,4,2] [] [] t225234 = true := by
  decide +kernel
def t225233 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225233_ok : checkTreeNode 11 72 15 [3,7,0,1,12,8,0,5,4,2] [14] [] t225233 = true := by
  decide +kernel
def t225232 : CertTree := (.conflictDup 0 4 6 9)
theorem t225232_ok : checkTreeNode 11 72 15 [3,7,12,1,0,8,14,5,4,2] [] [] t225232 = true := by
  decide +kernel
def t225231 : CertTree := (.conflictDup 0 3 4 6)
theorem t225231_ok : checkTreeNode 11 72 15 [3,7,12,1,14,8,0,5,4,2] [] [] t225231 = true := by
  decide +kernel
def t225230 : CertTree := (.dual 1 [] [])
theorem t225230_ok : checkTreeNode 11 72 15 [3,7,12,1,0,8,0,5,4,2] [14] [] t225230 = true := by
  decide +kernel
def t218997 : CertTree := (.conflictDup 4 6 6 9)
theorem t218997_ok : checkTreeNode 11 72 14 [3,7,0,1,13,8,12,5,4,2] [] [] t218997 = true := by
  decide +kernel
def t218996 : CertTree := (.conflictDup 0 3 6 10)
theorem t218996_ok : checkTreeNode 11 72 14 [3,7,13,1,0,8,12,5,4,2] [] [] t218996 = true := by
  decide +kernel
def t218995 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t218995_ok : checkTreeNode 11 72 14 [3,7,0,1,0,8,12,5,4,2] [13] [] t218995 = true := by
  decide +kernel
def t218994 : CertTree := (.branch false t225233 [(2,t225234),(6,t225235)])
theorem t218994_ok : checkTreeNode 11 72 14 [3,7,0,1,12,8,0,5,4,2] [] [] t218994 = true := by
  dsimp only [t218994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225233_ok,t225234_ok,t225235_ok]
  decide +kernel
def t218993 : CertTree := (.branch false t225230 [(4,t225231),(6,t225232)])
theorem t218993_ok : checkTreeNode 11 72 14 [3,7,12,1,0,8,0,5,4,2] [] [] t218993 = true := by
  dsimp only [t218993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225230_ok,t225231_ok,t225232_ok]
  decide +kernel
def t218992 : CertTree := (.conflictDup 3 6 7 9)
theorem t218992_ok : checkTreeNode 11 72 14 [3,8,0,1,9,7,5,13,4,2] [] [] t218992 = true := by
  decide +kernel
def t218991 : CertTree := (.conflictDup 1 3 4 7)
theorem t218991_ok : checkTreeNode 11 72 14 [3,8,13,1,9,7,5,0,4,2] [] [] t218991 = true := by
  decide +kernel
def t218990 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218990_ok : checkTreeNode 11 72 14 [3,8,0,1,9,7,5,0,4,2] [13] [] t218990 = true := by
  decide +kernel
def t218989 : CertTree := (.conflictDup 1 3 7 9)
theorem t218989_ok : checkTreeNode 11 72 14 [3,8,9,1,0,7,5,13,4,2] [] [] t218989 = true := by
  decide +kernel
def t218988 : CertTree := (.conflictDup 0 3 4 6)
theorem t218988_ok : checkTreeNode 11 72 14 [3,8,9,1,13,7,5,0,4,2] [] [] t218988 = true := by
  decide +kernel
def t218987 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t218987_ok : checkTreeNode 11 72 14 [3,8,9,1,0,7,5,0,4,2] [13] [] t218987 = true := by
  decide +kernel
def t218986 : CertTree := (.conflictDup 1 3 7 10)
theorem t218986_ok : checkTreeNode 11 72 14 [3,9,10,1,7,0,5,13,4,2] [] [] t218986 = true := by
  decide +kernel
def t218985 : CertTree := (.conflictDup 2 5 5 7)
theorem t218985_ok : checkTreeNode 11 72 14 [3,9,10,1,7,13,5,0,4,2] [] [] t218985 = true := by
  decide +kernel
def t218984 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218984_ok : checkTreeNode 11 72 14 [3,9,10,1,7,0,5,0,4,2] [13] [] t218984 = true := by
  decide +kernel
def t218983 : CertTree := (.conflictDup 0 3 7 10)
theorem t218983_ok : checkTreeNode 11 72 14 [3,9,7,1,10,0,5,13,4,2] [] [] t218983 = true := by
  decide +kernel
def t218982 : CertTree := (.conflictDup 2 5 5 7)
theorem t218982_ok : checkTreeNode 11 72 14 [3,9,7,1,10,13,5,0,4,2] [] [] t218982 = true := by
  decide +kernel
def t218981 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218981_ok : checkTreeNode 11 72 14 [3,9,7,1,10,0,5,0,4,2] [13] [] t218981 = true := by
  decide +kernel
def t218980 : CertTree := (.conflictDup 1 4 7 10)
theorem t218980_ok : checkTreeNode 11 72 14 [3,7,11,1,8,0,5,13,4,2] [] [] t218980 = true := by
  decide +kernel
def t218979 : CertTree := (.conflictDup 1 3 5 7)
theorem t218979_ok : checkTreeNode 11 72 14 [3,7,11,1,8,13,5,0,4,2] [] [] t218979 = true := by
  decide +kernel
def t218978 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218978_ok : checkTreeNode 11 72 14 [3,7,11,1,8,0,5,0,4,2] [13] [] t218978 = true := by
  decide +kernel
def t218977 : CertTree := (.conflictDup 0 4 7 10)
theorem t218977_ok : checkTreeNode 11 72 14 [3,7,8,1,11,0,5,13,4,2] [] [] t218977 = true := by
  decide +kernel
def t218976 : CertTree := (.conflictDup 0 3 5 7)
theorem t218976_ok : checkTreeNode 11 72 14 [3,7,8,1,11,13,5,0,4,2] [] [] t218976 = true := by
  decide +kernel
def t218975 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218975_ok : checkTreeNode 11 72 14 [3,7,8,1,11,0,5,0,4,2] [13] [] t218975 = true := by
  decide +kernel
def t205289 : CertTree := (.branch false t218995 [(2,t218996),(4,t218997)])
theorem t205289_ok : checkTreeNode 11 72 13 [3,7,0,1,0,8,12,5,4,2] [] [] t205289 = true := by
  dsimp only [t205289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218995_ok,t218996_ok,t218997_ok]
  decide +kernel
def t205288 : CertTree := (.advance 3 5 t218994)
theorem t205288_ok : checkTreeNode 11 72 13 [3,7,0,1,12,8,0,5,4,2] [] [] t205288 = true := by
  dsimp only [t205288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218994_ok]
  decide +kernel
def t205287 : CertTree := (.advance 2 4 t218993)
theorem t205287_ok : checkTreeNode 11 72 13 [3,7,12,1,0,8,0,5,4,2] [] [] t205287 = true := by
  dsimp only [t205287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218993_ok]
  decide +kernel
def t205286 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t205286_ok : checkTreeNode 11 72 13 [3,7,0,1,0,8,0,5,4,2] [12] [] t205286 = true := by
  decide +kernel
def t205285 : CertTree := (.branch false t218990 [(2,t218991),(7,t218992)])
theorem t205285_ok : checkTreeNode 11 72 13 [3,8,0,1,9,7,5,0,4,2] [] [] t205285 = true := by
  dsimp only [t205285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218990_ok,t218991_ok,t218992_ok]
  decide +kernel
def t205284 : CertTree := (.branch false t218987 [(4,t218988),(7,t218989)])
theorem t205284_ok : checkTreeNode 11 72 13 [3,8,9,1,0,7,5,0,4,2] [] [] t205284 = true := by
  dsimp only [t205284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218987_ok,t218988_ok,t218989_ok]
  decide +kernel
def t205283 : CertTree := (.conflictDup 2 5 7 10)
theorem t205283_ok : checkTreeNode 11 72 13 [3,0,10,1,7,9,5,12,4,2] [] [] t205283 = true := by
  decide +kernel
def t205282 : CertTree := (.conflictDup 1 3 3 7)
theorem t205282_ok : checkTreeNode 11 72 13 [3,12,10,1,7,9,5,0,4,2] [] [] t205282 = true := by
  decide +kernel
def t205281 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205281_ok : checkTreeNode 11 72 13 [3,0,10,1,7,9,5,0,4,2] [12] [] t205281 = true := by
  decide +kernel
def t205280 : CertTree := (.conflictDup 4 6 7 10)
theorem t205280_ok : checkTreeNode 11 72 13 [3,0,9,1,7,11,5,12,4,2] [] [] t205280 = true := by
  decide +kernel
def t205279 : CertTree := (.conflictDup 0 3 3 7)
theorem t205279_ok : checkTreeNode 11 72 13 [3,12,9,1,7,11,5,0,4,2] [] [] t205279 = true := by
  decide +kernel
def t205278 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205278_ok : checkTreeNode 11 72 13 [3,0,9,1,7,11,5,0,4,2] [12] [] t205278 = true := by
  decide +kernel
def t205277 : CertTree := (.conflictDup 0 3 6 10)
theorem t205277_ok : checkTreeNode 11 72 13 [3,11,9,1,7,0,5,12,4,2] [] [] t205277 = true := by
  decide +kernel
def t205276 : CertTree := (.conflictDup 2 5 5 7)
theorem t205276_ok : checkTreeNode 11 72 13 [3,11,9,1,7,12,5,0,4,2] [] [] t205276 = true := by
  decide +kernel
def t205275 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205275_ok : checkTreeNode 11 72 13 [3,11,9,1,7,0,5,0,4,2] [12] [] t205275 = true := by
  decide +kernel
def t205274 : CertTree := (.branch false t218984 [(5,t218985),(7,t218986)])
theorem t205274_ok : checkTreeNode 11 72 13 [3,9,10,1,7,0,5,0,4,2] [] [] t205274 = true := by
  dsimp only [t205274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218984_ok,t218985_ok,t218986_ok]
  decide +kernel
def t205273 : CertTree := (.conflictDup 2 5 7 10)
theorem t205273_ok : checkTreeNode 11 72 13 [3,0,7,1,10,9,5,12,4,2] [] [] t205273 = true := by
  decide +kernel
def t205272 : CertTree := (.conflictDup 1 3 4 6)
theorem t205272_ok : checkTreeNode 11 72 13 [3,12,7,1,10,9,5,0,4,2] [] [] t205272 = true := by
  decide +kernel
def t205271 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205271_ok : checkTreeNode 11 72 13 [3,0,7,1,10,9,5,0,4,2] [12] [] t205271 = true := by
  decide +kernel
def t205270 : CertTree := (.conflictDup 5 7 7 9)
theorem t205270_ok : checkTreeNode 11 72 13 [3,0,7,1,9,11,5,12,4,2] [] [] t205270 = true := by
  decide +kernel
def t205269 : CertTree := (.conflictDup 1 4 4 6)
theorem t205269_ok : checkTreeNode 11 72 13 [3,12,7,1,9,11,5,0,4,2] [] [] t205269 = true := by
  decide +kernel
def t205268 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205268_ok : checkTreeNode 11 72 13 [3,0,7,1,9,11,5,0,4,2] [12] [] t205268 = true := by
  decide +kernel
def t205267 : CertTree := (.conflictDup 1 3 7 10)
theorem t205267_ok : checkTreeNode 11 72 13 [3,11,7,1,9,0,5,12,4,2] [] [] t205267 = true := by
  decide +kernel
def t205266 : CertTree := (.conflictDup 2 5 5 7)
theorem t205266_ok : checkTreeNode 11 72 13 [3,11,7,1,9,12,5,0,4,2] [] [] t205266 = true := by
  decide +kernel
def t205265 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205265_ok : checkTreeNode 11 72 13 [3,11,7,1,9,0,5,0,4,2] [12] [] t205265 = true := by
  decide +kernel
def t205264 : CertTree := (.branch false t218981 [(5,t218982),(7,t218983)])
theorem t205264_ok : checkTreeNode 11 72 13 [3,9,7,1,10,0,5,0,4,2] [] [] t205264 = true := by
  dsimp only [t205264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218981_ok,t218982_ok,t218983_ok]
  decide +kernel
def t205263 : CertTree := (.conflictDup 5 7 7 10)
theorem t205263_ok : checkTreeNode 11 72 13 [3,7,0,1,8,12,5,11,4,2] [] [] t205263 = true := by
  decide +kernel
def t205262 : CertTree := (.conflictDup 0 3 6 10)
theorem t205262_ok : checkTreeNode 11 72 13 [3,7,12,1,8,0,5,11,4,2] [] [] t205262 = true := by
  decide +kernel
def t205261 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205261_ok : checkTreeNode 11 72 13 [3,7,0,1,8,0,5,11,4,2] [12] [] t205261 = true := by
  decide +kernel
def t205260 : CertTree := (.conflictDup 5 7 7 9)
theorem t205260_ok : checkTreeNode 11 72 13 [3,7,0,1,8,11,5,12,4,2] [] [] t205260 = true := by
  decide +kernel
def t205259 : CertTree := (.conflictDup 1 3 4 6)
theorem t205259_ok : checkTreeNode 11 72 13 [3,7,12,1,8,11,5,0,4,2] [] [] t205259 = true := by
  decide +kernel
def t205258 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t205258_ok : checkTreeNode 11 72 13 [3,7,0,1,8,11,5,0,4,2] [12] [] t205258 = true := by
  decide +kernel
def t205257 : CertTree := (.branch false t218978 [(5,t218979),(7,t218980)])
theorem t205257_ok : checkTreeNode 11 72 13 [3,7,11,1,8,0,5,0,4,2] [] [] t205257 = true := by
  dsimp only [t205257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218978_ok,t218979_ok,t218980_ok]
  decide +kernel
def t205256 : CertTree := (.branch false t218975 [(5,t218976),(7,t218977)])
theorem t205256_ok : checkTreeNode 11 72 13 [3,7,8,1,11,0,5,0,4,2] [] [] t205256 = true := by
  dsimp only [t205256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218975_ok,t218976_ok,t218977_ok]
  decide +kernel
def t180279 : CertTree := (.branch false t205286 [(2,t205287),(4,t205288),(6,t205289)])
theorem t180279_ok : checkTreeNode 11 72 12 [3,7,0,1,0,8,0,5,4,2] [] [] t180279 = true := by
  dsimp only [t180279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205286_ok,t205287_ok,t205288_ok,t205289_ok]
  decide +kernel
def t180278 : CertTree := (.conflictDup 4 6 7 9)
theorem t180278_ok : checkTreeNode 11 72 12 [3,10,0,1,8,7,5,11,4,2] [] [] t180278 = true := by
  decide +kernel
def t180277 : CertTree := (.conflictDup 2 4 5 7)
theorem t180277_ok : checkTreeNode 11 72 12 [3,10,11,1,8,7,5,0,4,2] [] [] t180277 = true := by
  decide +kernel
def t180276 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180276_ok : checkTreeNode 11 72 12 [3,10,0,1,8,7,5,0,4,2] [11] [] t180276 = true := by
  decide +kernel
def t180275 : CertTree := (.conflictDup 0 4 6 10)
theorem t180275_ok : checkTreeNode 11 72 12 [3,10,8,1,0,7,5,11,4,2] [] [] t180275 = true := by
  decide +kernel
def t180274 : CertTree := (.conflictDup 3 5 5 7)
theorem t180274_ok : checkTreeNode 11 72 12 [3,10,8,1,11,7,5,0,4,2] [] [] t180274 = true := by
  decide +kernel
def t180273 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180273_ok : checkTreeNode 11 72 12 [3,10,8,1,0,7,5,0,4,2] [11] [] t180273 = true := by
  decide +kernel
def t180272 : CertTree := (.advance 5 7 t205285)
theorem t180272_ok : checkTreeNode 11 72 12 [3,8,0,1,9,7,5,0,4,2] [] [] t180272 = true := by
  dsimp only [t180272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205285_ok]
  decide +kernel
def t180271 : CertTree := (.advance 5 7 t205284)
theorem t180271_ok : checkTreeNode 11 72 12 [3,8,9,1,0,7,5,0,4,2] [] [] t180271 = true := by
  dsimp only [t180271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205284_ok]
  decide +kernel
def t180270 : CertTree := (.branch false t205281 [(1,t205282),(7,t205283)])
theorem t180270_ok : checkTreeNode 11 72 12 [3,0,10,1,7,9,5,0,4,2] [] [] t180270 = true := by
  dsimp only [t180270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205281_ok,t205282_ok,t205283_ok]
  decide +kernel
def t180269 : CertTree := (.conflictDup 3 6 7 10)
theorem t180269_ok : checkTreeNode 11 72 12 [3,10,0,1,7,9,5,11,4,2] [] [] t180269 = true := by
  decide +kernel
def t180268 : CertTree := (.conflictDup 1 3 4 7)
theorem t180268_ok : checkTreeNode 11 72 12 [3,10,11,1,7,9,5,0,4,2] [] [] t180268 = true := by
  decide +kernel
def t180267 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180267_ok : checkTreeNode 11 72 12 [3,10,0,1,7,9,5,0,4,2] [11] [] t180267 = true := by
  decide +kernel
def t180266 : CertTree := (.conflictDup 2 5 7 10)
theorem t180266_ok : checkTreeNode 11 72 12 [3,0,9,1,7,0,5,11,4,2] [] [] t180266 = true := by
  decide +kernel
def t180265 : CertTree := (.branch false t205278 [(1,t205279),(7,t205280)])
theorem t180265_ok : checkTreeNode 11 72 12 [3,0,9,1,7,11,5,0,4,2] [] [] t180265 = true := by
  dsimp only [t180265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205278_ok,t205279_ok,t205280_ok]
  decide +kernel
def t180264 : CertTree := (.branch false t205275 [(5,t205276),(7,t205277)])
theorem t180264_ok : checkTreeNode 11 72 12 [3,11,9,1,7,0,5,0,4,2] [] [] t180264 = true := by
  dsimp only [t180264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205275_ok,t205276_ok,t205277_ok]
  decide +kernel
def t180263 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t180263_ok : checkTreeNode 11 72 12 [3,0,9,1,7,0,5,0,4,2] [11] [] t180263 = true := by
  decide +kernel
def t180262 : CertTree := (.conflictDup 5 7 7 10)
theorem t180262_ok : checkTreeNode 11 72 12 [3,9,0,1,7,11,5,10,4,2] [] [] t180262 = true := by
  decide +kernel
def t180261 : CertTree := (.conflictDup 1 4 6 10)
theorem t180261_ok : checkTreeNode 11 72 12 [3,9,11,1,7,0,5,10,4,2] [] [] t180261 = true := by
  decide +kernel
def t180260 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180260_ok : checkTreeNode 11 72 12 [3,9,0,1,7,0,5,10,4,2] [11] [] t180260 = true := by
  decide +kernel
def t180259 : CertTree := (.conflictDup 4 6 7 10)
theorem t180259_ok : checkTreeNode 11 72 12 [3,9,0,1,7,10,5,11,4,2] [] [] t180259 = true := by
  decide +kernel
def t180258 : CertTree := (.conflictDup 0 3 3 7)
theorem t180258_ok : checkTreeNode 11 72 12 [3,9,11,1,7,10,5,0,4,2] [] [] t180258 = true := by
  decide +kernel
def t180257 : CertTree := (.dual 9997 [(141,p 0x15290714830a41452083c718838c2),(422,p 0x15290714830a41452083c718830c2),(141,p 0x15290714830841442083c718830c2)] [])
theorem t180257_ok : checkTreeNode 11 72 12 [3,9,0,1,7,10,5,0,4,2] [11] [] t180257 = true := by
  decide +kernel
def t180256 : CertTree := (.advance 0 2 t205274)
theorem t180256_ok : checkTreeNode 11 72 12 [3,9,10,1,7,0,5,0,4,2] [] [] t180256 = true := by
  dsimp only [t180256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205274_ok]
  decide +kernel
def t180255 : CertTree := (.branch false t205271 [(1,t205272),(7,t205273)])
theorem t180255_ok : checkTreeNode 11 72 12 [3,0,7,1,10,9,5,0,4,2] [] [] t180255 = true := by
  dsimp only [t180255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205271_ok,t205272_ok,t205273_ok]
  decide +kernel
def t180254 : CertTree := (.conflictDup 1 3 7 10)
theorem t180254_ok : checkTreeNode 11 72 12 [3,10,7,1,0,9,5,11,4,2] [] [] t180254 = true := by
  decide +kernel
def t180253 : CertTree := (.conflictDup 0 3 4 6)
theorem t180253_ok : checkTreeNode 11 72 12 [3,10,7,1,11,9,5,0,4,2] [] [] t180253 = true := by
  decide +kernel
def t180252 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180252_ok : checkTreeNode 11 72 12 [3,10,7,1,0,9,5,0,4,2] [11] [] t180252 = true := by
  decide +kernel
def t180251 : CertTree := (.conflictDup 2 5 7 10)
theorem t180251_ok : checkTreeNode 11 72 12 [3,0,7,1,9,0,5,11,4,2] [] [] t180251 = true := by
  decide +kernel
def t180250 : CertTree := (.branch false t205268 [(1,t205269),(7,t205270)])
theorem t180250_ok : checkTreeNode 11 72 12 [3,0,7,1,9,11,5,0,4,2] [] [] t180250 = true := by
  dsimp only [t180250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205268_ok,t205269_ok,t205270_ok]
  decide +kernel
def t180249 : CertTree := (.branch false t205265 [(5,t205266),(7,t205267)])
theorem t180249_ok : checkTreeNode 11 72 12 [3,11,7,1,9,0,5,0,4,2] [] [] t180249 = true := by
  dsimp only [t180249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205265_ok,t205266_ok,t205267_ok]
  decide +kernel
def t180248 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t180248_ok : checkTreeNode 11 72 12 [3,0,7,1,9,0,5,0,4,2] [11] [] t180248 = true := by
  decide +kernel
def t180247 : CertTree := (.conflictDup 1 4 7 10)
theorem t180247_ok : checkTreeNode 11 72 12 [3,9,7,1,0,10,5,11,4,2] [] [] t180247 = true := by
  decide +kernel
def t180246 : CertTree := (.conflictDup 0 2 3 5)
theorem t180246_ok : checkTreeNode 11 72 12 [3,9,7,1,11,10,5,0,4,2] [] [] t180246 = true := by
  decide +kernel
def t180245 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180245_ok : checkTreeNode 11 72 12 [3,9,7,1,0,10,5,0,4,2] [11] [] t180245 = true := by
  decide +kernel
def t180244 : CertTree := (.advance 0 2 t205264)
theorem t180244_ok : checkTreeNode 11 72 12 [3,9,7,1,10,0,5,0,4,2] [] [] t180244 = true := by
  dsimp only [t180244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205264_ok]
  decide +kernel
def t180243 : CertTree := (.branch false t205261 [(2,t205262),(5,t205263)])
theorem t180243_ok : checkTreeNode 11 72 12 [3,7,0,1,8,0,5,11,4,2] [] [] t180243 = true := by
  dsimp only [t180243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205261_ok,t205262_ok,t205263_ok]
  decide +kernel
def t180242 : CertTree := (.branch false t205258 [(2,t205259),(7,t205260)])
theorem t180242_ok : checkTreeNode 11 72 12 [3,7,0,1,8,11,5,0,4,2] [] [] t180242 = true := by
  dsimp only [t180242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205258_ok,t205259_ok,t205260_ok]
  decide +kernel
def t180241 : CertTree := (.advance 2 4 t205257)
theorem t180241_ok : checkTreeNode 11 72 12 [3,7,11,1,8,0,5,0,4,2] [] [] t180241 = true := by
  dsimp only [t180241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205257_ok]
  decide +kernel
def t180240 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180240_ok : checkTreeNode 11 72 12 [3,7,0,1,8,0,5,0,4,2] [11] [] t180240 = true := by
  decide +kernel
def t180239 : CertTree := (.conflictDup 1 3 7 9)
theorem t180239_ok : checkTreeNode 11 72 12 [3,7,8,1,0,0,5,11,4,2] [] [] t180239 = true := by
  decide +kernel
def t180238 : CertTree := (.conflictDup 1 4 5 7)
theorem t180238_ok : checkTreeNode 11 72 12 [3,7,8,1,0,11,5,0,4,2] [] [] t180238 = true := by
  decide +kernel
def t180237 : CertTree := (.advance 3 5 t205256)
theorem t180237_ok : checkTreeNode 11 72 12 [3,7,8,1,11,0,5,0,4,2] [] [] t180237 = true := by
  dsimp only [t180237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205256_ok]
  decide +kernel
def t180236 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t180236_ok : checkTreeNode 11 72 12 [3,7,8,1,0,0,5,0,4,2] [11] [] t180236 = true := by
  decide +kernel
def t146591 : CertTree := (.advance 7 10 t180279)
theorem t146591_ok : checkTreeNode 11 72 11 [3,7,0,1,0,8,0,5,4,2] [] [] t146591 = true := by
  dsimp only [t146591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180279_ok]
  decide +kernel
def t146590 : CertTree := (.conflictDup 3 6 7 10)
theorem t146590_ok : checkTreeNode 11 72 11 [3,0,0,1,8,7,5,10,4,2] [] [] t146590 = true := by
  decide +kernel
def t146589 : CertTree := (.dual 9999 [(667,p 0x2a520e2506162082),(666,p 0x2a520e2106122082),(1334,p 0x1084)] [])
theorem t146589_ok : checkTreeNode 11 72 11 [3,0,10,1,8,7,5,0,4,2] [] [] t146589 = true := by
  decide +kernel
def t146588 : CertTree := (.branch false t180276 [(2,t180277),(7,t180278)])
theorem t146588_ok : checkTreeNode 11 72 11 [3,10,0,1,8,7,5,0,4,2] [] [] t146588 = true := by
  dsimp only [t146588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180276_ok,t180277_ok,t180278_ok]
  decide +kernel
def t146587 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146587_ok : checkTreeNode 11 72 11 [3,0,0,1,8,7,5,0,4,2] [10] [] t146587 = true := by
  decide +kernel
def t146586 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t146586_ok : checkTreeNode 11 72 11 [3,0,8,1,0,7,5,10,4,2] [] [] t146586 = true := by
  decide +kernel
def t146585 : CertTree := (.dual 9999 [(667,p 0x2a520e2506162082),(666,p 0x2a520e2106122082),(1334,p 0x1084)] [])
theorem t146585_ok : checkTreeNode 11 72 11 [3,0,8,1,10,7,5,0,4,2] [] [] t146585 = true := by
  decide +kernel
def t146584 : CertTree := (.branch false t180273 [(4,t180274),(7,t180275)])
theorem t146584_ok : checkTreeNode 11 72 11 [3,10,8,1,0,7,5,0,4,2] [] [] t146584 = true := by
  dsimp only [t146584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180273_ok,t180274_ok,t180275_ok]
  decide +kernel
def t146583 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146583_ok : checkTreeNode 11 72 11 [3,0,8,1,0,7,5,0,4,2] [10] [] t146583 = true := by
  decide +kernel
def t146582 : CertTree := (.advance 0 2 t180272)
theorem t146582_ok : checkTreeNode 11 72 11 [3,8,0,1,9,7,5,0,4,2] [] [] t146582 = true := by
  dsimp only [t146582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180272_ok]
  decide +kernel
def t146581 : CertTree := (.advance 0 2 t180271)
theorem t146581_ok : checkTreeNode 11 72 11 [3,8,9,1,0,7,5,0,4,2] [] [] t146581 = true := by
  dsimp only [t146581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180271_ok]
  decide +kernel
def t146580 : CertTree := (.conflictDup 5 7 7 10)
theorem t146580_ok : checkTreeNode 11 72 11 [3,0,0,1,7,10,5,9,4,2] [] [] t146580 = true := by
  decide +kernel
def t146579 : CertTree := (.conflictDup 2 5 6 9)
theorem t146579_ok : checkTreeNode 11 72 11 [3,0,10,1,7,0,5,9,4,2] [] [] t146579 = true := by
  decide +kernel
def t146578 : CertTree := (.conflictDup 0 2 7 9)
theorem t146578_ok : checkTreeNode 11 72 11 [3,10,0,1,7,0,5,9,4,2] [] [] t146578 = true := by
  decide +kernel
def t146577 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146577_ok : checkTreeNode 11 72 11 [3,0,0,1,7,0,5,9,4,2] [10] [] t146577 = true := by
  decide +kernel
def t146576 : CertTree := (.conflictDup 4 6 7 10)
theorem t146576_ok : checkTreeNode 11 72 11 [3,0,0,1,7,9,5,10,4,2] [] [] t146576 = true := by
  decide +kernel
def t146575 : CertTree := (.advance 2 4 t180270)
theorem t146575_ok : checkTreeNode 11 72 11 [3,0,10,1,7,9,5,0,4,2] [] [] t146575 = true := by
  dsimp only [t146575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180270_ok]
  decide +kernel
def t146574 : CertTree := (.branch false t180267 [(2,t180268),(7,t180269)])
theorem t146574_ok : checkTreeNode 11 72 11 [3,10,0,1,7,9,5,0,4,2] [] [] t146574 = true := by
  dsimp only [t146574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180267_ok,t180268_ok,t180269_ok]
  decide +kernel
def t146573 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146573_ok : checkTreeNode 11 72 11 [3,0,0,1,7,9,5,0,4,2] [10] [] t146573 = true := by
  decide +kernel
def t146572 : CertTree := (.branch false t180263 [(1,t180264),(5,t180265),(7,t180266)])
theorem t146572_ok : checkTreeNode 11 72 11 [3,0,9,1,7,0,5,0,4,2] [] [] t146572 = true := by
  dsimp only [t146572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180263_ok,t180264_ok,t180265_ok,t180266_ok]
  decide +kernel
def t146571 : CertTree := (.branch false t180260 [(2,t180261),(5,t180262)])
theorem t146571_ok : checkTreeNode 11 72 11 [3,9,0,1,7,0,5,10,4,2] [] [] t146571 = true := by
  dsimp only [t146571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180260_ok,t180261_ok,t180262_ok]
  decide +kernel
def t146570 : CertTree := (.branch false t180257 [(2,t180258),(7,t180259)])
theorem t146570_ok : checkTreeNode 11 72 11 [3,9,0,1,7,10,5,0,4,2] [] [] t146570 = true := by
  dsimp only [t146570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180257_ok,t180258_ok,t180259_ok]
  decide +kernel
def t146569 : CertTree := (.advance 2 4 t180256)
theorem t146569_ok : checkTreeNode 11 72 11 [3,9,10,1,7,0,5,0,4,2] [] [] t146569 = true := by
  dsimp only [t146569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180256_ok]
  decide +kernel
def t146568 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t146568_ok : checkTreeNode 11 72 11 [3,9,0,1,7,0,5,0,4,2] [10] [] t146568 = true := by
  decide +kernel
def t146567 : CertTree := (.conflictDup 5 7 7 10)
theorem t146567_ok : checkTreeNode 11 72 11 [3,0,7,1,0,10,5,9,4,2] [] [] t146567 = true := by
  decide +kernel
def t146566 : CertTree := (.conflictDup 2 5 6 9)
theorem t146566_ok : checkTreeNode 11 72 11 [3,0,7,1,10,0,5,9,4,2] [] [] t146566 = true := by
  decide +kernel
def t146565 : CertTree := (.conflictDup 0 2 7 9)
theorem t146565_ok : checkTreeNode 11 72 11 [3,10,7,1,0,0,5,9,4,2] [] [] t146565 = true := by
  decide +kernel
def t146564 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t146564_ok : checkTreeNode 11 72 11 [3,0,7,1,0,0,5,9,4,2] [10] [] t146564 = true := by
  decide +kernel
def t146563 : CertTree := (.conflictDup 5 7 7 9)
theorem t146563_ok : checkTreeNode 11 72 11 [3,0,7,1,0,9,5,10,4,2] [] [] t146563 = true := by
  decide +kernel
def t146562 : CertTree := (.advance 3 5 t180255)
theorem t146562_ok : checkTreeNode 11 72 11 [3,0,7,1,10,9,5,0,4,2] [] [] t146562 = true := by
  dsimp only [t146562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180255_ok]
  decide +kernel
def t146561 : CertTree := (.branch false t180252 [(4,t180253),(7,t180254)])
theorem t146561_ok : checkTreeNode 11 72 11 [3,10,7,1,0,9,5,0,4,2] [] [] t146561 = true := by
  dsimp only [t146561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180252_ok,t180253_ok,t180254_ok]
  decide +kernel
def t146560 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146560_ok : checkTreeNode 11 72 11 [3,0,7,1,0,9,5,0,4,2] [10] [] t146560 = true := by
  decide +kernel
def t146559 : CertTree := (.branch false t180248 [(1,t180249),(5,t180250),(7,t180251)])
theorem t146559_ok : checkTreeNode 11 72 11 [3,0,7,1,9,0,5,0,4,2] [] [] t146559 = true := by
  dsimp only [t146559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180248_ok,t180249_ok,t180250_ok,t180251_ok]
  decide +kernel
def t146558 : CertTree := (.conflictDup 1 3 7 10)
theorem t146558_ok : checkTreeNode 11 72 11 [3,9,7,1,0,0,5,10,4,2] [] [] t146558 = true := by
  decide +kernel
def t146557 : CertTree := (.branch false t180245 [(4,t180246),(7,t180247)])
theorem t146557_ok : checkTreeNode 11 72 11 [3,9,7,1,0,10,5,0,4,2] [] [] t146557 = true := by
  dsimp only [t146557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180245_ok,t180246_ok,t180247_ok]
  decide +kernel
def t146556 : CertTree := (.advance 3 5 t180244)
theorem t146556_ok : checkTreeNode 11 72 11 [3,9,7,1,10,0,5,0,4,2] [] [] t146556 = true := by
  dsimp only [t146556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180244_ok]
  decide +kernel
def t146555 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t146555_ok : checkTreeNode 11 72 11 [3,9,7,1,0,0,5,0,4,2] [10] [] t146555 = true := by
  decide +kernel
def t146554 : CertTree := (.branch false t180240 [(2,t180241),(5,t180242),(7,t180243)])
theorem t146554_ok : checkTreeNode 11 72 11 [3,7,0,1,8,0,5,0,4,2] [] [] t146554 = true := by
  dsimp only [t146554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180240_ok,t180241_ok,t180242_ok,t180243_ok]
  decide +kernel
def t146553 : CertTree := (.branch false t180236 [(4,t180237),(5,t180238),(7,t180239)])
theorem t146553_ok : checkTreeNode 11 72 11 [3,7,8,1,0,0,5,0,4,2] [] [] t146553 = true := by
  dsimp only [t146553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180236_ok,t180237_ok,t180238_ok,t180239_ok]
  decide +kernel
def t107392 : CertTree := (.advance 0 2 t146591)
theorem t107392_ok : checkTreeNode 11 72 10 [3,7,0,1,0,8,0,5,4,2] [] [] t107392 = true := by
  dsimp only [t107392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146591_ok]
  decide +kernel
def t107391 : CertTree := (.branch false t146587 [(1,t146588),(2,t146589),(7,t146590)])
theorem t107391_ok : checkTreeNode 11 72 10 [3,0,0,1,8,7,5,0,4,2] [] [] t107391 = true := by
  dsimp only [t107391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146587_ok,t146588_ok,t146589_ok,t146590_ok]
  decide +kernel
def t107390 : CertTree := (.branch false t146583 [(1,t146584),(4,t146585),(7,t146586)])
theorem t107390_ok : checkTreeNode 11 72 10 [3,0,8,1,0,7,5,0,4,2] [] [] t107390 = true := by
  dsimp only [t107390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146583_ok,t146584_ok,t146585_ok,t146586_ok]
  decide +kernel
def t107389 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t107389_ok : checkTreeNode 11 72 10 [3,8,0,1,0,7,5,9,4,2] [] [] t107389 = true := by
  decide +kernel
def t107388 : CertTree := (.advance 3 5 t146582)
theorem t107388_ok : checkTreeNode 11 72 10 [3,8,0,1,9,7,5,0,4,2] [] [] t107388 = true := by
  dsimp only [t107388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146582_ok]
  decide +kernel
def t107387 : CertTree := (.advance 2 4 t146581)
theorem t107387_ok : checkTreeNode 11 72 10 [3,8,9,1,0,7,5,0,4,2] [] [] t107387 = true := by
  dsimp only [t107387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146581_ok]
  decide +kernel
def t107386 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107386_ok : checkTreeNode 11 72 10 [3,8,0,1,0,7,5,0,4,2] [9] [] t107386 = true := by
  decide +kernel
def t107385 : CertTree := (.branch false t146577 [(1,t146578),(2,t146579),(5,t146580)])
theorem t107385_ok : checkTreeNode 11 72 10 [3,0,0,1,7,0,5,9,4,2] [] [] t107385 = true := by
  dsimp only [t107385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146577_ok,t146578_ok,t146579_ok,t146580_ok]
  decide +kernel
def t107384 : CertTree := (.branch false t146573 [(1,t146574),(2,t146575),(7,t146576)])
theorem t107384_ok : checkTreeNode 11 72 10 [3,0,0,1,7,9,5,0,4,2] [] [] t107384 = true := by
  dsimp only [t107384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146573_ok,t146574_ok,t146575_ok,t146576_ok]
  decide +kernel
def t107383 : CertTree := (.advance 2 4 t146572)
theorem t107383_ok : checkTreeNode 11 72 10 [3,0,9,1,7,0,5,0,4,2] [] [] t107383 = true := by
  dsimp only [t107383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146572_ok]
  decide +kernel
def t107382 : CertTree := (.branch false t146568 [(2,t146569),(5,t146570),(7,t146571)])
theorem t107382_ok : checkTreeNode 11 72 10 [3,9,0,1,7,0,5,0,4,2] [] [] t107382 = true := by
  dsimp only [t107382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146568_ok,t146569_ok,t146570_ok,t146571_ok]
  decide +kernel
def t107381 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t107381_ok : checkTreeNode 11 72 10 [3,0,0,1,7,0,5,0,4,2] [9] [] t107381 = true := by
  decide +kernel
def t107380 : CertTree := (.branch false t146564 [(1,t146565),(4,t146566),(5,t146567)])
theorem t107380_ok : checkTreeNode 11 72 10 [3,0,7,1,0,0,5,9,4,2] [] [] t107380 = true := by
  dsimp only [t107380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146564_ok,t146565_ok,t146566_ok,t146567_ok]
  decide +kernel
def t107379 : CertTree := (.branch false t146560 [(1,t146561),(4,t146562),(7,t146563)])
theorem t107379_ok : checkTreeNode 11 72 10 [3,0,7,1,0,9,5,0,4,2] [] [] t107379 = true := by
  dsimp only [t107379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146560_ok,t146561_ok,t146562_ok,t146563_ok]
  decide +kernel
def t107378 : CertTree := (.advance 3 5 t146559)
theorem t107378_ok : checkTreeNode 11 72 10 [3,0,7,1,9,0,5,0,4,2] [] [] t107378 = true := by
  dsimp only [t107378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146559_ok]
  decide +kernel
def t107377 : CertTree := (.branch false t146555 [(4,t146556),(5,t146557),(7,t146558)])
theorem t107377_ok : checkTreeNode 11 72 10 [3,9,7,1,0,0,5,0,4,2] [] [] t107377 = true := by
  dsimp only [t107377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146555_ok,t146556_ok,t146557_ok,t146558_ok]
  decide +kernel
def t107376 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t107376_ok : checkTreeNode 11 72 10 [3,0,7,1,0,0,5,0,4,2] [9] [] t107376 = true := by
  decide +kernel
def t107375 : CertTree := (.conflictDup 5 7 7 10)
theorem t107375_ok : checkTreeNode 11 72 10 [3,7,0,1,0,9,5,8,4,2] [] [] t107375 = true := by
  decide +kernel
def t107374 : CertTree := (.conflictDup 0 2 3 5)
theorem t107374_ok : checkTreeNode 11 72 10 [3,7,0,1,9,0,5,8,4,2] [] [] t107374 = true := by
  decide +kernel
def t107373 : CertTree := (.conflictDup 0 3 6 10)
theorem t107373_ok : checkTreeNode 11 72 10 [3,7,9,1,0,0,5,8,4,2] [] [] t107373 = true := by
  decide +kernel
def t107372 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t107372_ok : checkTreeNode 11 72 10 [3,7,0,1,0,0,5,8,4,2] [9] [] t107372 = true := by
  decide +kernel
def t107371 : CertTree := (.conflictDup 5 7 7 9)
theorem t107371_ok : checkTreeNode 11 72 10 [3,7,0,1,0,8,5,9,4,2] [] [] t107371 = true := by
  decide +kernel
def t107370 : CertTree := (.conflictDup 0 2 3 5)
theorem t107370_ok : checkTreeNode 11 72 10 [3,7,0,1,9,8,5,0,4,2] [] [] t107370 = true := by
  decide +kernel
def t107369 : CertTree := (.conflictDup 0 2 2 4)
theorem t107369_ok : checkTreeNode 11 72 10 [3,7,9,1,0,8,5,0,4,2] [] [] t107369 = true := by
  decide +kernel
def t107368 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107368_ok : checkTreeNode 11 72 10 [3,7,0,1,0,8,5,0,4,2] [9] [] t107368 = true := by
  decide +kernel
def t107367 : CertTree := (.advance 0 2 t146554)
theorem t107367_ok : checkTreeNode 11 72 10 [3,7,0,1,8,0,5,0,4,2] [] [] t107367 = true := by
  dsimp only [t107367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146554_ok]
  decide +kernel
def t107366 : CertTree := (.advance 0 2 t146553)
theorem t107366_ok : checkTreeNode 11 72 10 [3,7,8,1,0,0,5,0,4,2] [] [] t107366 = true := by
  dsimp only [t107366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146553_ok]
  decide +kernel
def t67989 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082),(2,p 0x1084)] [])
theorem t67989_ok : checkTreeNode 11 72 9 [3,0,0,1,0,7,8,5,4,2] [] [] t67989 = true := by
  decide +kernel
def t67988 : CertTree := (.conflictDup 3 5 7 9)
theorem t67988_ok : checkTreeNode 11 72 9 [3,0,0,1,8,7,0,5,4,2] [] [] t67988 = true := by
  decide +kernel
def t67987 : CertTree := (.conflictDup 2 4 7 9)
theorem t67987_ok : checkTreeNode 11 72 9 [3,0,8,1,0,7,0,5,4,2] [] [] t67987 = true := by
  decide +kernel
def t67986 : CertTree := (.conflictDup 0 2 7 10)
theorem t67986_ok : checkTreeNode 11 72 9 [3,8,0,1,0,7,0,5,4,2] [] [] t67986 = true := by
  decide +kernel
def t67985 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t67985_ok : checkTreeNode 11 72 9 [3,0,0,1,0,7,0,5,4,2] [8] [] t67985 = true := by
  decide +kernel
def t67984 : CertTree := (.dual 2 [(1,p 0xd2c529020c6),(1,p 0x318c)] [])
theorem t67984_ok : checkTreeNode 11 72 9 [3,7,0,1,0,0,8,5,4,2] [] [] t67984 = true := by
  decide +kernel
def t67983 : CertTree := (.advance 7 9 t107392)
theorem t67983_ok : checkTreeNode 11 72 9 [3,7,0,1,0,8,0,5,4,2] [] [] t67983 = true := by
  dsimp only [t67983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107392_ok]
  decide +kernel
def t67982 : CertTree := (.conflictDup 3 5 7 9)
theorem t67982_ok : checkTreeNode 11 72 9 [3,7,0,1,8,0,0,5,4,2] [] [] t67982 = true := by
  decide +kernel
def t67981 : CertTree := (.conflictDup 2 4 7 9)
theorem t67981_ok : checkTreeNode 11 72 9 [3,7,8,1,0,0,0,5,4,2] [] [] t67981 = true := by
  decide +kernel
def t67980 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t67980_ok : checkTreeNode 11 72 9 [3,7,0,1,0,0,0,5,4,2] [8] [] t67980 = true := by
  decide +kernel
def t67979 : CertTree := (.conflictDup 5 7 7 9)
theorem t67979_ok : checkTreeNode 11 72 9 [3,0,0,1,0,7,5,8,4,2] [] [] t67979 = true := by
  decide +kernel
def t67978 : CertTree := (.advance 3 5 t107391)
theorem t67978_ok : checkTreeNode 11 72 9 [3,0,0,1,8,7,5,0,4,2] [] [] t67978 = true := by
  dsimp only [t67978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107391_ok]
  decide +kernel
def t67977 : CertTree := (.advance 2 4 t107390)
theorem t67977_ok : checkTreeNode 11 72 9 [3,0,8,1,0,7,5,0,4,2] [] [] t67977 = true := by
  dsimp only [t67977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107390_ok]
  decide +kernel
def t67976 : CertTree := (.branch false t107386 [(2,t107387),(4,t107388),(7,t107389)])
theorem t67976_ok : checkTreeNode 11 72 9 [3,8,0,1,0,7,5,0,4,2] [] [] t67976 = true := by
  dsimp only [t67976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107386_ok,t107387_ok,t107388_ok,t107389_ok]
  decide +kernel
def t67975 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t67975_ok : checkTreeNode 11 72 9 [3,0,0,1,0,7,5,0,4,2] [8] [] t67975 = true := by
  decide +kernel
def t67974 : CertTree := (.branch false t107381 [(1,t107382),(2,t107383),(5,t107384),(7,t107385)])
theorem t67974_ok : checkTreeNode 11 72 9 [3,0,0,1,7,0,5,0,4,2] [] [] t67974 = true := by
  dsimp only [t67974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107381_ok,t107382_ok,t107383_ok,t107384_ok,t107385_ok]
  decide +kernel
def t67973 : CertTree := (.branch false t107376 [(1,t107377),(4,t107378),(5,t107379),(7,t107380)])
theorem t67973_ok : checkTreeNode 11 72 9 [3,0,7,1,0,0,5,0,4,2] [] [] t67973 = true := by
  dsimp only [t67973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107376_ok,t107377_ok,t107378_ok,t107379_ok,t107380_ok]
  decide +kernel
def t67972 : CertTree := (.branch false t107372 [(2,t107373),(4,t107374),(5,t107375)])
theorem t67972_ok : checkTreeNode 11 72 9 [3,7,0,1,0,0,5,8,4,2] [] [] t67972 = true := by
  dsimp only [t67972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107372_ok,t107373_ok,t107374_ok,t107375_ok]
  decide +kernel
def t67971 : CertTree := (.branch false t107368 [(2,t107369),(4,t107370),(7,t107371)])
theorem t67971_ok : checkTreeNode 11 72 9 [3,7,0,1,0,8,5,0,4,2] [] [] t67971 = true := by
  dsimp only [t67971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107368_ok,t107369_ok,t107370_ok,t107371_ok]
  decide +kernel
def t67970 : CertTree := (.advance 3 5 t107367)
theorem t67970_ok : checkTreeNode 11 72 9 [3,7,0,1,8,0,5,0,4,2] [] [] t67970 = true := by
  dsimp only [t67970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107367_ok]
  decide +kernel
def t67969 : CertTree := (.advance 2 4 t107366)
theorem t67969_ok : checkTreeNode 11 72 9 [3,7,8,1,0,0,5,0,4,2] [] [] t67969 = true := by
  dsimp only [t67969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107366_ok]
  decide +kernel
def t67968 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t67968_ok : checkTreeNode 11 72 9 [3,7,0,1,0,0,5,0,4,2] [8] [] t67968 = true := by
  decide +kernel
def t36396 : CertTree := (.dual 9999 [(769,p 0x153c72905922082),(2308,p 0xd2c529048a1082),(769,p 0x63181084)] [])
theorem t36396_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,7,5,4,2] [] [] t36396 = true := by
  decide +kernel
def t36395 : CertTree := (.branch false t67985 [(1,t67986),(2,t67987),(4,t67988),(6,t67989)])
theorem t36395_ok : checkTreeNode 11 72 8 [3,0,0,1,0,7,0,5,4,2] [] [] t36395 = true := by
  dsimp only [t36395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67985_ok,t67986_ok,t67987_ok,t67988_ok,t67989_ok]
  decide +kernel
def t36394 : CertTree := (.dual 8 [(1,p 0x2668c628631048a1082),(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082),(1,p 0x3c631848a1082)] [])
theorem t36394_ok : checkTreeNode 11 72 8 [3,0,0,1,7,0,0,5,4,2] [] [] t36394 = true := by
  decide +kernel
def t36393 : CertTree := (.dual 10002 [(1429,p 0x2a89a314814a3122082),(1428,p 0x3cd2c52901084),(1429,p 0x318c)] [])
theorem t36393_ok : checkTreeNode 11 72 8 [3,0,7,1,0,0,0,5,4,2] [] [] t36393 = true := by
  decide +kernel
def t36392 : CertTree := (.branch false t67980 [(2,t67981),(4,t67982),(5,t67983),(6,t67984)])
theorem t36392_ok : checkTreeNode 11 72 8 [3,7,0,1,0,0,0,5,4,2] [] [] t36392 = true := by
  dsimp only [t36392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67980_ok,t67981_ok,t67982_ok,t67983_ok,t67984_ok]
  decide +kernel
def t36391 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36391_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,0,5,4,2] [7] [] t36391 = true := by
  decide +kernel
def t36390 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t36390_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,5,7,4,2] [] [] t36390 = true := by
  decide +kernel
def t36389 : CertTree := (.branch false t67975 [(1,t67976),(2,t67977),(4,t67978),(7,t67979)])
theorem t36389_ok : checkTreeNode 11 72 8 [3,0,0,1,0,7,5,0,4,2] [] [] t36389 = true := by
  dsimp only [t36389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67975_ok,t67976_ok,t67977_ok,t67978_ok,t67979_ok]
  decide +kernel
def t36388 : CertTree := (.advance 3 5 t67974)
theorem t36388_ok : checkTreeNode 11 72 8 [3,0,0,1,7,0,5,0,4,2] [] [] t36388 = true := by
  dsimp only [t36388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67974_ok]
  decide +kernel
def t36387 : CertTree := (.advance 2 4 t67973)
theorem t36387_ok : checkTreeNode 11 72 8 [3,0,7,1,0,0,5,0,4,2] [] [] t36387 = true := by
  dsimp only [t36387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67973_ok]
  decide +kernel
def t36386 : CertTree := (.branch false t67968 [(2,t67969),(4,t67970),(5,t67971),(7,t67972)])
theorem t36386_ok : checkTreeNode 11 72 8 [3,7,0,1,0,0,5,0,4,2] [] [] t36386 = true := by
  dsimp only [t36386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67968_ok,t67969_ok,t67970_ok,t67971_ok,t67972_ok]
  decide +kernel
def t36385 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t36385_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,5,0,4,2] [7] [] t36385 = true := by
  decide +kernel
def t16828 : CertTree := (.branch false t36391 [(1,t36392),(2,t36393),(4,t36394),(5,t36395),(6,t36396)])
theorem t16828_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,0,5,4,2] [] [] t16828 = true := by
  dsimp only [t16828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36391_ok,t36392_ok,t36393_ok,t36394_ok,t36395_ok,t36396_ok]
  decide +kernel
def t16827 : CertTree := (.branch false t36385 [(1,t36386),(2,t36387),(4,t36388),(5,t36389),(7,t36390)])
theorem t16827_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,5,0,4,2] [] [] t16827 = true := by
  dsimp only [t16827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36385_ok,t36386_ok,t36387_ok,t36388_ok,t36389_ok,t36390_ok]
  decide +kernel
def t5945 : CertTree := (.dual 10000 [(263,p 0x155554cf1ca40e51852882942),(921,p 0x5555513462903146),(132,p 0x5554cf3462903146),(263,p 0x55344f2c52902946),(526,p 0x25291e318c),(132,p 0x94a4318c),(526,p 0x4a52)] [])
theorem t5945_ok : checkTreeNode 11 72 6 [4,3,5,1,0,0,0,0,0,2] [] [] t5945 = true := by
  decide +kernel
def t5944 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t5944_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,0,0,2] [5] [] t5944 = true := by
  decide +kernel
def t5943 : CertTree := (.advance 8 10 t16828)
theorem t5943_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,5,4,2] [] [] t5943 = true := by
  dsimp only [t5943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16828_ok]
  decide +kernel
def t5942 : CertTree := (.advance 8 10 t16827)
theorem t5942_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,5,0,4,2] [] [] t5942 = true := by
  dsimp only [t5942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16827_ok]
  decide +kernel
end Pure11L72
