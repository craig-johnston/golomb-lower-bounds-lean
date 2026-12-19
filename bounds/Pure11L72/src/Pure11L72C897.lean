import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225020 : CertTree := (.conflictDup 1 3 7 10)
theorem t225020_ok : checkTreeNode 11 72 15 [2,3,14,1,8,13,12,7,4,6] [] [] t225020 = true := by
  decide +kernel
def t225019 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225019_ok : checkTreeNode 11 72 15 [2,3,0,1,8,13,12,7,4,6] [14] [] t225019 = true := by
  decide +kernel
def t218227 : CertTree := (.conflictDup 0 3 7 9)
theorem t218227_ok : checkTreeNode 11 72 14 [2,3,13,1,6,9,11,10,8,4] [] [] t218227 = true := by
  decide +kernel
def t218226 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218226_ok : checkTreeNode 11 72 14 [2,3,0,1,6,9,11,10,8,4] [13] [] t218226 = true := by
  decide +kernel
def t218225 : CertTree := (.branch false t225019 [(2,t225020)])
theorem t218225_ok : checkTreeNode 11 72 14 [2,3,0,1,8,13,12,7,4,6] [] [] t218225 = true := by
  dsimp only [t218225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225019_ok,t225020_ok]
  decide +kernel
def t218224 : CertTree := (.conflictDup 1 4 7 10)
theorem t218224_ok : checkTreeNode 11 72 14 [2,3,13,1,8,0,12,7,4,6] [] [] t218224 = true := by
  decide +kernel
def t218223 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218223_ok : checkTreeNode 11 72 14 [2,3,0,1,8,0,12,7,4,6] [13] [] t218223 = true := by
  decide +kernel
def t218222 : CertTree := (.conflictDup 4 6 6 8)
theorem t218222_ok : checkTreeNode 11 72 14 [2,3,0,1,8,12,13,7,4,6] [] [] t218222 = true := by
  decide +kernel
def t218221 : CertTree := (.conflictDup 1 4 7 10)
theorem t218221_ok : checkTreeNode 11 72 14 [2,3,13,1,8,12,0,7,4,6] [] [] t218221 = true := by
  decide +kernel
def t218220 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t218220_ok : checkTreeNode 11 72 14 [2,3,0,1,8,12,0,7,4,6] [13] [] t218220 = true := by
  decide +kernel
def t218219 : CertTree := (.conflictDup 1 3 7 9)
theorem t218219_ok : checkTreeNode 11 72 14 [2,3,13,1,7,11,9,12,4,6] [] [] t218219 = true := by
  decide +kernel
def t218218 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218218_ok : checkTreeNode 11 72 14 [2,3,0,1,7,11,9,12,4,6] [13] [] t218218 = true := by
  decide +kernel
def t203969 : CertTree := (.branch false t218226 [(2,t218227)])
theorem t203969_ok : checkTreeNode 11 72 13 [2,3,0,1,6,9,11,10,8,4] [] [] t203969 = true := by
  dsimp only [t203969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218226_ok,t218227_ok]
  decide +kernel
def t203968 : CertTree := (.conflictDup 1 5 7 10)
theorem t203968_ok : checkTreeNode 11 72 13 [2,3,12,1,6,9,11,8,10,4] [] [] t203968 = true := by
  decide +kernel
def t203967 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t203967_ok : checkTreeNode 11 72 13 [2,3,0,1,6,9,11,8,10,4] [12] [] t203967 = true := by
  decide +kernel
def t203966 : CertTree := (.conflictDup 0 6 6 10)
theorem t203966_ok : checkTreeNode 11 72 13 [2,3,12,1,6,9,8,11,10,4] [] [] t203966 = true := by
  decide +kernel
def t203965 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t203965_ok : checkTreeNode 11 72 13 [2,3,0,1,6,9,8,11,10,4] [12] [] t203965 = true := by
  decide +kernel
def t203964 : CertTree := (.branch false t218223 [(2,t218224),(5,t218225)])
theorem t203964_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,12,7,4,6] [] [] t203964 = true := by
  dsimp only [t203964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218223_ok,t218224_ok,t218225_ok]
  decide +kernel
def t203963 : CertTree := (.branch false t218220 [(2,t218221),(6,t218222)])
theorem t203963_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,0,7,4,6] [] [] t203963 = true := by
  dsimp only [t203963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218220_ok,t218221_ok,t218222_ok]
  decide +kernel
def t203962 : CertTree := (.conflictDup 0 3 7 10)
theorem t203962_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,0,7,4,6] [] [] t203962 = true := by
  decide +kernel
def t203961 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t203961_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,0,7,4,6] [12] [] t203961 = true := by
  decide +kernel
def t203960 : CertTree := (.conflictDup 3 6 7 10)
theorem t203960_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,7,11,4,6] [] [] t203960 = true := by
  decide +kernel
def t203959 : CertTree := (.conflictDup 2 5 7 10)
theorem t203959_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,7,11,4,6] [] [] t203959 = true := by
  decide +kernel
def t203958 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t203958_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,7,11,4,6] [12] [] t203958 = true := by
  decide +kernel
def t203957 : CertTree := (.conflictDup 4 6 6 8)
theorem t203957_ok : checkTreeNode 11 72 13 [2,3,0,1,8,11,7,12,4,6] [] [] t203957 = true := by
  decide +kernel
def t203956 : CertTree := (.conflictDup 0 4 5 7)
theorem t203956_ok : checkTreeNode 11 72 13 [2,3,12,1,8,11,7,0,4,6] [] [] t203956 = true := by
  decide +kernel
def t203955 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203955_ok : checkTreeNode 11 72 13 [2,3,0,1,8,11,7,0,4,6] [12] [] t203955 = true := by
  decide +kernel
def t203954 : CertTree := (.conflictDup 3 6 7 9)
theorem t203954_ok : checkTreeNode 11 72 13 [2,3,0,1,8,7,11,12,4,6] [] [] t203954 = true := by
  decide +kernel
def t203953 : CertTree := (.conflictDup 0 4 5 7)
theorem t203953_ok : checkTreeNode 11 72 13 [2,3,12,1,8,7,11,0,4,6] [] [] t203953 = true := by
  decide +kernel
def t203952 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203952_ok : checkTreeNode 11 72 13 [2,3,0,1,8,7,11,0,4,6] [12] [] t203952 = true := by
  decide +kernel
def t203951 : CertTree := (.conflictDup 4 6 7 10)
theorem t203951_ok : checkTreeNode 11 72 13 [2,3,0,1,7,12,11,9,4,6] [] [] t203951 = true := by
  decide +kernel
def t203950 : CertTree := (.conflictDup 2 4 7 9)
theorem t203950_ok : checkTreeNode 11 72 13 [2,3,12,1,7,0,11,9,4,6] [] [] t203950 = true := by
  decide +kernel
def t203949 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t203949_ok : checkTreeNode 11 72 13 [2,3,0,1,7,0,11,9,4,6] [12] [] t203949 = true := by
  decide +kernel
def t203948 : CertTree := (.conflictDup 5 7 7 10)
theorem t203948_ok : checkTreeNode 11 72 13 [2,3,0,1,7,12,9,11,4,6] [] [] t203948 = true := by
  decide +kernel
def t203947 : CertTree := (.conflictDup 1 3 7 9)
theorem t203947_ok : checkTreeNode 11 72 13 [2,3,12,1,7,0,9,11,4,6] [] [] t203947 = true := by
  decide +kernel
def t203946 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t203946_ok : checkTreeNode 11 72 13 [2,3,0,1,7,0,9,11,4,6] [12] [] t203946 = true := by
  decide +kernel
def t203945 : CertTree := (.branch false t218218 [(2,t218219)])
theorem t203945_ok : checkTreeNode 11 72 13 [2,3,0,1,7,11,9,12,4,6] [] [] t203945 = true := by
  dsimp only [t203945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218218_ok,t218219_ok]
  decide +kernel
def t203944 : CertTree := (.conflictDup 2 5 5 7)
theorem t203944_ok : checkTreeNode 11 72 13 [2,3,12,1,7,11,9,0,4,6] [] [] t203944 = true := by
  decide +kernel
def t203943 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203943_ok : checkTreeNode 11 72 13 [2,3,0,1,7,11,9,0,4,6] [12] [] t203943 = true := by
  decide +kernel
def t203942 : CertTree := (.conflictDup 5 7 7 10)
theorem t203942_ok : checkTreeNode 11 72 13 [2,3,0,1,7,9,12,11,4,6] [] [] t203942 = true := by
  decide +kernel
def t203941 : CertTree := (.conflictDup 1 3 7 9)
theorem t203941_ok : checkTreeNode 11 72 13 [2,3,12,1,7,9,0,11,4,6] [] [] t203941 = true := by
  decide +kernel
def t203940 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t203940_ok : checkTreeNode 11 72 13 [2,3,0,1,7,9,0,11,4,6] [12] [] t203940 = true := by
  decide +kernel
def t203939 : CertTree := (.conflictDup 4 6 7 9)
theorem t203939_ok : checkTreeNode 11 72 13 [2,3,0,1,7,9,11,12,4,6] [] [] t203939 = true := by
  decide +kernel
def t203938 : CertTree := (.conflictDup 2 5 5 7)
theorem t203938_ok : checkTreeNode 11 72 13 [2,3,12,1,7,9,11,0,4,6] [] [] t203938 = true := by
  decide +kernel
def t203937 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t203937_ok : checkTreeNode 11 72 13 [2,3,0,1,7,9,11,0,4,6] [12] [] t203937 = true := by
  decide +kernel
def t178280 : CertTree := (.conflictDup 5 7 7 10)
theorem t178280_ok : checkTreeNode 11 72 12 [2,3,0,1,6,11,10,9,8,4] [] [] t178280 = true := by
  decide +kernel
def t178279 : CertTree := (.conflictDup 2 4 8 10)
theorem t178279_ok : checkTreeNode 11 72 12 [2,3,11,1,6,0,10,9,8,4] [] [] t178279 = true := by
  decide +kernel
def t178278 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178278_ok : checkTreeNode 11 72 12 [2,3,0,1,6,0,10,9,8,4] [11] [] t178278 = true := by
  decide +kernel
def t178277 : CertTree := (.conflictDup 3 6 7 9)
theorem t178277_ok : checkTreeNode 11 72 12 [2,3,0,1,6,11,9,10,8,4] [] [] t178277 = true := by
  decide +kernel
def t178276 : CertTree := (.conflictDup 2 4 8 10)
theorem t178276_ok : checkTreeNode 11 72 12 [2,3,11,1,6,0,9,10,8,4] [] [] t178276 = true := by
  decide +kernel
def t178275 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178275_ok : checkTreeNode 11 72 12 [2,3,0,1,6,0,9,10,8,4] [11] [] t178275 = true := by
  decide +kernel
def t178274 : CertTree := (.conflictDup 5 7 7 9)
theorem t178274_ok : checkTreeNode 11 72 12 [2,3,0,1,6,10,9,11,8,4] [] [] t178274 = true := by
  decide +kernel
def t178273 : CertTree := (.conflictDup 2 4 8 10)
theorem t178273_ok : checkTreeNode 11 72 12 [2,3,11,1,6,10,9,0,8,4] [] [] t178273 = true := by
  decide +kernel
def t178272 : CertTree := (.dual 10000 [(1111,p 0x2a420e2c518828c2),(5556,p 0x4210)] [])
theorem t178272_ok : checkTreeNode 11 72 12 [2,3,0,1,6,10,9,0,8,4] [11] [] t178272 = true := by
  decide +kernel
def t178271 : CertTree := (.advance 8 10 t203969)
theorem t178271_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,11,10,8,4] [] [] t178271 = true := by
  dsimp only [t178271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203969_ok]
  decide +kernel
def t178270 : CertTree := (.conflictDup 2 4 8 10)
theorem t178270_ok : checkTreeNode 11 72 12 [2,3,11,1,6,9,0,10,8,4] [] [] t178270 = true := by
  decide +kernel
def t178269 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t178269_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,0,10,8,4] [11] [] t178269 = true := by
  decide +kernel
def t178268 : CertTree := (.conflictDup 5 7 7 9)
theorem t178268_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,10,11,8,4] [] [] t178268 = true := by
  decide +kernel
def t178267 : CertTree := (.conflictDup 2 4 8 10)
theorem t178267_ok : checkTreeNode 11 72 12 [2,3,11,1,6,9,10,0,8,4] [] [] t178267 = true := by
  decide +kernel
def t178266 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178266_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,10,0,8,4] [11] [] t178266 = true := by
  decide +kernel
def t178265 : CertTree := (.conflictDup 5 7 7 10)
theorem t178265_ok : checkTreeNode 11 72 12 [2,3,0,1,6,11,10,8,9,4] [] [] t178265 = true := by
  decide +kernel
def t178264 : CertTree := (.conflictDup 1 5 7 10)
theorem t178264_ok : checkTreeNode 11 72 12 [2,3,11,1,6,0,10,8,9,4] [] [] t178264 = true := by
  decide +kernel
def t178263 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178263_ok : checkTreeNode 11 72 12 [2,3,0,1,6,0,10,8,9,4] [11] [] t178263 = true := by
  decide +kernel
def t178262 : CertTree := (.conflictDup 3 6 7 9)
theorem t178262_ok : checkTreeNode 11 72 12 [2,3,0,1,6,11,9,8,10,4] [] [] t178262 = true := by
  decide +kernel
def t178261 : CertTree := (.conflictDup 1 3 8 10)
theorem t178261_ok : checkTreeNode 11 72 12 [2,3,11,1,6,0,9,8,10,4] [] [] t178261 = true := by
  decide +kernel
def t178260 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178260_ok : checkTreeNode 11 72 12 [2,3,0,1,6,0,9,8,10,4] [11] [] t178260 = true := by
  decide +kernel
def t178259 : CertTree := (.branch false t203967 [(2,t203968)])
theorem t178259_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,11,8,10,4] [] [] t178259 = true := by
  dsimp only [t178259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203967_ok,t203968_ok]
  decide +kernel
def t178258 : CertTree := (.conflictDup 1 3 8 10)
theorem t178258_ok : checkTreeNode 11 72 12 [2,3,11,1,6,9,0,8,10,4] [] [] t178258 = true := by
  decide +kernel
def t178257 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t178257_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,0,8,10,4] [11] [] t178257 = true := by
  decide +kernel
def t178256 : CertTree := (.conflictDup 4 6 8 10)
theorem t178256_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,10,8,11,4] [] [] t178256 = true := by
  decide +kernel
def t178255 : CertTree := (.conflictDup 2 5 6 8)
theorem t178255_ok : checkTreeNode 11 72 12 [2,3,11,1,6,9,10,8,0,4] [] [] t178255 = true := by
  decide +kernel
def t178254 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178254_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,10,8,0,4] [11] [] t178254 = true := by
  decide +kernel
def t178253 : CertTree := (.conflictDup 5 7 7 9)
theorem t178253_ok : checkTreeNode 11 72 12 [2,3,0,1,6,11,8,10,9,4] [] [] t178253 = true := by
  decide +kernel
def t178252 : CertTree := (.conflictDup 0 5 7 10)
theorem t178252_ok : checkTreeNode 11 72 12 [2,3,11,1,6,0,8,10,9,4] [] [] t178252 = true := by
  decide +kernel
def t178251 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178251_ok : checkTreeNode 11 72 12 [2,3,0,1,6,0,8,10,9,4] [11] [] t178251 = true := by
  decide +kernel
def t178250 : CertTree := (.conflictDup 4 7 7 10)
theorem t178250_ok : checkTreeNode 11 72 12 [2,3,0,1,6,10,8,11,9,4] [] [] t178250 = true := by
  decide +kernel
def t178249 : CertTree := (.conflictDup 2 5 5 7)
theorem t178249_ok : checkTreeNode 11 72 12 [2,3,11,1,6,10,8,0,9,4] [] [] t178249 = true := by
  decide +kernel
def t178248 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178248_ok : checkTreeNode 11 72 12 [2,3,0,1,6,10,8,0,9,4] [11] [] t178248 = true := by
  decide +kernel
def t178247 : CertTree := (.conflictDup 5 7 7 9)
theorem t178247_ok : checkTreeNode 11 72 12 [2,3,0,1,6,11,8,9,10,4] [] [] t178247 = true := by
  decide +kernel
def t178246 : CertTree := (.conflictDup 1 3 8 10)
theorem t178246_ok : checkTreeNode 11 72 12 [2,3,11,1,6,0,8,9,10,4] [] [] t178246 = true := by
  decide +kernel
def t178245 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178245_ok : checkTreeNode 11 72 12 [2,3,0,1,6,0,8,9,10,4] [11] [] t178245 = true := by
  decide +kernel
def t178244 : CertTree := (.branch false t203965 [(2,t203966)])
theorem t178244_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,8,11,10,4] [] [] t178244 = true := by
  dsimp only [t178244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203965_ok,t203966_ok]
  decide +kernel
def t178243 : CertTree := (.conflictDup 1 3 8 10)
theorem t178243_ok : checkTreeNode 11 72 12 [2,3,11,1,6,9,8,0,10,4] [] [] t178243 = true := by
  decide +kernel
def t178242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178242_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,8,0,10,4] [11] [] t178242 = true := by
  decide +kernel
def t178241 : CertTree := (.conflictDup 4 6 8 10)
theorem t178241_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,8,10,11,4] [] [] t178241 = true := by
  decide +kernel
def t178240 : CertTree := (.conflictDup 2 5 6 8)
theorem t178240_ok : checkTreeNode 11 72 12 [2,3,11,1,6,9,8,10,0,4] [] [] t178240 = true := by
  decide +kernel
def t178239 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178239_ok : checkTreeNode 11 72 12 [2,3,0,1,6,9,8,10,0,4] [11] [] t178239 = true := by
  decide +kernel
def t178238 : CertTree := (.conflictDup 5 7 7 9)
theorem t178238_ok : checkTreeNode 11 72 12 [2,3,0,1,6,8,11,10,9,4] [] [] t178238 = true := by
  decide +kernel
def t178237 : CertTree := (.conflictDup 0 5 7 10)
theorem t178237_ok : checkTreeNode 11 72 12 [2,3,11,1,6,8,0,10,9,4] [] [] t178237 = true := by
  decide +kernel
def t178236 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t178236_ok : checkTreeNode 11 72 12 [2,3,0,1,6,8,0,10,9,4] [11] [] t178236 = true := by
  decide +kernel
def t178235 : CertTree := (.conflictDup 4 7 7 10)
theorem t178235_ok : checkTreeNode 11 72 12 [2,3,0,1,6,8,10,11,9,4] [] [] t178235 = true := by
  decide +kernel
def t178234 : CertTree := (.conflictDup 2 5 5 7)
theorem t178234_ok : checkTreeNode 11 72 12 [2,3,11,1,6,8,10,0,9,4] [] [] t178234 = true := by
  decide +kernel
def t178233 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178233_ok : checkTreeNode 11 72 12 [2,3,0,1,6,8,10,0,9,4] [11] [] t178233 = true := by
  decide +kernel
def t178232 : CertTree := (.conflictDup 3 6 8 10)
theorem t178232_ok : checkTreeNode 11 72 12 [2,3,0,1,6,8,10,9,11,4] [] [] t178232 = true := by
  decide +kernel
def t178231 : CertTree := (.conflictDup 2 5 5 7)
theorem t178231_ok : checkTreeNode 11 72 12 [2,3,11,1,6,8,10,9,0,4] [] [] t178231 = true := by
  decide +kernel
def t178230 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t178230_ok : checkTreeNode 11 72 12 [2,3,0,1,6,8,10,9,0,4] [11] [] t178230 = true := by
  decide +kernel
def t178229 : CertTree := (.branch false t203961 [(2,t203962),(5,t203963),(6,t203964)])
theorem t178229_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,0,7,4,6] [] [] t178229 = true := by
  dsimp only [t178229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203961_ok,t203962_ok,t203963_ok,t203964_ok]
  decide +kernel
def t178228 : CertTree := (.conflictDup 3 5 7 9)
theorem t178228_ok : checkTreeNode 11 72 12 [2,3,0,1,11,9,7,8,4,6] [] [] t178228 = true := by
  decide +kernel
def t178227 : CertTree := (.conflictDup 2 4 7 9)
theorem t178227_ok : checkTreeNode 11 72 12 [2,3,11,1,0,9,7,8,4,6] [] [] t178227 = true := by
  decide +kernel
def t178226 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178226_ok : checkTreeNode 11 72 12 [2,3,0,1,0,9,7,8,4,6] [11] [] t178226 = true := by
  decide +kernel
def t178225 : CertTree := (.conflictDup 4 6 7 10)
theorem t178225_ok : checkTreeNode 11 72 12 [2,3,0,1,11,8,7,9,4,6] [] [] t178225 = true := by
  decide +kernel
def t178224 : CertTree := (.conflictDup 0 3 6 8)
theorem t178224_ok : checkTreeNode 11 72 12 [2,3,11,1,0,8,7,9,4,6] [] [] t178224 = true := by
  decide +kernel
def t178223 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178223_ok : checkTreeNode 11 72 12 [2,3,0,1,0,8,7,9,4,6] [11] [] t178223 = true := by
  decide +kernel
def t178222 : CertTree := (.branch false t203958 [(2,t203959),(5,t203960)])
theorem t178222_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,7,11,4,6] [] [] t178222 = true := by
  dsimp only [t178222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203958_ok,t203959_ok,t203960_ok]
  decide +kernel
def t178221 : CertTree := (.branch false t203955 [(2,t203956),(7,t203957)])
theorem t178221_ok : checkTreeNode 11 72 12 [2,3,0,1,8,11,7,0,4,6] [] [] t178221 = true := by
  dsimp only [t178221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203955_ok,t203956_ok,t203957_ok]
  decide +kernel
def t178220 : CertTree := (.dual 5 [(1,p 0x1525071e318a)] [])
theorem t178220_ok : checkTreeNode 11 72 12 [2,3,11,1,8,0,7,0,4,6] [] [] t178220 = true := by
  decide +kernel
def t178219 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178219_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,7,0,4,6] [11] [] t178219 = true := by
  decide +kernel
def t178218 : CertTree := (.conflictDup 4 6 7 10)
theorem t178218_ok : checkTreeNode 11 72 12 [2,3,0,1,11,7,9,8,4,6] [] [] t178218 = true := by
  decide +kernel
def t178217 : CertTree := (.conflictDup 2 4 7 9)
theorem t178217_ok : checkTreeNode 11 72 12 [2,3,11,1,0,7,9,8,4,6] [] [] t178217 = true := by
  decide +kernel
def t178216 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178216_ok : checkTreeNode 11 72 12 [2,3,0,1,0,7,9,8,4,6] [11] [] t178216 = true := by
  decide +kernel
def t178215 : CertTree := (.conflictDup 3 6 7 10)
theorem t178215_ok : checkTreeNode 11 72 12 [2,3,0,1,11,7,8,9,4,6] [] [] t178215 = true := by
  decide +kernel
def t178214 : CertTree := (.conflictDup 0 4 6 8)
theorem t178214_ok : checkTreeNode 11 72 12 [2,3,11,1,0,7,8,9,4,6] [] [] t178214 = true := by
  decide +kernel
def t178213 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178213_ok : checkTreeNode 11 72 12 [2,3,0,1,0,7,8,9,4,6] [11] [] t178213 = true := by
  decide +kernel
def t178212 : CertTree := (.conflictDup 4 6 7 9)
theorem t178212_ok : checkTreeNode 11 72 12 [2,3,0,1,8,7,0,11,4,6] [] [] t178212 = true := by
  decide +kernel
def t178211 : CertTree := (.branch false t203952 [(2,t203953),(7,t203954)])
theorem t178211_ok : checkTreeNode 11 72 12 [2,3,0,1,8,7,11,0,4,6] [] [] t178211 = true := by
  dsimp only [t178211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203952_ok,t203953_ok,t203954_ok]
  decide +kernel
def t178210 : CertTree := (.conflictDup 1 4 4 6)
theorem t178210_ok : checkTreeNode 11 72 12 [2,3,11,1,8,7,0,0,4,6] [] [] t178210 = true := by
  decide +kernel
def t178209 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t178209_ok : checkTreeNode 11 72 12 [2,3,0,1,8,7,0,0,4,6] [11] [] t178209 = true := by
  decide +kernel
def t178208 : CertTree := (.branch false t203949 [(2,t203950),(5,t203951)])
theorem t178208_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,11,9,4,6] [] [] t178208 = true := by
  dsimp only [t178208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203949_ok,t203950_ok,t203951_ok]
  decide +kernel
def t178207 : CertTree := (.conflictDup 3 6 7 10)
theorem t178207_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,0,9,4,6] [] [] t178207 = true := by
  decide +kernel
def t178206 : CertTree := (.conflictDup 2 5 7 10)
theorem t178206_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,0,9,4,6] [] [] t178206 = true := by
  decide +kernel
def t178205 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t178205_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,0,9,4,6] [11] [] t178205 = true := by
  decide +kernel
def t178204 : CertTree := (.branch false t203946 [(2,t203947),(5,t203948)])
theorem t178204_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,9,11,4,6] [] [] t178204 = true := by
  dsimp only [t178204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203946_ok,t203947_ok,t203948_ok]
  decide +kernel
def t178203 : CertTree := (.branch false t203943 [(2,t203944),(7,t203945)])
theorem t178203_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,9,0,4,6] [] [] t178203 = true := by
  dsimp only [t178203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203943_ok,t203944_ok,t203945_ok]
  decide +kernel
def t178202 : CertTree := (.dual 5 [(1,p 0x1525071e318a)] [])
theorem t178202_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,9,0,4,6] [] [] t178202 = true := by
  decide +kernel
def t178201 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178201_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,9,0,4,6] [11] [] t178201 = true := by
  decide +kernel
def t178200 : CertTree := (.branch false t203940 [(2,t203941),(6,t203942)])
theorem t178200_ok : checkTreeNode 11 72 12 [2,3,0,1,7,9,0,11,4,6] [] [] t178200 = true := by
  dsimp only [t178200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203940_ok,t203941_ok,t203942_ok]
  decide +kernel
def t178199 : CertTree := (.branch false t203937 [(2,t203938),(7,t203939)])
theorem t178199_ok : checkTreeNode 11 72 12 [2,3,0,1,7,9,11,0,4,6] [] [] t178199 = true := by
  dsimp only [t178199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203937_ok,t203938_ok,t203939_ok]
  decide +kernel
def t178198 : CertTree := (.conflictDup 0 3 4 6)
theorem t178198_ok : checkTreeNode 11 72 12 [2,3,11,1,7,9,0,0,4,6] [] [] t178198 = true := by
  decide +kernel
def t178197 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t178197_ok : checkTreeNode 11 72 12 [2,3,0,1,7,9,0,0,4,6] [11] [] t178197 = true := by
  decide +kernel
def t144375 : CertTree := (.branch false t178278 [(2,t178279),(5,t178280)])
theorem t144375_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,10,9,8,4] [] [] t144375 = true := by
  dsimp only [t144375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178278_ok,t178279_ok,t178280_ok]
  decide +kernel
def t144374 : CertTree := (.conflictDup 3 6 7 9)
theorem t144374_ok : checkTreeNode 11 72 11 [2,3,0,1,6,10,0,9,8,4] [] [] t144374 = true := by
  decide +kernel
def t144373 : CertTree := (.conflictDup 2 5 7 9)
theorem t144373_ok : checkTreeNode 11 72 11 [2,3,10,1,6,0,0,9,8,4] [] [] t144373 = true := by
  decide +kernel
def t144372 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t144372_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,0,9,8,4] [10] [] t144372 = true := by
  decide +kernel
def t144371 : CertTree := (.branch false t178275 [(2,t178276),(5,t178277)])
theorem t144371_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,9,10,8,4] [] [] t144371 = true := by
  dsimp only [t144371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178275_ok,t178276_ok,t178277_ok]
  decide +kernel
def t144370 : CertTree := (.branch false t178272 [(2,t178273),(7,t178274)])
theorem t144370_ok : checkTreeNode 11 72 11 [2,3,0,1,6,10,9,0,8,4] [] [] t144370 = true := by
  dsimp only [t144370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178272_ok,t178273_ok,t178274_ok]
  decide +kernel
def t144369 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t144369_ok : checkTreeNode 11 72 11 [2,3,10,1,6,0,9,0,8,4] [] [] t144369 = true := by
  decide +kernel
def t144368 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144368_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,9,0,8,4] [10] [] t144368 = true := by
  decide +kernel
def t144367 : CertTree := (.branch false t178269 [(2,t178270),(6,t178271)])
theorem t144367_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,0,10,8,4] [] [] t144367 = true := by
  dsimp only [t144367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178269_ok,t178270_ok,t178271_ok]
  decide +kernel
def t144366 : CertTree := (.branch false t178266 [(2,t178267),(7,t178268)])
theorem t144366_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,10,0,8,4] [] [] t144366 = true := by
  dsimp only [t144366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178266_ok,t178267_ok,t178268_ok]
  decide +kernel
def t144365 : CertTree := (.conflictDup 0 3 4 6)
theorem t144365_ok : checkTreeNode 11 72 11 [2,3,10,1,6,9,0,0,8,4] [] [] t144365 = true := by
  decide +kernel
def t144364 : CertTree := (.dual 5 [(1,p 0x1544739839ca24418818c2),(1,p 0x2239ce)] [])
theorem t144364_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,0,0,8,4] [10] [] t144364 = true := by
  decide +kernel
def t144363 : CertTree := (.branch false t178263 [(2,t178264),(5,t178265)])
theorem t144363_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,10,8,9,4] [] [] t144363 = true := by
  dsimp only [t144363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178263_ok,t178264_ok,t178265_ok]
  decide +kernel
def t144362 : CertTree := (.conflictDup 3 6 7 9)
theorem t144362_ok : checkTreeNode 11 72 11 [2,3,0,1,6,10,0,8,9,4] [] [] t144362 = true := by
  decide +kernel
def t144361 : CertTree := (.conflictDup 1 3 8 10)
theorem t144361_ok : checkTreeNode 11 72 11 [2,3,10,1,6,0,0,8,9,4] [] [] t144361 = true := by
  decide +kernel
def t144360 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t144360_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,0,8,9,4] [10] [] t144360 = true := by
  decide +kernel
def t144359 : CertTree := (.branch false t178260 [(2,t178261),(5,t178262)])
theorem t144359_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,9,8,10,4] [] [] t144359 = true := by
  dsimp only [t144359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178260_ok,t178261_ok,t178262_ok]
  decide +kernel
def t144358 : CertTree := (.conflictDup 3 6 6 8)
theorem t144358_ok : checkTreeNode 11 72 11 [2,3,0,1,6,10,9,8,0,4] [] [] t144358 = true := by
  decide +kernel
def t144357 : CertTree := (.conflictDup 2 5 6 8)
theorem t144357_ok : checkTreeNode 11 72 11 [2,3,10,1,6,0,9,8,0,4] [] [] t144357 = true := by
  decide +kernel
def t144356 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t144356_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,9,8,0,4] [10] [] t144356 = true := by
  decide +kernel
def t144355 : CertTree := (.branch false t178257 [(2,t178258),(6,t178259)])
theorem t144355_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,0,8,10,4] [] [] t144355 = true := by
  dsimp only [t144355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178257_ok,t178258_ok,t178259_ok]
  decide +kernel
def t144354 : CertTree := (.branch false t178254 [(2,t178255),(8,t178256)])
theorem t144354_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,10,8,0,4] [] [] t144354 = true := by
  dsimp only [t144354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178254_ok,t178255_ok,t178256_ok]
  decide +kernel
def t144353 : CertTree := (.conflictDup 0 3 4 6)
theorem t144353_ok : checkTreeNode 11 72 11 [2,3,10,1,6,9,0,8,0,4] [] [] t144353 = true := by
  decide +kernel
def t144352 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144352_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,0,8,0,4] [10] [] t144352 = true := by
  decide +kernel
def t144351 : CertTree := (.branch false t178251 [(2,t178252),(5,t178253)])
theorem t144351_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,8,10,9,4] [] [] t144351 = true := by
  dsimp only [t144351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178251_ok,t178252_ok,t178253_ok]
  decide +kernel
def t144350 : CertTree := (.branch false t178248 [(2,t178249),(7,t178250)])
theorem t144350_ok : checkTreeNode 11 72 11 [2,3,0,1,6,10,8,0,9,4] [] [] t144350 = true := by
  dsimp only [t144350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178248_ok,t178249_ok,t178250_ok]
  decide +kernel
def t144349 : CertTree := (.conflictDup 1 3 8 10)
theorem t144349_ok : checkTreeNode 11 72 11 [2,3,10,1,6,0,8,0,9,4] [] [] t144349 = true := by
  decide +kernel
def t144348 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144348_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,8,0,9,4] [10] [] t144348 = true := by
  decide +kernel
def t144347 : CertTree := (.branch false t178245 [(2,t178246),(5,t178247)])
theorem t144347_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,8,9,10,4] [] [] t144347 = true := by
  dsimp only [t144347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178245_ok,t178246_ok,t178247_ok]
  decide +kernel
def t144346 : CertTree := (.conflictDup 3 6 6 8)
theorem t144346_ok : checkTreeNode 11 72 11 [2,3,0,1,6,10,8,9,0,4] [] [] t144346 = true := by
  decide +kernel
def t144345 : CertTree := (.conflictDup 2 5 6 8)
theorem t144345_ok : checkTreeNode 11 72 11 [2,3,10,1,6,0,8,9,0,4] [] [] t144345 = true := by
  decide +kernel
def t144344 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t144344_ok : checkTreeNode 11 72 11 [2,3,0,1,6,0,8,9,0,4] [10] [] t144344 = true := by
  decide +kernel
def t144343 : CertTree := (.branch false t178242 [(2,t178243),(7,t178244)])
theorem t144343_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,8,0,10,4] [] [] t144343 = true := by
  dsimp only [t144343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178242_ok,t178243_ok,t178244_ok]
  decide +kernel
def t144342 : CertTree := (.branch false t178239 [(2,t178240),(8,t178241)])
theorem t144342_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,8,10,0,4] [] [] t144342 = true := by
  dsimp only [t144342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178239_ok,t178240_ok,t178241_ok]
  decide +kernel
def t144341 : CertTree := (.conflictDup 2 5 5 7)
theorem t144341_ok : checkTreeNode 11 72 11 [2,3,10,1,6,9,8,0,0,4] [] [] t144341 = true := by
  decide +kernel
def t144340 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144340_ok : checkTreeNode 11 72 11 [2,3,0,1,6,9,8,0,0,4] [10] [] t144340 = true := by
  decide +kernel
def t144339 : CertTree := (.branch false t178236 [(2,t178237),(6,t178238)])
theorem t144339_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,0,10,9,4] [] [] t144339 = true := by
  dsimp only [t144339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178236_ok,t178237_ok,t178238_ok]
  decide +kernel
def t144338 : CertTree := (.branch false t178233 [(2,t178234),(7,t178235)])
theorem t144338_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,10,0,9,4] [] [] t144338 = true := by
  dsimp only [t144338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178233_ok,t178234_ok,t178235_ok]
  decide +kernel
def t144337 : CertTree := (.conflictDup 1 3 8 10)
theorem t144337_ok : checkTreeNode 11 72 11 [2,3,10,1,6,8,0,0,9,4] [] [] t144337 = true := by
  decide +kernel
def t144336 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t144336_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,0,0,9,4] [10] [] t144336 = true := by
  decide +kernel
def t144335 : CertTree := (.conflictDup 4 6 8 10)
theorem t144335_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,0,9,10,4] [] [] t144335 = true := by
  decide +kernel
def t144334 : CertTree := (.branch false t178230 [(2,t178231),(8,t178232)])
theorem t144334_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,10,9,0,4] [] [] t144334 = true := by
  dsimp only [t144334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178230_ok,t178231_ok,t178232_ok]
  decide +kernel
def t144333 : CertTree := (.conflictDup 1 4 4 6)
theorem t144333_ok : checkTreeNode 11 72 11 [2,3,10,1,6,8,0,9,0,4] [] [] t144333 = true := by
  decide +kernel
def t144332 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144332_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,0,9,0,4] [10] [] t144332 = true := by
  decide +kernel
def t144331 : CertTree := (.conflictDup 4 6 8 10)
theorem t144331_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,9,0,10,4] [] [] t144331 = true := by
  decide +kernel
def t144330 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e34618828c2),(4546,p 0x4a52)] [])
theorem t144330_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,9,10,0,4] [] [] t144330 = true := by
  decide +kernel
def t144329 : CertTree := (.conflictDup 2 5 5 7)
theorem t144329_ok : checkTreeNode 11 72 11 [2,3,10,1,6,8,9,0,0,4] [] [] t144329 = true := by
  decide +kernel
def t144328 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t144328_ok : checkTreeNode 11 72 11 [2,3,0,1,6,8,9,0,0,4] [10] [] t144328 = true := by
  decide +kernel
def t144327 : CertTree := (.advance 7 9 t178229)
theorem t144327_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,0,7,4,6] [] [] t144327 = true := by
  dsimp only [t144327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178229_ok]
  decide +kernel
def t144326 : CertTree := (.branch false t178226 [(2,t178227),(4,t178228)])
theorem t144326_ok : checkTreeNode 11 72 11 [2,3,0,1,0,9,7,8,4,6] [] [] t144326 = true := by
  dsimp only [t144326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178226_ok,t178227_ok,t178228_ok]
  decide +kernel
def t144325 : CertTree := (.branch false t178223 [(2,t178224),(4,t178225)])
theorem t144325_ok : checkTreeNode 11 72 11 [2,3,0,1,0,8,7,9,4,6] [] [] t144325 = true := by
  dsimp only [t144325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178223_ok,t178224_ok,t178225_ok]
  decide +kernel
def t144324 : CertTree := (.branch false t178219 [(2,t178220),(5,t178221),(7,t178222)])
theorem t144324_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,7,0,4,6] [] [] t144324 = true := by
  dsimp only [t144324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178219_ok,t178220_ok,t178221_ok,t178222_ok]
  decide +kernel
def t144323 : CertTree := (.branch false t178216 [(2,t178217),(4,t178218)])
theorem t144323_ok : checkTreeNode 11 72 11 [2,3,0,1,0,7,9,8,4,6] [] [] t144323 = true := by
  dsimp only [t144323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178216_ok,t178217_ok,t178218_ok]
  decide +kernel
def t144322 : CertTree := (.branch false t178213 [(2,t178214),(4,t178215)])
theorem t144322_ok : checkTreeNode 11 72 11 [2,3,0,1,0,7,8,9,4,6] [] [] t144322 = true := by
  dsimp only [t144322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178213_ok,t178214_ok,t178215_ok]
  decide +kernel
def t144321 : CertTree := (.branch false t178209 [(2,t178210),(6,t178211),(7,t178212)])
theorem t144321_ok : checkTreeNode 11 72 11 [2,3,0,1,8,7,0,0,4,6] [] [] t144321 = true := by
  dsimp only [t144321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178209_ok,t178210_ok,t178211_ok,t178212_ok]
  decide +kernel
def t144320 : CertTree := (.branch false t178205 [(2,t178206),(5,t178207),(6,t178208)])
theorem t144320_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,0,9,4,6] [] [] t144320 = true := by
  dsimp only [t144320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178205_ok,t178206_ok,t178207_ok,t178208_ok]
  decide +kernel
def t144319 : CertTree := (.branch false t178201 [(2,t178202),(5,t178203),(7,t178204)])
theorem t144319_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,9,0,4,6] [] [] t144319 = true := by
  dsimp only [t144319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178201_ok,t178202_ok,t178203_ok,t178204_ok]
  decide +kernel
def t144318 : CertTree := (.branch false t178197 [(2,t178198),(6,t178199),(7,t178200)])
theorem t144318_ok : checkTreeNode 11 72 11 [2,3,0,1,7,9,0,0,4,6] [] [] t144318 = true := by
  dsimp only [t144318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178197_ok,t178198_ok,t178199_ok,t178200_ok]
  decide +kernel
def t105071 : CertTree := (.branch false t144372 [(2,t144373),(5,t144374),(6,t144375)])
theorem t105071_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,0,9,8,4] [] [] t105071 = true := by
  dsimp only [t105071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144372_ok,t144373_ok,t144374_ok,t144375_ok]
  decide +kernel
def t105070 : CertTree := (.branch false t144368 [(2,t144369),(5,t144370),(7,t144371)])
theorem t105070_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,9,0,8,4] [] [] t105070 = true := by
  dsimp only [t105070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144368_ok,t144369_ok,t144370_ok,t144371_ok]
  decide +kernel
def t105069 : CertTree := (.branch false t144364 [(2,t144365),(6,t144366),(7,t144367)])
theorem t105069_ok : checkTreeNode 11 72 10 [2,3,0,1,6,9,0,0,8,4] [] [] t105069 = true := by
  dsimp only [t105069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144364_ok,t144365_ok,t144366_ok,t144367_ok]
  decide +kernel
def t105068 : CertTree := (.conflictDup 1 3 8 10)
theorem t105068_ok : checkTreeNode 11 72 10 [2,3,9,1,6,0,0,0,8,4] [] [] t105068 = true := by
  decide +kernel
def t105067 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t105067_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,0,0,8,4] [9] [] t105067 = true := by
  decide +kernel
def t105066 : CertTree := (.branch false t144360 [(2,t144361),(5,t144362),(6,t144363)])
theorem t105066_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,0,8,9,4] [] [] t105066 = true := by
  dsimp only [t105066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144360_ok,t144361_ok,t144362_ok,t144363_ok]
  decide +kernel
def t105065 : CertTree := (.branch false t144356 [(2,t144357),(5,t144358),(8,t144359)])
theorem t105065_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,9,8,0,4] [] [] t105065 = true := by
  dsimp only [t105065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144356_ok,t144357_ok,t144358_ok,t144359_ok]
  decide +kernel
def t105064 : CertTree := (.branch false t144352 [(2,t144353),(6,t144354),(8,t144355)])
theorem t105064_ok : checkTreeNode 11 72 10 [2,3,0,1,6,9,0,8,0,4] [] [] t105064 = true := by
  dsimp only [t105064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144352_ok,t144353_ok,t144354_ok,t144355_ok]
  decide +kernel
def t105063 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t105063_ok : checkTreeNode 11 72 10 [2,3,9,1,6,0,0,8,0,4] [] [] t105063 = true := by
  decide +kernel
def t105062 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t105062_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,0,8,0,4] [9] [] t105062 = true := by
  decide +kernel
def t105061 : CertTree := (.branch false t144348 [(2,t144349),(5,t144350),(7,t144351)])
theorem t105061_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,8,0,9,4] [] [] t105061 = true := by
  dsimp only [t105061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144348_ok,t144349_ok,t144350_ok,t144351_ok]
  decide +kernel
def t105060 : CertTree := (.branch false t144344 [(2,t144345),(5,t144346),(8,t144347)])
theorem t105060_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,8,9,0,4] [] [] t105060 = true := by
  dsimp only [t105060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144344_ok,t144345_ok,t144346_ok,t144347_ok]
  decide +kernel
def t105059 : CertTree := (.branch false t144340 [(2,t144341),(7,t144342),(8,t144343)])
theorem t105059_ok : checkTreeNode 11 72 10 [2,3,0,1,6,9,8,0,0,4] [] [] t105059 = true := by
  dsimp only [t105059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144340_ok,t144341_ok,t144342_ok,t144343_ok]
  decide +kernel
def t105058 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t105058_ok : checkTreeNode 11 72 10 [2,3,9,1,6,0,8,0,0,4] [] [] t105058 = true := by
  decide +kernel
def t105057 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t105057_ok : checkTreeNode 11 72 10 [2,3,0,1,6,0,8,0,0,4] [9] [] t105057 = true := by
  decide +kernel
def t105056 : CertTree := (.branch false t144336 [(2,t144337),(6,t144338),(7,t144339)])
theorem t105056_ok : checkTreeNode 11 72 10 [2,3,0,1,6,8,0,0,9,4] [] [] t105056 = true := by
  dsimp only [t105056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144336_ok,t144337_ok,t144338_ok,t144339_ok]
  decide +kernel
def t105055 : CertTree := (.branch false t144332 [(2,t144333),(6,t144334),(8,t144335)])
theorem t105055_ok : checkTreeNode 11 72 10 [2,3,0,1,6,8,0,9,0,4] [] [] t105055 = true := by
  dsimp only [t105055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144332_ok,t144333_ok,t144334_ok,t144335_ok]
  decide +kernel
def t105054 : CertTree := (.branch false t144328 [(2,t144329),(7,t144330),(8,t144331)])
theorem t105054_ok : checkTreeNode 11 72 10 [2,3,0,1,6,8,9,0,0,4] [] [] t105054 = true := by
  dsimp only [t105054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144328_ok,t144329_ok,t144330_ok,t144331_ok]
  decide +kernel
def t105053 : CertTree := (.conflictDup 0 3 4 6)
theorem t105053_ok : checkTreeNode 11 72 10 [2,3,9,1,6,8,0,0,0,4] [] [] t105053 = true := by
  decide +kernel
def t105052 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t105052_ok : checkTreeNode 11 72 10 [2,3,0,1,6,8,0,0,0,4] [9] [] t105052 = true := by
  decide +kernel
def t105051 : CertTree := (.conflictDup 5 7 7 10)
theorem t105051_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,8,7,4,6] [] [] t105051 = true := by
  decide +kernel
def t105050 : CertTree := (.conflictDup 3 5 8 10)
theorem t105050_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,8,7,4,6] [] [] t105050 = true := by
  decide +kernel
def t105049 : CertTree := (.conflictDup 2 4 8 10)
theorem t105049_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,8,7,4,6] [] [] t105049 = true := by
  decide +kernel
def t105048 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105048_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,8,7,4,6] [9] [] t105048 = true := by
  decide +kernel
def t105047 : CertTree := (.conflictDup 5 7 7 10)
theorem t105047_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,9,7,4,6] [] [] t105047 = true := by
  decide +kernel
def t105046 : CertTree := (.conflictDup 3 5 8 10)
theorem t105046_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,0,7,4,6] [] [] t105046 = true := by
  decide +kernel
def t105045 : CertTree := (.conflictDup 2 4 8 10)
theorem t105045_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,0,7,4,6] [] [] t105045 = true := by
  decide +kernel
def t105044 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105044_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,0,7,4,6] [9] [] t105044 = true := by
  decide +kernel
def t105043 : CertTree := (.advance 8 10 t144327)
theorem t105043_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,0,7,4,6] [] [] t105043 = true := by
  dsimp only [t105043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144327_ok]
  decide +kernel
def t105042 : CertTree := (.advance 8 10 t144326)
theorem t105042_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,7,8,4,6] [] [] t105042 = true := by
  dsimp only [t105042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144326_ok]
  decide +kernel
def t105041 : CertTree := (.conflictDup 3 5 8 10)
theorem t105041_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,7,8,4,6] [] [] t105041 = true := by
  decide +kernel
def t105040 : CertTree := (.conflictDup 2 4 8 10)
theorem t105040_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,7,8,4,6] [] [] t105040 = true := by
  decide +kernel
def t105039 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105039_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,7,8,4,6] [9] [] t105039 = true := by
  decide +kernel
def t105038 : CertTree := (.advance 8 10 t144325)
theorem t105038_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,7,9,4,6] [] [] t105038 = true := by
  dsimp only [t105038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144325_ok]
  decide +kernel
def t105037 : CertTree := (.conflictDup 3 5 8 10)
theorem t105037_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,7,0,4,6] [] [] t105037 = true := by
  decide +kernel
def t105036 : CertTree := (.conflictDup 2 4 8 10)
theorem t105036_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,7,0,4,6] [] [] t105036 = true := by
  decide +kernel
def t105035 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105035_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,7,0,4,6] [9] [] t105035 = true := by
  decide +kernel
def t105034 : CertTree := (.advance 8 10 t144324)
theorem t105034_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,7,0,4,6] [] [] t105034 = true := by
  dsimp only [t105034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144324_ok]
  decide +kernel
def t105033 : CertTree := (.advance 8 10 t144323)
theorem t105033_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,9,8,4,6] [] [] t105033 = true := by
  dsimp only [t105033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144323_ok]
  decide +kernel
def t105032 : CertTree := (.conflictDup 3 5 8 10)
theorem t105032_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,0,8,4,6] [] [] t105032 = true := by
  decide +kernel
def t105031 : CertTree := (.conflictDup 2 4 8 10)
theorem t105031_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,0,8,4,6] [] [] t105031 = true := by
  decide +kernel
def t105030 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105030_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,0,8,4,6] [9] [] t105030 = true := by
  decide +kernel
def t105029 : CertTree := (.advance 8 10 t144322)
theorem t105029_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,8,9,4,6] [] [] t105029 = true := by
  dsimp only [t105029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144322_ok]
  decide +kernel
def t105028 : CertTree := (.conflictDup 3 5 8 10)
theorem t105028_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,8,0,4,6] [] [] t105028 = true := by
  decide +kernel
def t105027 : CertTree := (.conflictDup 2 4 8 10)
theorem t105027_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,8,0,4,6] [] [] t105027 = true := by
  decide +kernel
def t105026 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105026_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,8,0,4,6] [9] [] t105026 = true := by
  decide +kernel
def t105025 : CertTree := (.advance 8 10 t144321)
theorem t105025_ok : checkTreeNode 11 72 10 [2,3,0,1,8,7,0,0,4,6] [] [] t105025 = true := by
  dsimp only [t105025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144321_ok]
  decide +kernel
def t105024 : CertTree := (.advance 8 10 t144320)
theorem t105024_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,0,9,4,6] [] [] t105024 = true := by
  dsimp only [t105024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144320_ok]
  decide +kernel
def t105023 : CertTree := (.advance 8 10 t144319)
theorem t105023_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,9,0,4,6] [] [] t105023 = true := by
  dsimp only [t105023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144319_ok]
  decide +kernel
def t105022 : CertTree := (.advance 8 10 t144318)
theorem t105022_ok : checkTreeNode 11 72 10 [2,3,0,1,7,9,0,0,4,6] [] [] t105022 = true := by
  dsimp only [t105022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144318_ok]
  decide +kernel
def t105021 : CertTree := (.conflictDup 2 4 8 10)
theorem t105021_ok : checkTreeNode 11 72 10 [2,3,9,1,7,0,0,0,4,6] [] [] t105021 = true := by
  decide +kernel
def t105020 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105020_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,0,0,4,6] [9] [] t105020 = true := by
  decide +kernel
def t66074 : CertTree := (.branch false t105067 [(2,t105068),(5,t105069),(6,t105070),(7,t105071)])
theorem t66074_ok : checkTreeNode 11 72 9 [2,3,0,1,6,0,0,0,8,4] [] [] t66074 = true := by
  dsimp only [t66074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105067_ok,t105068_ok,t105069_ok,t105070_ok,t105071_ok]
  decide +kernel
def t66073 : CertTree := (.branch false t105062 [(2,t105063),(5,t105064),(6,t105065),(8,t105066)])
theorem t66073_ok : checkTreeNode 11 72 9 [2,3,0,1,6,0,0,8,0,4] [] [] t66073 = true := by
  dsimp only [t66073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105062_ok,t105063_ok,t105064_ok,t105065_ok,t105066_ok]
  decide +kernel
def t66072 : CertTree := (.branch false t105057 [(2,t105058),(5,t105059),(7,t105060),(8,t105061)])
theorem t66072_ok : checkTreeNode 11 72 9 [2,3,0,1,6,0,8,0,0,4] [] [] t66072 = true := by
  dsimp only [t66072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105057_ok,t105058_ok,t105059_ok,t105060_ok,t105061_ok]
  decide +kernel
def t66071 : CertTree := (.branch false t105052 [(2,t105053),(6,t105054),(7,t105055),(8,t105056)])
theorem t66071_ok : checkTreeNode 11 72 9 [2,3,0,1,6,8,0,0,0,4] [] [] t66071 = true := by
  dsimp only [t66071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105052_ok,t105053_ok,t105054_ok,t105055_ok,t105056_ok]
  decide +kernel
def t66070 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t66070_ok : checkTreeNode 11 72 9 [2,3,8,1,6,0,0,0,0,4] [] [] t66070 = true := by
  decide +kernel
def t66069 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t66069_ok : checkTreeNode 11 72 9 [2,3,0,1,6,0,0,0,0,4] [8] [] t66069 = true := by
  decide +kernel
def t66068 : CertTree := (.branch false t105048 [(2,t105049),(4,t105050),(5,t105051)])
theorem t66068_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,8,7,4,6] [] [] t66068 = true := by
  dsimp only [t66068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105048_ok,t105049_ok,t105050_ok,t105051_ok]
  decide +kernel
def t66067 : CertTree := (.branch false t105044 [(2,t105045),(4,t105046),(6,t105047)])
theorem t66067_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,0,7,4,6] [] [] t66067 = true := by
  dsimp only [t66067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105044_ok,t105045_ok,t105046_ok,t105047_ok]
  decide +kernel
def t66066 : CertTree := (.advance 3 5 t105043)
theorem t66066_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,0,7,4,6] [] [] t66066 = true := by
  dsimp only [t66066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105043_ok]
  decide +kernel
def t66065 : CertTree := (.conflictDup 1 3 7 9)
theorem t66065_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,0,7,4,6] [] [] t66065 = true := by
  decide +kernel
def t66064 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66064_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,0,7,4,6] [8] [] t66064 = true := by
  decide +kernel
def t66063 : CertTree := (.branch false t105039 [(2,t105040),(4,t105041),(5,t105042)])
theorem t66063_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,8,4,6] [] [] t66063 = true := by
  dsimp only [t66063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105039_ok,t105040_ok,t105041_ok,t105042_ok]
  decide +kernel
def t66062 : CertTree := (.branch false t105035 [(2,t105036),(4,t105037),(7,t105038)])
theorem t66062_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,7,0,4,6] [] [] t66062 = true := by
  dsimp only [t66062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105035_ok,t105036_ok,t105037_ok,t105038_ok]
  decide +kernel
def t66061 : CertTree := (.advance 3 5 t105034)
theorem t66061_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,7,0,4,6] [] [] t66061 = true := by
  dsimp only [t66061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105034_ok]
  decide +kernel
def t66060 : CertTree := (.dual 5 [(1,p 0x54841c79a2948),(1,p 0x21081a294a),(1,p 0x1a294a)] [])
theorem t66060_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,7,0,4,6] [] [] t66060 = true := by
  decide +kernel
def t66059 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66059_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,0,4,6] [8] [] t66059 = true := by
  decide +kernel
def t66058 : CertTree := (.branch false t105030 [(2,t105031),(4,t105032),(6,t105033)])
theorem t66058_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,8,4,6] [] [] t66058 = true := by
  dsimp only [t66058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105030_ok,t105031_ok,t105032_ok,t105033_ok]
  decide +kernel
def t66057 : CertTree := (.branch false t105026 [(2,t105027),(4,t105028),(7,t105029)])
theorem t66057_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,8,0,4,6] [] [] t66057 = true := by
  dsimp only [t66057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105026_ok,t105027_ok,t105028_ok,t105029_ok]
  decide +kernel
def t66056 : CertTree := (.advance 3 5 t105025)
theorem t66056_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,0,0,4,6] [] [] t66056 = true := by
  dsimp only [t66056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105025_ok]
  decide +kernel
def t66055 : CertTree := (.dual 8 [(1,p 0x15447398314a),(2,p 0x113c7398314a),(1,p 0x44739c314a)] [])
theorem t66055_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,0,0,4,6] [] [] t66055 = true := by
  decide +kernel
def t66054 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66054_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,0,4,6] [8] [] t66054 = true := by
  decide +kernel
def t66053 : CertTree := (.branch false t105020 [(2,t105021),(5,t105022),(6,t105023),(7,t105024)])
theorem t66053_ok : checkTreeNode 11 72 9 [2,3,0,1,7,0,0,0,4,6] [] [] t66053 = true := by
  dsimp only [t66053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105020_ok,t105021_ok,t105022_ok,t105023_ok,t105024_ok]
  decide +kernel
def t34933 : CertTree := (.branch false t66069 [(2,t66070),(5,t66071),(6,t66072),(7,t66073),(8,t66074)])
theorem t34933_ok : checkTreeNode 11 72 8 [2,3,0,1,6,0,0,0,0,4] [] [] t34933 = true := by
  dsimp only [t34933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66069_ok,t66070_ok,t66071_ok,t66072_ok,t66073_ok,t66074_ok]
  decide +kernel
def t34932 : CertTree := (.branch false t66064 [(2,t66065),(4,t66066),(5,t66067),(6,t66068)])
theorem t34932_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,7,4,6] [] [] t34932 = true := by
  dsimp only [t34932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66064_ok,t66065_ok,t66066_ok,t66067_ok,t66068_ok]
  decide +kernel
def t34931 : CertTree := (.branch false t66059 [(2,t66060),(4,t66061),(5,t66062),(7,t66063)])
theorem t34931_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,7,0,4,6] [] [] t34931 = true := by
  dsimp only [t34931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66059_ok,t66060_ok,t66061_ok,t66062_ok,t66063_ok]
  decide +kernel
def t34930 : CertTree := (.branch false t66054 [(2,t66055),(4,t66056),(6,t66057),(7,t66058)])
theorem t34930_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,0,0,4,6] [] [] t34930 = true := by
  dsimp only [t34930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66054_ok,t66055_ok,t66056_ok,t66057_ok,t66058_ok]
  decide +kernel
def t34929 : CertTree := (.advance 3 5 t66053)
theorem t34929_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,0,0,4,6] [] [] t34929 = true := by
  dsimp only [t34929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66053_ok]
  decide +kernel
def t34928 : CertTree := (.conflictDup 1 3 8 10)
theorem t34928_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,0,0,4,6] [] [] t34928 = true := by
  decide +kernel
def t34927 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t34927_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,0,4,6] [7] [] t34927 = true := by
  decide +kernel
def t15557 : CertTree := (.advance 3 5 t34933)
theorem t15557_ok : checkTreeNode 11 72 7 [2,3,0,1,6,0,0,0,0,4] [] [] t15557 = true := by
  dsimp only [t15557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34933_ok]
  decide +kernel
def t15556 : CertTree := (.dual 10001 [(1429,p 0x55544f1cc50a520528c2944),(2142,p 0x2a89e318c),(2143,p 0x89e318c)] [])
theorem t15556_ok : checkTreeNode 11 72 7 [2,3,6,1,0,0,0,0,0,4] [] [] t15556 = true := by
  decide +kernel
def t15555 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t15555_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,0,0,4] [6] [] t15555 = true := by
  decide +kernel
def t15554 : CertTree := (.branch false t34927 [(2,t34928),(4,t34929),(5,t34930),(6,t34931),(7,t34932)])
theorem t15554_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,0,4,6] [] [] t15554 = true := by
  dsimp only [t15554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34927_ok,t34928_ok,t34929_ok,t34930_ok,t34931_ok,t34932_ok]
  decide +kernel
end Pure11L72
