import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200133 : CertTree := (.conflictDup 3 5 6 9)
theorem t200133_ok : checkTreeNode 11 72 13 [3,1,0,10,9,8,12,2,5,6] [] [] t200133 = true := by
  decide +kernel
def t200132 : CertTree := (.conflictDup 1 3 7 10)
theorem t200132_ok : checkTreeNode 11 72 13 [3,1,12,10,9,8,0,2,5,6] [] [] t200132 = true := by
  decide +kernel
def t200131 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200131_ok : checkTreeNode 11 72 13 [3,1,0,10,9,8,0,2,5,6] [12] [] t200131 = true := by
  decide +kernel
def t200130 : CertTree := (.conflictDup 3 5 6 9)
theorem t200130_ok : checkTreeNode 11 72 13 [3,1,0,9,10,8,12,2,5,6] [] [] t200130 = true := by
  decide +kernel
def t200129 : CertTree := (.conflictDup 1 3 7 10)
theorem t200129_ok : checkTreeNode 11 72 13 [3,1,12,9,10,8,0,2,5,6] [] [] t200129 = true := by
  decide +kernel
def t200128 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200128_ok : checkTreeNode 11 72 13 [3,1,0,9,10,8,0,2,5,6] [12] [] t200128 = true := by
  decide +kernel
def t200127 : CertTree := (.conflictDup 4 6 6 9)
theorem t200127_ok : checkTreeNode 11 72 13 [3,1,0,8,10,9,12,2,5,6] [] [] t200127 = true := by
  decide +kernel
def t200126 : CertTree := (.conflictDup 1 3 7 10)
theorem t200126_ok : checkTreeNode 11 72 13 [3,1,12,8,10,9,0,2,5,6] [] [] t200126 = true := by
  decide +kernel
def t200125 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200125_ok : checkTreeNode 11 72 13 [3,1,0,8,10,9,0,2,5,6] [12] [] t200125 = true := by
  decide +kernel
def t200124 : CertTree := (.conflictDup 4 6 6 9)
theorem t200124_ok : checkTreeNode 11 72 13 [3,1,0,8,9,10,12,2,5,6] [] [] t200124 = true := by
  decide +kernel
def t200123 : CertTree := (.conflictDup 1 3 7 10)
theorem t200123_ok : checkTreeNode 11 72 13 [3,1,12,8,9,10,0,2,5,6] [] [] t200123 = true := by
  decide +kernel
def t200122 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200122_ok : checkTreeNode 11 72 13 [3,1,0,8,9,10,0,2,5,6] [12] [] t200122 = true := by
  decide +kernel
def t173021 : CertTree := (.branch false t200131 [(2,t200132),(6,t200133)])
theorem t173021_ok : checkTreeNode 11 72 12 [3,1,0,10,9,8,0,2,5,6] [] [] t173021 = true := by
  dsimp only [t173021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200131_ok,t200132_ok,t200133_ok]
  decide +kernel
def t173020 : CertTree := (.branch false t200128 [(2,t200129),(6,t200130)])
theorem t173020_ok : checkTreeNode 11 72 12 [3,1,0,9,10,8,0,2,5,6] [] [] t173020 = true := by
  dsimp only [t173020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200128_ok,t200129_ok,t200130_ok]
  decide +kernel
def t173019 : CertTree := (.branch false t200125 [(2,t200126),(6,t200127)])
theorem t173019_ok : checkTreeNode 11 72 12 [3,1,0,8,10,9,0,2,5,6] [] [] t173019 = true := by
  dsimp only [t173019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200125_ok,t200126_ok,t200127_ok]
  decide +kernel
def t173018 : CertTree := (.branch false t200122 [(2,t200123),(6,t200124)])
theorem t173018_ok : checkTreeNode 11 72 12 [3,1,0,8,9,10,0,2,5,6] [] [] t173018 = true := by
  dsimp only [t173018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200122_ok,t200123_ok,t200124_ok]
  decide +kernel
def t173017 : CertTree := (.conflictDup 6 8 8 10)
theorem t173017_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,11,2,5,8] [] [] t173017 = true := by
  decide +kernel
def t173016 : CertTree := (.conflictDup 0 3 7 10)
theorem t173016_ok : checkTreeNode 11 72 12 [3,1,11,9,10,6,0,2,5,8] [] [] t173016 = true := by
  decide +kernel
def t173015 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173015_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,0,2,5,8] [11] [] t173015 = true := by
  decide +kernel
def t138098 : CertTree := (.conflictDup 4 6 6 9)
theorem t138098_ok : checkTreeNode 11 72 11 [3,1,0,0,9,8,10,2,5,6] [] [] t138098 = true := by
  decide +kernel
def t138097 : CertTree := (.advance 8 10 t173021)
theorem t138097_ok : checkTreeNode 11 72 11 [3,1,0,10,9,8,0,2,5,6] [] [] t138097 = true := by
  dsimp only [t138097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173021_ok]
  decide +kernel
def t138096 : CertTree := (.conflictDup 1 3 8 10)
theorem t138096_ok : checkTreeNode 11 72 11 [3,1,10,0,9,8,0,2,5,6] [] [] t138096 = true := by
  decide +kernel
def t138095 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138095_ok : checkTreeNode 11 72 11 [3,1,0,0,9,8,0,2,5,6] [10] [] t138095 = true := by
  decide +kernel
def t138094 : CertTree := (.dual 9 [(1,p 0x1e294824418820c2),(1,p 0x1a29481c318818c2),(2,p 0x294a)] [])
theorem t138094_ok : checkTreeNode 11 72 11 [3,1,0,9,0,8,10,2,5,6] [] [] t138094 = true := by
  decide +kernel
def t138093 : CertTree := (.advance 8 10 t173020)
theorem t138093_ok : checkTreeNode 11 72 11 [3,1,0,9,10,8,0,2,5,6] [] [] t138093 = true := by
  dsimp only [t138093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173020_ok]
  decide +kernel
def t138092 : CertTree := (.conflictDup 1 3 8 10)
theorem t138092_ok : checkTreeNode 11 72 11 [3,1,10,9,0,8,0,2,5,6] [] [] t138092 = true := by
  decide +kernel
def t138091 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138091_ok : checkTreeNode 11 72 11 [3,1,0,9,0,8,0,2,5,6] [10] [] t138091 = true := by
  decide +kernel
def t138090 : CertTree := (.dual 9 [(1,p 0x1e294824418820c2),(1,p 0x1a29481c318818c2),(2,p 0x294a)] [])
theorem t138090_ok : checkTreeNode 11 72 11 [3,1,0,8,0,9,10,2,5,6] [] [] t138090 = true := by
  decide +kernel
def t138089 : CertTree := (.advance 8 10 t173019)
theorem t138089_ok : checkTreeNode 11 72 11 [3,1,0,8,10,9,0,2,5,6] [] [] t138089 = true := by
  dsimp only [t138089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173019_ok]
  decide +kernel
def t138088 : CertTree := (.conflictDup 1 3 8 10)
theorem t138088_ok : checkTreeNode 11 72 11 [3,1,10,8,0,9,0,2,5,6] [] [] t138088 = true := by
  decide +kernel
def t138087 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138087_ok : checkTreeNode 11 72 11 [3,1,0,8,0,9,0,2,5,6] [10] [] t138087 = true := by
  decide +kernel
def t138086 : CertTree := (.conflictDup 3 5 6 9)
theorem t138086_ok : checkTreeNode 11 72 11 [3,1,0,8,9,0,10,2,5,6] [] [] t138086 = true := by
  decide +kernel
def t138085 : CertTree := (.advance 8 10 t173018)
theorem t138085_ok : checkTreeNode 11 72 11 [3,1,0,8,9,10,0,2,5,6] [] [] t138085 = true := by
  dsimp only [t138085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173018_ok]
  decide +kernel
def t138084 : CertTree := (.conflictDup 1 3 8 10)
theorem t138084_ok : checkTreeNode 11 72 11 [3,1,10,8,9,0,0,2,5,6] [] [] t138084 = true := by
  decide +kernel
def t138083 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138083_ok : checkTreeNode 11 72 11 [3,1,0,8,9,0,0,2,5,6] [10] [] t138083 = true := by
  decide +kernel
def t138082 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t138082_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,10,2,5,8] [] [] t138082 = true := by
  decide +kernel
def t138081 : CertTree := (.branch false t173015 [(2,t173016),(6,t173017)])
theorem t138081_ok : checkTreeNode 11 72 11 [3,1,0,9,10,6,0,2,5,8] [] [] t138081 = true := by
  dsimp only [t138081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173015_ok,t173016_ok,t173017_ok]
  decide +kernel
def t138080 : CertTree := (.dual 3 [(1,p 0x111ce61a2948)] [])
theorem t138080_ok : checkTreeNode 11 72 11 [3,1,10,9,0,6,0,2,5,8] [] [] t138080 = true := by
  decide +kernel
def t138079 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138079_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,0,2,5,8] [10] [] t138079 = true := by
  decide +kernel
def t99264 : CertTree := (.conflictDup 6 8 8 10)
theorem t99264_ok : checkTreeNode 11 72 10 [3,1,0,0,0,8,9,2,5,6] [] [] t99264 = true := by
  decide +kernel
def t99263 : CertTree := (.branch false t138095 [(2,t138096),(3,t138097),(6,t138098)])
theorem t99263_ok : checkTreeNode 11 72 10 [3,1,0,0,9,8,0,2,5,6] [] [] t99263 = true := by
  dsimp only [t99263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138095_ok,t138096_ok,t138097_ok,t138098_ok]
  decide +kernel
def t99262 : CertTree := (.branch false t138091 [(2,t138092),(4,t138093),(6,t138094)])
theorem t99262_ok : checkTreeNode 11 72 10 [3,1,0,9,0,8,0,2,5,6] [] [] t99262 = true := by
  dsimp only [t99262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138091_ok,t138092_ok,t138093_ok,t138094_ok]
  decide +kernel
def t99261 : CertTree := (.conflictDup 0 3 7 10)
theorem t99261_ok : checkTreeNode 11 72 10 [3,1,9,0,0,8,0,2,5,6] [] [] t99261 = true := by
  decide +kernel
def t99260 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t99260_ok : checkTreeNode 11 72 10 [3,1,0,0,0,8,0,2,5,6] [9] [] t99260 = true := by
  decide +kernel
def t99259 : CertTree := (.conflictDup 6 8 8 10)
theorem t99259_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,9,2,5,6] [] [] t99259 = true := by
  decide +kernel
def t99258 : CertTree := (.branch false t138087 [(2,t138088),(4,t138089),(6,t138090)])
theorem t99258_ok : checkTreeNode 11 72 10 [3,1,0,8,0,9,0,2,5,6] [] [] t99258 = true := by
  dsimp only [t99258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138087_ok,t138088_ok,t138089_ok,t138090_ok]
  decide +kernel
def t99257 : CertTree := (.branch false t138083 [(2,t138084),(5,t138085),(6,t138086)])
theorem t99257_ok : checkTreeNode 11 72 10 [3,1,0,8,9,0,0,2,5,6] [] [] t99257 = true := by
  dsimp only [t99257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138083_ok,t138084_ok,t138085_ok,t138086_ok]
  decide +kernel
def t99256 : CertTree := (.conflictDup 0 3 7 10)
theorem t99256_ok : checkTreeNode 11 72 10 [3,1,9,8,0,0,0,2,5,6] [] [] t99256 = true := by
  decide +kernel
def t99255 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t99255_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,0,2,5,6] [9] [] t99255 = true := by
  decide +kernel
def t99254 : CertTree := (.conflictDup 5 7 7 10)
theorem t99254_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,9,2,5,8] [] [] t99254 = true := by
  decide +kernel
def t99253 : CertTree := (.conflictDup 4 6 7 10)
theorem t99253_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,0,2,5,8] [] [] t99253 = true := by
  decide +kernel
def t99252 : CertTree := (.branch false t138079 [(2,t138080),(4,t138081),(6,t138082)])
theorem t99252_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,0,2,5,8] [] [] t99252 = true := by
  dsimp only [t99252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138079_ok,t138080_ok,t138081_ok,t138082_ok]
  decide +kernel
def t99251 : CertTree := (.conflictDup 0 3 8 10)
theorem t99251_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,0,2,5,8] [] [] t99251 = true := by
  decide +kernel
def t99250 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t99250_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,0,2,5,8] [9] [] t99250 = true := by
  decide +kernel
def t99249 : CertTree := (.conflictDup 4 6 8 10)
theorem t99249_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,0,2,5,9] [] [] t99249 = true := by
  decide +kernel
def t99248 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t99248_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,9,2,5,0] [] [] t99248 = true := by
  decide +kernel
def t99247 : CertTree := (.dual 9 [(1,p 0x54a524529054939841ca2c518828c2)] [])
theorem t99247_ok : checkTreeNode 11 72 10 [3,1,0,9,8,6,0,2,5,0] [] [] t99247 = true := by
  decide +kernel
def t99246 : CertTree := (.dual 10001 [(455,p 0x54a524529054939868841842082102),(227,p 0x54a52452904c839868841842082102),(454,p 0x2a529229482641cc34420c2104),(1591,p 0x15294914a40839c2908),(228,p 0x15294914a40739c2108),(227,p 0xa94a48a5202108)] [])
theorem t99246_ok : checkTreeNode 11 72 10 [3,1,9,0,8,6,0,2,5,0] [] [] t99246 = true := by
  decide +kernel
def t99245 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t99245_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,0,2,5,0] [9] [] t99245 = true := by
  decide +kernel
def t99244 : CertTree := (.conflictDup 4 6 8 10)
theorem t99244_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,0,2,5,9] [] [] t99244 = true := by
  decide +kernel
def t99243 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t99243_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,9,2,5,0] [] [] t99243 = true := by
  decide +kernel
def t99242 : CertTree := (.dual 9 [(1,p 0x54a524529054939841ca2c518828c2)] [])
theorem t99242_ok : checkTreeNode 11 72 10 [3,1,0,9,6,8,0,2,5,0] [] [] t99242 = true := by
  decide +kernel
def t99241 : CertTree := (.dual 16 [(1,p 0xa94a48a520a92730939468c41852082902),(2,p 0x15294914a40939c2908),(1,p 0xa94a48a5202908),(3,p 0x5294)] [])
theorem t99241_ok : checkTreeNode 11 72 10 [3,1,9,0,6,8,0,2,5,0] [] [] t99241 = true := by
  decide +kernel
def t99240 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t99240_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,0,2,5,0] [9] [] t99240 = true := by
  decide +kernel
def t99239 : CertTree := (.conflictDup 3 5 8 10)
theorem t99239_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,0,2,5,9] [] [] t99239 = true := by
  decide +kernel
def t99238 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t99238_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,9,2,5,0] [] [] t99238 = true := by
  decide +kernel
def t99237 : CertTree := (.dual 9 [(1,p 0x54a524529054939841ca2c518828c2)] [])
theorem t99237_ok : checkTreeNode 11 72 10 [3,1,0,8,6,9,0,2,5,0] [] [] t99237 = true := by
  decide +kernel
def t99236 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t99236_ok : checkTreeNode 11 72 10 [3,1,9,8,6,0,0,2,5,0] [] [] t99236 = true := by
  decide +kernel
def t99235 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t99235_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,0,2,5,0] [9] [] t99235 = true := by
  decide +kernel
def t99234 : CertTree := (.dual 10000 [(455,p 0x99a314824418820c2),(227,p 0x89a314824418820c2),(454,p 0x89a314824418818c2),(1591,p 0x34d14a40e18c4),(228,p 0xd18a50e18c4),(227,p 0x1a294a)] [])
theorem t99234_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,9,2,5,8] [] [] t99234 = true := by
  decide +kernel
def t99233 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t99233_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,0,2,5,8] [] [] t99233 = true := by
  decide +kernel
def t99232 : CertTree := (.conflictDup 3 5 7 10)
theorem t99232_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,0,2,5,8] [] [] t99232 = true := by
  decide +kernel
def t99231 : CertTree := (.conflictDup 0 3 8 10)
theorem t99231_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,0,2,5,8] [] [] t99231 = true := by
  decide +kernel
def t99230 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t99230_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,0,2,5,8] [9] [] t99230 = true := by
  decide +kernel
def t61125 : CertTree := (.dual 1 [(1,p 0x1a59218c6)] [])
theorem t61125_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,8,2,5,6] [] [] t61125 = true := by
  decide +kernel
def t61124 : CertTree := (.branch false t99260 [(2,t99261),(3,t99262),(4,t99263),(6,t99264)])
theorem t61124_ok : checkTreeNode 11 72 9 [3,1,0,0,0,8,0,2,5,6] [] [] t61124 = true := by
  dsimp only [t61124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99260_ok,t99261_ok,t99262_ok,t99263_ok,t99264_ok]
  decide +kernel
def t61123 : CertTree := (.dual 10000 [(3333,p 0x2668c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t61123_ok : checkTreeNode 11 72 9 [3,1,0,0,8,0,0,2,5,6] [] [] t61123 = true := by
  decide +kernel
def t61122 : CertTree := (.branch false t99255 [(2,t99256),(4,t99257),(5,t99258),(6,t99259)])
theorem t61122_ok : checkTreeNode 11 72 9 [3,1,0,8,0,0,0,2,5,6] [] [] t61122 = true := by
  dsimp only [t61122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99255_ok,t99256_ok,t99257_ok,t99258_ok,t99259_ok]
  decide +kernel
def t61121 : CertTree := (.dual 2 [(1,p 0x841c7962108),(1,p 0x162108)] [])
theorem t61121_ok : checkTreeNode 11 72 9 [3,1,8,0,0,0,0,2,5,6] [] [] t61121 = true := by
  decide +kernel
def t61120 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t61120_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,0,2,5,6] [8] [] t61120 = true := by
  decide +kernel
def t61119 : CertTree := (.branch false t99250 [(2,t99251),(3,t99252),(4,t99253),(6,t99254)])
theorem t61119_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,2,5,8] [] [] t61119 = true := by
  dsimp only [t61119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99250_ok,t99251_ok,t99252_ok,t99253_ok,t99254_ok]
  decide +kernel
def t61118 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t61118_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,8,2,5,0] [] [] t61118 = true := by
  decide +kernel
def t61117 : CertTree := (.branch false t99245 [(2,t99246),(3,t99247),(6,t99248),(9,t99249)])
theorem t61117_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,0,2,5,0] [] [] t61117 = true := by
  dsimp only [t61117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99245_ok,t99246_ok,t99247_ok,t99248_ok,t99249_ok]
  decide +kernel
def t61116 : CertTree := (.dual 10003 [(417,p 0x15294914a41524e622314824418820c2),(1250,p 0x15294914a41320e61a314824418820c2),(2500,p 0xa528294a)] [])
theorem t61116_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,0,2,5,0] [] [] t61116 = true := by
  decide +kernel
def t61115 : CertTree := (.dual 10001 [(455,p 0x15294914a41524e61a68841842082102),(227,p 0x15294914a41320e61a68841842082102),(454,p 0xa94a48a520990730d34420c2104),(1591,p 0x54a524529020e71a2908),(228,p 0x54a52452901ce71a2108),(227,p 0x2a52922948162108)] [])
theorem t61115_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,0,2,5,0] [] [] t61115 = true := by
  decide +kernel
def t61114 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t61114_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,2,5,0] [8] [] t61114 = true := by
  decide +kernel
def t61113 : CertTree := (.dual 10000 [(3333,p 0x2668c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t61113_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,2,5,8] [] [] t61113 = true := by
  decide +kernel
def t61112 : CertTree := (.dual 10001 [(455,p 0x15294914a40a51c98c628d24418820c2),(227,p 0xa94a48a52088c628d24418820c2),(454,p 0xa94a48a52088c628d24418818c2),(1591,p 0x54a524529034631458e18c4),(228,p 0x54a524529034631448e18c4),(227,p 0x15294914a4063182108)] [])
theorem t61112_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,8,2,5,0] [] [] t61112 = true := by
  decide +kernel
def t61111 : CertTree := (.branch false t99240 [(2,t99241),(3,t99242),(6,t99243),(9,t99244)])
theorem t61111_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,0,2,5,0] [] [] t61111 = true := by
  dsimp only [t61111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99240_ok,t99241_ok,t99242_ok,t99243_ok,t99244_ok]
  decide +kernel
def t61110 : CertTree := (.branch false t99235 [(2,t99236),(5,t99237),(6,t99238),(9,t99239)])
theorem t61110_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,0,2,5,0] [] [] t61110 = true := by
  dsimp only [t61110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99235_ok,t99236_ok,t99237_ok,t99238_ok,t99239_ok]
  decide +kernel
def t61109 : CertTree := (.dual 16 [(1,p 0x15294914a4154c931468c41852082902),(2,p 0x15294914a4133463142908),(1,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t61109_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,0,2,5,0] [] [] t61109 = true := by
  decide +kernel
def t61108 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t61108_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,2,5,0] [8] [] t61108 = true := by
  decide +kernel
def t61107 : CertTree := (.branch false t99230 [(2,t99231),(4,t99232),(5,t99233),(6,t99234)])
theorem t61107_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,2,5,8] [] [] t61107 = true := by
  dsimp only [t61107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99230_ok,t99231_ok,t99232_ok,t99233_ok,t99234_ok]
  decide +kernel
def t61106 : CertTree := (.dual 10001 [(455,p 0x15294914a40a51c99a314824418820c2),(227,p 0xa94a48a52089a314824418820c2),(454,p 0xa94a48a52089a314824418818c2),(1591,p 0x54a524529034d14a40e18c4),(228,p 0x15294914a40d18a50e18c4),(227,p 0x2a529229481a294a)] [])
theorem t61106_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,8,2,5,0] [] [] t61106 = true := by
  decide +kernel
def t61105 : CertTree := (.dual 10003 [(417,p 0x15294914a41524e622314824418820c2),(1250,p 0x15294914a41320e61a314824418820c2),(2500,p 0xa528294a)] [])
theorem t61105_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,0,2,5,0] [] [] t61105 = true := by
  decide +kernel
def t61104 : CertTree := (.dual 10002 [(714,p 0x15294914a4154c831431882c518820c2),(715,p 0x15294914a413446314318824418820c2),(714,p 0xa528318c)] [])
theorem t61104_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,0,2,5,0] [] [] t61104 = true := by
  decide +kernel
def t61103 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t61103_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,0,2,5,0] [] [] t61103 = true := by
  decide +kernel
def t61102 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t61102_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,2,5,0] [8] [] t61102 = true := by
  decide +kernel
def t31203 : CertTree := (.branch false t61120 [(2,t61121),(3,t61122),(4,t61123),(5,t61124),(6,t61125)])
theorem t31203_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,0,2,5,6] [] [] t31203 = true := by
  dsimp only [t31203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61120_ok,t61121_ok,t61122_ok,t61123_ok,t61124_ok,t61125_ok]
  decide +kernel
def t31202 : CertTree := (.branch false t61114 [(2,t61115),(3,t61116),(4,t61117),(6,t61118),(9,t61119)])
theorem t31202_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,0,2,5,0] [] [] t31202 = true := by
  dsimp only [t31202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61114_ok,t61115_ok,t61116_ok,t61117_ok,t61118_ok,t61119_ok]
  decide +kernel
def t31201 : CertTree := (.branch false t61108 [(2,t61109),(3,t61110),(5,t61111),(6,t61112),(9,t61113)])
theorem t31201_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,0,2,5,0] [] [] t31201 = true := by
  dsimp only [t31201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61108_ok,t61109_ok,t61110_ok,t61111_ok,t61112_ok,t61113_ok]
  decide +kernel
def t31200 : CertTree := (.branch false t61102 [(2,t61103),(4,t61104),(5,t61105),(6,t61106),(9,t61107)])
theorem t31200_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,0,2,5,0] [] [] t31200 = true := by
  dsimp only [t31200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61102_ok,t61103_ok,t61104_ok,t61105_ok,t61106_ok,t61107_ok]
  decide +kernel
def t13065 : CertTree := (.advance 7 9 t31203)
theorem t13065_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,2,5,6] [] [] t13065 = true := by
  dsimp only [t13065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31203_ok]
  decide +kernel
def t13064 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f34518828c2),(2,p 0x2a5292294814a3913cd2c418820c2),(2,p 0x15294914a40f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t13064_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,6,2,5,0] [] [] t13064 = true := by
  decide +kernel
def t13063 : CertTree := (.advance 7 9 t31202)
theorem t13063_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,0,2,5,0] [] [] t13063 = true := by
  dsimp only [t13063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31202_ok]
  decide +kernel
def t13062 : CertTree := (.advance 7 9 t31201)
theorem t13062_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,0,2,5,0] [] [] t13062 = true := by
  dsimp only [t13062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31201_ok]
  decide +kernel
def t13061 : CertTree := (.advance 7 9 t31200)
theorem t13061_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,0,2,5,0] [] [] t13061 = true := by
  dsimp only [t13061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31200_ok]
  decide +kernel
def t13060 : CertTree := (.conflictDup 1 3 7 9)
theorem t13060_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,0,2,5,0] [] [] t13060 = true := by
  decide +kernel
def t13059 : CertTree := (.dual 30 [(1,p 0x54a524529055544f34518828c2),(2,p 0x54a52452905513cd2c418820c2),(2,p 0x54a52452903cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t13059_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,2,5,0] [6] [] t13059 = true := by
  decide +kernel
def t4245 : CertTree := (.dual 10000 [(588,p 0x54a524aaaaa278c41852082902),(2059,p 0x54a52499e6962108),(1471,p 0x1529491e6962108)] [])
theorem t4245_ok : checkTreeNode 11 72 6 [3,1,5,0,0,0,0,0,2,0] [] [] t4245 = true := by
  decide +kernel
def t4244 : CertTree := (.dual 30 [(1,p 0xa94a49555544f34518828c2),(2,p 0xa94a4955513cd2c418820c2),(2,p 0xa94a4953cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t4244_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,0,0,2,0] [5] [] t4244 = true := by
  decide +kernel
def t4196 : CertTree := (.branch false t13059 [(2,t13060),(3,t13061),(4,t13062),(5,t13063),(6,t13064),(9,t13065)])
theorem t4196_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,0,2,5,0] [] [] t4196 = true := by
  dsimp only [t4196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13059_ok,t13060_ok,t13061_ok,t13062_ok,t13063_ok,t13064_ok,t13065_ok]
  decide +kernel
end Pure11L72
