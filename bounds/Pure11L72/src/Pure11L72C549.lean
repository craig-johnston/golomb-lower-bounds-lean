import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227507 : CertTree := (.conflictDup 0 5 6 10)
theorem t227507_ok : checkTreeNode 11 72 16 [2,1,8,15,7,5,13,4,10,6] [] [] t227507 = true := by
  decide +kernel
def t227506 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227506_ok : checkTreeNode 11 72 16 [2,1,8,0,7,5,13,4,10,6] [15] [] t227506 = true := by
  decide +kernel
def t223925 : CertTree := (.branch false t227506 [(3,t227507)])
theorem t223925_ok : checkTreeNode 11 72 15 [2,1,8,0,7,5,13,4,10,6] [] [] t223925 = true := by
  dsimp only [t223925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227506_ok,t227507_ok]
  decide +kernel
def t215468 : CertTree := (.advance 7 9 t223925)
theorem t215468_ok : checkTreeNode 11 72 14 [2,1,8,0,7,5,13,4,10,6] [] [] t215468 = true := by
  dsimp only [t215468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223925_ok]
  decide +kernel
def t215467 : CertTree := (.conflictDup 3 5 7 10)
theorem t215467_ok : checkTreeNode 11 72 14 [2,1,8,13,7,5,0,4,10,6] [] [] t215467 = true := by
  decide +kernel
def t215466 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t215466_ok : checkTreeNode 11 72 14 [2,1,8,0,7,5,0,4,10,6] [13] [] t215466 = true := by
  decide +kernel
def t198141 : CertTree := (.branch false t215466 [(3,t215467),(6,t215468)])
theorem t198141_ok : checkTreeNode 11 72 13 [2,1,8,0,7,5,0,4,10,6] [] [] t198141 = true := by
  dsimp only [t198141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215466_ok,t215467_ok,t215468_ok]
  decide +kernel
def t198140 : CertTree := (.conflictDup 4 6 6 8)
theorem t198140_ok : checkTreeNode 11 72 13 [2,1,7,0,11,5,12,4,9,6] [] [] t198140 = true := by
  decide +kernel
def t198139 : CertTree := (.conflictDup 2 4 7 10)
theorem t198139_ok : checkTreeNode 11 72 13 [2,1,7,12,11,5,0,4,9,6] [] [] t198139 = true := by
  decide +kernel
def t198138 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t198138_ok : checkTreeNode 11 72 13 [2,1,7,0,11,5,0,4,9,6] [12] [] t198138 = true := by
  decide +kernel
def t198137 : CertTree := (.conflictDup 5 7 8 10)
theorem t198137_ok : checkTreeNode 11 72 13 [2,1,7,0,9,5,12,4,11,6] [] [] t198137 = true := by
  decide +kernel
def t198136 : CertTree := (.conflictDup 3 5 7 10)
theorem t198136_ok : checkTreeNode 11 72 13 [2,1,7,12,9,5,0,4,11,6] [] [] t198136 = true := by
  decide +kernel
def t198135 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t198135_ok : checkTreeNode 11 72 13 [2,1,7,0,9,5,0,4,11,6] [12] [] t198135 = true := by
  decide +kernel
def t198134 : CertTree := (.conflictDup 5 7 7 9)
theorem t198134_ok : checkTreeNode 11 72 13 [2,1,7,0,9,5,11,4,12,6] [] [] t198134 = true := by
  decide +kernel
def t198133 : CertTree := (.conflictDup 1 4 5 8)
theorem t198133_ok : checkTreeNode 11 72 13 [2,1,7,12,9,5,11,4,0,6] [] [] t198133 = true := by
  decide +kernel
def t198132 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198132_ok : checkTreeNode 11 72 13 [2,1,7,0,9,5,11,4,0,6] [12] [] t198132 = true := by
  decide +kernel
def t198131 : CertTree := (.conflictDup 2 4 8 10)
theorem t198131_ok : checkTreeNode 11 72 13 [2,1,7,11,9,5,0,4,12,6] [] [] t198131 = true := by
  decide +kernel
def t198130 : CertTree := (.conflictDup 0 4 5 8)
theorem t198130_ok : checkTreeNode 11 72 13 [2,1,7,11,9,5,12,4,0,6] [] [] t198130 = true := by
  decide +kernel
def t198129 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198129_ok : checkTreeNode 11 72 13 [2,1,7,11,9,5,0,4,0,6] [12] [] t198129 = true := by
  decide +kernel
def t170354 : CertTree := (.advance 4 6 t198141)
theorem t170354_ok : checkTreeNode 11 72 12 [2,1,8,0,7,5,0,4,10,6] [] [] t170354 = true := by
  dsimp only [t170354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198141_ok]
  decide +kernel
def t170353 : CertTree := (.conflictDup 6 8 8 10)
theorem t170353_ok : checkTreeNode 11 72 12 [2,1,7,0,0,5,11,4,9,6] [] [] t170353 = true := by
  decide +kernel
def t170352 : CertTree := (.branch false t198138 [(3,t198139),(6,t198140)])
theorem t170352_ok : checkTreeNode 11 72 12 [2,1,7,0,11,5,0,4,9,6] [] [] t170352 = true := by
  dsimp only [t170352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198138_ok,t198139_ok,t198140_ok]
  decide +kernel
def t170351 : CertTree := (.conflictDup 1 4 7 10)
theorem t170351_ok : checkTreeNode 11 72 12 [2,1,7,11,0,5,0,4,9,6] [] [] t170351 = true := by
  decide +kernel
def t170350 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t170350_ok : checkTreeNode 11 72 12 [2,1,7,0,0,5,0,4,9,6] [11] [] t170350 = true := by
  decide +kernel
def t170349 : CertTree := (.branch false t198135 [(3,t198136),(6,t198137)])
theorem t170349_ok : checkTreeNode 11 72 12 [2,1,7,0,9,5,0,4,11,6] [] [] t170349 = true := by
  dsimp only [t170349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198135_ok,t198136_ok,t198137_ok]
  decide +kernel
def t170348 : CertTree := (.branch false t198132 [(3,t198133),(8,t198134)])
theorem t170348_ok : checkTreeNode 11 72 12 [2,1,7,0,9,5,11,4,0,6] [] [] t170348 = true := by
  dsimp only [t170348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198132_ok,t198133_ok,t198134_ok]
  decide +kernel
def t170347 : CertTree := (.branch false t198129 [(6,t198130),(8,t198131)])
theorem t170347_ok : checkTreeNode 11 72 12 [2,1,7,11,9,5,0,4,0,6] [] [] t170347 = true := by
  dsimp only [t170347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198129_ok,t198130_ok,t198131_ok]
  decide +kernel
def t170346 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t170346_ok : checkTreeNode 11 72 12 [2,1,7,0,9,5,0,4,0,6] [11] [] t170346 = true := by
  decide +kernel
def t170345 : CertTree := (.conflictDup 3 6 6 9)
theorem t170345_ok : checkTreeNode 11 72 12 [2,1,0,9,7,5,11,4,6,8] [] [] t170345 = true := by
  decide +kernel
def t170344 : CertTree := (.conflictDup 0 3 8 10)
theorem t170344_ok : checkTreeNode 11 72 12 [2,1,11,9,7,5,0,4,6,8] [] [] t170344 = true := by
  decide +kernel
def t170343 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170343_ok : checkTreeNode 11 72 12 [2,1,0,9,7,5,0,4,6,8] [11] [] t170343 = true := by
  decide +kernel
def t134188 : CertTree := (.conflictDup 3 6 7 10)
theorem t134188_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,9,4,10,6] [] [] t134188 = true := by
  decide +kernel
def t134187 : CertTree := (.conflictDup 0 3 6 8)
theorem t134187_ok : checkTreeNode 11 72 11 [2,1,10,8,7,5,9,4,0,6] [] [] t134187 = true := by
  decide +kernel
def t134186 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134186_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,9,4,0,6] [10] [] t134186 = true := by
  decide +kernel
def t134185 : CertTree := (.advance 0 3 t170354)
theorem t134185_ok : checkTreeNode 11 72 11 [2,1,8,0,7,5,0,4,10,6] [] [] t134185 = true := by
  dsimp only [t134185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170354_ok]
  decide +kernel
def t134184 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t134184_ok : checkTreeNode 11 72 11 [2,1,8,0,7,5,10,4,0,6] [] [] t134184 = true := by
  decide +kernel
def t134183 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t134183_ok : checkTreeNode 11 72 11 [2,1,8,10,7,5,0,4,0,6] [] [] t134183 = true := by
  decide +kernel
def t134182 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t134182_ok : checkTreeNode 11 72 11 [2,1,8,0,7,5,0,4,0,6] [10] [] t134182 = true := by
  decide +kernel
def t134181 : CertTree := (.conflictDup 3 5 8 10)
theorem t134181_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,8,4,10,6] [] [] t134181 = true := by
  decide +kernel
def t134180 : CertTree := (.conflictDup 2 4 5 8)
theorem t134180_ok : checkTreeNode 11 72 11 [2,1,10,7,9,5,8,4,0,6] [] [] t134180 = true := by
  decide +kernel
def t134179 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134179_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,8,4,0,6] [10] [] t134179 = true := by
  decide +kernel
def t134178 : CertTree := (.branch false t170350 [(3,t170351),(4,t170352),(6,t170353)])
theorem t134178_ok : checkTreeNode 11 72 11 [2,1,7,0,0,5,0,4,9,6] [] [] t134178 = true := by
  dsimp only [t134178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170350_ok,t170351_ok,t170352_ok,t170353_ok]
  decide +kernel
def t134177 : CertTree := (.branch false t170346 [(3,t170347),(6,t170348),(8,t170349)])
theorem t134177_ok : checkTreeNode 11 72 11 [2,1,7,0,9,5,0,4,0,6] [] [] t134177 = true := by
  dsimp only [t134177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170346_ok,t170347_ok,t170348_ok,t170349_ok]
  decide +kernel
def t134176 : CertTree := (.branch false t170343 [(2,t170344),(6,t170345)])
theorem t134176_ok : checkTreeNode 11 72 11 [2,1,0,9,7,5,0,4,6,8] [] [] t134176 = true := by
  dsimp only [t134176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170343_ok,t170344_ok,t170345_ok]
  decide +kernel
def t134175 : CertTree := (.conflictDup 3 5 6 8)
theorem t134175_ok : checkTreeNode 11 72 11 [2,1,0,8,6,5,10,4,9,7] [] [] t134175 = true := by
  decide +kernel
def t134174 : CertTree := (.conflictDup 0 3 7 9)
theorem t134174_ok : checkTreeNode 11 72 11 [2,1,10,8,6,5,0,4,9,7] [] [] t134174 = true := by
  decide +kernel
def t134173 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134173_ok : checkTreeNode 11 72 11 [2,1,0,8,6,5,0,4,9,7] [10] [] t134173 = true := by
  decide +kernel
def t134172 : CertTree := (.conflictDup 4 6 8 10)
theorem t134172_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,9,4,8,7] [] [] t134172 = true := by
  decide +kernel
def t134171 : CertTree := (.conflictDup 0 4 7 10)
theorem t134171_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,9,4,8,7] [] [] t134171 = true := by
  decide +kernel
def t134170 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134170_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,9,4,8,7] [10] [] t134170 = true := by
  decide +kernel
def t134169 : CertTree := (.conflictDup 3 5 6 8)
theorem t134169_ok : checkTreeNode 11 72 11 [2,1,0,6,8,5,10,4,7,9] [] [] t134169 = true := by
  decide +kernel
def t134168 : CertTree := (.conflictDup 2 4 8 10)
theorem t134168_ok : checkTreeNode 11 72 11 [2,1,10,6,8,5,0,4,7,9] [] [] t134168 = true := by
  decide +kernel
def t134167 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134167_ok : checkTreeNode 11 72 11 [2,1,0,6,8,5,0,4,7,9] [10] [] t134167 = true := by
  decide +kernel
def t95080 : CertTree := (.conflictDup 6 8 8 10)
theorem t95080_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,9,4,7,6] [] [] t95080 = true := by
  decide +kernel
def t95079 : CertTree := (.conflictDup 3 5 7 10)
theorem t95079_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,0,4,7,6] [] [] t95079 = true := by
  decide +kernel
def t95078 : CertTree := (.conflictDup 2 4 7 10)
theorem t95078_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,0,4,7,6] [] [] t95078 = true := by
  decide +kernel
def t95077 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95077_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,0,4,7,6] [9] [] t95077 = true := by
  decide +kernel
def t95076 : CertTree := (.conflictDup 4 6 7 9)
theorem t95076_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,7,4,9,6] [] [] t95076 = true := by
  decide +kernel
def t95075 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t95075_ok : checkTreeNode 11 72 10 [2,1,0,9,8,5,7,4,0,6] [] [] t95075 = true := by
  decide +kernel
def t95074 : CertTree := (.conflictDup 0 3 5 7)
theorem t95074_ok : checkTreeNode 11 72 10 [2,1,9,0,8,5,7,4,0,6] [] [] t95074 = true := by
  decide +kernel
def t95073 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t95073_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,7,4,0,6] [9] [] t95073 = true := by
  decide +kernel
def t95072 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t95072_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,7,4,9,6] [] [] t95072 = true := by
  decide +kernel
def t95071 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t95071_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,7,4,0,6] [] [] t95071 = true := by
  decide +kernel
def t95070 : CertTree := (.conflictDup 0 3 5 7)
theorem t95070_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,7,4,0,6] [] [] t95070 = true := by
  decide +kernel
def t95069 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95069_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,7,4,0,6] [9] [] t95069 = true := by
  decide +kernel
def t95068 : CertTree := (.conflictDup 3 5 8 10)
theorem t95068_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,4,9,6] [] [] t95068 = true := by
  decide +kernel
def t95067 : CertTree := (.branch false t134186 [(2,t134187),(8,t134188)])
theorem t95067_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,9,4,0,6] [] [] t95067 = true := by
  dsimp only [t95067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134186_ok,t134187_ok,t134188_ok]
  decide +kernel
def t95066 : CertTree := (.conflictDup 0 3 4 6)
theorem t95066_ok : checkTreeNode 11 72 10 [2,1,9,8,7,5,0,4,0,6] [] [] t95066 = true := by
  decide +kernel
def t95065 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95065_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,4,0,6] [9] [] t95065 = true := by
  decide +kernel
def t95064 : CertTree := (.branch false t134182 [(3,t134183),(6,t134184),(8,t134185)])
theorem t95064_ok : checkTreeNode 11 72 10 [2,1,8,0,7,5,0,4,0,6] [] [] t95064 = true := by
  dsimp only [t95064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134182_ok,t134183_ok,t134184_ok,t134185_ok]
  decide +kernel
def t95063 : CertTree := (.conflictDup 5 7 8 10)
theorem t95063_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,9,4,8,6] [] [] t95063 = true := by
  decide +kernel
def t95062 : CertTree := (.conflictDup 4 6 8 10)
theorem t95062_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,0,4,8,6] [] [] t95062 = true := by
  decide +kernel
def t95061 : CertTree := (.conflictDup 0 3 7 9)
theorem t95061_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,0,4,8,6] [] [] t95061 = true := by
  decide +kernel
def t95060 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95060_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,0,4,8,6] [9] [] t95060 = true := by
  decide +kernel
def t95059 : CertTree := (.conflictDup 5 7 7 9)
theorem t95059_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,8,4,9,6] [] [] t95059 = true := by
  decide +kernel
def t95058 : CertTree := (.branch false t134179 [(2,t134180),(8,t134181)])
theorem t95058_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,8,4,0,6] [] [] t95058 = true := by
  dsimp only [t95058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134179_ok,t134180_ok,t134181_ok]
  decide +kernel
def t95057 : CertTree := (.conflictDup 0 3 6 8)
theorem t95057_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,8,4,0,6] [] [] t95057 = true := by
  decide +kernel
def t95056 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95056_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,8,4,0,6] [9] [] t95056 = true := by
  decide +kernel
def t95055 : CertTree := (.conflictDup 3 5 8 10)
theorem t95055_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,4,9,6] [] [] t95055 = true := by
  decide +kernel
def t95054 : CertTree := (.conflictDup 4 6 6 8)
theorem t95054_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,9,4,0,6] [] [] t95054 = true := by
  decide +kernel
def t95053 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t95053_ok : checkTreeNode 11 72 10 [2,1,9,7,8,5,0,4,0,6] [] [] t95053 = true := by
  decide +kernel
def t95052 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95052_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,4,0,6] [9] [] t95052 = true := by
  decide +kernel
def t95051 : CertTree := (.advance 0 3 t134178)
theorem t95051_ok : checkTreeNode 11 72 10 [2,1,7,0,0,5,0,4,9,6] [] [] t95051 = true := by
  dsimp only [t95051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134178_ok]
  decide +kernel
def t95050 : CertTree := (.dual 4 [(1,p 0xa92940d24420c2104),(1,p 0x25291a2108)] [])
theorem t95050_ok : checkTreeNode 11 72 10 [2,1,7,0,0,5,9,4,0,6] [] [] t95050 = true := by
  decide +kernel
def t95049 : CertTree := (.advance 0 3 t134177)
theorem t95049_ok : checkTreeNode 11 72 10 [2,1,7,0,9,5,0,4,0,6] [] [] t95049 = true := by
  dsimp only [t95049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134177_ok]
  decide +kernel
def t95048 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t95048_ok : checkTreeNode 11 72 10 [2,1,7,9,0,5,0,4,0,6] [] [] t95048 = true := by
  decide +kernel
def t95047 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t95047_ok : checkTreeNode 11 72 10 [2,1,7,0,0,5,0,4,0,6] [9] [] t95047 = true := by
  decide +kernel
def t95046 : CertTree := (.conflictDup 6 8 8 10)
theorem t95046_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,9,4,6,7] [] [] t95046 = true := by
  decide +kernel
def t95045 : CertTree := (.conflictDup 3 5 7 10)
theorem t95045_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,0,4,6,7] [] [] t95045 = true := by
  decide +kernel
def t95044 : CertTree := (.conflictDup 2 4 7 10)
theorem t95044_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,0,4,6,7] [] [] t95044 = true := by
  decide +kernel
def t95043 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95043_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,0,4,6,7] [9] [] t95043 = true := by
  decide +kernel
def t95042 : CertTree := (.conflictDup 5 7 8 10)
theorem t95042_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,9,4,6,8] [] [] t95042 = true := by
  decide +kernel
def t95041 : CertTree := (.advance 7 9 t134176)
theorem t95041_ok : checkTreeNode 11 72 10 [2,1,0,9,7,5,0,4,6,8] [] [] t95041 = true := by
  dsimp only [t95041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134176_ok]
  decide +kernel
def t95040 : CertTree := (.conflictDup 1 3 7 9)
theorem t95040_ok : checkTreeNode 11 72 10 [2,1,9,0,7,5,0,4,6,8] [] [] t95040 = true := by
  decide +kernel
def t95039 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95039_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,0,4,6,8] [9] [] t95039 = true := by
  decide +kernel
def t95038 : CertTree := (.conflictDup 3 5 8 10)
theorem t95038_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,4,6,9] [] [] t95038 = true := by
  decide +kernel
def t95037 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95037_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,9,4,6,0] [] [] t95037 = true := by
  decide +kernel
def t95036 : CertTree := (.conflictDup 1 3 7 9)
theorem t95036_ok : checkTreeNode 11 72 10 [2,1,9,8,7,5,0,4,6,0] [] [] t95036 = true := by
  decide +kernel
def t95035 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95035_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,4,6,0] [9] [] t95035 = true := by
  decide +kernel
def t95034 : CertTree := (.conflictDup 5 7 8 10)
theorem t95034_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,9,4,6,8] [] [] t95034 = true := by
  decide +kernel
def t95033 : CertTree := (.conflictDup 4 6 8 10)
theorem t95033_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,0,4,6,8] [] [] t95033 = true := by
  decide +kernel
def t95032 : CertTree := (.conflictDup 1 3 7 9)
theorem t95032_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,0,4,6,8] [] [] t95032 = true := by
  decide +kernel
def t95031 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95031_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,0,4,6,8] [9] [] t95031 = true := by
  decide +kernel
def t95030 : CertTree := (.conflictDup 3 5 8 10)
theorem t95030_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,4,6,9] [] [] t95030 = true := by
  decide +kernel
def t95029 : CertTree := (.conflictDup 4 6 6 8)
theorem t95029_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,9,4,6,0] [] [] t95029 = true := by
  decide +kernel
def t95028 : CertTree := (.conflictDup 1 3 7 9)
theorem t95028_ok : checkTreeNode 11 72 10 [2,1,9,7,8,5,0,4,6,0] [] [] t95028 = true := by
  decide +kernel
def t95027 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95027_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,4,6,0] [9] [] t95027 = true := by
  decide +kernel
def t95026 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95026_ok : checkTreeNode 11 72 10 [2,1,0,0,6,5,9,4,8,7] [] [] t95026 = true := by
  decide +kernel
def t95025 : CertTree := (.conflictDup 3 5 8 10)
theorem t95025_ok : checkTreeNode 11 72 10 [2,1,0,9,6,5,0,4,8,7] [] [] t95025 = true := by
  decide +kernel
def t95024 : CertTree := (.conflictDup 0 3 7 9)
theorem t95024_ok : checkTreeNode 11 72 10 [2,1,9,0,6,5,0,4,8,7] [] [] t95024 = true := by
  decide +kernel
def t95023 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95023_ok : checkTreeNode 11 72 10 [2,1,0,0,6,5,0,4,8,7] [9] [] t95023 = true := by
  decide +kernel
def t95022 : CertTree := (.branch false t134173 [(2,t134174),(6,t134175)])
theorem t95022_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,0,4,9,7] [] [] t95022 = true := by
  dsimp only [t95022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134173_ok,t134174_ok,t134175_ok]
  decide +kernel
def t95021 : CertTree := (.conflictDup 3 5 5 7)
theorem t95021_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,9,4,0,7] [] [] t95021 = true := by
  decide +kernel
def t95020 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t95020_ok : checkTreeNode 11 72 10 [2,1,9,8,6,5,0,4,0,7] [] [] t95020 = true := by
  decide +kernel
def t95019 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95019_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,0,4,0,7] [9] [] t95019 = true := by
  decide +kernel
def t95018 : CertTree := (.branch false t134170 [(2,t134171),(4,t134172)])
theorem t95018_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,9,4,8,7] [] [] t95018 = true := by
  dsimp only [t95018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134170_ok,t134171_ok,t134172_ok]
  decide +kernel
def t95017 : CertTree := (.conflictDup 3 5 8 10)
theorem t95017_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,0,4,8,7] [] [] t95017 = true := by
  decide +kernel
def t95016 : CertTree := (.conflictDup 2 4 8 10)
theorem t95016_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,0,4,8,7] [] [] t95016 = true := by
  decide +kernel
def t95015 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95015_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,0,4,8,7] [9] [] t95015 = true := by
  decide +kernel
def t95014 : CertTree := (.conflictDup 5 7 7 9)
theorem t95014_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,8,4,9,7] [] [] t95014 = true := by
  decide +kernel
def t95013 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t95013_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,8,4,0,7] [] [] t95013 = true := by
  decide +kernel
def t95012 : CertTree := (.conflictDup 0 3 6 8)
theorem t95012_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,8,4,0,7] [] [] t95012 = true := by
  decide +kernel
def t95011 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95011_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,8,4,0,7] [9] [] t95011 = true := by
  decide +kernel
def t95010 : CertTree := (.conflictDup 4 6 7 9)
theorem t95010_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,4,9,7] [] [] t95010 = true := by
  decide +kernel
def t95009 : CertTree := (.conflictDup 4 6 6 8)
theorem t95009_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,9,4,0,7] [] [] t95009 = true := by
  decide +kernel
def t95008 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t95008_ok : checkTreeNode 11 72 10 [2,1,9,6,8,5,0,4,0,7] [] [] t95008 = true := by
  decide +kernel
def t95007 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95007_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,4,0,7] [9] [] t95007 = true := by
  decide +kernel
def t95006 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t95006_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,9,4,7,8] [] [] t95006 = true := by
  decide +kernel
def t95005 : CertTree := (.conflictDup 3 5 8 10)
theorem t95005_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,0,4,7,8] [] [] t95005 = true := by
  decide +kernel
def t95004 : CertTree := (.conflictDup 2 4 8 10)
theorem t95004_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,0,4,7,8] [] [] t95004 = true := by
  decide +kernel
def t95003 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95003_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,0,4,7,8] [9] [] t95003 = true := by
  decide +kernel
def t95002 : CertTree := (.branch false t134167 [(2,t134168),(6,t134169)])
theorem t95002_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,4,7,9] [] [] t95002 = true := by
  dsimp only [t95002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134167_ok,t134168_ok,t134169_ok]
  decide +kernel
def t95001 : CertTree := (.conflictDup 4 6 6 8)
theorem t95001_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,9,4,7,0] [] [] t95001 = true := by
  decide +kernel
def t95000 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95000_ok : checkTreeNode 11 72 10 [2,1,9,6,8,5,0,4,7,0] [] [] t95000 = true := by
  decide +kernel
def t94999 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94999_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,4,7,0] [9] [] t94999 = true := by
  decide +kernel
def t57902 : CertTree := (.conflictDup 5 7 8 10)
theorem t57902_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,8,4,7,6] [] [] t57902 = true := by
  decide +kernel
def t57901 : CertTree := (.conflictDup 4 6 8 10)
theorem t57901_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,0,4,7,6] [] [] t57901 = true := by
  decide +kernel
def t57900 : CertTree := (.branch false t95077 [(2,t95078),(4,t95079),(6,t95080)])
theorem t57900_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,0,4,7,6] [] [] t57900 = true := by
  dsimp only [t57900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95077_ok,t95078_ok,t95079_ok,t95080_ok]
  decide +kernel
def t57899 : CertTree := (.conflictDup 0 3 7 9)
theorem t57899_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,0,4,7,6] [] [] t57899 = true := by
  decide +kernel
def t57898 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57898_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,0,4,7,6] [8] [] t57898 = true := by
  decide +kernel
def t57897 : CertTree := (.conflictDup 5 7 7 9)
theorem t57897_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,7,4,8,6] [] [] t57897 = true := by
  decide +kernel
def t57896 : CertTree := (.branch false t95073 [(2,t95074),(3,t95075),(8,t95076)])
theorem t57896_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,7,4,0,6] [] [] t57896 = true := by
  dsimp only [t57896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95073_ok,t95074_ok,t95075_ok,t95076_ok]
  decide +kernel
def t57895 : CertTree := (.branch false t95069 [(2,t95070),(4,t95071),(8,t95072)])
theorem t57895_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,7,4,0,6] [] [] t57895 = true := by
  dsimp only [t57895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95069_ok,t95070_ok,t95071_ok,t95072_ok]
  decide +kernel
def t57894 : CertTree := (.conflictDup 0 3 6 8)
theorem t57894_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,7,4,0,6] [] [] t57894 = true := by
  decide +kernel
def t57893 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57893_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,7,4,0,6] [8] [] t57893 = true := by
  decide +kernel
def t57892 : CertTree := (.conflictDup 4 6 7 9)
theorem t57892_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,4,8,6] [] [] t57892 = true := by
  decide +kernel
def t57891 : CertTree := (.conflictDup 4 6 6 8)
theorem t57891_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,8,4,0,6] [] [] t57891 = true := by
  decide +kernel
def t57890 : CertTree := (.branch false t95065 [(2,t95066),(6,t95067),(8,t95068)])
theorem t57890_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,0,4,0,6] [] [] t57890 = true := by
  dsimp only [t57890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95065_ok,t95066_ok,t95067_ok,t95068_ok]
  decide +kernel
def t57889 : CertTree := (.advance 1 3 t95064)
theorem t57889_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,0,4,0,6] [] [] t57889 = true := by
  dsimp only [t57889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95064_ok]
  decide +kernel
def t57888 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57888_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,4,0,6] [8] [] t57888 = true := by
  decide +kernel
def t57887 : CertTree := (.branch false t95060 [(2,t95061),(4,t95062),(6,t95063)])
theorem t57887_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,4,8,6] [] [] t57887 = true := by
  dsimp only [t57887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95060_ok,t95061_ok,t95062_ok,t95063_ok]
  decide +kernel
def t57886 : CertTree := (.branch false t95056 [(2,t95057),(4,t95058),(8,t95059)])
theorem t57886_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,8,4,0,6] [] [] t57886 = true := by
  dsimp only [t57886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95056_ok,t95057_ok,t95058_ok,t95059_ok]
  decide +kernel
def t57885 : CertTree := (.branch false t95052 [(2,t95053),(6,t95054),(8,t95055)])
theorem t57885_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,0,4,0,6] [] [] t57885 = true := by
  dsimp only [t57885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95052_ok,t95053_ok,t95054_ok,t95055_ok]
  decide +kernel
def t57884 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57884_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,0,4,0,6] [] [] t57884 = true := by
  decide +kernel
def t57883 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57883_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,4,0,6] [8] [] t57883 = true := by
  decide +kernel
def t57882 : CertTree := (.branch false t95047 [(3,t95048),(4,t95049),(6,t95050),(8,t95051)])
theorem t57882_ok : checkTreeNode 11 72 9 [2,1,7,0,0,5,0,4,0,6] [] [] t57882 = true := by
  dsimp only [t57882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95047_ok,t95048_ok,t95049_ok,t95050_ok,t95051_ok]
  decide +kernel
def t57881 : CertTree := (.conflictDup 5 7 8 10)
theorem t57881_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,8,4,6,7] [] [] t57881 = true := by
  decide +kernel
def t57880 : CertTree := (.conflictDup 4 6 8 10)
theorem t57880_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,0,4,6,7] [] [] t57880 = true := by
  decide +kernel
def t57879 : CertTree := (.branch false t95043 [(2,t95044),(4,t95045),(6,t95046)])
theorem t57879_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,0,4,6,7] [] [] t57879 = true := by
  dsimp only [t57879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95043_ok,t95044_ok,t95045_ok,t95046_ok]
  decide +kernel
def t57878 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t57878_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,0,4,6,7] [] [] t57878 = true := by
  decide +kernel
def t57877 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57877_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,0,4,6,7] [8] [] t57877 = true := by
  decide +kernel
def t57876 : CertTree := (.branch false t95039 [(2,t95040),(3,t95041),(6,t95042)])
theorem t57876_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,4,6,8] [] [] t57876 = true := by
  dsimp only [t57876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95039_ok,t95040_ok,t95041_ok,t95042_ok]
  decide +kernel
def t57875 : CertTree := (.conflictDup 4 6 6 8)
theorem t57875_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,8,4,6,0] [] [] t57875 = true := by
  decide +kernel
def t57874 : CertTree := (.branch false t95035 [(2,t95036),(6,t95037),(9,t95038)])
theorem t57874_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,0,4,6,0] [] [] t57874 = true := by
  dsimp only [t57874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95035_ok,t95036_ok,t95037_ok,t95038_ok]
  decide +kernel
def t57873 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57873_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,0,4,6,0] [] [] t57873 = true := by
  decide +kernel
def t57872 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57872_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,4,6,0] [8] [] t57872 = true := by
  decide +kernel
def t57871 : CertTree := (.branch false t95031 [(2,t95032),(4,t95033),(6,t95034)])
theorem t57871_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,4,6,8] [] [] t57871 = true := by
  dsimp only [t57871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95031_ok,t95032_ok,t95033_ok,t95034_ok]
  decide +kernel
def t57870 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57870_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,8,4,6,0] [] [] t57870 = true := by
  decide +kernel
def t57869 : CertTree := (.branch false t95027 [(2,t95028),(6,t95029),(9,t95030)])
theorem t57869_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,0,4,6,0] [] [] t57869 = true := by
  dsimp only [t57869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95027_ok,t95028_ok,t95029_ok,t95030_ok]
  decide +kernel
def t57868 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57868_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,0,4,6,0] [] [] t57868 = true := by
  decide +kernel
def t57867 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57867_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,4,6,0] [8] [] t57867 = true := by
  decide +kernel
def t57866 : CertTree := (.branch false t95023 [(2,t95024),(3,t95025),(6,t95026)])
theorem t57866_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,0,4,8,7] [] [] t57866 = true := by
  dsimp only [t57866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95023_ok,t95024_ok,t95025_ok,t95026_ok]
  decide +kernel
def t57865 : CertTree := (.dual 9998 [(444,p 0x54a4a0524e292612929134618830c2),(667,p 0x15292812938d1c318818c2),(889,p 0xa92940b1c318818c2)] [])
theorem t57865_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,8,4,0,7] [] [] t57865 = true := by
  decide +kernel
def t57864 : CertTree := (.branch false t95019 [(2,t95020),(6,t95021),(8,t95022)])
theorem t57864_ok : checkTreeNode 11 72 9 [2,1,0,8,6,5,0,4,0,7] [] [] t57864 = true := by
  dsimp only [t57864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95019_ok,t95020_ok,t95021_ok,t95022_ok]
  decide +kernel
def t57863 : CertTree := (.conflictDup 0 3 4 6)
theorem t57863_ok : checkTreeNode 11 72 9 [2,1,8,0,6,5,0,4,0,7] [] [] t57863 = true := by
  decide +kernel
def t57862 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57862_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,0,4,0,7] [8] [] t57862 = true := by
  decide +kernel
def t57861 : CertTree := (.branch false t95015 [(2,t95016),(4,t95017),(6,t95018)])
theorem t57861_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,4,8,7] [] [] t57861 = true := by
  dsimp only [t57861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95015_ok,t95016_ok,t95017_ok,t95018_ok]
  decide +kernel
def t57860 : CertTree := (.branch false t95011 [(2,t95012),(4,t95013),(8,t95014)])
theorem t57860_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,8,4,0,7] [] [] t57860 = true := by
  dsimp only [t57860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95011_ok,t95012_ok,t95013_ok,t95014_ok]
  decide +kernel
def t57859 : CertTree := (.branch false t95007 [(2,t95008),(6,t95009),(8,t95010)])
theorem t57859_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,0,4,0,7] [] [] t57859 = true := by
  dsimp only [t57859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95007_ok,t95008_ok,t95009_ok,t95010_ok]
  decide +kernel
def t57858 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57858_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,0,4,0,7] [] [] t57858 = true := by
  decide +kernel
def t57857 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57857_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,4,0,7] [8] [] t57857 = true := by
  decide +kernel
def t57856 : CertTree := (.branch false t95003 [(2,t95004),(4,t95005),(6,t95006)])
theorem t57856_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,4,7,8] [] [] t57856 = true := by
  dsimp only [t57856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95003_ok,t95004_ok,t95005_ok,t95006_ok]
  decide +kernel
def t57855 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t57855_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,8,4,7,0] [] [] t57855 = true := by
  decide +kernel
def t57854 : CertTree := (.branch false t94999 [(2,t95000),(6,t95001),(9,t95002)])
theorem t57854_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,0,4,7,0] [] [] t57854 = true := by
  dsimp only [t57854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94999_ok,t95000_ok,t95001_ok,t95002_ok]
  decide +kernel
def t57853 : CertTree := (.conflictDup 0 3 7 9)
theorem t57853_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,0,4,7,0] [] [] t57853 = true := by
  decide +kernel
def t57852 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t57852_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,4,7,0] [8] [] t57852 = true := by
  decide +kernel
def t29669 : CertTree := (.branch false t57898 [(2,t57899),(3,t57900),(4,t57901),(6,t57902)])
theorem t29669_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,4,7,6] [] [] t29669 = true := by
  dsimp only [t29669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57898_ok,t57899_ok,t57900_ok,t57901_ok,t57902_ok]
  decide +kernel
def t29668 : CertTree := (.branch false t57893 [(2,t57894),(3,t57895),(4,t57896),(8,t57897)])
theorem t29668_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,7,4,0,6] [] [] t29668 = true := by
  dsimp only [t29668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57893_ok,t57894_ok,t57895_ok,t57896_ok,t57897_ok]
  decide +kernel
def t29667 : CertTree := (.branch false t57888 [(2,t57889),(3,t57890),(6,t57891),(8,t57892)])
theorem t29667_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,0,4,0,6] [] [] t29667 = true := by
  dsimp only [t29667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57888_ok,t57889_ok,t57890_ok,t57891_ok,t57892_ok]
  decide +kernel
def t29666 : CertTree := (.branch false t57883 [(2,t57884),(4,t57885),(6,t57886),(8,t57887)])
theorem t29666_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,0,4,0,6] [] [] t29666 = true := by
  dsimp only [t29666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57883_ok,t57884_ok,t57885_ok,t57886_ok,t57887_ok]
  decide +kernel
def t29665 : CertTree := (.advance 1 3 t57882)
theorem t29665_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,0,4,0,6] [] [] t29665 = true := by
  dsimp only [t29665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57882_ok]
  decide +kernel
def t29664 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t29664_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,4,0,6] [7] [] t29664 = true := by
  decide +kernel
def t29663 : CertTree := (.branch false t57877 [(2,t57878),(3,t57879),(4,t57880),(6,t57881)])
theorem t29663_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,4,6,7] [] [] t29663 = true := by
  dsimp only [t29663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57877_ok,t57878_ok,t57879_ok,t57880_ok,t57881_ok]
  decide +kernel
def t29662 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29662_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,7,4,6,0] [] [] t29662 = true := by
  decide +kernel
def t29661 : CertTree := (.branch false t57872 [(2,t57873),(3,t57874),(6,t57875),(9,t57876)])
theorem t29661_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,0,4,6,0] [] [] t29661 = true := by
  dsimp only [t29661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57872_ok,t57873_ok,t57874_ok,t57875_ok,t57876_ok]
  decide +kernel
def t29660 : CertTree := (.branch false t57867 [(2,t57868),(4,t57869),(6,t57870),(9,t57871)])
theorem t29660_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,0,4,6,0] [] [] t29660 = true := by
  dsimp only [t29660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57867_ok,t57868_ok,t57869_ok,t57870_ok,t57871_ok]
  decide +kernel
def t29659 : CertTree := (.conflictDup 0 3 7 9)
theorem t29659_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,0,4,6,0] [] [] t29659 = true := by
  decide +kernel
def t29658 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t29658_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,4,6,0] [7] [] t29658 = true := by
  decide +kernel
def t29657 : CertTree := (.branch false t57862 [(2,t57863),(3,t57864),(6,t57865),(8,t57866)])
theorem t29657_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,4,0,7] [] [] t29657 = true := by
  dsimp only [t29657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57862_ok,t57863_ok,t57864_ok,t57865_ok,t57866_ok]
  decide +kernel
def t29656 : CertTree := (.conflictDup 4 6 7 9)
theorem t29656_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,4,7,0] [] [] t29656 = true := by
  decide +kernel
def t29655 : CertTree := (.conflictDup 4 6 6 8)
theorem t29655_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,7,4,0,0] [] [] t29655 = true := by
  decide +kernel
def t29654 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29654_ok : checkTreeNode 11 72 8 [2,1,0,7,6,5,0,4,0,0] [] [] t29654 = true := by
  decide +kernel
def t29653 : CertTree := (.dual 16 [(1,p 0x1554a4a0a92730939468c41862083102),(4,p 0x2a992940739c2108),(8,p 0x5294)] [])
theorem t29653_ok : checkTreeNode 11 72 8 [2,1,7,0,6,5,0,4,0,0] [] [] t29653 = true := by
  decide +kernel
def t29652 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t29652_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,4,0,0] [7] [] t29652 = true := by
  decide +kernel
def t29651 : CertTree := (.branch false t57857 [(2,t57858),(4,t57859),(6,t57860),(8,t57861)])
theorem t29651_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,4,0,7] [] [] t29651 = true := by
  dsimp only [t29651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57857_ok,t57858_ok,t57859_ok,t57860_ok,t57861_ok]
  decide +kernel
def t29650 : CertTree := (.branch false t57852 [(2,t57853),(4,t57854),(6,t57855),(9,t57856)])
theorem t29650_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,4,7,0] [] [] t29650 = true := by
  dsimp only [t29650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57852_ok,t57853_ok,t57854_ok,t57855_ok,t57856_ok]
  decide +kernel
def t29649 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29649_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,7,4,0,0] [] [] t29649 = true := by
  decide +kernel
def t29648 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29648_ok : checkTreeNode 11 72 8 [2,1,0,6,7,5,0,4,0,0] [] [] t29648 = true := by
  decide +kernel
def t29647 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29647_ok : checkTreeNode 11 72 8 [2,1,7,6,0,5,0,4,0,0] [] [] t29647 = true := by
  decide +kernel
def t29646 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t29646_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,4,0,0] [7] [] t29646 = true := by
  decide +kernel
def t12276 : CertTree := (.branch false t29664 [(2,t29665),(3,t29666),(4,t29667),(6,t29668),(8,t29669)])
theorem t12276_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,4,0,6] [] [] t12276 = true := by
  dsimp only [t12276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29664_ok,t29665_ok,t29666_ok,t29667_ok,t29668_ok,t29669_ok]
  decide +kernel
def t12275 : CertTree := (.branch false t29658 [(2,t29659),(3,t29660),(4,t29661),(6,t29662),(9,t29663)])
theorem t12275_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,4,6,0] [] [] t12275 = true := by
  dsimp only [t12275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29658_ok,t29659_ok,t29660_ok,t29661_ok,t29662_ok,t29663_ok]
  decide +kernel
def t12274 : CertTree := (.dual 9997 [(192,p 0x2aa94940a49c524c44f34518828c2),(577,p 0x2aa94940a49c524c44f24418820c2),(769,p 0x1554a4a04a4e44b24418820c2)] [])
theorem t12274_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,6,4,0,0] [] [] t12274 = true := by
  decide +kernel
def t12273 : CertTree := (.branch false t29652 [(2,t29653),(3,t29654),(6,t29655),(8,t29656),(9,t29657)])
theorem t12273_ok : checkTreeNode 11 72 7 [2,1,0,0,6,5,0,4,0,0] [] [] t12273 = true := by
  dsimp only [t12273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29652_ok,t29653_ok,t29654_ok,t29655_ok,t29656_ok,t29657_ok]
  decide +kernel
def t12272 : CertTree := (.branch false t29646 [(2,t29647),(4,t29648),(6,t29649),(8,t29650),(9,t29651)])
theorem t12272_ok : checkTreeNode 11 72 7 [2,1,0,6,0,5,0,4,0,0] [] [] t12272 = true := by
  dsimp only [t12272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29646_ok,t29647_ok,t29648_ok,t29649_ok,t29650_ok,t29651_ok]
  decide +kernel
def t12271 : CertTree := (.dual 10001 [(1667,p 0x2aa94941120e61a58841842082102),(1666,p 0xaa64a5020e71a2108),(1667,p 0xa528294a)] [])
theorem t12271_ok : checkTreeNode 11 72 7 [2,1,6,0,0,5,0,4,0,0] [] [] t12271 = true := by
  decide +kernel
def t12270 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t12270_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,4,0,0] [6] [] t12270 = true := by
  decide +kernel
def t3838 : CertTree := (.branch false t12270 [(2,t12271),(3,t12272),(4,t12273),(6,t12274),(8,t12275),(9,t12276)])
theorem t3838_ok : checkTreeNode 11 72 6 [2,1,0,0,0,5,0,4,0,0] [] [] t3838 = true := by
  dsimp only [t3838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12270_ok,t12271_ok,t12272_ok,t12273_ok,t12274_ok,t12275_ok,t12276_ok]
  decide +kernel
end Pure11L72
