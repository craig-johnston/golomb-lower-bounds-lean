import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230250 : CertTree := (.conflictDup 1 4 7 10)
theorem t230250_ok : checkTreeNode 11 72 18 [2,4,17,1,8,5,11,12,3,7] [] [] t230250 = true := by
  decide +kernel
def t230249 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230249_ok : checkTreeNode 11 72 18 [2,4,0,1,8,5,11,12,3,7] [17] [] t230249 = true := by
  decide +kernel
def t229643 : CertTree := (.branch false t230249 [(2,t230250)])
theorem t229643_ok : checkTreeNode 11 72 17 [2,4,0,1,8,5,11,12,3,7] [] [] t229643 = true := by
  dsimp only [t229643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230249_ok,t230250_ok]
  decide +kernel
def t228097 : CertTree := (.advance 5 7 t229643)
theorem t228097_ok : checkTreeNode 11 72 16 [2,4,0,1,8,5,11,12,3,7] [] [] t228097 = true := by
  dsimp only [t228097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229643_ok]
  decide +kernel
def t225054 : CertTree := (.conflictDup 2 4 7 10)
theorem t225054_ok : checkTreeNode 11 72 15 [2,4,14,1,12,9,11,5,3,7] [] [] t225054 = true := by
  decide +kernel
def t225053 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225053_ok : checkTreeNode 11 72 15 [2,4,0,1,12,9,11,5,3,7] [14] [] t225053 = true := by
  decide +kernel
def t225052 : CertTree := (.advance 7 9 t228097)
theorem t225052_ok : checkTreeNode 11 72 15 [2,4,0,1,8,5,11,12,3,7] [] [] t225052 = true := by
  dsimp only [t225052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228097_ok]
  decide +kernel
def t218368 : CertTree := (.conflictDup 4 6 6 10)
theorem t218368_ok : checkTreeNode 11 72 14 [2,4,0,1,11,13,9,7,3,5] [] [] t218368 = true := by
  decide +kernel
def t218367 : CertTree := (.conflictDup 0 3 6 9)
theorem t218367_ok : checkTreeNode 11 72 14 [2,4,13,1,11,0,9,7,3,5] [] [] t218367 = true := by
  decide +kernel
def t218366 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t218366_ok : checkTreeNode 11 72 14 [2,4,0,1,11,0,9,7,3,5] [13] [] t218366 = true := by
  decide +kernel
def t218365 : CertTree := (.conflictDup 4 6 6 8)
theorem t218365_ok : checkTreeNode 11 72 14 [2,4,0,1,11,9,13,7,3,5] [] [] t218365 = true := by
  decide +kernel
def t218364 : CertTree := (.conflictDup 0 4 4 6)
theorem t218364_ok : checkTreeNode 11 72 14 [2,4,13,1,11,9,0,7,3,5] [] [] t218364 = true := by
  decide +kernel
def t218363 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t218363_ok : checkTreeNode 11 72 14 [2,4,0,1,11,9,0,7,3,5] [13] [] t218363 = true := by
  decide +kernel
def t218362 : CertTree := (.conflictDup 3 6 6 10)
theorem t218362_ok : checkTreeNode 11 72 14 [2,4,0,1,10,13,7,9,3,5] [] [] t218362 = true := by
  decide +kernel
def t218361 : CertTree := (.conflictDup 1 3 7 10)
theorem t218361_ok : checkTreeNode 11 72 14 [2,4,13,1,10,0,7,9,3,5] [] [] t218361 = true := by
  decide +kernel
def t218360 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218360_ok : checkTreeNode 11 72 14 [2,4,0,1,10,0,7,9,3,5] [13] [] t218360 = true := by
  decide +kernel
def t218359 : CertTree := (.conflictDup 0 4 7 10)
theorem t218359_ok : checkTreeNode 11 72 14 [2,4,13,1,10,7,9,12,3,5] [] [] t218359 = true := by
  decide +kernel
def t218358 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218358_ok : checkTreeNode 11 72 14 [2,4,0,1,10,7,9,12,3,5] [13] [] t218358 = true := by
  decide +kernel
def t218357 : CertTree := (.conflictDup 0 4 7 10)
theorem t218357_ok : checkTreeNode 11 72 14 [2,4,13,1,9,7,11,12,3,5] [] [] t218357 = true := by
  decide +kernel
def t218356 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218356_ok : checkTreeNode 11 72 14 [2,4,0,1,9,7,11,12,3,5] [13] [] t218356 = true := by
  decide +kernel
def t218355 : CertTree := (.branch false t225053 [(2,t225054)])
theorem t218355_ok : checkTreeNode 11 72 14 [2,4,0,1,12,9,11,5,3,7] [] [] t218355 = true := by
  dsimp only [t218355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225053_ok,t225054_ok]
  decide +kernel
def t218354 : CertTree := (.conflictDup 3 6 6 9)
theorem t218354_ok : checkTreeNode 11 72 14 [2,4,0,1,11,9,13,5,3,7] [] [] t218354 = true := by
  decide +kernel
def t218353 : CertTree := (.conflictDup 0 4 4 6)
theorem t218353_ok : checkTreeNode 11 72 14 [2,4,13,1,11,9,0,5,3,7] [] [] t218353 = true := by
  decide +kernel
def t218352 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218352_ok : checkTreeNode 11 72 14 [2,4,0,1,11,9,0,5,3,7] [13] [] t218352 = true := by
  decide +kernel
def t218351 : CertTree := (.advance 3 6 t225052)
theorem t218351_ok : checkTreeNode 11 72 14 [2,4,0,1,8,5,11,12,3,7] [] [] t218351 = true := by
  dsimp only [t218351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225052_ok]
  decide +kernel
def t204173 : CertTree := (.conflictDup 3 6 6 10)
theorem t204173_ok : checkTreeNode 11 72 13 [2,4,0,1,12,11,9,7,3,5] [] [] t204173 = true := by
  decide +kernel
def t204172 : CertTree := (.conflictDup 0 4 6 9)
theorem t204172_ok : checkTreeNode 11 72 13 [2,4,12,1,0,11,9,7,3,5] [] [] t204172 = true := by
  decide +kernel
def t204171 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204171_ok : checkTreeNode 11 72 13 [2,4,0,1,0,11,9,7,3,5] [12] [] t204171 = true := by
  decide +kernel
def t204170 : CertTree := (.branch false t218366 [(2,t218367),(5,t218368)])
theorem t204170_ok : checkTreeNode 11 72 13 [2,4,0,1,11,0,9,7,3,5] [] [] t204170 = true := by
  dsimp only [t204170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218366_ok,t218367_ok,t218368_ok]
  decide +kernel
def t204169 : CertTree := (.conflictDup 4 6 6 9)
theorem t204169_ok : checkTreeNode 11 72 13 [2,4,0,1,12,9,11,7,3,5] [] [] t204169 = true := by
  decide +kernel
def t204168 : CertTree := (.conflictDup 0 3 6 8)
theorem t204168_ok : checkTreeNode 11 72 13 [2,4,12,1,0,9,11,7,3,5] [] [] t204168 = true := by
  decide +kernel
def t204167 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t204167_ok : checkTreeNode 11 72 13 [2,4,0,1,0,9,11,7,3,5] [12] [] t204167 = true := by
  decide +kernel
def t204166 : CertTree := (.branch false t218363 [(2,t218364),(6,t218365)])
theorem t204166_ok : checkTreeNode 11 72 13 [2,4,0,1,11,9,0,7,3,5] [] [] t204166 = true := by
  dsimp only [t204166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218363_ok,t218364_ok,t218365_ok]
  decide +kernel
def t204165 : CertTree := (.branch false t218360 [(2,t218361),(5,t218362)])
theorem t204165_ok : checkTreeNode 11 72 13 [2,4,0,1,10,0,7,9,3,5] [] [] t204165 = true := by
  dsimp only [t204165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218360_ok,t218361_ok,t218362_ok]
  decide +kernel
def t204164 : CertTree := (.conflictDup 3 6 7 10)
theorem t204164_ok : checkTreeNode 11 72 13 [2,4,0,1,10,9,7,12,3,5] [] [] t204164 = true := by
  decide +kernel
def t204163 : CertTree := (.conflictDup 1 3 5 7)
theorem t204163_ok : checkTreeNode 11 72 13 [2,4,12,1,10,9,7,0,3,5] [] [] t204163 = true := by
  decide +kernel
def t204162 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t204162_ok : checkTreeNode 11 72 13 [2,4,0,1,10,9,7,0,3,5] [12] [] t204162 = true := by
  decide +kernel
def t204161 : CertTree := (.conflictDup 5 7 7 10)
theorem t204161_ok : checkTreeNode 11 72 13 [2,4,0,1,9,12,7,11,3,5] [] [] t204161 = true := by
  decide +kernel
def t204160 : CertTree := (.conflictDup 0 4 7 10)
theorem t204160_ok : checkTreeNode 11 72 13 [2,4,12,1,9,0,7,11,3,5] [] [] t204160 = true := by
  decide +kernel
def t204159 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204159_ok : checkTreeNode 11 72 13 [2,4,0,1,9,0,7,11,3,5] [12] [] t204159 = true := by
  decide +kernel
def t204158 : CertTree := (.conflictDup 4 6 7 10)
theorem t204158_ok : checkTreeNode 11 72 13 [2,4,0,1,9,11,7,12,3,5] [] [] t204158 = true := by
  decide +kernel
def t204157 : CertTree := (.conflictDup 0 3 5 7)
theorem t204157_ok : checkTreeNode 11 72 13 [2,4,12,1,9,11,7,0,3,5] [] [] t204157 = true := by
  decide +kernel
def t204156 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t204156_ok : checkTreeNode 11 72 13 [2,4,0,1,9,11,7,0,3,5] [12] [] t204156 = true := by
  decide +kernel
def t204155 : CertTree := (.branch false t218358 [(2,t218359)])
theorem t204155_ok : checkTreeNode 11 72 13 [2,4,0,1,10,7,9,12,3,5] [] [] t204155 = true := by
  dsimp only [t204155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218358_ok,t218359_ok]
  decide +kernel
def t204154 : CertTree := (.conflictDup 1 3 5 7)
theorem t204154_ok : checkTreeNode 11 72 13 [2,4,12,1,10,7,9,0,3,5] [] [] t204154 = true := by
  decide +kernel
def t204153 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204153_ok : checkTreeNode 11 72 13 [2,4,0,1,10,7,9,0,3,5] [12] [] t204153 = true := by
  decide +kernel
def t204152 : CertTree := (.conflictDup 5 7 7 10)
theorem t204152_ok : checkTreeNode 11 72 13 [2,4,0,1,9,7,12,11,3,5] [] [] t204152 = true := by
  decide +kernel
def t204151 : CertTree := (.conflictDup 0 4 7 10)
theorem t204151_ok : checkTreeNode 11 72 13 [2,4,12,1,9,7,0,11,3,5] [] [] t204151 = true := by
  decide +kernel
def t204150 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t204150_ok : checkTreeNode 11 72 13 [2,4,0,1,9,7,0,11,3,5] [12] [] t204150 = true := by
  decide +kernel
def t204149 : CertTree := (.branch false t218356 [(2,t218357)])
theorem t204149_ok : checkTreeNode 11 72 13 [2,4,0,1,9,7,11,12,3,5] [] [] t204149 = true := by
  dsimp only [t204149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218356_ok,t218357_ok]
  decide +kernel
def t204148 : CertTree := (.conflictDup 0 3 5 7)
theorem t204148_ok : checkTreeNode 11 72 13 [2,4,12,1,9,7,11,0,3,5] [] [] t204148 = true := by
  decide +kernel
def t204147 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204147_ok : checkTreeNode 11 72 13 [2,4,0,1,9,7,11,0,3,5] [12] [] t204147 = true := by
  decide +kernel
def t204146 : CertTree := (.conflictDup 3 6 6 10)
theorem t204146_ok : checkTreeNode 11 72 13 [2,4,0,1,12,11,9,5,3,7] [] [] t204146 = true := by
  decide +kernel
def t204145 : CertTree := (.conflictDup 1 4 6 9)
theorem t204145_ok : checkTreeNode 11 72 13 [2,4,12,1,0,11,9,5,3,7] [] [] t204145 = true := by
  decide +kernel
def t204144 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204144_ok : checkTreeNode 11 72 13 [2,4,0,1,0,11,9,5,3,7] [12] [] t204144 = true := by
  decide +kernel
def t204143 : CertTree := (.advance 3 5 t218355)
theorem t204143_ok : checkTreeNode 11 72 13 [2,4,0,1,12,9,11,5,3,7] [] [] t204143 = true := by
  dsimp only [t204143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218355_ok]
  decide +kernel
def t204142 : CertTree := (.conflictDup 0 4 6 9)
theorem t204142_ok : checkTreeNode 11 72 13 [2,4,12,1,0,9,11,5,3,7] [] [] t204142 = true := by
  decide +kernel
def t204141 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204141_ok : checkTreeNode 11 72 13 [2,4,0,1,0,9,11,5,3,7] [12] [] t204141 = true := by
  decide +kernel
def t204140 : CertTree := (.branch false t218352 [(2,t218353),(6,t218354)])
theorem t204140_ok : checkTreeNode 11 72 13 [2,4,0,1,11,9,0,5,3,7] [] [] t204140 = true := by
  dsimp only [t204140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218352_ok,t218353_ok,t218354_ok]
  decide +kernel
def t204139 : CertTree := (.conflictDup 3 6 7 10)
theorem t204139_ok : checkTreeNode 11 72 13 [2,4,0,1,8,12,5,11,3,7] [] [] t204139 = true := by
  decide +kernel
def t204138 : CertTree := (.conflictDup 2 5 7 10)
theorem t204138_ok : checkTreeNode 11 72 13 [2,4,12,1,8,0,5,11,3,7] [] [] t204138 = true := by
  decide +kernel
def t204137 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204137_ok : checkTreeNode 11 72 13 [2,4,0,1,8,0,5,11,3,7] [12] [] t204137 = true := by
  decide +kernel
def t204136 : CertTree := (.conflictDup 3 6 6 9)
theorem t204136_ok : checkTreeNode 11 72 13 [2,4,0,1,8,11,5,12,3,7] [] [] t204136 = true := by
  decide +kernel
def t204135 : CertTree := (.conflictDup 1 3 5 7)
theorem t204135_ok : checkTreeNode 11 72 13 [2,4,12,1,8,11,5,0,3,7] [] [] t204135 = true := by
  decide +kernel
def t204134 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204134_ok : checkTreeNode 11 72 13 [2,4,0,1,8,11,5,0,3,7] [12] [] t204134 = true := by
  decide +kernel
def t204133 : CertTree := (.conflictDup 3 6 7 10)
theorem t204133_ok : checkTreeNode 11 72 13 [2,4,0,1,12,5,9,8,3,7] [] [] t204133 = true := by
  decide +kernel
def t204132 : CertTree := (.conflictDup 0 3 7 10)
theorem t204132_ok : checkTreeNode 11 72 13 [2,4,12,1,0,5,9,8,3,7] [] [] t204132 = true := by
  decide +kernel
def t204131 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204131_ok : checkTreeNode 11 72 13 [2,4,0,1,0,5,9,8,3,7] [12] [] t204131 = true := by
  decide +kernel
def t204130 : CertTree := (.advance 4 6 t218351)
theorem t204130_ok : checkTreeNode 11 72 13 [2,4,0,1,8,5,11,12,3,7] [] [] t204130 = true := by
  dsimp only [t204130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218351_ok]
  decide +kernel
def t204129 : CertTree := (.conflictDup 1 3 5 7)
theorem t204129_ok : checkTreeNode 11 72 13 [2,4,12,1,8,5,11,0,3,7] [] [] t204129 = true := by
  decide +kernel
def t204128 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204128_ok : checkTreeNode 11 72 13 [2,4,0,1,8,5,11,0,3,7] [12] [] t204128 = true := by
  decide +kernel
def t178563 : CertTree := (.branch false t204171 [(2,t204172),(4,t204173)])
theorem t178563_ok : checkTreeNode 11 72 12 [2,4,0,1,0,11,9,7,3,5] [] [] t178563 = true := by
  dsimp only [t178563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204171_ok,t204172_ok,t204173_ok]
  decide +kernel
def t178562 : CertTree := (.advance 3 5 t204170)
theorem t178562_ok : checkTreeNode 11 72 12 [2,4,0,1,11,0,9,7,3,5] [] [] t178562 = true := by
  dsimp only [t178562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204170_ok]
  decide +kernel
def t178561 : CertTree := (.conflictDup 1 3 7 10)
theorem t178561_ok : checkTreeNode 11 72 12 [2,4,11,1,0,0,9,7,3,5] [] [] t178561 = true := by
  decide +kernel
def t178560 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t178560_ok : checkTreeNode 11 72 12 [2,4,0,1,0,0,9,7,3,5] [11] [] t178560 = true := by
  decide +kernel
def t178559 : CertTree := (.branch false t204167 [(2,t204168),(4,t204169)])
theorem t178559_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,11,7,3,5] [] [] t178559 = true := by
  dsimp only [t178559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204167_ok,t204168_ok,t204169_ok]
  decide +kernel
def t178558 : CertTree := (.advance 3 5 t204166)
theorem t178558_ok : checkTreeNode 11 72 12 [2,4,0,1,11,9,0,7,3,5] [] [] t178558 = true := by
  dsimp only [t178558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204166_ok]
  decide +kernel
def t178557 : CertTree := (.conflictDup 1 3 7 10)
theorem t178557_ok : checkTreeNode 11 72 12 [2,4,11,1,0,9,0,7,3,5] [] [] t178557 = true := by
  decide +kernel
def t178556 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t178556_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,0,7,3,5] [11] [] t178556 = true := by
  decide +kernel
def t178555 : CertTree := (.advance 7 9 t204165)
theorem t178555_ok : checkTreeNode 11 72 12 [2,4,0,1,10,0,7,9,3,5] [] [] t178555 = true := by
  dsimp only [t178555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204165_ok]
  decide +kernel
def t178554 : CertTree := (.conflictDup 4 6 6 9)
theorem t178554_ok : checkTreeNode 11 72 12 [2,4,0,1,11,9,7,10,3,5] [] [] t178554 = true := by
  decide +kernel
def t178553 : CertTree := (.conflictDup 0 4 7 10)
theorem t178553_ok : checkTreeNode 11 72 12 [2,4,11,1,0,9,7,10,3,5] [] [] t178553 = true := by
  decide +kernel
def t178552 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178552_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,7,10,3,5] [11] [] t178552 = true := by
  decide +kernel
def t178551 : CertTree := (.branch false t204162 [(2,t204163),(7,t204164)])
theorem t178551_ok : checkTreeNode 11 72 12 [2,4,0,1,10,9,7,0,3,5] [] [] t178551 = true := by
  dsimp only [t178551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204162_ok,t204163_ok,t204164_ok]
  decide +kernel
def t178550 : CertTree := (.branch false t204159 [(2,t204160),(5,t204161)])
theorem t178550_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,7,11,3,5] [] [] t178550 = true := by
  dsimp only [t178550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204159_ok,t204160_ok,t204161_ok]
  decide +kernel
def t178549 : CertTree := (.branch false t204156 [(2,t204157),(7,t204158)])
theorem t178549_ok : checkTreeNode 11 72 12 [2,4,0,1,9,11,7,0,3,5] [] [] t178549 = true := by
  dsimp only [t178549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204156_ok,t204157_ok,t204158_ok]
  decide +kernel
def t178548 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t178548_ok : checkTreeNode 11 72 12 [2,4,11,1,9,0,7,0,3,5] [] [] t178548 = true := by
  decide +kernel
def t178547 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178547_ok : checkTreeNode 11 72 12 [2,4,0,1,9,0,7,0,3,5] [11] [] t178547 = true := by
  decide +kernel
def t178546 : CertTree := (.conflictDup 4 6 7 10)
theorem t178546_ok : checkTreeNode 11 72 12 [2,4,0,1,11,7,9,10,3,5] [] [] t178546 = true := by
  decide +kernel
def t178545 : CertTree := (.conflictDup 0 4 7 10)
theorem t178545_ok : checkTreeNode 11 72 12 [2,4,11,1,0,7,9,10,3,5] [] [] t178545 = true := by
  decide +kernel
def t178544 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178544_ok : checkTreeNode 11 72 12 [2,4,0,1,0,7,9,10,3,5] [11] [] t178544 = true := by
  decide +kernel
def t178543 : CertTree := (.branch false t204153 [(2,t204154),(7,t204155)])
theorem t178543_ok : checkTreeNode 11 72 12 [2,4,0,1,10,7,9,0,3,5] [] [] t178543 = true := by
  dsimp only [t178543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204153_ok,t204154_ok,t204155_ok]
  decide +kernel
def t178542 : CertTree := (.branch false t204150 [(2,t204151),(6,t204152)])
theorem t178542_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,0,11,3,5] [] [] t178542 = true := by
  dsimp only [t178542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204150_ok,t204151_ok,t204152_ok]
  decide +kernel
def t178541 : CertTree := (.branch false t204147 [(2,t204148),(7,t204149)])
theorem t178541_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,11,0,3,5] [] [] t178541 = true := by
  dsimp only [t178541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204147_ok,t204148_ok,t204149_ok]
  decide +kernel
def t178540 : CertTree := (.conflictDup 1 4 4 6)
theorem t178540_ok : checkTreeNode 11 72 12 [2,4,11,1,9,7,0,0,3,5] [] [] t178540 = true := by
  decide +kernel
def t178539 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t178539_ok : checkTreeNode 11 72 12 [2,4,0,1,9,7,0,0,3,5] [11] [] t178539 = true := by
  decide +kernel
def t178538 : CertTree := (.branch false t204144 [(2,t204145),(4,t204146)])
theorem t178538_ok : checkTreeNode 11 72 12 [2,4,0,1,0,11,9,5,3,7] [] [] t178538 = true := by
  dsimp only [t178538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204144_ok,t204145_ok,t204146_ok]
  decide +kernel
def t178537 : CertTree := (.dual 2 [(1,p 0x631820c6),(1,p 0x318c)] [])
theorem t178537_ok : checkTreeNode 11 72 12 [2,4,0,1,11,0,9,5,3,7] [] [] t178537 = true := by
  decide +kernel
def t178536 : CertTree := (.conflictDup 1 3 7 10)
theorem t178536_ok : checkTreeNode 11 72 12 [2,4,11,1,0,0,9,5,3,7] [] [] t178536 = true := by
  decide +kernel
def t178535 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t178535_ok : checkTreeNode 11 72 12 [2,4,0,1,0,0,9,5,3,7] [11] [] t178535 = true := by
  decide +kernel
def t178534 : CertTree := (.branch false t204141 [(2,t204142),(4,t204143)])
theorem t178534_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,11,5,3,7] [] [] t178534 = true := by
  dsimp only [t178534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204141_ok,t204142_ok,t204143_ok]
  decide +kernel
def t178533 : CertTree := (.advance 3 5 t204140)
theorem t178533_ok : checkTreeNode 11 72 12 [2,4,0,1,11,9,0,5,3,7] [] [] t178533 = true := by
  dsimp only [t178533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204140_ok]
  decide +kernel
def t178532 : CertTree := (.conflictDup 1 3 7 10)
theorem t178532_ok : checkTreeNode 11 72 12 [2,4,11,1,0,9,0,5,3,7] [] [] t178532 = true := by
  decide +kernel
def t178531 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t178531_ok : checkTreeNode 11 72 12 [2,4,0,1,0,9,0,5,3,7] [11] [] t178531 = true := by
  decide +kernel
def t178530 : CertTree := (.branch false t204137 [(2,t204138),(5,t204139)])
theorem t178530_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,5,11,3,7] [] [] t178530 = true := by
  dsimp only [t178530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204137_ok,t204138_ok,t204139_ok]
  decide +kernel
def t178529 : CertTree := (.branch false t204134 [(2,t204135),(7,t204136)])
theorem t178529_ok : checkTreeNode 11 72 12 [2,4,0,1,8,11,5,0,3,7] [] [] t178529 = true := by
  dsimp only [t178529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204134_ok,t204135_ok,t204136_ok]
  decide +kernel
def t178528 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178528_ok : checkTreeNode 11 72 12 [2,4,11,1,8,0,5,0,3,7] [] [] t178528 = true := by
  decide +kernel
def t178527 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t178527_ok : checkTreeNode 11 72 12 [2,4,0,1,8,0,5,0,3,7] [11] [] t178527 = true := by
  decide +kernel
def t178526 : CertTree := (.branch false t204131 [(2,t204132),(4,t204133)])
theorem t178526_ok : checkTreeNode 11 72 12 [2,4,0,1,0,5,9,8,3,7] [] [] t178526 = true := by
  dsimp only [t178526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204131_ok,t204132_ok,t204133_ok]
  decide +kernel
def t178525 : CertTree := (.conflictDup 3 6 7 9)
theorem t178525_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,0,11,3,7] [] [] t178525 = true := by
  decide +kernel
def t178524 : CertTree := (.branch false t204128 [(2,t204129),(7,t204130)])
theorem t178524_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,11,0,3,7] [] [] t178524 = true := by
  dsimp only [t178524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204128_ok,t204129_ok,t204130_ok]
  decide +kernel
def t178523 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t178523_ok : checkTreeNode 11 72 12 [2,4,11,1,8,5,0,0,3,7] [] [] t178523 = true := by
  decide +kernel
def t178522 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t178522_ok : checkTreeNode 11 72 12 [2,4,0,1,8,5,0,0,3,7] [11] [] t178522 = true := by
  decide +kernel
def t144698 : CertTree := (.branch false t178560 [(2,t178561),(4,t178562),(5,t178563)])
theorem t144698_ok : checkTreeNode 11 72 11 [2,4,0,1,0,0,9,7,3,5] [] [] t144698 = true := by
  dsimp only [t144698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178560_ok,t178561_ok,t178562_ok,t178563_ok]
  decide +kernel
def t144697 : CertTree := (.branch false t178556 [(2,t178557),(4,t178558),(6,t178559)])
theorem t144697_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,0,7,3,5] [] [] t144697 = true := by
  dsimp only [t144697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178556_ok,t178557_ok,t178558_ok,t178559_ok]
  decide +kernel
def t144696 : CertTree := (.conflictDup 5 7 7 10)
theorem t144696_ok : checkTreeNode 11 72 11 [2,4,0,1,0,10,7,9,3,5] [] [] t144696 = true := by
  decide +kernel
def t144695 : CertTree := (.advance 3 5 t178555)
theorem t144695_ok : checkTreeNode 11 72 11 [2,4,0,1,10,0,7,9,3,5] [] [] t144695 = true := by
  dsimp only [t144695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178555_ok]
  decide +kernel
def t144694 : CertTree := (.conflictDup 0 4 7 10)
theorem t144694_ok : checkTreeNode 11 72 11 [2,4,10,1,0,0,7,9,3,5] [] [] t144694 = true := by
  decide +kernel
def t144693 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144693_ok : checkTreeNode 11 72 11 [2,4,0,1,0,0,7,9,3,5] [10] [] t144693 = true := by
  decide +kernel
def t144692 : CertTree := (.branch false t178552 [(2,t178553),(4,t178554)])
theorem t144692_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,7,10,3,5] [] [] t144692 = true := by
  dsimp only [t144692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178552_ok,t178553_ok,t178554_ok]
  decide +kernel
def t144691 : CertTree := (.advance 3 5 t178551)
theorem t144691_ok : checkTreeNode 11 72 11 [2,4,0,1,10,9,7,0,3,5] [] [] t144691 = true := by
  dsimp only [t144691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178551_ok]
  decide +kernel
def t144690 : CertTree := (.conflictDup 0 3 5 7)
theorem t144690_ok : checkTreeNode 11 72 11 [2,4,10,1,0,9,7,0,3,5] [] [] t144690 = true := by
  decide +kernel
def t144689 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t144689_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,7,0,3,5] [10] [] t144689 = true := by
  decide +kernel
def t144688 : CertTree := (.branch false t178547 [(2,t178548),(5,t178549),(7,t178550)])
theorem t144688_ok : checkTreeNode 11 72 11 [2,4,0,1,9,0,7,0,3,5] [] [] t144688 = true := by
  dsimp only [t144688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178547_ok,t178548_ok,t178549_ok,t178550_ok]
  decide +kernel
def t144687 : CertTree := (.conflictDup 5 7 7 10)
theorem t144687_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,10,9,3,5] [] [] t144687 = true := by
  decide +kernel
def t144686 : CertTree := (.conflictDup 4 6 7 10)
theorem t144686_ok : checkTreeNode 11 72 11 [2,4,0,1,10,7,0,9,3,5] [] [] t144686 = true := by
  decide +kernel
def t144685 : CertTree := (.conflictDup 0 4 7 10)
theorem t144685_ok : checkTreeNode 11 72 11 [2,4,10,1,0,7,0,9,3,5] [] [] t144685 = true := by
  decide +kernel
def t144684 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t144684_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,0,9,3,5] [10] [] t144684 = true := by
  decide +kernel
def t144683 : CertTree := (.branch false t178544 [(2,t178545),(4,t178546)])
theorem t144683_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,9,10,3,5] [] [] t144683 = true := by
  dsimp only [t144683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178544_ok,t178545_ok,t178546_ok]
  decide +kernel
def t144682 : CertTree := (.advance 3 5 t178543)
theorem t144682_ok : checkTreeNode 11 72 11 [2,4,0,1,10,7,9,0,3,5] [] [] t144682 = true := by
  dsimp only [t144682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178543_ok]
  decide +kernel
def t144681 : CertTree := (.conflictDup 0 3 5 7)
theorem t144681_ok : checkTreeNode 11 72 11 [2,4,10,1,0,7,9,0,3,5] [] [] t144681 = true := by
  decide +kernel
def t144680 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t144680_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,9,0,3,5] [10] [] t144680 = true := by
  decide +kernel
def t144679 : CertTree := (.branch false t178539 [(2,t178540),(6,t178541),(7,t178542)])
theorem t144679_ok : checkTreeNode 11 72 11 [2,4,0,1,9,7,0,0,3,5] [] [] t144679 = true := by
  dsimp only [t144679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178539_ok,t178540_ok,t178541_ok,t178542_ok]
  decide +kernel
def t144678 : CertTree := (.branch false t178535 [(2,t178536),(4,t178537),(5,t178538)])
theorem t144678_ok : checkTreeNode 11 72 11 [2,4,0,1,0,0,9,5,3,7] [] [] t144678 = true := by
  dsimp only [t144678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178535_ok,t178536_ok,t178537_ok,t178538_ok]
  decide +kernel
def t144677 : CertTree := (.branch false t178531 [(2,t178532),(4,t178533),(6,t178534)])
theorem t144677_ok : checkTreeNode 11 72 11 [2,4,0,1,0,9,0,5,3,7] [] [] t144677 = true := by
  dsimp only [t144677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178531_ok,t178532_ok,t178533_ok,t178534_ok]
  decide +kernel
def t144676 : CertTree := (.conflictDup 5 7 7 10)
theorem t144676_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,10,5,3,9] [] [] t144676 = true := by
  decide +kernel
def t144675 : CertTree := (.conflictDup 4 6 7 10)
theorem t144675_ok : checkTreeNode 11 72 11 [2,4,0,1,10,7,0,5,3,9] [] [] t144675 = true := by
  decide +kernel
def t144674 : CertTree := (.conflictDup 0 4 7 10)
theorem t144674_ok : checkTreeNode 11 72 11 [2,4,10,1,0,7,0,5,3,9] [] [] t144674 = true := by
  decide +kernel
def t144673 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144673_ok : checkTreeNode 11 72 11 [2,4,0,1,0,7,0,5,3,9] [10] [] t144673 = true := by
  decide +kernel
def t144672 : CertTree := (.branch false t178527 [(2,t178528),(5,t178529),(7,t178530)])
theorem t144672_ok : checkTreeNode 11 72 11 [2,4,0,1,8,0,5,0,3,7] [] [] t144672 = true := by
  dsimp only [t144672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178527_ok,t178528_ok,t178529_ok,t178530_ok]
  decide +kernel
def t144671 : CertTree := (.advance 7 9 t178526)
theorem t144671_ok : checkTreeNode 11 72 11 [2,4,0,1,0,5,9,8,3,7] [] [] t144671 = true := by
  dsimp only [t144671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178526_ok]
  decide +kernel
def t144670 : CertTree := (.branch false t178522 [(2,t178523),(6,t178524),(7,t178525)])
theorem t144670_ok : checkTreeNode 11 72 11 [2,4,0,1,8,5,0,0,3,7] [] [] t144670 = true := by
  dsimp only [t144670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178522_ok,t178523_ok,t178524_ok,t178525_ok]
  decide +kernel
def t105497 : CertTree := (.advance 7 9 t144698)
theorem t105497_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,9,7,3,5] [] [] t105497 = true := by
  dsimp only [t105497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144698_ok]
  decide +kernel
def t105496 : CertTree := (.advance 7 9 t144697)
theorem t105496_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,0,7,3,5] [] [] t105496 = true := by
  dsimp only [t105496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144697_ok]
  decide +kernel
def t105495 : CertTree := (.conflictDup 3 5 7 9)
theorem t105495_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,0,7,3,5] [] [] t105495 = true := by
  decide +kernel
def t105494 : CertTree := (.conflictDup 0 3 7 10)
theorem t105494_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,0,7,3,5] [] [] t105494 = true := by
  decide +kernel
def t105493 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t105493_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,0,7,3,5] [9] [] t105493 = true := by
  decide +kernel
def t105492 : CertTree := (.branch false t144693 [(2,t144694),(4,t144695),(5,t144696)])
theorem t105492_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,7,9,3,5] [] [] t105492 = true := by
  dsimp only [t105492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144693_ok,t144694_ok,t144695_ok,t144696_ok]
  decide +kernel
def t105491 : CertTree := (.branch false t144689 [(2,t144690),(4,t144691),(7,t144692)])
theorem t105491_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,7,0,3,5] [] [] t105491 = true := by
  dsimp only [t105491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144689_ok,t144690_ok,t144691_ok,t144692_ok]
  decide +kernel
def t105490 : CertTree := (.advance 3 5 t144688)
theorem t105490_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,7,0,3,5] [] [] t105490 = true := by
  dsimp only [t105490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144688_ok]
  decide +kernel
def t105489 : CertTree := (.dual 10000 [(3333,p 0x14840f2c52902946),(3334,p 0x318c)] [])
theorem t105489_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,7,0,3,5] [] [] t105489 = true := by
  decide +kernel
def t105488 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t105488_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,7,0,3,5] [9] [] t105488 = true := by
  decide +kernel
def t105487 : CertTree := (.branch false t144684 [(2,t144685),(4,t144686),(6,t144687)])
theorem t105487_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,0,9,3,5] [] [] t105487 = true := by
  dsimp only [t105487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144684_ok,t144685_ok,t144686_ok,t144687_ok]
  decide +kernel
def t105486 : CertTree := (.branch false t144680 [(2,t144681),(4,t144682),(7,t144683)])
theorem t105486_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,9,0,3,5] [] [] t105486 = true := by
  dsimp only [t105486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144680_ok,t144681_ok,t144682_ok,t144683_ok]
  decide +kernel
def t105485 : CertTree := (.advance 3 5 t144679)
theorem t105485_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,0,0,3,5] [] [] t105485 = true := by
  dsimp only [t105485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144679_ok]
  decide +kernel
def t105484 : CertTree := (.dual 10000 [(2222,p 0xa9e39cc3452902946),(1111,p 0x153c7398294a),(3334,p 0x39ce)] [])
theorem t105484_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,0,0,3,5] [] [] t105484 = true := by
  decide +kernel
def t105483 : CertTree := (.dual 7 [(1,p 0x55520e61e31482c418820c2)] [])
theorem t105483_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,0,0,3,5] [9] [] t105483 = true := by
  decide +kernel
def t105482 : CertTree := (.advance 8 10 t144678)
theorem t105482_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,9,5,3,7] [] [] t105482 = true := by
  dsimp only [t105482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144678_ok]
  decide +kernel
def t105481 : CertTree := (.advance 8 10 t144677)
theorem t105481_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,0,5,3,7] [] [] t105481 = true := by
  dsimp only [t105481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144677_ok]
  decide +kernel
def t105480 : CertTree := (.conflictDup 3 5 8 10)
theorem t105480_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,0,5,3,7] [] [] t105480 = true := by
  decide +kernel
def t105479 : CertTree := (.conflictDup 2 4 8 10)
theorem t105479_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,0,5,3,7] [] [] t105479 = true := by
  decide +kernel
def t105478 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t105478_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,0,5,3,7] [9] [] t105478 = true := by
  decide +kernel
def t105477 : CertTree := (.branch false t144673 [(2,t144674),(4,t144675),(6,t144676)])
theorem t105477_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,0,5,3,9] [] [] t105477 = true := by
  dsimp only [t105477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144673_ok,t144674_ok,t144675_ok,t144676_ok]
  decide +kernel
def t105476 : CertTree := (.dual 10004 [(78,p 0xa94a48a520528e294626494834618828c2),(310,p 0x54a524529029471e31482c418820c2),(930,p 0x54a524529029471a31482c418820c2),(232,p 0x54a524529034629020c6),(698,p 0x2a52922948162948),(1861,p 0x5294)] [])
theorem t105476_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,9,5,3,0] [] [] t105476 = true := by
  decide +kernel
def t105475 : CertTree := (.dual 9999 [(638,p 0xa94a48a520a94730939441c834618830c2),(213,p 0x54a52452904c939841ca34618828c2)] [])
theorem t105475_ok : checkTreeNode 11 72 10 [2,4,0,1,9,7,0,5,3,0] [] [] t105475 = true := by
  decide +kernel
def t105474 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t105474_ok : checkTreeNode 11 72 10 [2,4,9,1,0,7,0,5,3,0] [] [] t105474 = true := by
  decide +kernel
def t105473 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t105473_ok : checkTreeNode 11 72 10 [2,4,0,1,0,7,0,5,3,0] [9] [] t105473 = true := by
  decide +kernel
def t105472 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105472_ok : checkTreeNode 11 72 10 [2,4,0,1,0,9,5,8,3,7] [] [] t105472 = true := by
  decide +kernel
def t105471 : CertTree := (.conflictDup 3 5 8 10)
theorem t105471_ok : checkTreeNode 11 72 10 [2,4,0,1,9,0,5,8,3,7] [] [] t105471 = true := by
  decide +kernel
def t105470 : CertTree := (.conflictDup 2 4 8 10)
theorem t105470_ok : checkTreeNode 11 72 10 [2,4,9,1,0,0,5,8,3,7] [] [] t105470 = true := by
  decide +kernel
def t105469 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105469_ok : checkTreeNode 11 72 10 [2,4,0,1,0,0,5,8,3,7] [9] [] t105469 = true := by
  decide +kernel
def t105468 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105468_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,5,9,3,7] [] [] t105468 = true := by
  decide +kernel
def t105467 : CertTree := (.conflictDup 3 5 8 10)
theorem t105467_ok : checkTreeNode 11 72 10 [2,4,0,1,9,8,5,0,3,7] [] [] t105467 = true := by
  decide +kernel
def t105466 : CertTree := (.conflictDup 2 4 8 10)
theorem t105466_ok : checkTreeNode 11 72 10 [2,4,9,1,0,8,5,0,3,7] [] [] t105466 = true := by
  decide +kernel
def t105465 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105465_ok : checkTreeNode 11 72 10 [2,4,0,1,0,8,5,0,3,7] [9] [] t105465 = true := by
  decide +kernel
def t105464 : CertTree := (.advance 8 10 t144672)
theorem t105464_ok : checkTreeNode 11 72 10 [2,4,0,1,8,0,5,0,3,7] [] [] t105464 = true := by
  dsimp only [t105464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144672_ok]
  decide +kernel
def t105463 : CertTree := (.advance 8 10 t144671)
theorem t105463_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,9,8,3,7] [] [] t105463 = true := by
  dsimp only [t105463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144671_ok]
  decide +kernel
def t105462 : CertTree := (.conflictDup 3 5 8 10)
theorem t105462_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,0,8,3,7] [] [] t105462 = true := by
  decide +kernel
def t105461 : CertTree := (.conflictDup 2 4 8 10)
theorem t105461_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,0,8,3,7] [] [] t105461 = true := by
  decide +kernel
def t105460 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105460_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,0,8,3,7] [9] [] t105460 = true := by
  decide +kernel
def t105459 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105459_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,8,9,3,7] [] [] t105459 = true := by
  decide +kernel
def t105458 : CertTree := (.conflictDup 3 5 8 10)
theorem t105458_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,8,0,3,7] [] [] t105458 = true := by
  decide +kernel
def t105457 : CertTree := (.conflictDup 2 4 8 10)
theorem t105457_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,8,0,3,7] [] [] t105457 = true := by
  decide +kernel
def t105456 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105456_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,8,0,3,7] [9] [] t105456 = true := by
  decide +kernel
def t105455 : CertTree := (.advance 8 10 t144670)
theorem t105455_ok : checkTreeNode 11 72 10 [2,4,0,1,8,5,0,0,3,7] [] [] t105455 = true := by
  dsimp only [t105455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144670_ok]
  decide +kernel
def t105454 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105454_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,9,7,3,8] [] [] t105454 = true := by
  decide +kernel
def t105453 : CertTree := (.conflictDup 3 5 7 9)
theorem t105453_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,0,7,3,8] [] [] t105453 = true := by
  decide +kernel
def t105452 : CertTree := (.conflictDup 2 4 7 9)
theorem t105452_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,0,7,3,8] [] [] t105452 = true := by
  decide +kernel
def t105451 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105451_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,0,7,3,8] [9] [] t105451 = true := by
  decide +kernel
def t105450 : CertTree := (.conflictDup 5 7 7 9)
theorem t105450_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,7,9,3,8] [] [] t105450 = true := by
  decide +kernel
def t105449 : CertTree := (.dual 9998 [(513,p 0x1529071483094144a083c718830c2),(256,p 0x1529071483094144a0834618828c2)] [])
theorem t105449_ok : checkTreeNode 11 72 10 [2,4,0,1,9,5,7,0,3,8] [] [] t105449 = true := by
  decide +kernel
def t105448 : CertTree := (.dual 10004 [(455,p 0xa94838a41878e520628c3144),(454,p 0xa420314a),(2273,p 0x9420314a)] [])
theorem t105448_ok : checkTreeNode 11 72 10 [2,4,9,1,0,5,7,0,3,8] [] [] t105448 = true := by
  decide +kernel
def t105447 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105447_ok : checkTreeNode 11 72 10 [2,4,0,1,0,5,7,0,3,8] [9] [] t105447 = true := by
  decide +kernel
def t66431 : CertTree := (.branch false t105493 [(2,t105494),(4,t105495),(5,t105496),(6,t105497)])
theorem t66431_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,0,7,3,5] [] [] t66431 = true := by
  dsimp only [t66431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105493_ok,t105494_ok,t105495_ok,t105496_ok,t105497_ok]
  decide +kernel
def t66430 : CertTree := (.branch false t105488 [(2,t105489),(4,t105490),(5,t105491),(7,t105492)])
theorem t66430_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,7,0,3,5] [] [] t66430 = true := by
  dsimp only [t66430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105488_ok,t105489_ok,t105490_ok,t105491_ok,t105492_ok]
  decide +kernel
def t66429 : CertTree := (.branch false t105483 [(2,t105484),(4,t105485),(6,t105486),(7,t105487)])
theorem t66429_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,0,0,3,5] [] [] t66429 = true := by
  dsimp only [t66429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105483_ok,t105484_ok,t105485_ok,t105486_ok,t105487_ok]
  decide +kernel
def t66428 : CertTree := (.branch false t105478 [(2,t105479),(4,t105480),(5,t105481),(6,t105482)])
theorem t66428_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,0,5,3,7] [] [] t66428 = true := by
  dsimp only [t66428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105478_ok,t105479_ok,t105480_ok,t105481_ok,t105482_ok]
  decide +kernel
def t66427 : CertTree := (.branch false t105473 [(2,t105474),(4,t105475),(6,t105476),(9,t105477)])
theorem t66427_ok : checkTreeNode 11 72 9 [2,4,0,1,0,7,0,5,3,0] [] [] t66427 = true := by
  dsimp only [t66427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105473_ok,t105474_ok,t105475_ok,t105476_ok,t105477_ok]
  decide +kernel
def t66426 : CertTree := (.branch false t105469 [(2,t105470),(4,t105471),(5,t105472)])
theorem t66426_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,5,8,3,7] [] [] t66426 = true := by
  dsimp only [t66426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105469_ok,t105470_ok,t105471_ok,t105472_ok]
  decide +kernel
def t66425 : CertTree := (.branch false t105465 [(2,t105466),(4,t105467),(7,t105468)])
theorem t66425_ok : checkTreeNode 11 72 9 [2,4,0,1,0,8,5,0,3,7] [] [] t66425 = true := by
  dsimp only [t66425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105465_ok,t105466_ok,t105467_ok,t105468_ok]
  decide +kernel
def t66424 : CertTree := (.advance 3 5 t105464)
theorem t66424_ok : checkTreeNode 11 72 9 [2,4,0,1,8,0,5,0,3,7] [] [] t66424 = true := by
  dsimp only [t66424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105464_ok]
  decide +kernel
def t66423 : CertTree := (.dual 10002 [(1429,p 0xa92838f2c52902946),(2857,p 0x84207962948),(1428,p 0x318c)] [])
theorem t66423_ok : checkTreeNode 11 72 9 [2,4,8,1,0,0,5,0,3,7] [] [] t66423 = true := by
  decide +kernel
def t66422 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66422_ok : checkTreeNode 11 72 9 [2,4,0,1,0,0,5,0,3,7] [8] [] t66422 = true := by
  decide +kernel
def t66421 : CertTree := (.branch false t105460 [(2,t105461),(4,t105462),(6,t105463)])
theorem t66421_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,8,3,7] [] [] t66421 = true := by
  dsimp only [t66421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105460_ok,t105461_ok,t105462_ok,t105463_ok]
  decide +kernel
def t66420 : CertTree := (.branch false t105456 [(2,t105457),(4,t105458),(7,t105459)])
theorem t66420_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,8,0,3,7] [] [] t66420 = true := by
  dsimp only [t66420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105456_ok,t105457_ok,t105458_ok,t105459_ok]
  decide +kernel
def t66419 : CertTree := (.advance 3 5 t105455)
theorem t66419_ok : checkTreeNode 11 72 9 [2,4,0,1,8,5,0,0,3,7] [] [] t66419 = true := by
  dsimp only [t66419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105455_ok]
  decide +kernel
def t66418 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t66418_ok : checkTreeNode 11 72 9 [2,4,8,1,0,5,0,0,3,7] [] [] t66418 = true := by
  decide +kernel
def t66417 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66417_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,0,3,7] [8] [] t66417 = true := by
  decide +kernel
def t66416 : CertTree := (.branch false t105451 [(2,t105452),(4,t105453),(6,t105454)])
theorem t66416_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,7,3,8] [] [] t66416 = true := by
  dsimp only [t66416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105451_ok,t105452_ok,t105453_ok,t105454_ok]
  decide +kernel
def t66415 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66415_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,8,7,3,0] [] [] t66415 = true := by
  decide +kernel
def t66414 : CertTree := (.dual 10002 [(370,p 0xa94a48a520a92730839441c834618830c2),(618,p 0xa94a48a520a90730739439c82c518828c2),(987,p 0x54a52439ce),(62,p 0x2a5292),(1296,p 0x5294)] [])
theorem t66414_ok : checkTreeNode 11 72 9 [2,4,0,1,8,5,0,7,3,0] [] [] t66414 = true := by
  decide +kernel
def t66413 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66413_ok : checkTreeNode 11 72 9 [2,4,8,1,0,5,0,7,3,0] [] [] t66413 = true := by
  decide +kernel
def t66412 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66412_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,0,7,3,0] [8] [] t66412 = true := by
  decide +kernel
def t66411 : CertTree := (.branch false t105447 [(2,t105448),(4,t105449),(7,t105450)])
theorem t66411_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,7,0,3,8] [] [] t66411 = true := by
  dsimp only [t66411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105447_ok,t105448_ok,t105449_ok,t105450_ok]
  decide +kernel
def t66410 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66410_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,7,8,3,0] [] [] t66410 = true := by
  decide +kernel
def t66409 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c2c518820c2),(666,p 0x2a529254a41c420c2c418820c2),(4667,p 0x5294)] [])
theorem t66409_ok : checkTreeNode 11 72 9 [2,4,0,1,8,5,7,0,3,0] [] [] t66409 = true := by
  decide +kernel
def t66408 : CertTree := (.conflictDup 1 3 5 7)
theorem t66408_ok : checkTreeNode 11 72 9 [2,4,8,1,0,5,7,0,3,0] [] [] t66408 = true := by
  decide +kernel
def t66407 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t66407_ok : checkTreeNode 11 72 9 [2,4,0,1,0,5,7,0,3,0] [8] [] t66407 = true := by
  decide +kernel
def t35193 : CertTree := (.advance 8 10 t66431)
theorem t35193_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,7,3,5] [] [] t35193 = true := by
  dsimp only [t35193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66431_ok]
  decide +kernel
def t35192 : CertTree := (.advance 8 10 t66430)
theorem t35192_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,7,0,3,5] [] [] t35192 = true := by
  dsimp only [t35192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66430_ok]
  decide +kernel
def t35191 : CertTree := (.advance 8 10 t66429)
theorem t35191_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,0,0,3,5] [] [] t35191 = true := by
  dsimp only [t35191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66429_ok]
  decide +kernel
def t35190 : CertTree := (.conflictDup 3 5 8 10)
theorem t35190_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,0,0,3,5] [] [] t35190 = true := by
  decide +kernel
def t35189 : CertTree := (.conflictDup 2 4 8 10)
theorem t35189_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,0,0,3,5] [] [] t35189 = true := by
  decide +kernel
def t35188 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t35188_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,0,3,5] [7] [] t35188 = true := by
  decide +kernel
def t35187 : CertTree := (.advance 7 9 t66428)
theorem t35187_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,5,3,7] [] [] t35187 = true := by
  dsimp only [t35187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66428_ok]
  decide +kernel
def t35186 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c89a314824418820c2),(1666,p 0x54a5246962948)] [])
theorem t35186_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,7,5,3,0] [] [] t35186 = true := by
  decide +kernel
def t35185 : CertTree := (.advance 7 9 t66427)
theorem t35185_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,0,5,3,0] [] [] t35185 = true := by
  dsimp only [t35185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66427_ok]
  decide +kernel
def t35184 : CertTree := (.conflictDup 3 5 7 9)
theorem t35184_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,0,5,3,0] [] [] t35184 = true := by
  decide +kernel
def t35183 : CertTree := (.conflictDup 2 4 7 9)
theorem t35183_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,0,5,3,0] [] [] t35183 = true := by
  decide +kernel
def t35182 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t35182_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,0,5,3,0] [7] [] t35182 = true := by
  decide +kernel
def t35181 : CertTree := (.branch false t66422 [(2,t66423),(4,t66424),(5,t66425),(7,t66426)])
theorem t35181_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,5,0,3,7] [] [] t35181 = true := by
  dsimp only [t35181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66422_ok,t66423_ok,t66424_ok,t66425_ok,t66426_ok]
  decide +kernel
def t35180 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t35180_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,5,7,3,0] [] [] t35180 = true := by
  decide +kernel
def t35179 : CertTree := (.dual 10001 [(417,p 0x1529492a520e25061e394834518828c2),(833,p 0x1529492a520e25061e39482c418820c2)] [])
theorem t35179_ok : checkTreeNode 11 72 8 [2,4,0,1,0,7,5,0,3,0] [] [] t35179 = true := by
  decide +kernel
def t35178 : CertTree := (.dual 8 [(1,p 0x1529492a520e4c731439882c518820c2)] [])
theorem t35178_ok : checkTreeNode 11 72 8 [2,4,0,1,7,0,5,0,3,0] [] [] t35178 = true := by
  decide +kernel
def t35177 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t35177_ok : checkTreeNode 11 72 8 [2,4,7,1,0,0,5,0,3,0] [] [] t35177 = true := by
  decide +kernel
def t35176 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t35176_ok : checkTreeNode 11 72 8 [2,4,0,1,0,0,5,0,3,0] [7] [] t35176 = true := by
  decide +kernel
def t35175 : CertTree := (.branch false t66417 [(2,t66418),(4,t66419),(6,t66420),(7,t66421)])
theorem t35175_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,0,3,7] [] [] t35175 = true := by
  dsimp only [t35175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66417_ok,t66418_ok,t66419_ok,t66420_ok,t66421_ok]
  decide +kernel
def t35174 : CertTree := (.branch false t66412 [(2,t66413),(4,t66414),(6,t66415),(9,t66416)])
theorem t35174_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,7,3,0] [] [] t35174 = true := by
  dsimp only [t35174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66412_ok,t66413_ok,t66414_ok,t66415_ok,t66416_ok]
  decide +kernel
def t35173 : CertTree := (.branch false t66407 [(2,t66408),(4,t66409),(7,t66410),(9,t66411)])
theorem t35173_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,7,0,3,0] [] [] t35173 = true := by
  dsimp only [t35173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66407_ok,t66408_ok,t66409_ok,t66410_ok,t66411_ok]
  decide +kernel
def t35172 : CertTree := (.dual 10002 [(455,p 0x1529492aa94730939449c834618830c2),(454,p 0x1529492a992730739439c834518828c2),(909,p 0xa5284210),(5455,p 0x5294)] [])
theorem t35172_ok : checkTreeNode 11 72 8 [2,4,0,1,7,5,0,0,3,0] [] [] t35172 = true := by
  decide +kernel
def t35171 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35171_ok : checkTreeNode 11 72 8 [2,4,7,1,0,5,0,0,3,0] [] [] t35171 = true := by
  decide +kernel
def t35170 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35170_ok : checkTreeNode 11 72 8 [2,4,0,1,0,5,0,0,3,0] [7] [] t35170 = true := by
  decide +kernel
def t15752 : CertTree := (.branch false t35188 [(2,t35189),(4,t35190),(5,t35191),(6,t35192),(7,t35193)])
theorem t15752_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,0,0,3,5] [] [] t15752 = true := by
  dsimp only [t15752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35188_ok,t35189_ok,t35190_ok,t35191_ok,t35192_ok,t35193_ok]
  decide +kernel
def t15751 : CertTree := (.branch false t35182 [(2,t35183),(4,t35184),(5,t35185),(6,t35186),(9,t35187)])
theorem t15751_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,0,5,3,0] [] [] t15751 = true := by
  dsimp only [t15751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35182_ok,t35183_ok,t35184_ok,t35185_ok,t35186_ok,t35187_ok]
  decide +kernel
def t15750 : CertTree := (.branch false t35176 [(2,t35177),(4,t35178),(5,t35179),(7,t35180),(9,t35181)])
theorem t15750_ok : checkTreeNode 11 72 7 [2,4,0,1,0,0,5,0,3,0] [] [] t15750 = true := by
  dsimp only [t15750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35176_ok,t35177_ok,t35178_ok,t35179_ok,t35180_ok,t35181_ok]
  decide +kernel
def t15749 : CertTree := (.branch false t35170 [(2,t35171),(4,t35172),(6,t35173),(7,t35174),(9,t35175)])
theorem t15749_ok : checkTreeNode 11 72 7 [2,4,0,1,0,5,0,0,3,0] [] [] t15749 = true := by
  dsimp only [t15749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35170_ok,t35171_ok,t35172_ok,t35173_ok,t35174_ok,t35175_ok]
  decide +kernel
def t5417 : CertTree := (.advance 0 2 t15752)
theorem t5417_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,0,3,5] [] [] t5417 = true := by
  dsimp only [t5417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15752_ok]
  decide +kernel
def t5416 : CertTree := (.advance 0 2 t15751)
theorem t5416_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,5,3,0] [] [] t5416 = true := by
  dsimp only [t5416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15751_ok]
  decide +kernel
def t5415 : CertTree := (.advance 0 2 t15750)
theorem t5415_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,5,0,3,0] [] [] t5415 = true := by
  dsimp only [t5415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15750_ok]
  decide +kernel
def t5414 : CertTree := (.advance 0 2 t15749)
theorem t5414_ok : checkTreeNode 11 72 6 [2,4,0,1,0,5,0,0,3,0] [] [] t5414 = true := by
  dsimp only [t5414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15749_ok]
  decide +kernel
def t5413 : CertTree := (.conflictDup 0 2 3 5)
theorem t5413_ok : checkTreeNode 11 72 6 [2,4,0,1,5,0,0,0,3,0] [] [] t5413 = true := by
  decide +kernel
def t5412 : CertTree := (.conflictDup 0 2 2 4)
theorem t5412_ok : checkTreeNode 11 72 6 [2,4,5,1,0,0,0,0,3,0] [] [] t5412 = true := by
  decide +kernel
def t5411 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t5411_ok : checkTreeNode 11 72 6 [2,4,0,1,0,0,0,0,3,0] [5] [] t5411 = true := by
  decide +kernel
def t1444 : CertTree := (.dual 10000 [(385,p 0x54a524aaa99e39481ca3162882),(1153,p 0x54a524aa689a314814a3122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t1444_ok : checkTreeNode 11 72 5 [2,0,4,1,0,0,0,0,3,0] [] [] t1444 = true := by
  decide +kernel
def t1443 : CertTree := (.branch false t5411 [(2,t5412),(4,t5413),(5,t5414),(6,t5415),(7,t5416),(9,t5417)])
theorem t1443_ok : checkTreeNode 11 72 5 [2,4,0,1,0,0,0,0,3,0] [] [] t1443 = true := by
  dsimp only [t1443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5411_ok,t5412_ok,t5413_ok,t5414_ok,t5415_ok,t5416_ok,t5417_ok]
  decide +kernel
end Pure11L72
