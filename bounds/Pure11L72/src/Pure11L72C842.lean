import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227667 : CertTree := (.conflictDup 4 6 6 10)
theorem t227667_ok : checkTreeNode 11 72 16 [4,1,0,6,7,15,8,2,9,3] [] [] t227667 = true := by
  decide +kernel
def t227666 : CertTree := (.conflictDup 1 4 6 10)
theorem t227666_ok : checkTreeNode 11 72 16 [4,1,15,6,7,0,8,2,9,3] [] [] t227666 = true := by
  decide +kernel
def t227665 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t227665_ok : checkTreeNode 11 72 16 [4,1,0,6,7,0,8,2,9,3] [15] [] t227665 = true := by
  decide +kernel
def t227663 : CertTree := (.conflictDup 2 4 6 10)
theorem t227663_ok : checkTreeNode 11 72 16 [3,1,15,10,7,9,12,2,6,5] [] [] t227663 = true := by
  decide +kernel
def t227662 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227662_ok : checkTreeNode 11 72 16 [3,1,0,10,7,9,12,2,6,5] [15] [] t227662 = true := by
  decide +kernel
def t227661 : CertTree := (.conflictDup 1 4 6 10)
theorem t227661_ok : checkTreeNode 11 72 16 [3,1,15,9,7,10,12,2,6,5] [] [] t227661 = true := by
  decide +kernel
def t227660 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227660_ok : checkTreeNode 11 72 16 [3,1,0,9,7,10,12,2,6,5] [15] [] t227660 = true := by
  decide +kernel
def t227659 : CertTree := (.conflictDup 1 4 5 8)
theorem t227659_ok : checkTreeNode 11 72 16 [3,1,15,7,10,9,12,2,6,5] [] [] t227659 = true := by
  decide +kernel
def t227658 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227658_ok : checkTreeNode 11 72 16 [3,1,0,7,10,9,12,2,6,5] [15] [] t227658 = true := by
  decide +kernel
def t227657 : CertTree := (.conflictDup 0 5 5 10)
theorem t227657_ok : checkTreeNode 11 72 16 [3,1,15,7,9,10,12,2,6,5] [] [] t227657 = true := by
  decide +kernel
def t227656 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227656_ok : checkTreeNode 11 72 16 [3,1,0,7,9,10,12,2,6,5] [15] [] t227656 = true := by
  decide +kernel
def t224262 : CertTree := (.branch false t227665 [(2,t227666),(5,t227667)])
theorem t224262_ok : checkTreeNode 11 72 15 [4,1,0,6,7,0,8,2,9,3] [] [] t224262 = true := by
  dsimp only [t224262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227665_ok,t227666_ok,t227667_ok]
  decide +kernel
def t224261 : CertTree := (.conflictDup 2 5 6 10)
theorem t224261_ok : checkTreeNode 11 72 15 [4,1,6,14,8,9,10,2,13,3] [] [] t224261 = true := by
  decide +kernel
def t224260 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224260_ok : checkTreeNode 11 72 15 [4,1,6,0,8,9,10,2,13,3] [14] [] t224260 = true := by
  decide +kernel
def t224256 : CertTree := (.branch false t227662 [(2,t227663)])
theorem t224256_ok : checkTreeNode 11 72 15 [3,1,0,10,7,9,12,2,6,5] [] [] t224256 = true := by
  dsimp only [t224256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227662_ok,t227663_ok]
  decide +kernel
def t224255 : CertTree := (.branch false t227660 [(2,t227661)])
theorem t224255_ok : checkTreeNode 11 72 15 [3,1,0,9,7,10,12,2,6,5] [] [] t224255 = true := by
  dsimp only [t224255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227660_ok,t227661_ok]
  decide +kernel
def t224254 : CertTree := (.branch false t227658 [(2,t227659)])
theorem t224254_ok : checkTreeNode 11 72 15 [3,1,0,7,10,9,12,2,6,5] [] [] t224254 = true := by
  dsimp only [t224254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227658_ok,t227659_ok]
  decide +kernel
def t224253 : CertTree := (.branch false t227656 [(2,t227657)])
theorem t224253_ok : checkTreeNode 11 72 15 [3,1,0,7,9,10,12,2,6,5] [] [] t224253 = true := by
  dsimp only [t224253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227656_ok,t227657_ok]
  decide +kernel
def t216390 : CertTree := (.conflictDup 3 6 6 10)
theorem t216390_ok : checkTreeNode 11 72 14 [4,1,0,6,11,8,13,2,7,3] [] [] t216390 = true := by
  decide +kernel
def t216389 : CertTree := (.conflictDup 2 4 4 6)
theorem t216389_ok : checkTreeNode 11 72 14 [4,1,13,6,11,8,0,2,7,3] [] [] t216389 = true := by
  decide +kernel
def t216388 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t216388_ok : checkTreeNode 11 72 14 [4,1,0,6,11,8,0,2,7,3] [13] [] t216388 = true := by
  decide +kernel
def t216387 : CertTree := (.conflictDup 3 6 6 10)
theorem t216387_ok : checkTreeNode 11 72 14 [4,1,0,6,8,11,13,2,7,3] [] [] t216387 = true := by
  decide +kernel
def t216386 : CertTree := (.conflictDup 2 4 4 6)
theorem t216386_ok : checkTreeNode 11 72 14 [4,1,13,6,8,11,0,2,7,3] [] [] t216386 = true := by
  decide +kernel
def t216385 : CertTree := (.dual 2 [(1,p 0x21070e18c4)] [])
theorem t216385_ok : checkTreeNode 11 72 14 [4,1,0,6,8,11,0,2,7,3] [13] [] t216385 = true := by
  decide +kernel
def t216384 : CertTree := (.advance 7 10 t224262)
theorem t216384_ok : checkTreeNode 11 72 14 [4,1,0,6,7,0,8,2,9,3] [] [] t216384 = true := by
  dsimp only [t216384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224262_ok]
  decide +kernel
def t216383 : CertTree := (.conflictDup 5 7 7 10)
theorem t216383_ok : checkTreeNode 11 72 14 [4,1,6,0,9,8,10,2,13,3] [] [] t216383 = true := by
  decide +kernel
def t216382 : CertTree := (.conflictDup 1 4 5 8)
theorem t216382_ok : checkTreeNode 11 72 14 [4,1,6,13,9,8,10,2,0,3] [] [] t216382 = true := by
  decide +kernel
def t216381 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216381_ok : checkTreeNode 11 72 14 [4,1,6,0,9,8,10,2,0,3] [13] [] t216381 = true := by
  decide +kernel
def t216380 : CertTree := (.branch false t224260 [(3,t224261)])
theorem t216380_ok : checkTreeNode 11 72 14 [4,1,6,0,8,9,10,2,13,3] [] [] t216380 = true := by
  dsimp only [t216380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224260_ok,t224261_ok]
  decide +kernel
def t216379 : CertTree := (.conflictDup 3 5 5 8)
theorem t216379_ok : checkTreeNode 11 72 14 [4,1,6,13,8,9,10,2,0,3] [] [] t216379 = true := by
  decide +kernel
def t216378 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216378_ok : checkTreeNode 11 72 14 [4,1,6,0,8,9,10,2,0,3] [13] [] t216378 = true := by
  decide +kernel
def t216367 : CertTree := (.advance 6 8 t224256)
theorem t216367_ok : checkTreeNode 11 72 14 [3,1,0,10,7,9,12,2,6,5] [] [] t216367 = true := by
  dsimp only [t216367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224256_ok]
  decide +kernel
def t216366 : CertTree := (.advance 6 8 t224255)
theorem t216366_ok : checkTreeNode 11 72 14 [3,1,0,9,7,10,12,2,6,5] [] [] t216366 = true := by
  dsimp only [t216366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224255_ok]
  decide +kernel
def t216365 : CertTree := (.advance 6 8 t224254)
theorem t216365_ok : checkTreeNode 11 72 14 [3,1,0,7,10,9,12,2,6,5] [] [] t216365 = true := by
  dsimp only [t216365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224254_ok]
  decide +kernel
def t216364 : CertTree := (.advance 6 8 t224253)
theorem t216364_ok : checkTreeNode 11 72 14 [3,1,0,7,9,10,12,2,6,5] [] [] t216364 = true := by
  dsimp only [t216364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224253_ok]
  decide +kernel
def t200208 : CertTree := (.branch false t216388 [(2,t216389),(6,t216390)])
theorem t200208_ok : checkTreeNode 11 72 13 [4,1,0,6,11,8,0,2,7,3] [] [] t200208 = true := by
  dsimp only [t200208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216388_ok,t216389_ok,t216390_ok]
  decide +kernel
def t200207 : CertTree := (.branch false t216385 [(2,t216386),(6,t216387)])
theorem t200207_ok : checkTreeNode 11 72 13 [4,1,0,6,8,11,0,2,7,3] [] [] t200207 = true := by
  dsimp only [t200207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216385_ok,t216386_ok,t216387_ok]
  decide +kernel
def t200206 : CertTree := (.conflictDup 3 6 6 9)
theorem t200206_ok : checkTreeNode 11 72 13 [4,1,0,6,9,7,12,2,8,3] [] [] t200206 = true := by
  decide +kernel
def t200205 : CertTree := (.conflictDup 1 3 7 10)
theorem t200205_ok : checkTreeNode 11 72 13 [4,1,12,6,9,7,0,2,8,3] [] [] t200205 = true := by
  decide +kernel
def t200204 : CertTree := (.dual 10004 [(78,p 0xa94730939449c834618828c2),(310,p 0x54939839ca2c418820c2),(620,p 0x2a49cc2c418820c2),(310,p 0x2a41cc2c418820c2),(232,p 0x739c20c6)] [])
theorem t200204_ok : checkTreeNode 11 72 13 [4,1,0,6,9,7,0,2,8,3] [12] [] t200204 = true := by
  decide +kernel
def t200203 : CertTree := (.advance 3 5 t216384)
theorem t200203_ok : checkTreeNode 11 72 13 [4,1,0,6,7,0,8,2,9,3] [] [] t200203 = true := by
  dsimp only [t200203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216384_ok]
  decide +kernel
def t200202 : CertTree := (.branch false t216381 [(3,t216382),(8,t216383)])
theorem t200202_ok : checkTreeNode 11 72 13 [4,1,6,0,9,8,10,2,0,3] [] [] t200202 = true := by
  dsimp only [t200202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216381_ok,t216382_ok,t216383_ok]
  decide +kernel
def t200201 : CertTree := (.branch false t216378 [(3,t216379),(8,t216380)])
theorem t200201_ok : checkTreeNode 11 72 13 [4,1,6,0,8,9,10,2,0,3] [] [] t200201 = true := by
  dsimp only [t200201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216378_ok,t216379_ok,t216380_ok]
  decide +kernel
def t200176 : CertTree := (.conflictDup 3 5 5 7)
theorem t200176_ok : checkTreeNode 11 72 13 [3,1,0,10,9,7,12,2,6,5] [] [] t200176 = true := by
  decide +kernel
def t200175 : CertTree := (.conflictDup 1 3 7 10)
theorem t200175_ok : checkTreeNode 11 72 13 [3,1,12,10,9,7,0,2,6,5] [] [] t200175 = true := by
  decide +kernel
def t200174 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200174_ok : checkTreeNode 11 72 13 [3,1,0,10,9,7,0,2,6,5] [12] [] t200174 = true := by
  decide +kernel
def t200173 : CertTree := (.conflictDup 3 5 5 7)
theorem t200173_ok : checkTreeNode 11 72 13 [3,1,0,9,10,7,12,2,6,5] [] [] t200173 = true := by
  decide +kernel
def t200172 : CertTree := (.conflictDup 1 3 7 10)
theorem t200172_ok : checkTreeNode 11 72 13 [3,1,12,9,10,7,0,2,6,5] [] [] t200172 = true := by
  decide +kernel
def t200171 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200171_ok : checkTreeNode 11 72 13 [3,1,0,9,10,7,0,2,6,5] [12] [] t200171 = true := by
  decide +kernel
def t200170 : CertTree := (.advance 7 10 t216367)
theorem t200170_ok : checkTreeNode 11 72 13 [3,1,0,10,7,9,12,2,6,5] [] [] t200170 = true := by
  dsimp only [t200170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216367_ok]
  decide +kernel
def t200169 : CertTree := (.conflictDup 1 3 7 10)
theorem t200169_ok : checkTreeNode 11 72 13 [3,1,12,10,7,9,0,2,6,5] [] [] t200169 = true := by
  decide +kernel
def t200168 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200168_ok : checkTreeNode 11 72 13 [3,1,0,10,7,9,0,2,6,5] [12] [] t200168 = true := by
  decide +kernel
def t200167 : CertTree := (.advance 7 10 t216366)
theorem t200167_ok : checkTreeNode 11 72 13 [3,1,0,9,7,10,12,2,6,5] [] [] t200167 = true := by
  dsimp only [t200167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216366_ok]
  decide +kernel
def t200166 : CertTree := (.conflictDup 1 3 7 10)
theorem t200166_ok : checkTreeNode 11 72 13 [3,1,12,9,7,10,0,2,6,5] [] [] t200166 = true := by
  decide +kernel
def t200165 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200165_ok : checkTreeNode 11 72 13 [3,1,0,9,7,10,0,2,6,5] [12] [] t200165 = true := by
  decide +kernel
def t200164 : CertTree := (.advance 7 10 t216365)
theorem t200164_ok : checkTreeNode 11 72 13 [3,1,0,7,10,9,12,2,6,5] [] [] t200164 = true := by
  dsimp only [t200164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216365_ok]
  decide +kernel
def t200163 : CertTree := (.conflictDup 1 3 7 10)
theorem t200163_ok : checkTreeNode 11 72 13 [3,1,12,7,10,9,0,2,6,5] [] [] t200163 = true := by
  decide +kernel
def t200162 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200162_ok : checkTreeNode 11 72 13 [3,1,0,7,10,9,0,2,6,5] [12] [] t200162 = true := by
  decide +kernel
def t200161 : CertTree := (.advance 7 10 t216364)
theorem t200161_ok : checkTreeNode 11 72 13 [3,1,0,7,9,10,12,2,6,5] [] [] t200161 = true := by
  dsimp only [t200161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216364_ok]
  decide +kernel
def t200160 : CertTree := (.conflictDup 1 3 7 10)
theorem t200160_ok : checkTreeNode 11 72 13 [3,1,12,7,9,10,0,2,6,5] [] [] t200160 = true := by
  decide +kernel
def t200159 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200159_ok : checkTreeNode 11 72 13 [3,1,0,7,9,10,0,2,6,5] [12] [] t200159 = true := by
  decide +kernel
def t200158 : CertTree := (.conflictDup 5 8 8 10)
theorem t200158_ok : checkTreeNode 11 72 13 [3,1,10,0,7,9,6,2,12,5] [] [] t200158 = true := by
  decide +kernel
def t200157 : CertTree := (.conflictDup 2 4 4 7)
theorem t200157_ok : checkTreeNode 11 72 13 [3,1,10,12,7,9,6,2,0,5] [] [] t200157 = true := by
  decide +kernel
def t200156 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t200156_ok : checkTreeNode 11 72 13 [3,1,10,0,7,9,6,2,0,5] [12] [] t200156 = true := by
  decide +kernel
def t200155 : CertTree := (.conflictDup 5 7 8 10)
theorem t200155_ok : checkTreeNode 11 72 13 [3,1,9,0,7,11,6,2,12,5] [] [] t200155 = true := by
  decide +kernel
def t200154 : CertTree := (.conflictDup 3 5 5 8)
theorem t200154_ok : checkTreeNode 11 72 13 [3,1,9,12,7,11,6,2,0,5] [] [] t200154 = true := by
  decide +kernel
def t200153 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t200153_ok : checkTreeNode 11 72 13 [3,1,9,0,7,11,6,2,0,5] [12] [] t200153 = true := by
  decide +kernel
def t173140 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t173140_ok : checkTreeNode 11 72 12 [4,1,0,6,0,8,11,2,7,3] [] [] t173140 = true := by
  decide +kernel
def t173139 : CertTree := (.advance 7 10 t200208)
theorem t173139_ok : checkTreeNode 11 72 12 [4,1,0,6,11,8,0,2,7,3] [] [] t173139 = true := by
  dsimp only [t173139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200208_ok]
  decide +kernel
def t173138 : CertTree := (.conflictDup 1 3 7 10)
theorem t173138_ok : checkTreeNode 11 72 12 [4,1,11,6,0,8,0,2,7,3] [] [] t173138 = true := by
  decide +kernel
def t173137 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173137_ok : checkTreeNode 11 72 12 [4,1,0,6,0,8,0,2,7,3] [11] [] t173137 = true := by
  decide +kernel
def t173136 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t173136_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,11,2,7,3] [] [] t173136 = true := by
  decide +kernel
def t173135 : CertTree := (.advance 7 10 t200207)
theorem t173135_ok : checkTreeNode 11 72 12 [4,1,0,6,8,11,0,2,7,3] [] [] t173135 = true := by
  dsimp only [t173135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200207_ok]
  decide +kernel
def t173134 : CertTree := (.conflictDup 1 3 7 10)
theorem t173134_ok : checkTreeNode 11 72 12 [4,1,11,6,8,0,0,2,7,3] [] [] t173134 = true := by
  decide +kernel
def t173133 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t173133_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,0,2,7,3] [11] [] t173133 = true := by
  decide +kernel
def t173132 : CertTree := (.conflictDup 3 5 7 10)
theorem t173132_ok : checkTreeNode 11 72 12 [4,1,0,6,10,8,7,2,11,3] [] [] t173132 = true := by
  decide +kernel
def t173131 : CertTree := (.conflictDup 2 4 5 8)
theorem t173131_ok : checkTreeNode 11 72 12 [4,1,11,6,10,8,7,2,0,3] [] [] t173131 = true := by
  decide +kernel
def t173130 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173130_ok : checkTreeNode 11 72 12 [4,1,0,6,10,8,7,2,0,3] [11] [] t173130 = true := by
  decide +kernel
def t173129 : CertTree := (.conflictDup 4 6 6 9)
theorem t173129_ok : checkTreeNode 11 72 12 [4,1,0,6,8,11,7,2,10,3] [] [] t173129 = true := by
  decide +kernel
def t173128 : CertTree := (.conflictDup 1 3 7 9)
theorem t173128_ok : checkTreeNode 11 72 12 [4,1,11,6,8,0,7,2,10,3] [] [] t173128 = true := by
  decide +kernel
def t173127 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173127_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,7,2,10,3] [11] [] t173127 = true := by
  decide +kernel
def t173126 : CertTree := (.conflictDup 3 5 8 10)
theorem t173126_ok : checkTreeNode 11 72 12 [4,1,0,6,8,10,7,2,11,3] [] [] t173126 = true := by
  decide +kernel
def t173125 : CertTree := (.conflictDup 2 4 5 7)
theorem t173125_ok : checkTreeNode 11 72 12 [4,1,11,6,8,10,7,2,0,3] [] [] t173125 = true := by
  decide +kernel
def t173124 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173124_ok : checkTreeNode 11 72 12 [4,1,0,6,8,10,7,2,0,3] [11] [] t173124 = true := by
  decide +kernel
def t173123 : CertTree := (.branch false t200204 [(2,t200205),(6,t200206)])
theorem t173123_ok : checkTreeNode 11 72 12 [4,1,0,6,9,7,0,2,8,3] [] [] t173123 = true := by
  dsimp only [t173123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200204_ok,t200205_ok,t200206_ok]
  decide +kernel
def t173122 : CertTree := (.advance 8 10 t200203)
theorem t173122_ok : checkTreeNode 11 72 12 [4,1,0,6,7,0,8,2,9,3] [] [] t173122 = true := by
  dsimp only [t173122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200203_ok]
  decide +kernel
def t173121 : CertTree := (.conflictDup 4 6 7 10)
theorem t173121_ok : checkTreeNode 11 72 12 [4,1,0,6,7,9,8,2,11,3] [] [] t173121 = true := by
  decide +kernel
def t173120 : CertTree := (.conflictDup 2 4 5 7)
theorem t173120_ok : checkTreeNode 11 72 12 [4,1,11,6,7,9,8,2,0,3] [] [] t173120 = true := by
  decide +kernel
def t173119 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t173119_ok : checkTreeNode 11 72 12 [4,1,0,6,7,9,8,2,0,3] [11] [] t173119 = true := by
  decide +kernel
def t173118 : CertTree := (.advance 6 8 t200202)
theorem t173118_ok : checkTreeNode 11 72 12 [4,1,6,0,9,8,10,2,0,3] [] [] t173118 = true := by
  dsimp only [t173118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200202_ok]
  decide +kernel
def t173117 : CertTree := (.advance 6 8 t200201)
theorem t173117_ok : checkTreeNode 11 72 12 [4,1,6,0,8,9,10,2,0,3] [] [] t173117 = true := by
  dsimp only [t173117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200201_ok]
  decide +kernel
def t173074 : CertTree := (.branch false t200174 [(2,t200175),(6,t200176)])
theorem t173074_ok : checkTreeNode 11 72 12 [3,1,0,10,9,7,0,2,6,5] [] [] t173074 = true := by
  dsimp only [t173074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200174_ok,t200175_ok,t200176_ok]
  decide +kernel
def t173073 : CertTree := (.branch false t200171 [(2,t200172),(6,t200173)])
theorem t173073_ok : checkTreeNode 11 72 12 [3,1,0,9,10,7,0,2,6,5] [] [] t173073 = true := by
  dsimp only [t173073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200171_ok,t200172_ok,t200173_ok]
  decide +kernel
def t173072 : CertTree := (.branch false t200168 [(2,t200169),(6,t200170)])
theorem t173072_ok : checkTreeNode 11 72 12 [3,1,0,10,7,9,0,2,6,5] [] [] t173072 = true := by
  dsimp only [t173072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200168_ok,t200169_ok,t200170_ok]
  decide +kernel
def t173071 : CertTree := (.branch false t200165 [(2,t200166),(6,t200167)])
theorem t173071_ok : checkTreeNode 11 72 12 [3,1,0,9,7,10,0,2,6,5] [] [] t173071 = true := by
  dsimp only [t173071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200165_ok,t200166_ok,t200167_ok]
  decide +kernel
def t173070 : CertTree := (.branch false t200162 [(2,t200163),(6,t200164)])
theorem t173070_ok : checkTreeNode 11 72 12 [3,1,0,7,10,9,0,2,6,5] [] [] t173070 = true := by
  dsimp only [t173070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200162_ok,t200163_ok,t200164_ok]
  decide +kernel
def t173069 : CertTree := (.branch false t200159 [(2,t200160),(6,t200161)])
theorem t173069_ok : checkTreeNode 11 72 12 [3,1,0,7,9,10,0,2,6,5] [] [] t173069 = true := by
  dsimp only [t173069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200159_ok,t200160_ok,t200161_ok]
  decide +kernel
def t173068 : CertTree := (.branch false t200156 [(3,t200157),(8,t200158)])
theorem t173068_ok : checkTreeNode 11 72 12 [3,1,10,0,7,9,6,2,0,5] [] [] t173068 = true := by
  dsimp only [t173068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200156_ok,t200157_ok,t200158_ok]
  decide +kernel
def t173067 : CertTree := (.conflictDup 5 7 7 10)
theorem t173067_ok : checkTreeNode 11 72 12 [3,1,0,9,7,11,6,2,10,5] [] [] t173067 = true := by
  decide +kernel
def t173066 : CertTree := (.conflictDup 0 3 8 10)
theorem t173066_ok : checkTreeNode 11 72 12 [3,1,11,9,7,0,6,2,10,5] [] [] t173066 = true := by
  decide +kernel
def t173065 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173065_ok : checkTreeNode 11 72 12 [3,1,0,9,7,0,6,2,10,5] [11] [] t173065 = true := by
  decide +kernel
def t173064 : CertTree := (.conflictDup 0 3 7 9)
theorem t173064_ok : checkTreeNode 11 72 12 [3,1,9,0,7,0,6,2,11,5] [] [] t173064 = true := by
  decide +kernel
def t173063 : CertTree := (.branch false t200153 [(3,t200154),(8,t200155)])
theorem t173063_ok : checkTreeNode 11 72 12 [3,1,9,0,7,11,6,2,0,5] [] [] t173063 = true := by
  dsimp only [t173063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200153_ok,t200154_ok,t200155_ok]
  decide +kernel
def t173062 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t173062_ok : checkTreeNode 11 72 12 [3,1,9,11,7,0,6,2,0,5] [] [] t173062 = true := by
  decide +kernel
def t173061 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t173061_ok : checkTreeNode 11 72 12 [3,1,9,0,7,0,6,2,0,5] [11] [] t173061 = true := by
  decide +kernel
def t173060 : CertTree := (.conflictDup 5 7 7 10)
theorem t173060_ok : checkTreeNode 11 72 12 [3,1,0,7,9,11,6,2,10,5] [] [] t173060 = true := by
  decide +kernel
def t173059 : CertTree := (.conflictDup 0 3 8 10)
theorem t173059_ok : checkTreeNode 11 72 12 [3,1,11,7,9,0,6,2,10,5] [] [] t173059 = true := by
  decide +kernel
def t173058 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173058_ok : checkTreeNode 11 72 12 [3,1,0,7,9,0,6,2,10,5] [11] [] t173058 = true := by
  decide +kernel
def t138317 : CertTree := (.branch false t173137 [(2,t173138),(4,t173139),(6,t173140)])
theorem t138317_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,0,2,7,3] [] [] t138317 = true := by
  dsimp only [t138317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173137_ok,t173138_ok,t173139_ok,t173140_ok]
  decide +kernel
def t138316 : CertTree := (.branch false t173133 [(2,t173134),(5,t173135),(6,t173136)])
theorem t138316_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,0,2,7,3] [] [] t138316 = true := by
  dsimp only [t138316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173133_ok,t173134_ok,t173135_ok,t173136_ok]
  decide +kernel
def t138315 : CertTree := (.conflictDup 5 7 7 10)
theorem t138315_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,7,2,10,3] [] [] t138315 = true := by
  decide +kernel
def t138314 : CertTree := (.branch false t173130 [(2,t173131),(8,t173132)])
theorem t138314_ok : checkTreeNode 11 72 11 [4,1,0,6,10,8,7,2,0,3] [] [] t138314 = true := by
  dsimp only [t138314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173130_ok,t173131_ok,t173132_ok]
  decide +kernel
def t138313 : CertTree := (.conflictDup 1 4 5 8)
theorem t138313_ok : checkTreeNode 11 72 11 [4,1,10,6,0,8,7,2,0,3] [] [] t138313 = true := by
  decide +kernel
def t138312 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t138312_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,7,2,0,3] [10] [] t138312 = true := by
  decide +kernel
def t138311 : CertTree := (.branch false t173127 [(2,t173128),(5,t173129)])
theorem t138311_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,7,2,10,3] [] [] t138311 = true := by
  dsimp only [t138311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173127_ok,t173128_ok,t173129_ok]
  decide +kernel
def t138310 : CertTree := (.branch false t173124 [(2,t173125),(8,t173126)])
theorem t138310_ok : checkTreeNode 11 72 11 [4,1,0,6,8,10,7,2,0,3] [] [] t138310 = true := by
  dsimp only [t138310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173124_ok,t173125_ok,t173126_ok]
  decide +kernel
def t138309 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t138309_ok : checkTreeNode 11 72 11 [4,1,10,6,8,0,7,2,0,3] [] [] t138309 = true := by
  decide +kernel
def t138308 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138308_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,7,2,0,3] [10] [] t138308 = true := by
  decide +kernel
def t138307 : CertTree := (.advance 8 10 t173123)
theorem t138307_ok : checkTreeNode 11 72 11 [4,1,0,6,9,7,0,2,8,3] [] [] t138307 = true := by
  dsimp only [t138307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173123_ok]
  decide +kernel
def t138306 : CertTree := (.conflictDup 4 6 7 10)
theorem t138306_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,9,2,10,3] [] [] t138306 = true := by
  decide +kernel
def t138305 : CertTree := (.conflictDup 1 3 6 8)
theorem t138305_ok : checkTreeNode 11 72 11 [4,1,10,6,8,7,9,2,0,3] [] [] t138305 = true := by
  decide +kernel
def t138304 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138304_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,9,2,0,3] [10] [] t138304 = true := by
  decide +kernel
def t138303 : CertTree := (.advance 7 9 t173122)
theorem t138303_ok : checkTreeNode 11 72 11 [4,1,0,6,7,0,8,2,9,3] [] [] t138303 = true := by
  dsimp only [t138303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173122_ok]
  decide +kernel
def t138302 : CertTree := (.branch false t173119 [(2,t173120),(8,t173121)])
theorem t138302_ok : checkTreeNode 11 72 11 [4,1,0,6,7,9,8,2,0,3] [] [] t138302 = true := by
  dsimp only [t138302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173119_ok,t173120_ok,t173121_ok]
  decide +kernel
def t138301 : CertTree := (.conflictDup 6 8 8 10)
theorem t138301_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,10,2,9,3] [] [] t138301 = true := by
  decide +kernel
def t138300 : CertTree := (.conflictDup 1 3 7 9)
theorem t138300_ok : checkTreeNode 11 72 11 [4,1,10,6,7,8,0,2,9,3] [] [] t138300 = true := by
  decide +kernel
def t138299 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138299_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,0,2,9,3] [10] [] t138299 = true := by
  decide +kernel
def t138298 : CertTree := (.conflictDup 3 5 8 10)
theorem t138298_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,9,2,10,3] [] [] t138298 = true := by
  decide +kernel
def t138297 : CertTree := (.conflictDup 1 3 6 8)
theorem t138297_ok : checkTreeNode 11 72 11 [4,1,10,6,7,8,9,2,0,3] [] [] t138297 = true := by
  decide +kernel
def t138296 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138296_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,9,2,0,3] [10] [] t138296 = true := by
  decide +kernel
def t138295 : CertTree := (.dual 3 [(1,p 0x2239cc24420c2104)] [])
theorem t138295_ok : checkTreeNode 11 72 11 [4,1,6,0,9,8,0,2,10,3] [] [] t138295 = true := by
  decide +kernel
def t138294 : CertTree := (.advance 0 3 t173118)
theorem t138294_ok : checkTreeNode 11 72 11 [4,1,6,0,9,8,10,2,0,3] [] [] t138294 = true := by
  dsimp only [t138294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173118_ok]
  decide +kernel
def t138293 : CertTree := (.conflictDup 1 4 4 6)
theorem t138293_ok : checkTreeNode 11 72 11 [4,1,6,10,9,8,0,2,0,3] [] [] t138293 = true := by
  decide +kernel
def t138292 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138292_ok : checkTreeNode 11 72 11 [4,1,6,0,9,8,0,2,0,3] [10] [] t138292 = true := by
  decide +kernel
def t138291 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t138291_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,0,2,10,3] [] [] t138291 = true := by
  decide +kernel
def t138290 : CertTree := (.advance 0 3 t173117)
theorem t138290_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,10,2,0,3] [] [] t138290 = true := by
  dsimp only [t138290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173117_ok]
  decide +kernel
def t138289 : CertTree := (.conflictDup 1 4 4 6)
theorem t138289_ok : checkTreeNode 11 72 11 [4,1,6,10,8,9,0,2,0,3] [] [] t138289 = true := by
  decide +kernel
def t138288 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138288_ok : checkTreeNode 11 72 11 [4,1,6,0,8,9,0,2,0,3] [10] [] t138288 = true := by
  decide +kernel
def t138207 : CertTree := (.dual 9 [(1,p 0xb24418820c2),(1,p 0xb1c318818c2),(2,p 0x2108)] [])
theorem t138207_ok : checkTreeNode 11 72 11 [3,1,0,0,9,7,10,2,6,5] [] [] t138207 = true := by
  decide +kernel
def t138206 : CertTree := (.advance 8 10 t173074)
theorem t138206_ok : checkTreeNode 11 72 11 [3,1,0,10,9,7,0,2,6,5] [] [] t138206 = true := by
  dsimp only [t138206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173074_ok]
  decide +kernel
def t138205 : CertTree := (.conflictDup 1 3 8 10)
theorem t138205_ok : checkTreeNode 11 72 11 [3,1,10,0,9,7,0,2,6,5] [] [] t138205 = true := by
  decide +kernel
def t138204 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138204_ok : checkTreeNode 11 72 11 [3,1,0,0,9,7,0,2,6,5] [10] [] t138204 = true := by
  decide +kernel
def t138203 : CertTree := (.dual 9 [(1,p 0x1e294824418820c2),(1,p 0x1a29481c318818c2),(2,p 0x294a)] [])
theorem t138203_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,10,2,6,5] [] [] t138203 = true := by
  decide +kernel
def t138202 : CertTree := (.advance 8 10 t173073)
theorem t138202_ok : checkTreeNode 11 72 11 [3,1,0,9,10,7,0,2,6,5] [] [] t138202 = true := by
  dsimp only [t138202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173073_ok]
  decide +kernel
def t138201 : CertTree := (.conflictDup 1 3 8 10)
theorem t138201_ok : checkTreeNode 11 72 11 [3,1,10,9,0,7,0,2,6,5] [] [] t138201 = true := by
  decide +kernel
def t138200 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138200_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,0,2,6,5] [10] [] t138200 = true := by
  decide +kernel
def t138199 : CertTree := (.dual 9 [(1,p 0xb24418820c2),(1,p 0xb1c318818c2),(2,p 0x2108)] [])
theorem t138199_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,10,2,6,5] [] [] t138199 = true := by
  decide +kernel
def t138198 : CertTree := (.advance 8 10 t173072)
theorem t138198_ok : checkTreeNode 11 72 11 [3,1,0,10,7,9,0,2,6,5] [] [] t138198 = true := by
  dsimp only [t138198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173072_ok]
  decide +kernel
def t138197 : CertTree := (.conflictDup 1 3 8 10)
theorem t138197_ok : checkTreeNode 11 72 11 [3,1,10,0,7,9,0,2,6,5] [] [] t138197 = true := by
  decide +kernel
def t138196 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138196_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,0,2,6,5] [10] [] t138196 = true := by
  decide +kernel
def t138195 : CertTree := (.dual 2 [(1,p 0xd18c50e18c4)] [])
theorem t138195_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,10,2,6,5] [] [] t138195 = true := by
  decide +kernel
def t138194 : CertTree := (.advance 8 10 t173071)
theorem t138194_ok : checkTreeNode 11 72 11 [3,1,0,9,7,10,0,2,6,5] [] [] t138194 = true := by
  dsimp only [t138194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173071_ok]
  decide +kernel
def t138193 : CertTree := (.conflictDup 1 3 8 10)
theorem t138193_ok : checkTreeNode 11 72 11 [3,1,10,9,7,0,0,2,6,5] [] [] t138193 = true := by
  decide +kernel
def t138192 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138192_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,0,2,6,5] [10] [] t138192 = true := by
  decide +kernel
def t138191 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t138191_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,10,2,6,5] [] [] t138191 = true := by
  decide +kernel
def t138190 : CertTree := (.advance 8 10 t173070)
theorem t138190_ok : checkTreeNode 11 72 11 [3,1,0,7,10,9,0,2,6,5] [] [] t138190 = true := by
  dsimp only [t138190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173070_ok]
  decide +kernel
def t138189 : CertTree := (.conflictDup 1 3 8 10)
theorem t138189_ok : checkTreeNode 11 72 11 [3,1,10,7,0,9,0,2,6,5] [] [] t138189 = true := by
  decide +kernel
def t138188 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138188_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,0,2,6,5] [10] [] t138188 = true := by
  decide +kernel
def t138187 : CertTree := (.dual 2 [(2,p 0x631818c6)] [])
theorem t138187_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,10,2,6,5] [] [] t138187 = true := by
  decide +kernel
def t138186 : CertTree := (.advance 8 10 t173069)
theorem t138186_ok : checkTreeNode 11 72 11 [3,1,0,7,9,10,0,2,6,5] [] [] t138186 = true := by
  dsimp only [t138186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173069_ok]
  decide +kernel
def t138185 : CertTree := (.conflictDup 1 3 8 10)
theorem t138185_ok : checkTreeNode 11 72 11 [3,1,10,7,9,0,0,2,6,5] [] [] t138185 = true := by
  decide +kernel
def t138184 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138184_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,0,2,6,5] [10] [] t138184 = true := by
  decide +kernel
def t138183 : CertTree := (.conflictDup 5 7 7 10)
theorem t138183_ok : checkTreeNode 11 72 11 [3,1,0,0,7,10,6,2,9,5] [] [] t138183 = true := by
  decide +kernel
def t138182 : CertTree := (.conflictDup 3 5 6 9)
theorem t138182_ok : checkTreeNode 11 72 11 [3,1,0,10,7,0,6,2,9,5] [] [] t138182 = true := by
  decide +kernel
def t138181 : CertTree := (.conflictDup 0 3 8 10)
theorem t138181_ok : checkTreeNode 11 72 11 [3,1,10,0,7,0,6,2,9,5] [] [] t138181 = true := by
  decide +kernel
def t138180 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138180_ok : checkTreeNode 11 72 11 [3,1,0,0,7,0,6,2,9,5] [10] [] t138180 = true := by
  decide +kernel
def t138179 : CertTree := (.conflictDup 5 7 8 10)
theorem t138179_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,6,2,10,5] [] [] t138179 = true := by
  decide +kernel
def t138178 : CertTree := (.conflictDup 3 5 5 8)
theorem t138178_ok : checkTreeNode 11 72 11 [3,1,0,10,7,9,6,2,0,5] [] [] t138178 = true := by
  decide +kernel
def t138177 : CertTree := (.advance 1 3 t173068)
theorem t138177_ok : checkTreeNode 11 72 11 [3,1,10,0,7,9,6,2,0,5] [] [] t138177 = true := by
  dsimp only [t138177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173068_ok]
  decide +kernel
def t138176 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t138176_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,6,2,0,5] [10] [] t138176 = true := by
  decide +kernel
def t138175 : CertTree := (.branch false t173065 [(2,t173066),(5,t173067)])
theorem t138175_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,6,2,10,5] [] [] t138175 = true := by
  dsimp only [t138175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173065_ok,t173066_ok,t173067_ok]
  decide +kernel
def t138174 : CertTree := (.conflictDup 3 5 5 7)
theorem t138174_ok : checkTreeNode 11 72 11 [3,1,0,9,7,10,6,2,0,5] [] [] t138174 = true := by
  decide +kernel
def t138173 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t138173_ok : checkTreeNode 11 72 11 [3,1,10,9,7,0,6,2,0,5] [] [] t138173 = true := by
  decide +kernel
def t138172 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138172_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,6,2,0,5] [10] [] t138172 = true := by
  decide +kernel
def t138171 : CertTree := (.branch false t173061 [(3,t173062),(5,t173063),(8,t173064)])
theorem t138171_ok : checkTreeNode 11 72 11 [3,1,9,0,7,0,6,2,0,5] [] [] t138171 = true := by
  dsimp only [t138171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173061_ok,t173062_ok,t173063_ok,t173064_ok]
  decide +kernel
def t138170 : CertTree := (.conflictDup 5 7 8 10)
theorem t138170_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,6,2,10,5] [] [] t138170 = true := by
  decide +kernel
def t138169 : CertTree := (.conflictDup 3 5 5 8)
theorem t138169_ok : checkTreeNode 11 72 11 [3,1,0,7,10,9,6,2,0,5] [] [] t138169 = true := by
  decide +kernel
def t138168 : CertTree := (.conflictDup 2 4 5 8)
theorem t138168_ok : checkTreeNode 11 72 11 [3,1,10,7,0,9,6,2,0,5] [] [] t138168 = true := by
  decide +kernel
def t138167 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t138167_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,6,2,0,5] [10] [] t138167 = true := by
  decide +kernel
def t138166 : CertTree := (.branch false t173058 [(2,t173059),(5,t173060)])
theorem t138166_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,6,2,10,5] [] [] t138166 = true := by
  dsimp only [t138166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173058_ok,t173059_ok,t173060_ok]
  decide +kernel
def t138165 : CertTree := (.conflictDup 3 5 5 7)
theorem t138165_ok : checkTreeNode 11 72 11 [3,1,0,7,9,10,6,2,0,5] [] [] t138165 = true := by
  decide +kernel
def t138164 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t138164_ok : checkTreeNode 11 72 11 [3,1,10,7,9,0,6,2,0,5] [] [] t138164 = true := by
  decide +kernel
def t138163 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138163_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,6,2,0,5] [10] [] t138163 = true := by
  decide +kernel
def t99528 : CertTree := (.advance 8 10 t138317)
theorem t99528_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,0,2,7,3] [] [] t99528 = true := by
  dsimp only [t99528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138317_ok]
  decide +kernel
def t99527 : CertTree := (.advance 8 10 t138316)
theorem t99527_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,0,2,7,3] [] [] t99527 = true := by
  dsimp only [t99527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138316_ok]
  decide +kernel
def t99526 : CertTree := (.branch false t138312 [(2,t138313),(4,t138314),(8,t138315)])
theorem t99526_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,7,2,0,3] [] [] t99526 = true := by
  dsimp only [t99526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138312_ok,t138313_ok,t138314_ok,t138315_ok]
  decide +kernel
def t99525 : CertTree := (.branch false t138308 [(2,t138309),(5,t138310),(8,t138311)])
theorem t99525_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,7,2,0,3] [] [] t99525 = true := by
  dsimp only [t99525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138308_ok,t138309_ok,t138310_ok,t138311_ok]
  decide +kernel
def t99524 : CertTree := (.conflictDup 6 8 8 10)
theorem t99524_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,9,2,8,3] [] [] t99524 = true := by
  decide +kernel
def t99523 : CertTree := (.advance 7 9 t138307)
theorem t99523_ok : checkTreeNode 11 72 10 [4,1,0,6,9,7,0,2,8,3] [] [] t99523 = true := by
  dsimp only [t99523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138307_ok]
  decide +kernel
def t99522 : CertTree := (.conflictDup 1 3 7 9)
theorem t99522_ok : checkTreeNode 11 72 10 [4,1,9,6,0,7,0,2,8,3] [] [] t99522 = true := by
  decide +kernel
def t99521 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99521_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,0,2,8,3] [9] [] t99521 = true := by
  decide +kernel
def t99520 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t99520_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,8,2,9,3] [] [] t99520 = true := by
  decide +kernel
def t99519 : CertTree := (.conflictDup 3 5 5 7)
theorem t99519_ok : checkTreeNode 11 72 10 [4,1,0,6,9,7,8,2,0,3] [] [] t99519 = true := by
  decide +kernel
def t99518 : CertTree := (.conflictDup 1 3 6 8)
theorem t99518_ok : checkTreeNode 11 72 10 [4,1,9,6,0,7,8,2,0,3] [] [] t99518 = true := by
  decide +kernel
def t99517 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t99517_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,8,2,0,3] [9] [] t99517 = true := by
  decide +kernel
def t99516 : CertTree := (.conflictDup 3 5 7 10)
theorem t99516_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,0,2,9,3] [] [] t99516 = true := by
  decide +kernel
def t99515 : CertTree := (.branch false t138304 [(2,t138305),(8,t138306)])
theorem t99515_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,9,2,0,3] [] [] t99515 = true := by
  dsimp only [t99515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138304_ok,t138305_ok,t138306_ok]
  decide +kernel
def t99514 : CertTree := (.conflictDup 2 4 4 6)
theorem t99514_ok : checkTreeNode 11 72 10 [4,1,9,6,8,7,0,2,0,3] [] [] t99514 = true := by
  decide +kernel
def t99513 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99513_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,0,2,0,3] [9] [] t99513 = true := by
  decide +kernel
def t99512 : CertTree := (.advance 6 8 t138303)
theorem t99512_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,8,2,9,3] [] [] t99512 = true := by
  dsimp only [t99512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138303_ok]
  decide +kernel
def t99511 : CertTree := (.advance 6 8 t138302)
theorem t99511_ok : checkTreeNode 11 72 10 [4,1,0,6,7,9,8,2,0,3] [] [] t99511 = true := by
  dsimp only [t99511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138302_ok]
  decide +kernel
def t99510 : CertTree := (.conflictDup 1 3 6 8)
theorem t99510_ok : checkTreeNode 11 72 10 [4,1,9,6,7,0,8,2,0,3] [] [] t99510 = true := by
  decide +kernel
def t99509 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99509_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,8,2,0,3] [9] [] t99509 = true := by
  decide +kernel
def t99508 : CertTree := (.branch false t138299 [(2,t138300),(6,t138301)])
theorem t99508_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,0,2,9,3] [] [] t99508 = true := by
  dsimp only [t99508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138299_ok,t138300_ok,t138301_ok]
  decide +kernel
def t99507 : CertTree := (.branch false t138296 [(2,t138297),(8,t138298)])
theorem t99507_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,9,2,0,3] [] [] t99507 = true := by
  dsimp only [t99507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138296_ok,t138297_ok,t138298_ok]
  decide +kernel
def t99506 : CertTree := (.conflictDup 2 4 4 6)
theorem t99506_ok : checkTreeNode 11 72 10 [4,1,9,6,7,8,0,2,0,3] [] [] t99506 = true := by
  decide +kernel
def t99505 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99505_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,0,2,0,3] [9] [] t99505 = true := by
  decide +kernel
def t99504 : CertTree := (.conflictDup 0 3 7 9)
theorem t99504_ok : checkTreeNode 11 72 10 [4,1,6,0,0,8,0,2,9,3] [] [] t99504 = true := by
  decide +kernel
def t99503 : CertTree := (.conflictDup 0 3 6 8)
theorem t99503_ok : checkTreeNode 11 72 10 [4,1,6,0,0,8,9,2,0,3] [] [] t99503 = true := by
  decide +kernel
def t99502 : CertTree := (.branch false t138292 [(3,t138293),(6,t138294),(8,t138295)])
theorem t99502_ok : checkTreeNode 11 72 10 [4,1,6,0,9,8,0,2,0,3] [] [] t99502 = true := by
  dsimp only [t99502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138292_ok,t138293_ok,t138294_ok,t138295_ok]
  decide +kernel
def t99501 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t99501_ok : checkTreeNode 11 72 10 [4,1,6,9,0,8,0,2,0,3] [] [] t99501 = true := by
  decide +kernel
def t99500 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t99500_ok : checkTreeNode 11 72 10 [4,1,6,0,0,8,0,2,0,3] [9] [] t99500 = true := by
  decide +kernel
def t99499 : CertTree := (.conflictDup 0 3 7 9)
theorem t99499_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,0,2,9,3] [] [] t99499 = true := by
  decide +kernel
def t99498 : CertTree := (.conflictDup 0 3 6 8)
theorem t99498_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,9,2,0,3] [] [] t99498 = true := by
  decide +kernel
def t99497 : CertTree := (.branch false t138288 [(3,t138289),(6,t138290),(8,t138291)])
theorem t99497_ok : checkTreeNode 11 72 10 [4,1,6,0,8,9,0,2,0,3] [] [] t99497 = true := by
  dsimp only [t99497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138288_ok,t138289_ok,t138290_ok,t138291_ok]
  decide +kernel
def t99496 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t99496_ok : checkTreeNode 11 72 10 [4,1,6,9,8,0,0,2,0,3] [] [] t99496 = true := by
  decide +kernel
def t99495 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t99495_ok : checkTreeNode 11 72 10 [4,1,6,0,8,0,0,2,0,3] [9] [] t99495 = true := by
  decide +kernel
def t99368 : CertTree := (.conflictDup 6 8 8 10)
theorem t99368_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,9,2,6,5] [] [] t99368 = true := by
  decide +kernel
def t99367 : CertTree := (.branch false t138204 [(2,t138205),(3,t138206),(6,t138207)])
theorem t99367_ok : checkTreeNode 11 72 10 [3,1,0,0,9,7,0,2,6,5] [] [] t99367 = true := by
  dsimp only [t99367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138204_ok,t138205_ok,t138206_ok,t138207_ok]
  decide +kernel
def t99366 : CertTree := (.branch false t138200 [(2,t138201),(4,t138202),(6,t138203)])
theorem t99366_ok : checkTreeNode 11 72 10 [3,1,0,9,0,7,0,2,6,5] [] [] t99366 = true := by
  dsimp only [t99366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138200_ok,t138201_ok,t138202_ok,t138203_ok]
  decide +kernel
def t99365 : CertTree := (.conflictDup 0 3 7 10)
theorem t99365_ok : checkTreeNode 11 72 10 [3,1,9,0,0,7,0,2,6,5] [] [] t99365 = true := by
  decide +kernel
def t99364 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t99364_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,0,2,6,5] [9] [] t99364 = true := by
  decide +kernel
def t99363 : CertTree := (.conflictDup 6 8 8 10)
theorem t99363_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,9,2,6,5] [] [] t99363 = true := by
  decide +kernel
def t99362 : CertTree := (.branch false t138196 [(2,t138197),(3,t138198),(6,t138199)])
theorem t99362_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,0,2,6,5] [] [] t99362 = true := by
  dsimp only [t99362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138196_ok,t138197_ok,t138198_ok,t138199_ok]
  decide +kernel
def t99361 : CertTree := (.branch false t138192 [(2,t138193),(5,t138194),(6,t138195)])
theorem t99361_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,0,2,6,5] [] [] t99361 = true := by
  dsimp only [t99361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138192_ok,t138193_ok,t138194_ok,t138195_ok]
  decide +kernel
def t99360 : CertTree := (.conflictDup 0 3 7 10)
theorem t99360_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,0,2,6,5] [] [] t99360 = true := by
  decide +kernel
def t99359 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t99359_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,0,2,6,5] [9] [] t99359 = true := by
  decide +kernel
def t99358 : CertTree := (.conflictDup 6 8 8 10)
theorem t99358_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,9,2,6,5] [] [] t99358 = true := by
  decide +kernel
def t99357 : CertTree := (.branch false t138188 [(2,t138189),(4,t138190),(6,t138191)])
theorem t99357_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,0,2,6,5] [] [] t99357 = true := by
  dsimp only [t99357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138188_ok,t138189_ok,t138190_ok,t138191_ok]
  decide +kernel
def t99356 : CertTree := (.branch false t138184 [(2,t138185),(5,t138186),(6,t138187)])
theorem t99356_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,0,2,6,5] [] [] t99356 = true := by
  dsimp only [t99356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138184_ok,t138185_ok,t138186_ok,t138187_ok]
  decide +kernel
def t99355 : CertTree := (.conflictDup 0 3 7 10)
theorem t99355_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,0,2,6,5] [] [] t99355 = true := by
  decide +kernel
def t99354 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t99354_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,0,2,6,5] [9] [] t99354 = true := by
  decide +kernel
def t99353 : CertTree := (.branch false t138180 [(2,t138181),(3,t138182),(5,t138183)])
theorem t99353_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,6,2,9,5] [] [] t99353 = true := by
  dsimp only [t99353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138180_ok,t138181_ok,t138182_ok,t138183_ok]
  decide +kernel
def t99352 : CertTree := (.branch false t138176 [(2,t138177),(3,t138178),(8,t138179)])
theorem t99352_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,6,2,0,5] [] [] t99352 = true := by
  dsimp only [t99352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138176_ok,t138177_ok,t138178_ok,t138179_ok]
  decide +kernel
def t99351 : CertTree := (.branch false t138172 [(2,t138173),(5,t138174),(8,t138175)])
theorem t99351_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,6,2,0,5] [] [] t99351 = true := by
  dsimp only [t99351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138172_ok,t138173_ok,t138174_ok,t138175_ok]
  decide +kernel
def t99350 : CertTree := (.advance 1 3 t138171)
theorem t99350_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,6,2,0,5] [] [] t99350 = true := by
  dsimp only [t99350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138171_ok]
  decide +kernel
def t99349 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t99349_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,6,2,0,5] [9] [] t99349 = true := by
  decide +kernel
def t99348 : CertTree := (.dual 5 [(1,p 0x89a294824418818c2),(1,p 0x1a294a)] [])
theorem t99348_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,6,2,9,5] [] [] t99348 = true := by
  decide +kernel
def t99347 : CertTree := (.branch false t138167 [(2,t138168),(4,t138169),(8,t138170)])
theorem t99347_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,6,2,0,5] [] [] t99347 = true := by
  dsimp only [t99347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138167_ok,t138168_ok,t138169_ok,t138170_ok]
  decide +kernel
def t99346 : CertTree := (.branch false t138163 [(2,t138164),(5,t138165),(8,t138166)])
theorem t99346_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,6,2,0,5] [] [] t99346 = true := by
  dsimp only [t99346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138163_ok,t138164_ok,t138165_ok,t138166_ok]
  decide +kernel
def t99345 : CertTree := (.dual 6 [(1,p 0x1529281493913c62902946)] [])
theorem t99345_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,6,2,0,5] [] [] t99345 = true := by
  decide +kernel
def t99344 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t99344_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,6,2,0,5] [9] [] t99344 = true := by
  decide +kernel
def t61337 : CertTree := (.conflictDup 6 8 8 10)
theorem t61337_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,8,2,7,3] [] [] t61337 = true := by
  decide +kernel
def t61336 : CertTree := (.advance 7 9 t99528)
theorem t61336_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,0,2,7,3] [] [] t61336 = true := by
  dsimp only [t61336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99528_ok]
  decide +kernel
def t61335 : CertTree := (.advance 7 9 t99527)
theorem t61335_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,0,2,7,3] [] [] t61335 = true := by
  dsimp only [t61335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99527_ok]
  decide +kernel
def t61334 : CertTree := (.conflictDup 1 3 7 9)
theorem t61334_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,0,2,7,3] [] [] t61334 = true := by
  decide +kernel
def t61333 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61333_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,0,2,7,3] [8] [] t61333 = true := by
  decide +kernel
def t61332 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61332_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,7,2,8,3] [] [] t61332 = true := by
  decide +kernel
def t61331 : CertTree := (.advance 6 8 t99526)
theorem t61331_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,7,2,0,3] [] [] t61331 = true := by
  dsimp only [t61331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99526_ok]
  decide +kernel
def t61330 : CertTree := (.advance 6 8 t99525)
theorem t61330_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,7,2,0,3] [] [] t61330 = true := by
  dsimp only [t61330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99525_ok]
  decide +kernel
def t61329 : CertTree := (.conflictDup 1 3 6 8)
theorem t61329_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,7,2,0,3] [] [] t61329 = true := by
  decide +kernel
def t61328 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t61328_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,7,2,0,3] [8] [] t61328 = true := by
  decide +kernel
def t61327 : CertTree := (.branch false t99521 [(2,t99522),(4,t99523),(6,t99524)])
theorem t61327_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,0,2,8,3] [] [] t61327 = true := by
  dsimp only [t61327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99521_ok,t99522_ok,t99523_ok,t99524_ok]
  decide +kernel
def t61326 : CertTree := (.branch false t99517 [(2,t99518),(4,t99519),(8,t99520)])
theorem t61326_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,8,2,0,3] [] [] t61326 = true := by
  dsimp only [t61326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99517_ok,t99518_ok,t99519_ok,t99520_ok]
  decide +kernel
def t61325 : CertTree := (.branch false t99513 [(2,t99514),(6,t99515),(8,t99516)])
theorem t61325_ok : checkTreeNode 11 72 9 [4,1,0,6,8,7,0,2,0,3] [] [] t61325 = true := by
  dsimp only [t61325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99513_ok,t99514_ok,t99515_ok,t99516_ok]
  decide +kernel
def t61324 : CertTree := (.dual 9 [(1,p 0x2a52504c839868c520528c2944),(1,p 0xa94941120e61a2948)] [])
theorem t61324_ok : checkTreeNode 11 72 9 [4,1,8,6,0,7,0,2,0,3] [] [] t61324 = true := by
  decide +kernel
def t61323 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61323_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,0,2,0,3] [8] [] t61323 = true := by
  decide +kernel
def t61322 : CertTree := (.conflictDup 3 5 7 10)
theorem t61322_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,0,2,8,3] [] [] t61322 = true := by
  decide +kernel
def t61321 : CertTree := (.branch false t99509 [(2,t99510),(5,t99511),(8,t99512)])
theorem t61321_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,8,2,0,3] [] [] t61321 = true := by
  dsimp only [t61321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99509_ok,t99510_ok,t99511_ok,t99512_ok]
  decide +kernel
def t61320 : CertTree := (.branch false t99505 [(2,t99506),(6,t99507),(8,t99508)])
theorem t61320_ok : checkTreeNode 11 72 9 [4,1,0,6,7,8,0,2,0,3] [] [] t61320 = true := by
  dsimp only [t61320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99505_ok,t99506_ok,t99507_ok,t99508_ok]
  decide +kernel
def t61319 : CertTree := (.conflictDup 0 3 3 5)
theorem t61319_ok : checkTreeNode 11 72 9 [4,1,8,6,7,0,0,2,0,3] [] [] t61319 = true := by
  decide +kernel
def t61318 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61318_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,0,2,0,3] [8] [] t61318 = true := by
  decide +kernel
def t61317 : CertTree := (.conflictDup 0 3 8 10)
theorem t61317_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,0,2,8,3] [] [] t61317 = true := by
  decide +kernel
def t61316 : CertTree := (.dual 5 [(1,p 0xa94940949c89a58841842082102),(1,p 0x1a294a)] [])
theorem t61316_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,8,2,0,3] [] [] t61316 = true := by
  decide +kernel
def t61315 : CertTree := (.branch false t99500 [(3,t99501),(4,t99502),(6,t99503),(8,t99504)])
theorem t61315_ok : checkTreeNode 11 72 9 [4,1,6,0,0,8,0,2,0,3] [] [] t61315 = true := by
  dsimp only [t61315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99500_ok,t99501_ok,t99502_ok,t99503_ok,t99504_ok]
  decide +kernel
def t61314 : CertTree := (.branch false t99495 [(3,t99496),(5,t99497),(6,t99498),(8,t99499)])
theorem t61314_ok : checkTreeNode 11 72 9 [4,1,6,0,8,0,0,2,0,3] [] [] t61314 = true := by
  dsimp only [t61314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99495_ok,t99496_ok,t99497_ok,t99498_ok,t99499_ok]
  decide +kernel
def t61313 : CertTree := (.dual 9 [(1,p 0x54a4a09a268c520528c2944),(1,p 0x1529282289a2948)] [])
theorem t61313_ok : checkTreeNode 11 72 9 [4,1,6,8,0,0,0,2,0,3] [] [] t61313 = true := by
  decide +kernel
def t61312 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t61312_ok : checkTreeNode 11 72 9 [4,1,6,0,0,0,0,2,0,3] [8] [] t61312 = true := by
  decide +kernel
def t61193 : CertTree := (.branch false t99364 [(2,t99365),(3,t99366),(4,t99367),(6,t99368)])
theorem t61193_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,0,2,6,5] [] [] t61193 = true := by
  dsimp only [t61193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99364_ok,t99365_ok,t99366_ok,t99367_ok,t99368_ok]
  decide +kernel
def t61192 : CertTree := (.branch false t99359 [(2,t99360),(3,t99361),(5,t99362),(6,t99363)])
theorem t61192_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,0,2,6,5] [] [] t61192 = true := by
  dsimp only [t61192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99359_ok,t99360_ok,t99361_ok,t99362_ok,t99363_ok]
  decide +kernel
def t61191 : CertTree := (.branch false t99354 [(2,t99355),(4,t99356),(5,t99357),(6,t99358)])
theorem t61191_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,0,2,6,5] [] [] t61191 = true := by
  dsimp only [t61191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99354_ok,t99355_ok,t99356_ok,t99357_ok,t99358_ok]
  decide +kernel
def t61190 : CertTree := (.branch false t99349 [(2,t99350),(3,t99351),(5,t99352),(8,t99353)])
theorem t61190_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,6,2,0,5] [] [] t61190 = true := by
  dsimp only [t61190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99349_ok,t99350_ok,t99351_ok,t99352_ok,t99353_ok]
  decide +kernel
def t61189 : CertTree := (.branch false t99344 [(2,t99345),(4,t99346),(5,t99347),(8,t99348)])
theorem t61189_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,6,2,0,5] [] [] t61189 = true := by
  dsimp only [t61189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99344_ok,t99345_ok,t99346_ok,t99347_ok,t99348_ok]
  decide +kernel
def t31307 : CertTree := (.branch false t61333 [(2,t61334),(4,t61335),(5,t61336),(6,t61337)])
theorem t31307_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,0,2,7,3] [] [] t31307 = true := by
  dsimp only [t31307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61333_ok,t61334_ok,t61335_ok,t61336_ok,t61337_ok]
  decide +kernel
def t31306 : CertTree := (.branch false t61328 [(2,t61329),(4,t61330),(5,t61331),(8,t61332)])
theorem t31306_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,7,2,0,3] [] [] t31306 = true := by
  dsimp only [t31306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61328_ok,t61329_ok,t61330_ok,t61331_ok,t61332_ok]
  decide +kernel
def t31305 : CertTree := (.branch false t61323 [(2,t61324),(4,t61325),(6,t61326),(8,t61327)])
theorem t31305_ok : checkTreeNode 11 72 8 [4,1,0,6,0,7,0,2,0,3] [] [] t31305 = true := by
  dsimp only [t31305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61323_ok,t61324_ok,t61325_ok,t61326_ok,t61327_ok]
  decide +kernel
def t31304 : CertTree := (.branch false t61318 [(2,t61319),(5,t61320),(6,t61321),(8,t61322)])
theorem t31304_ok : checkTreeNode 11 72 8 [4,1,0,6,7,0,0,2,0,3] [] [] t31304 = true := by
  dsimp only [t31304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61318_ok,t61319_ok,t61320_ok,t61321_ok,t61322_ok]
  decide +kernel
def t31303 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t31303_ok : checkTreeNode 11 72 8 [4,1,7,6,0,0,0,2,0,3] [] [] t31303 = true := by
  decide +kernel
def t31302 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t31302_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,0,2,0,3] [7] [] t31302 = true := by
  decide +kernel
def t31301 : CertTree := (.branch false t61312 [(3,t61313),(4,t61314),(5,t61315),(6,t61316),(8,t61317)])
theorem t31301_ok : checkTreeNode 11 72 8 [4,1,6,0,0,0,0,2,0,3] [] [] t31301 = true := by
  dsimp only [t31301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61312_ok,t61313_ok,t61314_ok,t61315_ok,t61316_ok,t61317_ok]
  decide +kernel
def t31234 : CertTree := (.dual 5 [(1,p 0x113cb24418818c2),(1,p 0x162108)] [])
theorem t31234_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,7,2,6,5] [] [] t31234 = true := by
  decide +kernel
def t31233 : CertTree := (.advance 7 9 t61193)
theorem t31233_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,0,2,6,5] [] [] t31233 = true := by
  dsimp only [t31233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61193_ok]
  decide +kernel
def t31232 : CertTree := (.advance 7 9 t61192)
theorem t31232_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,0,2,6,5] [] [] t31232 = true := by
  dsimp only [t31232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61192_ok]
  decide +kernel
def t31231 : CertTree := (.advance 7 9 t61191)
theorem t31231_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,0,2,6,5] [] [] t31231 = true := by
  dsimp only [t31231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61191_ok]
  decide +kernel
def t31230 : CertTree := (.conflictDup 0 3 8 10)
theorem t31230_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,0,2,6,5] [] [] t31230 = true := by
  decide +kernel
def t31229 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t31229_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,0,2,6,5] [7] [] t31229 = true := by
  decide +kernel
def t31228 : CertTree := (.dual 5 [(1,p 0x113cb24418818c2),(1,p 0x162108)] [])
theorem t31228_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,6,2,7,5] [] [] t31228 = true := by
  decide +kernel
def t31227 : CertTree := (.dual 10002 [(833,p 0xa94940a49c4a4c44d24418820c2),(834,p 0x54a4a04a4e44d24418820c2)] [])
theorem t31227_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,6,2,0,5] [] [] t31227 = true := by
  decide +kernel
def t31226 : CertTree := (.advance 6 8 t61190)
theorem t31226_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,6,2,0,5] [] [] t31226 = true := by
  dsimp only [t31226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61190_ok]
  decide +kernel
def t31225 : CertTree := (.advance 6 8 t61189)
theorem t31225_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,6,2,0,5] [] [] t31225 = true := by
  dsimp only [t31225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61189_ok]
  decide +kernel
def t31224 : CertTree := (.conflictDup 1 3 6 8)
theorem t31224_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,6,2,0,5] [] [] t31224 = true := by
  decide +kernel
def t31223 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t31223_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,6,2,0,5] [7] [] t31223 = true := by
  decide +kernel
def t13135 : CertTree := (.branch false t31302 [(2,t31303),(4,t31304),(5,t31305),(6,t31306),(8,t31307)])
theorem t13135_ok : checkTreeNode 11 72 7 [4,1,0,6,0,0,0,2,0,3] [] [] t13135 = true := by
  dsimp only [t13135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31302_ok,t31303_ok,t31304_ok,t31305_ok,t31306_ok,t31307_ok]
  decide +kernel
def t13134 : CertTree := (.advance 1 3 t31301)
theorem t13134_ok : checkTreeNode 11 72 7 [4,1,6,0,0,0,0,2,0,3] [] [] t13134 = true := by
  dsimp only [t13134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31301_ok]
  decide +kernel
def t13133 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t13133_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,0,2,0,3] [6] [] t13133 = true := by
  decide +kernel
def t13072 : CertTree := (.branch false t31229 [(2,t31230),(3,t31231),(4,t31232),(5,t31233),(6,t31234)])
theorem t13072_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,2,6,5] [] [] t13072 = true := by
  dsimp only [t13072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31229_ok,t31230_ok,t31231_ok,t31232_ok,t31233_ok,t31234_ok]
  decide +kernel
def t13071 : CertTree := (.branch false t31223 [(2,t31224),(3,t31225),(4,t31226),(5,t31227),(8,t31228)])
theorem t13071_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,6,2,0,5] [] [] t13071 = true := by
  dsimp only [t13071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31223_ok,t31224_ok,t31225_ok,t31226_ok,t31227_ok,t31228_ok]
  decide +kernel
end Pure11L72
