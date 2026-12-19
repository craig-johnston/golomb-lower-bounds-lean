import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229688 : CertTree := (.conflictDup 1 3 6 10)
theorem t229688_ok : checkTreeNode 11 72 17 [3,7,16,1,5,14,8,4,9,2] [] [] t229688 = true := by
  decide +kernel
def t229687 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229687_ok : checkTreeNode 11 72 17 [3,7,0,1,5,14,8,4,9,2] [16] [] t229687 = true := by
  decide +kernel
def t229686 : CertTree := (.conflictDup 0 4 6 10)
theorem t229686_ok : checkTreeNode 11 72 17 [3,5,16,1,6,12,10,4,9,2] [] [] t229686 = true := by
  decide +kernel
def t229685 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229685_ok : checkTreeNode 11 72 17 [3,5,0,1,6,12,10,4,9,2] [16] [] t229685 = true := by
  decide +kernel
def t228207 : CertTree := (.branch false t229687 [(2,t229688)])
theorem t228207_ok : checkTreeNode 11 72 16 [3,7,0,1,5,14,8,4,9,2] [] [] t228207 = true := by
  dsimp only [t228207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229687_ok,t229688_ok]
  decide +kernel
def t228206 : CertTree := (.branch false t229685 [(2,t229686)])
theorem t228206_ok : checkTreeNode 11 72 16 [3,5,0,1,6,12,10,4,9,2] [] [] t228206 = true := by
  dsimp only [t228206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229685_ok,t229686_ok]
  decide +kernel
def t228205 : CertTree := (.conflictDup 2 4 7 10)
theorem t228205_ok : checkTreeNode 11 72 16 [3,5,15,1,6,11,9,4,10,2] [] [] t228205 = true := by
  decide +kernel
def t228204 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228204_ok : checkTreeNode 11 72 16 [3,5,0,1,6,11,9,4,10,2] [15] [] t228204 = true := by
  decide +kernel
def t225225 : CertTree := (.advance 7 10 t228207)
theorem t225225_ok : checkTreeNode 11 72 15 [3,7,0,1,5,14,8,4,9,2] [] [] t225225 = true := by
  dsimp only [t225225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228207_ok]
  decide +kernel
def t225224 : CertTree := (.conflictDup 2 4 7 10)
theorem t225224_ok : checkTreeNode 11 72 15 [3,7,14,1,5,0,8,4,9,2] [] [] t225224 = true := by
  decide +kernel
def t225223 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t225223_ok : checkTreeNode 11 72 15 [3,7,0,1,5,0,8,4,9,2] [14] [] t225223 = true := by
  decide +kernel
def t225222 : CertTree := (.advance 7 10 t228206)
theorem t225222_ok : checkTreeNode 11 72 15 [3,5,0,1,6,12,10,4,9,2] [] [] t225222 = true := by
  dsimp only [t225222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228206_ok]
  decide +kernel
def t225221 : CertTree := (.branch false t228204 [(2,t228205)])
theorem t225221_ok : checkTreeNode 11 72 15 [3,5,0,1,6,11,9,4,10,2] [] [] t225221 = true := by
  dsimp only [t225221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228204_ok,t228205_ok]
  decide +kernel
def t218958 : CertTree := (.conflictDup 4 6 6 9)
theorem t218958_ok : checkTreeNode 11 72 14 [3,8,0,1,6,13,5,4,10,2] [] [] t218958 = true := by
  decide +kernel
def t218957 : CertTree := (.conflictDup 2 4 7 9)
theorem t218957_ok : checkTreeNode 11 72 14 [3,8,13,1,6,0,5,4,10,2] [] [] t218957 = true := by
  decide +kernel
def t218956 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218956_ok : checkTreeNode 11 72 14 [3,8,0,1,6,0,5,4,10,2] [13] [] t218956 = true := by
  decide +kernel
def t218955 : CertTree := (.branch false t225223 [(2,t225224),(5,t225225)])
theorem t218955_ok : checkTreeNode 11 72 14 [3,7,0,1,5,0,8,4,9,2] [] [] t218955 = true := by
  dsimp only [t218955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225223_ok,t225224_ok,t225225_ok]
  decide +kernel
def t218954 : CertTree := (.advance 6 8 t225222)
theorem t218954_ok : checkTreeNode 11 72 14 [3,5,0,1,6,12,10,4,9,2] [] [] t218954 = true := by
  dsimp only [t218954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225222_ok]
  decide +kernel
def t218953 : CertTree := (.advance 7 9 t225221)
theorem t218953_ok : checkTreeNode 11 72 14 [3,5,0,1,6,11,9,4,10,2] [] [] t218953 = true := by
  dsimp only [t218953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225221_ok]
  decide +kernel
def t205212 : CertTree := (.branch false t218956 [(2,t218957),(5,t218958)])
theorem t205212_ok : checkTreeNode 11 72 13 [3,8,0,1,6,0,5,4,10,2] [] [] t205212 = true := by
  dsimp only [t205212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218956_ok,t218957_ok,t218958_ok]
  decide +kernel
def t205211 : CertTree := (.advance 7 9 t218955)
theorem t205211_ok : checkTreeNode 11 72 13 [3,7,0,1,5,0,8,4,9,2] [] [] t205211 = true := by
  dsimp only [t205211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218955_ok]
  decide +kernel
def t205210 : CertTree := (.conflictDup 3 5 7 10)
theorem t205210_ok : checkTreeNode 11 72 13 [3,5,0,1,12,6,10,4,7,2] [] [] t205210 = true := by
  decide +kernel
def t205209 : CertTree := (.conflictDup 2 4 7 10)
theorem t205209_ok : checkTreeNode 11 72 13 [3,5,12,1,0,6,10,4,7,2] [] [] t205209 = true := by
  decide +kernel
def t205208 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205208_ok : checkTreeNode 11 72 13 [3,5,0,1,0,6,10,4,7,2] [12] [] t205208 = true := by
  decide +kernel
def t205207 : CertTree := (.advance 7 9 t218954)
theorem t205207_ok : checkTreeNode 11 72 13 [3,5,0,1,6,12,10,4,9,2] [] [] t205207 = true := by
  dsimp only [t205207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218954_ok]
  decide +kernel
def t205206 : CertTree := (.conflictDup 2 4 7 9)
theorem t205206_ok : checkTreeNode 11 72 13 [3,5,12,1,6,0,10,4,9,2] [] [] t205206 = true := by
  decide +kernel
def t205205 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205205_ok : checkTreeNode 11 72 13 [3,5,0,1,6,0,10,4,9,2] [12] [] t205205 = true := by
  decide +kernel
def t205204 : CertTree := (.conflictDup 4 6 6 8)
theorem t205204_ok : checkTreeNode 11 72 13 [3,5,0,1,6,10,12,4,9,2] [] [] t205204 = true := by
  decide +kernel
def t205203 : CertTree := (.conflictDup 2 4 7 9)
theorem t205203_ok : checkTreeNode 11 72 13 [3,5,12,1,6,10,0,4,9,2] [] [] t205203 = true := by
  decide +kernel
def t205202 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t205202_ok : checkTreeNode 11 72 13 [3,5,0,1,6,10,0,4,9,2] [12] [] t205202 = true := by
  decide +kernel
def t205201 : CertTree := (.advance 6 8 t218953)
theorem t205201_ok : checkTreeNode 11 72 13 [3,5,0,1,6,11,9,4,10,2] [] [] t205201 = true := by
  dsimp only [t205201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218953_ok]
  decide +kernel
def t180180 : CertTree := (.conflictDup 4 6 6 9)
theorem t180180_ok : checkTreeNode 11 72 12 [3,0,0,1,6,11,5,4,8,2] [] [] t180180 = true := by
  decide +kernel
def t180179 : CertTree := (.conflictDup 2 4 7 9)
theorem t180179_ok : checkTreeNode 11 72 12 [3,0,11,1,6,0,5,4,8,2] [] [] t180179 = true := by
  decide +kernel
def t180178 : CertTree := (.conflictDup 0 2 7 10)
theorem t180178_ok : checkTreeNode 11 72 12 [3,11,0,1,6,0,5,4,8,2] [] [] t180178 = true := by
  decide +kernel
def t180177 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t180177_ok : checkTreeNode 11 72 12 [3,0,0,1,6,0,5,4,8,2] [11] [] t180177 = true := by
  decide +kernel
def t180176 : CertTree := (.advance 8 10 t205212)
theorem t180176_ok : checkTreeNode 11 72 12 [3,8,0,1,6,0,5,4,10,2] [] [] t180176 = true := by
  dsimp only [t180176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205212_ok]
  decide +kernel
def t180175 : CertTree := (.advance 6 8 t205211)
theorem t180175_ok : checkTreeNode 11 72 12 [3,7,0,1,5,0,8,4,9,2] [] [] t180175 = true := by
  dsimp only [t180175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205211_ok]
  decide +kernel
def t180174 : CertTree := (.branch false t205208 [(2,t205209),(4,t205210)])
theorem t180174_ok : checkTreeNode 11 72 12 [3,5,0,1,0,6,10,4,7,2] [] [] t180174 = true := by
  dsimp only [t180174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205208_ok,t205209_ok,t205210_ok]
  decide +kernel
def t180173 : CertTree := (.branch false t205205 [(2,t205206),(5,t205207)])
theorem t180173_ok : checkTreeNode 11 72 12 [3,5,0,1,6,0,10,4,9,2] [] [] t180173 = true := by
  dsimp only [t180173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205205_ok,t205206_ok,t205207_ok]
  decide +kernel
def t180172 : CertTree := (.branch false t205202 [(2,t205203),(6,t205204)])
theorem t180172_ok : checkTreeNode 11 72 12 [3,5,0,1,6,10,0,4,9,2] [] [] t180172 = true := by
  dsimp only [t180172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205202_ok,t205203_ok,t205204_ok]
  decide +kernel
def t180171 : CertTree := (.advance 8 10 t205201)
theorem t180171_ok : checkTreeNode 11 72 12 [3,5,0,1,6,11,9,4,10,2] [] [] t180171 = true := by
  dsimp only [t180171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205201_ok]
  decide +kernel
def t180170 : CertTree := (.conflictDup 2 4 8 10)
theorem t180170_ok : checkTreeNode 11 72 12 [3,5,11,1,6,0,9,4,10,2] [] [] t180170 = true := by
  decide +kernel
def t180169 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180169_ok : checkTreeNode 11 72 12 [3,5,0,1,6,0,9,4,10,2] [11] [] t180169 = true := by
  decide +kernel
def t180168 : CertTree := (.conflictDup 6 8 8 10)
theorem t180168_ok : checkTreeNode 11 72 12 [3,5,0,1,6,10,9,4,11,2] [] [] t180168 = true := by
  decide +kernel
def t180167 : CertTree := (.conflictDup 1 5 5 8)
theorem t180167_ok : checkTreeNode 11 72 12 [3,5,11,1,6,10,9,4,0,2] [] [] t180167 = true := by
  decide +kernel
def t180166 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180166_ok : checkTreeNode 11 72 12 [3,5,0,1,6,10,9,4,0,2] [11] [] t180166 = true := by
  decide +kernel
def t180165 : CertTree := (.conflictDup 4 6 7 9)
theorem t180165_ok : checkTreeNode 11 72 12 [3,5,0,1,6,9,10,4,11,2] [] [] t180165 = true := by
  decide +kernel
def t180164 : CertTree := (.conflictDup 1 5 5 8)
theorem t180164_ok : checkTreeNode 11 72 12 [3,5,11,1,6,9,10,4,0,2] [] [] t180164 = true := by
  decide +kernel
def t180163 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180163_ok : checkTreeNode 11 72 12 [3,5,0,1,6,9,10,4,0,2] [11] [] t180163 = true := by
  decide +kernel
def t146488 : CertTree := (.branch false t180177 [(1,t180178),(2,t180179),(5,t180180)])
theorem t146488_ok : checkTreeNode 11 72 11 [3,0,0,1,6,0,5,4,8,2] [] [] t146488 = true := by
  dsimp only [t146488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180177_ok,t180178_ok,t180179_ok,t180180_ok]
  decide +kernel
def t146487 : CertTree := (.advance 0 2 t180176)
theorem t146487_ok : checkTreeNode 11 72 11 [3,8,0,1,6,0,5,4,10,2] [] [] t146487 = true := by
  dsimp only [t146487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180176_ok]
  decide +kernel
def t146486 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t146486_ok : checkTreeNode 11 72 11 [3,8,0,1,6,10,5,4,0,2] [] [] t146486 = true := by
  decide +kernel
def t146485 : CertTree := (.conflictDup 0 2 2 4)
theorem t146485_ok : checkTreeNode 11 72 11 [3,8,10,1,6,0,5,4,0,2] [] [] t146485 = true := by
  decide +kernel
def t146484 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146484_ok : checkTreeNode 11 72 11 [3,8,0,1,6,0,5,4,0,2] [10] [] t146484 = true := by
  decide +kernel
def t146483 : CertTree := (.conflictDup 4 6 8 10)
theorem t146483_ok : checkTreeNode 11 72 11 [3,6,0,1,7,5,0,4,10,2] [] [] t146483 = true := by
  decide +kernel
def t146482 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t146482_ok : checkTreeNode 11 72 11 [3,6,0,1,7,5,10,4,0,2] [] [] t146482 = true := by
  decide +kernel
def t146481 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t146481_ok : checkTreeNode 11 72 11 [3,6,10,1,7,5,0,4,0,2] [] [] t146481 = true := by
  decide +kernel
def t146480 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146480_ok : checkTreeNode 11 72 11 [3,6,0,1,7,5,0,4,0,2] [10] [] t146480 = true := by
  decide +kernel
def t146479 : CertTree := (.dual 30 [(1,p 0x6962882),(2,p 0x5922082),(2,p 0x38e1882),(1,p 0xa1082)] [])
theorem t146479_ok : checkTreeNode 11 72 11 [3,0,0,1,5,10,8,4,7,2] [] [] t146479 = true := by
  decide +kernel
def t146478 : CertTree := (.conflictDup 2 4 7 9)
theorem t146478_ok : checkTreeNode 11 72 11 [3,0,10,1,5,0,8,4,7,2] [] [] t146478 = true := by
  decide +kernel
def t146477 : CertTree := (.conflictDup 0 2 7 10)
theorem t146477_ok : checkTreeNode 11 72 11 [3,10,0,1,5,0,8,4,7,2] [] [] t146477 = true := by
  decide +kernel
def t146476 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146476_ok : checkTreeNode 11 72 11 [3,0,0,1,5,0,8,4,7,2] [10] [] t146476 = true := by
  decide +kernel
def t146475 : CertTree := (.advance 8 10 t180175)
theorem t146475_ok : checkTreeNode 11 72 11 [3,7,0,1,5,0,8,4,9,2] [] [] t146475 = true := by
  dsimp only [t146475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180175_ok]
  decide +kernel
def t146474 : CertTree := (.advance 7 9 t180174)
theorem t146474_ok : checkTreeNode 11 72 11 [3,5,0,1,0,6,10,4,7,2] [] [] t146474 = true := by
  dsimp only [t146474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180174_ok]
  decide +kernel
def t146473 : CertTree := (.conflictDup 3 5 7 9)
theorem t146473_ok : checkTreeNode 11 72 11 [3,5,0,1,10,6,0,4,7,2] [] [] t146473 = true := by
  decide +kernel
def t146472 : CertTree := (.conflictDup 2 4 7 9)
theorem t146472_ok : checkTreeNode 11 72 11 [3,5,10,1,0,6,0,4,7,2] [] [] t146472 = true := by
  decide +kernel
def t146471 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146471_ok : checkTreeNode 11 72 11 [3,5,0,1,0,6,0,4,7,2] [10] [] t146471 = true := by
  decide +kernel
def t146470 : CertTree := (.advance 8 10 t180173)
theorem t146470_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,10,4,9,2] [] [] t146470 = true := by
  dsimp only [t146470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180173_ok]
  decide +kernel
def t146469 : CertTree := (.advance 8 10 t180172)
theorem t146469_ok : checkTreeNode 11 72 11 [3,5,0,1,6,10,0,4,9,2] [] [] t146469 = true := by
  dsimp only [t146469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180172_ok]
  decide +kernel
def t146468 : CertTree := (.conflictDup 2 4 8 10)
theorem t146468_ok : checkTreeNode 11 72 11 [3,5,10,1,6,0,0,4,9,2] [] [] t146468 = true := by
  decide +kernel
def t146467 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t146467_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,0,4,9,2] [10] [] t146467 = true := by
  decide +kernel
def t146466 : CertTree := (.branch false t180169 [(2,t180170),(5,t180171)])
theorem t146466_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,9,4,10,2] [] [] t146466 = true := by
  dsimp only [t146466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180169_ok,t180170_ok,t180171_ok]
  decide +kernel
def t146465 : CertTree := (.branch false t180166 [(2,t180167),(8,t180168)])
theorem t146465_ok : checkTreeNode 11 72 11 [3,5,0,1,6,10,9,4,0,2] [] [] t146465 = true := by
  dsimp only [t146465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180166_ok,t180167_ok,t180168_ok]
  decide +kernel
def t146464 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t146464_ok : checkTreeNode 11 72 11 [3,5,10,1,6,0,9,4,0,2] [] [] t146464 = true := by
  decide +kernel
def t146463 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146463_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,9,4,0,2] [10] [] t146463 = true := by
  decide +kernel
def t146462 : CertTree := (.conflictDup 3 6 7 10)
theorem t146462_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,0,4,10,2] [] [] t146462 = true := by
  decide +kernel
def t146461 : CertTree := (.branch false t180163 [(2,t180164),(8,t180165)])
theorem t146461_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,10,4,0,2] [] [] t146461 = true := by
  dsimp only [t146461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180163_ok,t180164_ok,t180165_ok]
  decide +kernel
def t146460 : CertTree := (.conflictDup 1 3 4 6)
theorem t146460_ok : checkTreeNode 11 72 11 [3,5,10,1,6,9,0,4,0,2] [] [] t146460 = true := by
  decide +kernel
def t146459 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t146459_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,0,4,0,2] [10] [] t146459 = true := by
  decide +kernel
def t107323 : CertTree := (.advance 8 10 t146488)
theorem t107323_ok : checkTreeNode 11 72 10 [3,0,0,1,6,0,5,4,8,2] [] [] t107323 = true := by
  dsimp only [t107323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146488_ok]
  decide +kernel
def t107322 : CertTree := (.branch false t146484 [(2,t146485),(5,t146486),(8,t146487)])
theorem t107322_ok : checkTreeNode 11 72 10 [3,8,0,1,6,0,5,4,0,2] [] [] t107322 = true := by
  dsimp only [t107322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146484_ok,t146485_ok,t146486_ok,t146487_ok]
  decide +kernel
def t107321 : CertTree := (.branch false t146480 [(2,t146481),(6,t146482),(8,t146483)])
theorem t107321_ok : checkTreeNode 11 72 10 [3,6,0,1,7,5,0,4,0,2] [] [] t107321 = true := by
  dsimp only [t107321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146480_ok,t146481_ok,t146482_ok,t146483_ok]
  decide +kernel
def t107320 : CertTree := (.branch false t146476 [(1,t146477),(2,t146478),(5,t146479)])
theorem t107320_ok : checkTreeNode 11 72 10 [3,0,0,1,5,0,8,4,7,2] [] [] t107320 = true := by
  dsimp only [t107320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146476_ok,t146477_ok,t146478_ok,t146479_ok]
  decide +kernel
def t107319 : CertTree := (.conflictDup 4 6 7 10)
theorem t107319_ok : checkTreeNode 11 72 10 [3,0,0,1,5,9,7,4,8,2] [] [] t107319 = true := by
  decide +kernel
def t107318 : CertTree := (.conflictDup 2 4 8 10)
theorem t107318_ok : checkTreeNode 11 72 10 [3,0,9,1,5,0,7,4,8,2] [] [] t107318 = true := by
  decide +kernel
def t107317 : CertTree := (.conflictDup 0 2 7 9)
theorem t107317_ok : checkTreeNode 11 72 10 [3,9,0,1,5,0,7,4,8,2] [] [] t107317 = true := by
  decide +kernel
def t107316 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t107316_ok : checkTreeNode 11 72 10 [3,0,0,1,5,0,7,4,8,2] [9] [] t107316 = true := by
  decide +kernel
def t107315 : CertTree := (.conflictDup 0 2 8 10)
theorem t107315_ok : checkTreeNode 11 72 10 [3,8,0,1,5,7,0,4,9,2] [] [] t107315 = true := by
  decide +kernel
def t107314 : CertTree := (.conflictDup 3 6 6 8)
theorem t107314_ok : checkTreeNode 11 72 10 [3,8,0,1,5,7,9,4,0,2] [] [] t107314 = true := by
  decide +kernel
def t107313 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t107313_ok : checkTreeNode 11 72 10 [3,8,9,1,5,7,0,4,0,2] [] [] t107313 = true := by
  decide +kernel
def t107312 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t107312_ok : checkTreeNode 11 72 10 [3,8,0,1,5,7,0,4,0,2] [9] [] t107312 = true := by
  decide +kernel
def t107311 : CertTree := (.advance 0 2 t146475)
theorem t107311_ok : checkTreeNode 11 72 10 [3,7,0,1,5,0,8,4,9,2] [] [] t107311 = true := by
  dsimp only [t107311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146475_ok]
  decide +kernel
def t107310 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t107310_ok : checkTreeNode 11 72 10 [3,7,0,1,5,9,8,4,0,2] [] [] t107310 = true := by
  decide +kernel
def t107309 : CertTree := (.conflictDup 0 2 2 4)
theorem t107309_ok : checkTreeNode 11 72 10 [3,7,9,1,5,0,8,4,0,2] [] [] t107309 = true := by
  decide +kernel
def t107308 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t107308_ok : checkTreeNode 11 72 10 [3,7,0,1,5,0,8,4,0,2] [9] [] t107308 = true := by
  decide +kernel
def t107307 : CertTree := (.conflictDup 4 6 7 9)
theorem t107307_ok : checkTreeNode 11 72 10 [3,7,0,1,5,8,0,4,9,2] [] [] t107307 = true := by
  decide +kernel
def t107306 : CertTree := (.conflictDup 4 6 6 8)
theorem t107306_ok : checkTreeNode 11 72 10 [3,7,0,1,5,8,9,4,0,2] [] [] t107306 = true := by
  decide +kernel
def t107305 : CertTree := (.conflictDup 0 2 2 4)
theorem t107305_ok : checkTreeNode 11 72 10 [3,7,9,1,5,8,0,4,0,2] [] [] t107305 = true := by
  decide +kernel
def t107304 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t107304_ok : checkTreeNode 11 72 10 [3,7,0,1,5,8,0,4,0,2] [9] [] t107304 = true := by
  decide +kernel
def t107303 : CertTree := (.conflictDup 5 7 7 9)
theorem t107303_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,6,4,9,2] [] [] t107303 = true := by
  decide +kernel
def t107302 : CertTree := (.conflictDup 3 5 6 8)
theorem t107302_ok : checkTreeNode 11 72 10 [3,5,0,1,9,7,6,4,0,2] [] [] t107302 = true := by
  decide +kernel
def t107301 : CertTree := (.conflictDup 2 4 6 8)
theorem t107301_ok : checkTreeNode 11 72 10 [3,5,9,1,0,7,6,4,0,2] [] [] t107301 = true := by
  decide +kernel
def t107300 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107300_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,6,4,0,2] [9] [] t107300 = true := by
  decide +kernel
def t107299 : CertTree := (.branch false t146471 [(2,t146472),(4,t146473),(6,t146474)])
theorem t107299_ok : checkTreeNode 11 72 10 [3,5,0,1,0,6,0,4,7,2] [] [] t107299 = true := by
  dsimp only [t107299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146471_ok,t146472_ok,t146473_ok,t146474_ok]
  decide +kernel
def t107298 : CertTree := (.conflictDup 6 8 8 10)
theorem t107298_ok : checkTreeNode 11 72 10 [3,5,0,1,0,6,7,4,9,2] [] [] t107298 = true := by
  decide +kernel
def t107297 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t107297_ok : checkTreeNode 11 72 10 [3,5,0,1,9,6,7,4,0,2] [] [] t107297 = true := by
  decide +kernel
def t107296 : CertTree := (.conflictDup 0 3 5 8)
theorem t107296_ok : checkTreeNode 11 72 10 [3,5,9,1,0,6,7,4,0,2] [] [] t107296 = true := by
  decide +kernel
def t107295 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107295_ok : checkTreeNode 11 72 10 [3,5,0,1,0,6,7,4,0,2] [9] [] t107295 = true := by
  decide +kernel
def t107294 : CertTree := (.branch false t146467 [(2,t146468),(5,t146469),(6,t146470)])
theorem t107294_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,0,4,9,2] [] [] t107294 = true := by
  dsimp only [t107294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146467_ok,t146468_ok,t146469_ok,t146470_ok]
  decide +kernel
def t107293 : CertTree := (.branch false t146463 [(2,t146464),(5,t146465),(8,t146466)])
theorem t107293_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,9,4,0,2] [] [] t107293 = true := by
  dsimp only [t107293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146463_ok,t146464_ok,t146465_ok,t146466_ok]
  decide +kernel
def t107292 : CertTree := (.branch false t146459 [(2,t146460),(6,t146461),(8,t146462)])
theorem t107292_ok : checkTreeNode 11 72 10 [3,5,0,1,6,9,0,4,0,2] [] [] t107292 = true := by
  dsimp only [t107292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146459_ok,t146460_ok,t146461_ok,t146462_ok]
  decide +kernel
def t107291 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t107291_ok : checkTreeNode 11 72 10 [3,5,9,1,6,0,0,4,0,2] [] [] t107291 = true := by
  decide +kernel
def t107290 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t107290_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,0,4,0,2] [9] [] t107290 = true := by
  decide +kernel
def t67947 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c62904921082)] [])
theorem t67947_ok : checkTreeNode 11 72 9 [3,0,0,1,0,6,8,4,5,2] [] [] t67947 = true := by
  decide +kernel
def t67946 : CertTree := (.conflictDup 3 5 7 9)
theorem t67946_ok : checkTreeNode 11 72 9 [3,0,0,1,8,6,0,4,5,2] [] [] t67946 = true := by
  decide +kernel
def t67945 : CertTree := (.conflictDup 2 4 7 9)
theorem t67945_ok : checkTreeNode 11 72 9 [3,0,8,1,0,6,0,4,5,2] [] [] t67945 = true := by
  decide +kernel
def t67944 : CertTree := (.conflictDup 0 2 7 10)
theorem t67944_ok : checkTreeNode 11 72 9 [3,8,0,1,0,6,0,4,5,2] [] [] t67944 = true := by
  decide +kernel
def t67943 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67943_ok : checkTreeNode 11 72 9 [3,0,0,1,0,6,0,4,5,2] [8] [] t67943 = true := by
  decide +kernel
def t67942 : CertTree := (.conflictDup 0 2 8 10)
theorem t67942_ok : checkTreeNode 11 72 9 [3,7,0,1,0,6,5,4,8,2] [] [] t67942 = true := by
  decide +kernel
def t67941 : CertTree := (.conflictDup 3 5 6 8)
theorem t67941_ok : checkTreeNode 11 72 9 [3,7,0,1,8,6,5,4,0,2] [] [] t67941 = true := by
  decide +kernel
def t67940 : CertTree := (.conflictDup 2 4 6 8)
theorem t67940_ok : checkTreeNode 11 72 9 [3,7,8,1,0,6,5,4,0,2] [] [] t67940 = true := by
  decide +kernel
def t67939 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67939_ok : checkTreeNode 11 72 9 [3,7,0,1,0,6,5,4,0,2] [8] [] t67939 = true := by
  decide +kernel
def t67938 : CertTree := (.advance 6 8 t107323)
theorem t67938_ok : checkTreeNode 11 72 9 [3,0,0,1,6,0,5,4,8,2] [] [] t67938 = true := by
  dsimp only [t67938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107323_ok]
  decide +kernel
def t67937 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t67937_ok : checkTreeNode 11 72 9 [3,0,0,1,6,8,5,4,0,2] [] [] t67937 = true := by
  decide +kernel
def t67936 : CertTree := (.conflictDup 2 4 6 8)
theorem t67936_ok : checkTreeNode 11 72 9 [3,0,8,1,6,0,5,4,0,2] [] [] t67936 = true := by
  decide +kernel
def t67935 : CertTree := (.advance 6 8 t107322)
theorem t67935_ok : checkTreeNode 11 72 9 [3,8,0,1,6,0,5,4,0,2] [] [] t67935 = true := by
  dsimp only [t67935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107322_ok]
  decide +kernel
def t67934 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t67934_ok : checkTreeNode 11 72 9 [3,0,0,1,6,0,5,4,0,2] [8] [] t67934 = true := by
  decide +kernel
def t67933 : CertTree := (.conflictDup 3 6 7 9)
theorem t67933_ok : checkTreeNode 11 72 9 [3,0,0,1,6,5,0,4,8,2] [] [] t67933 = true := by
  decide +kernel
def t67932 : CertTree := (.conflictDup 3 6 6 8)
theorem t67932_ok : checkTreeNode 11 72 9 [3,0,0,1,6,5,8,4,0,2] [] [] t67932 = true := by
  decide +kernel
def t67931 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t67931_ok : checkTreeNode 11 72 9 [3,0,8,1,6,5,0,4,0,2] [] [] t67931 = true := by
  decide +kernel
def t67930 : CertTree := (.conflictDup 0 2 4 6)
theorem t67930_ok : checkTreeNode 11 72 9 [3,8,0,1,6,5,0,4,0,2] [] [] t67930 = true := by
  decide +kernel
def t67929 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t67929_ok : checkTreeNode 11 72 9 [3,0,0,1,6,5,0,4,0,2] [8] [] t67929 = true := by
  decide +kernel
def t67928 : CertTree := (.conflictDup 5 7 7 9)
theorem t67928_ok : checkTreeNode 11 72 9 [3,6,0,1,0,5,7,4,8,2] [] [] t67928 = true := by
  decide +kernel
def t67927 : CertTree := (.conflictDup 0 2 3 5)
theorem t67927_ok : checkTreeNode 11 72 9 [3,6,0,1,8,5,7,4,0,2] [] [] t67927 = true := by
  decide +kernel
def t67926 : CertTree := (.conflictDup 0 2 2 4)
theorem t67926_ok : checkTreeNode 11 72 9 [3,6,8,1,0,5,7,4,0,2] [] [] t67926 = true := by
  decide +kernel
def t67925 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67925_ok : checkTreeNode 11 72 9 [3,6,0,1,0,5,7,4,0,2] [8] [] t67925 = true := by
  decide +kernel
def t67924 : CertTree := (.advance 0 2 t107321)
theorem t67924_ok : checkTreeNode 11 72 9 [3,6,0,1,7,5,0,4,0,2] [] [] t67924 = true := by
  dsimp only [t67924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107321_ok]
  decide +kernel
def t67923 : CertTree := (.advance 8 10 t107320)
theorem t67923_ok : checkTreeNode 11 72 9 [3,0,0,1,5,0,8,4,7,2] [] [] t67923 = true := by
  dsimp only [t67923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107320_ok]
  decide +kernel
def t67922 : CertTree := (.conflictDup 4 6 7 10)
theorem t67922_ok : checkTreeNode 11 72 9 [3,0,0,1,5,8,0,4,7,2] [] [] t67922 = true := by
  decide +kernel
def t67921 : CertTree := (.conflictDup 2 4 8 10)
theorem t67921_ok : checkTreeNode 11 72 9 [3,0,8,1,5,0,0,4,7,2] [] [] t67921 = true := by
  decide +kernel
def t67920 : CertTree := (.conflictDup 0 2 7 9)
theorem t67920_ok : checkTreeNode 11 72 9 [3,8,0,1,5,0,0,4,7,2] [] [] t67920 = true := by
  decide +kernel
def t67919 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t67919_ok : checkTreeNode 11 72 9 [3,0,0,1,5,0,0,4,7,2] [8] [] t67919 = true := by
  decide +kernel
def t67918 : CertTree := (.branch false t107316 [(1,t107317),(2,t107318),(5,t107319)])
theorem t67918_ok : checkTreeNode 11 72 9 [3,0,0,1,5,0,7,4,8,2] [] [] t67918 = true := by
  dsimp only [t67918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107316_ok,t107317_ok,t107318_ok,t107319_ok]
  decide +kernel
def t67917 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t67917_ok : checkTreeNode 11 72 9 [3,0,0,1,5,8,7,4,0,2] [] [] t67917 = true := by
  decide +kernel
def t67916 : CertTree := (.dual 10000 [(769,p 0x54a4a0524e448314418818c3162882),(385,p 0x2a525029271e318a18c4122082),(769,p 0x2a525018c60a1082)] [])
theorem t67916_ok : checkTreeNode 11 72 9 [3,0,8,1,5,0,7,4,0,2] [] [] t67916 = true := by
  decide +kernel
def t67915 : CertTree := (.conflictDup 0 2 6 8)
theorem t67915_ok : checkTreeNode 11 72 9 [3,8,0,1,5,0,7,4,0,2] [] [] t67915 = true := by
  decide +kernel
def t67914 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t67914_ok : checkTreeNode 11 72 9 [3,0,0,1,5,0,7,4,0,2] [8] [] t67914 = true := by
  decide +kernel
def t67913 : CertTree := (.conflictDup 4 6 7 9)
theorem t67913_ok : checkTreeNode 11 72 9 [3,0,0,1,5,7,0,4,8,2] [] [] t67913 = true := by
  decide +kernel
def t67912 : CertTree := (.conflictDup 4 6 6 8)
theorem t67912_ok : checkTreeNode 11 72 9 [3,0,0,1,5,7,8,4,0,2] [] [] t67912 = true := by
  decide +kernel
def t67911 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t67911_ok : checkTreeNode 11 72 9 [3,0,8,1,5,7,0,4,0,2] [] [] t67911 = true := by
  decide +kernel
def t67910 : CertTree := (.branch false t107312 [(2,t107313),(6,t107314),(8,t107315)])
theorem t67910_ok : checkTreeNode 11 72 9 [3,8,0,1,5,7,0,4,0,2] [] [] t67910 = true := by
  dsimp only [t67910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107312_ok,t107313_ok,t107314_ok,t107315_ok]
  decide +kernel
def t67909 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t67909_ok : checkTreeNode 11 72 9 [3,0,0,1,5,7,0,4,0,2] [8] [] t67909 = true := by
  decide +kernel
def t67908 : CertTree := (.conflictDup 0 2 8 10)
theorem t67908_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,0,4,8,2] [] [] t67908 = true := by
  decide +kernel
def t67907 : CertTree := (.branch false t107308 [(2,t107309),(5,t107310),(8,t107311)])
theorem t67907_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,8,4,0,2] [] [] t67907 = true := by
  dsimp only [t67907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107308_ok,t107309_ok,t107310_ok,t107311_ok]
  decide +kernel
def t67906 : CertTree := (.branch false t107304 [(2,t107305),(6,t107306),(8,t107307)])
theorem t67906_ok : checkTreeNode 11 72 9 [3,7,0,1,5,8,0,4,0,2] [] [] t67906 = true := by
  dsimp only [t67906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107304_ok,t107305_ok,t107306_ok,t107307_ok]
  decide +kernel
def t67905 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t67905_ok : checkTreeNode 11 72 9 [3,7,8,1,5,0,0,4,0,2] [] [] t67905 = true := by
  decide +kernel
def t67904 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t67904_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,0,4,0,2] [8] [] t67904 = true := by
  decide +kernel
def t67903 : CertTree := (.branch false t107300 [(2,t107301),(4,t107302),(8,t107303)])
theorem t67903_ok : checkTreeNode 11 72 9 [3,5,0,1,0,7,6,4,0,2] [] [] t67903 = true := by
  dsimp only [t67903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107300_ok,t107301_ok,t107302_ok,t107303_ok]
  decide +kernel
def t67902 : CertTree := (.advance 8 10 t107299)
theorem t67902_ok : checkTreeNode 11 72 9 [3,5,0,1,0,6,0,4,7,2] [] [] t67902 = true := by
  dsimp only [t67902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107299_ok]
  decide +kernel
def t67901 : CertTree := (.branch false t107295 [(2,t107296),(4,t107297),(8,t107298)])
theorem t67901_ok : checkTreeNode 11 72 9 [3,5,0,1,0,6,7,4,0,2] [] [] t67901 = true := by
  dsimp only [t67901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107295_ok,t107296_ok,t107297_ok,t107298_ok]
  decide +kernel
def t67900 : CertTree := (.branch false t107290 [(2,t107291),(5,t107292),(6,t107293),(8,t107294)])
theorem t67900_ok : checkTreeNode 11 72 9 [3,5,0,1,6,0,0,4,0,2] [] [] t67900 = true := by
  dsimp only [t67900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107290_ok,t107291_ok,t107292_ok,t107293_ok,t107294_ok]
  decide +kernel
def t36372 : CertTree := (.branch false t67943 [(1,t67944),(2,t67945),(4,t67946),(6,t67947)])
theorem t36372_ok : checkTreeNode 11 72 8 [3,0,0,1,0,6,0,4,5,2] [] [] t36372 = true := by
  dsimp only [t36372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67943_ok,t67944_ok,t67945_ok,t67946_ok,t67947_ok]
  decide +kernel
def t36371 : CertTree := (.conflictDup 6 8 8 10)
theorem t36371_ok : checkTreeNode 11 72 8 [3,0,0,1,0,6,5,4,7,2] [] [] t36371 = true := by
  decide +kernel
def t36370 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t36370_ok : checkTreeNode 11 72 8 [3,0,0,1,7,6,5,4,0,2] [] [] t36370 = true := by
  decide +kernel
def t36369 : CertTree := (.dual 10004 [(556,p 0x54a4a0524e292622414818a3122082),(1111,p 0x15292812938d18a4122082)] [])
theorem t36369_ok : checkTreeNode 11 72 8 [3,0,7,1,0,6,5,4,0,2] [] [] t36369 = true := by
  decide +kernel
def t36368 : CertTree := (.branch false t67939 [(2,t67940),(4,t67941),(8,t67942)])
theorem t36368_ok : checkTreeNode 11 72 8 [3,7,0,1,0,6,5,4,0,2] [] [] t36368 = true := by
  dsimp only [t36368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67939_ok,t67940_ok,t67941_ok,t67942_ok]
  decide +kernel
def t36367 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t36367_ok : checkTreeNode 11 72 8 [3,0,0,1,0,6,5,4,0,2] [7] [] t36367 = true := by
  decide +kernel
def t36366 : CertTree := (.branch false t67934 [(1,t67935),(2,t67936),(5,t67937),(8,t67938)])
theorem t36366_ok : checkTreeNode 11 72 8 [3,0,0,1,6,0,5,4,0,2] [] [] t36366 = true := by
  dsimp only [t36366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67934_ok,t67935_ok,t67936_ok,t67937_ok,t67938_ok]
  decide +kernel
def t36365 : CertTree := (.conflictDup 5 7 7 10)
theorem t36365_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,7,4,6,2] [] [] t36365 = true := by
  decide +kernel
def t36364 : CertTree := (.conflictDup 3 5 8 10)
theorem t36364_ok : checkTreeNode 11 72 8 [3,0,0,1,7,5,0,4,6,2] [] [] t36364 = true := by
  decide +kernel
def t36363 : CertTree := (.conflictDup 2 4 8 10)
theorem t36363_ok : checkTreeNode 11 72 8 [3,0,7,1,0,5,0,4,6,2] [] [] t36363 = true := by
  decide +kernel
def t36362 : CertTree := (.conflictDup 0 2 7 9)
theorem t36362_ok : checkTreeNode 11 72 8 [3,7,0,1,0,5,0,4,6,2] [] [] t36362 = true := by
  decide +kernel
def t36361 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36361_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,0,4,6,2] [7] [] t36361 = true := by
  decide +kernel
def t36360 : CertTree := (.conflictDup 5 7 7 9)
theorem t36360_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,6,4,7,2] [] [] t36360 = true := by
  decide +kernel
def t36359 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t36359_ok : checkTreeNode 11 72 8 [3,0,0,1,7,5,6,4,0,2] [] [] t36359 = true := by
  decide +kernel
def t36358 : CertTree := (.dual 10004 [(556,p 0x54a4a0524e292622414818a3122082),(1111,p 0x15292812938d18a4122082)] [])
theorem t36358_ok : checkTreeNode 11 72 8 [3,0,7,1,0,5,6,4,0,2] [] [] t36358 = true := by
  decide +kernel
def t36357 : CertTree := (.conflictDup 0 2 6 8)
theorem t36357_ok : checkTreeNode 11 72 8 [3,7,0,1,0,5,6,4,0,2] [] [] t36357 = true := by
  decide +kernel
def t36356 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t36356_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,6,4,0,2] [7] [] t36356 = true := by
  decide +kernel
def t36355 : CertTree := (.branch false t67929 [(1,t67930),(2,t67931),(6,t67932),(8,t67933)])
theorem t36355_ok : checkTreeNode 11 72 8 [3,0,0,1,6,5,0,4,0,2] [] [] t36355 = true := by
  dsimp only [t36355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67929_ok,t67930_ok,t67931_ok,t67932_ok,t67933_ok]
  decide +kernel
def t36354 : CertTree := (.conflictDup 0 2 8 10)
theorem t36354_ok : checkTreeNode 11 72 8 [3,6,0,1,0,5,0,4,7,2] [] [] t36354 = true := by
  decide +kernel
def t36353 : CertTree := (.branch false t67925 [(2,t67926),(4,t67927),(8,t67928)])
theorem t36353_ok : checkTreeNode 11 72 8 [3,6,0,1,0,5,7,4,0,2] [] [] t36353 = true := by
  dsimp only [t36353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67925_ok,t67926_ok,t67927_ok,t67928_ok]
  decide +kernel
def t36352 : CertTree := (.advance 3 5 t67924)
theorem t36352_ok : checkTreeNode 11 72 8 [3,6,0,1,7,5,0,4,0,2] [] [] t36352 = true := by
  dsimp only [t36352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67924_ok]
  decide +kernel
def t36351 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36351_ok : checkTreeNode 11 72 8 [3,6,7,1,0,5,0,4,0,2] [] [] t36351 = true := by
  decide +kernel
def t36350 : CertTree := (.dual 20 [(1,p 0xa94941528e622394834518828c2),(1,p 0xa94941520e61e31482c418820c2),(1,p 0xa94940f1ce61a29481c318818c2)] [])
theorem t36350_ok : checkTreeNode 11 72 8 [3,6,0,1,0,5,0,4,0,2] [7] [] t36350 = true := by
  decide +kernel
def t36349 : CertTree := (.branch false t67919 [(1,t67920),(2,t67921),(5,t67922),(6,t67923)])
theorem t36349_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,0,4,7,2] [] [] t36349 = true := by
  dsimp only [t36349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67919_ok,t67920_ok,t67921_ok,t67922_ok,t67923_ok]
  decide +kernel
def t36348 : CertTree := (.branch false t67914 [(1,t67915),(2,t67916),(5,t67917),(8,t67918)])
theorem t36348_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,7,4,0,2] [] [] t36348 = true := by
  dsimp only [t36348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67914_ok,t67915_ok,t67916_ok,t67917_ok,t67918_ok]
  decide +kernel
def t36347 : CertTree := (.branch false t67909 [(1,t67910),(2,t67911),(6,t67912),(8,t67913)])
theorem t36347_ok : checkTreeNode 11 72 8 [3,0,0,1,5,7,0,4,0,2] [] [] t36347 = true := by
  dsimp only [t36347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67909_ok,t67910_ok,t67911_ok,t67912_ok,t67913_ok]
  decide +kernel
def t36346 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t36346_ok : checkTreeNode 11 72 8 [3,0,7,1,5,0,0,4,0,2] [] [] t36346 = true := by
  decide +kernel
def t36345 : CertTree := (.branch false t67904 [(2,t67905),(5,t67906),(6,t67907),(8,t67908)])
theorem t36345_ok : checkTreeNode 11 72 8 [3,7,0,1,5,0,0,4,0,2] [] [] t36345 = true := by
  dsimp only [t36345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67904_ok,t67905_ok,t67906_ok,t67907_ok,t67908_ok]
  decide +kernel
def t36344 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t36344_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,0,4,0,2] [7] [] t36344 = true := by
  decide +kernel
def t36343 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t36343_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,6,4,7,2] [] [] t36343 = true := by
  decide +kernel
def t36342 : CertTree := (.advance 0 2 t67903)
theorem t36342_ok : checkTreeNode 11 72 8 [3,5,0,1,0,7,6,4,0,2] [] [] t36342 = true := by
  dsimp only [t36342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67903_ok]
  decide +kernel
def t36341 : CertTree := (.conflictDup 0 2 3 5)
theorem t36341_ok : checkTreeNode 11 72 8 [3,5,0,1,7,0,6,4,0,2] [] [] t36341 = true := by
  decide +kernel
def t36340 : CertTree := (.conflictDup 0 2 2 4)
theorem t36340_ok : checkTreeNode 11 72 8 [3,5,7,1,0,0,6,4,0,2] [] [] t36340 = true := by
  decide +kernel
def t36339 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t36339_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,6,4,0,2] [7] [] t36339 = true := by
  decide +kernel
def t36338 : CertTree := (.advance 0 2 t67902)
theorem t36338_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,0,4,7,2] [] [] t36338 = true := by
  dsimp only [t36338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67902_ok]
  decide +kernel
def t36337 : CertTree := (.advance 0 2 t67901)
theorem t36337_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,7,4,0,2] [] [] t36337 = true := by
  dsimp only [t36337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67901_ok]
  decide +kernel
def t36336 : CertTree := (.conflictDup 0 2 3 5)
theorem t36336_ok : checkTreeNode 11 72 8 [3,5,0,1,7,6,0,4,0,2] [] [] t36336 = true := by
  decide +kernel
def t36335 : CertTree := (.conflictDup 0 2 2 4)
theorem t36335_ok : checkTreeNode 11 72 8 [3,5,7,1,0,6,0,4,0,2] [] [] t36335 = true := by
  decide +kernel
def t36334 : CertTree := (.dual 20 [(1,p 0xa94941528e622394834518828c2),(1,p 0xa94941520e61e31482c418820c2),(1,p 0xa94940f1ce61a29481c318818c2)] [])
theorem t36334_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,0,4,0,2] [7] [] t36334 = true := by
  decide +kernel
def t36333 : CertTree := (.advance 0 2 t67900)
theorem t36333_ok : checkTreeNode 11 72 8 [3,5,0,1,6,0,0,4,0,2] [] [] t36333 = true := by
  dsimp only [t36333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67900_ok]
  decide +kernel
def t16824 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16824_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,6,4,5,2] [] [] t16824 = true := by
  decide +kernel
def t16823 : CertTree := (.advance 8 10 t36372)
theorem t16823_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,0,4,5,2] [] [] t16823 = true := by
  dsimp only [t16823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36372_ok]
  decide +kernel
def t16822 : CertTree := (.conflictDup 3 5 8 10)
theorem t16822_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,0,4,5,2] [] [] t16822 = true := by
  decide +kernel
def t16821 : CertTree := (.conflictDup 2 4 8 10)
theorem t16821_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,0,4,5,2] [] [] t16821 = true := by
  decide +kernel
def t16820 : CertTree := (.conflictDup 0 2 7 9)
theorem t16820_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,0,4,5,2] [] [] t16820 = true := by
  decide +kernel
def t16819 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t16819_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,0,4,5,2] [6] [] t16819 = true := by
  decide +kernel
def t16818 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16818_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,5,4,6,2] [] [] t16818 = true := by
  decide +kernel
def t16817 : CertTree := (.branch false t36367 [(1,t36368),(2,t36369),(4,t36370),(8,t36371)])
theorem t16817_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,5,4,0,2] [] [] t16817 = true := by
  dsimp only [t16817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36367_ok,t36368_ok,t36369_ok,t36370_ok,t36371_ok]
  decide +kernel
def t16816 : CertTree := (.advance 3 5 t36366)
theorem t16816_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,5,4,0,2] [] [] t16816 = true := by
  dsimp only [t16816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36366_ok]
  decide +kernel
def t16815 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t16815_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,5,4,0,2] [] [] t16815 = true := by
  decide +kernel
def t16814 : CertTree := (.conflictDup 0 2 6 8)
theorem t16814_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,5,4,0,2] [] [] t16814 = true := by
  decide +kernel
def t16813 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t16813_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,5,4,0,2] [6] [] t16813 = true := by
  decide +kernel
def t16812 : CertTree := (.branch false t36361 [(1,t36362),(2,t36363),(4,t36364),(6,t36365)])
theorem t16812_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,0,4,6,2] [] [] t16812 = true := by
  dsimp only [t16812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36361_ok,t36362_ok,t36363_ok,t36364_ok,t36365_ok]
  decide +kernel
def t16811 : CertTree := (.branch false t36356 [(1,t36357),(2,t36358),(4,t36359),(8,t36360)])
theorem t16811_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,6,4,0,2] [] [] t16811 = true := by
  dsimp only [t16811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36356_ok,t36357_ok,t36358_ok,t36359_ok,t36360_ok]
  decide +kernel
def t16810 : CertTree := (.advance 3 5 t36355)
theorem t16810_ok : checkTreeNode 11 72 7 [3,0,0,1,6,5,0,4,0,2] [] [] t16810 = true := by
  dsimp only [t16810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36355_ok]
  decide +kernel
def t16809 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16809_ok : checkTreeNode 11 72 7 [3,0,6,1,0,5,0,4,0,2] [] [] t16809 = true := by
  decide +kernel
def t16808 : CertTree := (.branch false t36350 [(2,t36351),(4,t36352),(6,t36353),(8,t36354)])
theorem t16808_ok : checkTreeNode 11 72 7 [3,6,0,1,0,5,0,4,0,2] [] [] t16808 = true := by
  dsimp only [t16808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36350_ok,t36351_ok,t36352_ok,t36353_ok,t36354_ok]
  decide +kernel
def t16807 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16807_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,0,4,0,2] [6] [] t16807 = true := by
  decide +kernel
def t16806 : CertTree := (.branch false t36344 [(1,t36345),(2,t36346),(5,t36347),(6,t36348),(8,t36349)])
theorem t16806_ok : checkTreeNode 11 72 7 [3,0,0,1,5,0,0,4,0,2] [] [] t16806 = true := by
  dsimp only [t16806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36344_ok,t36345_ok,t36346_ok,t36347_ok,t36348_ok,t36349_ok]
  decide +kernel
def t16805 : CertTree := (.conflictDup 0 2 8 10)
theorem t16805_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,0,4,6,2] [] [] t16805 = true := by
  decide +kernel
def t16804 : CertTree := (.branch false t36339 [(2,t36340),(4,t36341),(5,t36342),(8,t36343)])
theorem t16804_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,6,4,0,2] [] [] t16804 = true := by
  dsimp only [t16804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36339_ok,t36340_ok,t36341_ok,t36342_ok,t36343_ok]
  decide +kernel
def t16803 : CertTree := (.branch false t36334 [(2,t36335),(4,t36336),(6,t36337),(8,t36338)])
theorem t16803_ok : checkTreeNode 11 72 7 [3,5,0,1,0,6,0,4,0,2] [] [] t16803 = true := by
  dsimp only [t16803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36334_ok,t36335_ok,t36336_ok,t36337_ok,t36338_ok]
  decide +kernel
def t16802 : CertTree := (.advance 3 5 t36333)
theorem t16802_ok : checkTreeNode 11 72 7 [3,5,0,1,6,0,0,4,0,2] [] [] t16802 = true := by
  dsimp only [t16802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36333_ok]
  decide +kernel
def t16801 : CertTree := (.dual 4 [(1,p 0x1529282279a2948),(1,p 0x79a294a)] [])
theorem t16801_ok : checkTreeNode 11 72 7 [3,5,6,1,0,0,0,4,0,2] [] [] t16801 = true := by
  decide +kernel
def t16800 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16800_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,0,4,0,2] [6] [] t16800 = true := by
  decide +kernel
def t5936 : CertTree := (.branch false t16819 [(1,t16820),(2,t16821),(4,t16822),(5,t16823),(6,t16824)])
theorem t5936_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,4,5,2] [] [] t5936 = true := by
  dsimp only [t5936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16819_ok,t16820_ok,t16821_ok,t16822_ok,t16823_ok,t16824_ok]
  decide +kernel
def t5935 : CertTree := (.branch false t16813 [(1,t16814),(2,t16815),(4,t16816),(5,t16817),(8,t16818)])
theorem t5935_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,5,4,0,2] [] [] t5935 = true := by
  dsimp only [t5935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16813_ok,t16814_ok,t16815_ok,t16816_ok,t16817_ok,t16818_ok]
  decide +kernel
def t5934 : CertTree := (.branch false t16807 [(1,t16808),(2,t16809),(4,t16810),(6,t16811),(8,t16812)])
theorem t5934_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,0,4,0,2] [] [] t5934 = true := by
  dsimp only [t5934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16807_ok,t16808_ok,t16809_ok,t16810_ok,t16811_ok,t16812_ok]
  decide +kernel
def t5933 : CertTree := (.advance 3 5 t16806)
theorem t5933_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,0,4,0,2] [] [] t5933 = true := by
  dsimp only [t5933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16806_ok]
  decide +kernel
def t5932 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t5932_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,0,4,0,2] [] [] t5932 = true := by
  decide +kernel
def t5931 : CertTree := (.branch false t16800 [(2,t16801),(4,t16802),(5,t16803),(6,t16804),(8,t16805)])
theorem t5931_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,0,4,0,2] [] [] t5931 = true := by
  dsimp only [t5931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16800_ok,t16801_ok,t16802_ok,t16803_ok,t16804_ok,t16805_ok]
  decide +kernel
def t5930 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t5930_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,4,0,2] [5] [] t5930 = true := by
  decide +kernel
def t1644 : CertTree := (.dual 9999 [(833,p 0x2aaaa99e314818a30a5109),(417,p 0x1555344d18a40c5189),(208,p 0x155513cd14a40a5189),(209,p 0xa4a478c6303),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1644_ok : checkTreeNode 11 72 5 [0,3,4,1,0,0,0,0,0,2] [] [] t1644 = true := by
  decide +kernel
def t1642 : CertTree := (.dual 30 [(1,p 0x55555544729068a310b),(2,p 0x5555513c62905883109),(2,p 0x5553cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t1642_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,0,0,2] [4] [] t1642 = true := by
  decide +kernel
def t1640 : CertTree := (.branch false t5930 [(1,t5931),(2,t5932),(4,t5933),(5,t5934),(6,t5935),(8,t5936)])
theorem t1640_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,0,4,0,2] [] [] t1640 = true := by
  dsimp only [t1640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5930_ok,t5931_ok,t5932_ok,t5933_ok,t5934_ok,t5935_ok,t5936_ok]
  decide +kernel
end Pure11L72
