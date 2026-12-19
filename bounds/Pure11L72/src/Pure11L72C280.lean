import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228072 : CertTree := (.conflictDup 2 5 6 10)
theorem t228072_ok : checkTreeNode 11 72 16 [2,3,15,1,9,14,8,4,7,6] [] [] t228072 = true := by
  decide +kernel
def t228071 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228071_ok : checkTreeNode 11 72 16 [2,3,0,1,9,14,8,4,7,6] [15] [] t228071 = true := by
  decide +kernel
def t228070 : CertTree := (.conflictDup 1 3 7 10)
theorem t228070_ok : checkTreeNode 11 72 16 [2,3,15,1,9,13,7,4,8,6] [] [] t228070 = true := by
  decide +kernel
def t228069 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228069_ok : checkTreeNode 11 72 16 [2,3,0,1,9,13,7,4,8,6] [15] [] t228069 = true := by
  decide +kernel
def t225018 : CertTree := (.branch false t228071 [(2,t228072)])
theorem t225018_ok : checkTreeNode 11 72 15 [2,3,0,1,9,14,8,4,7,6] [] [] t225018 = true := by
  dsimp only [t225018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228071_ok,t228072_ok]
  decide +kernel
def t225017 : CertTree := (.conflictDup 1 3 7 10)
theorem t225017_ok : checkTreeNode 11 72 15 [2,3,14,1,9,0,8,4,7,6] [] [] t225017 = true := by
  decide +kernel
def t225016 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225016_ok : checkTreeNode 11 72 15 [2,3,0,1,9,0,8,4,7,6] [14] [] t225016 = true := by
  decide +kernel
def t225015 : CertTree := (.conflictDup 1 3 7 10)
theorem t225015_ok : checkTreeNode 11 72 15 [2,3,14,1,8,10,12,4,7,6] [] [] t225015 = true := by
  decide +kernel
def t225014 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225014_ok : checkTreeNode 11 72 15 [2,3,0,1,8,10,12,4,7,6] [14] [] t225014 = true := by
  decide +kernel
def t225013 : CertTree := (.branch false t228069 [(2,t228070)])
theorem t225013_ok : checkTreeNode 11 72 15 [2,3,0,1,9,13,7,4,8,6] [] [] t225013 = true := by
  dsimp only [t225013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228069_ok,t228070_ok]
  decide +kernel
def t225012 : CertTree := (.conflictDup 1 3 7 10)
theorem t225012_ok : checkTreeNode 11 72 15 [2,3,14,1,8,11,12,4,6,7] [] [] t225012 = true := by
  decide +kernel
def t225011 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225011_ok : checkTreeNode 11 72 15 [2,3,0,1,8,11,12,4,6,7] [14] [] t225011 = true := by
  decide +kernel
def t218208 : CertTree := (.branch false t225016 [(2,t225017),(5,t225018)])
theorem t218208_ok : checkTreeNode 11 72 14 [2,3,0,1,9,0,8,4,7,6] [] [] t218208 = true := by
  dsimp only [t218208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225016_ok,t225017_ok,t225018_ok]
  decide +kernel
def t218207 : CertTree := (.branch false t225014 [(2,t225015)])
theorem t218207_ok : checkTreeNode 11 72 14 [2,3,0,1,8,10,12,4,7,6] [] [] t218207 = true := by
  dsimp only [t218207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225014_ok,t225015_ok]
  decide +kernel
def t218206 : CertTree := (.advance 8 10 t225013)
theorem t218206_ok : checkTreeNode 11 72 14 [2,3,0,1,9,13,7,4,8,6] [] [] t218206 = true := by
  dsimp only [t218206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225013_ok]
  decide +kernel
def t218205 : CertTree := (.conflictDup 2 4 8 10)
theorem t218205_ok : checkTreeNode 11 72 14 [2,3,13,1,9,0,7,4,8,6] [] [] t218205 = true := by
  decide +kernel
def t218204 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218204_ok : checkTreeNode 11 72 14 [2,3,0,1,9,0,7,4,8,6] [13] [] t218204 = true := by
  decide +kernel
def t218203 : CertTree := (.branch false t225011 [(2,t225012)])
theorem t218203_ok : checkTreeNode 11 72 14 [2,3,0,1,8,11,12,4,6,7] [] [] t218203 = true := by
  dsimp only [t218203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225011_ok,t225012_ok]
  decide +kernel
def t203918 : CertTree := (.advance 8 10 t218208)
theorem t203918_ok : checkTreeNode 11 72 13 [2,3,0,1,9,0,8,4,7,6] [] [] t203918 = true := by
  dsimp only [t203918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218208_ok]
  decide +kernel
def t203917 : CertTree := (.conflictDup 3 6 6 9)
theorem t203917_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,10,4,7,6] [] [] t203917 = true := by
  decide +kernel
def t203916 : CertTree := (.conflictDup 2 4 8 10)
theorem t203916_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,10,4,7,6] [] [] t203916 = true := by
  decide +kernel
def t203915 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203915_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,10,4,7,6] [12] [] t203915 = true := by
  decide +kernel
def t203914 : CertTree := (.advance 8 10 t218207)
theorem t203914_ok : checkTreeNode 11 72 13 [2,3,0,1,8,10,12,4,7,6] [] [] t203914 = true := by
  dsimp only [t203914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218207_ok]
  decide +kernel
def t203913 : CertTree := (.conflictDup 2 4 8 10)
theorem t203913_ok : checkTreeNode 11 72 13 [2,3,12,1,8,10,0,4,7,6] [] [] t203913 = true := by
  decide +kernel
def t203912 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t203912_ok : checkTreeNode 11 72 13 [2,3,0,1,8,10,0,4,7,6] [12] [] t203912 = true := by
  decide +kernel
def t203911 : CertTree := (.branch false t218204 [(2,t218205),(5,t218206)])
theorem t203911_ok : checkTreeNode 11 72 13 [2,3,0,1,9,0,7,4,8,6] [] [] t203911 = true := by
  dsimp only [t203911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218204_ok,t218205_ok,t218206_ok]
  decide +kernel
def t203910 : CertTree := (.conflictDup 3 6 6 9)
theorem t203910_ok : checkTreeNode 11 72 13 [2,3,0,1,8,12,11,4,6,7] [] [] t203910 = true := by
  decide +kernel
def t203909 : CertTree := (.conflictDup 2 4 8 10)
theorem t203909_ok : checkTreeNode 11 72 13 [2,3,12,1,8,0,11,4,6,7] [] [] t203909 = true := by
  decide +kernel
def t203908 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203908_ok : checkTreeNode 11 72 13 [2,3,0,1,8,0,11,4,6,7] [12] [] t203908 = true := by
  decide +kernel
def t203907 : CertTree := (.advance 8 10 t218203)
theorem t203907_ok : checkTreeNode 11 72 13 [2,3,0,1,8,11,12,4,6,7] [] [] t203907 = true := by
  dsimp only [t203907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218203_ok]
  decide +kernel
def t203906 : CertTree := (.conflictDup 2 4 8 10)
theorem t203906_ok : checkTreeNode 11 72 13 [2,3,12,1,8,11,0,4,6,7] [] [] t203906 = true := by
  decide +kernel
def t203905 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t203905_ok : checkTreeNode 11 72 13 [2,3,0,1,8,11,0,4,6,7] [12] [] t203905 = true := by
  decide +kernel
def t178182 : CertTree := (.advance 6 8 t203918)
theorem t178182_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,8,4,7,6] [] [] t178182 = true := by
  dsimp only [t178182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203918_ok]
  decide +kernel
def t178181 : CertTree := (.branch false t203915 [(2,t203916),(5,t203917)])
theorem t178181_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,10,4,7,6] [] [] t178181 = true := by
  dsimp only [t178181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203915_ok,t203916_ok,t203917_ok]
  decide +kernel
def t178180 : CertTree := (.branch false t203912 [(2,t203913),(6,t203914)])
theorem t178180_ok : checkTreeNode 11 72 12 [2,3,0,1,8,10,0,4,7,6] [] [] t178180 = true := by
  dsimp only [t178180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203912_ok,t203913_ok,t203914_ok]
  decide +kernel
def t178179 : CertTree := (.advance 7 9 t203911)
theorem t178179_ok : checkTreeNode 11 72 12 [2,3,0,1,9,0,7,4,8,6] [] [] t178179 = true := by
  dsimp only [t178179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203911_ok]
  decide +kernel
def t178178 : CertTree := (.conflictDup 5 7 7 10)
theorem t178178_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,11,4,8,6] [] [] t178178 = true := by
  decide +kernel
def t178177 : CertTree := (.conflictDup 1 3 8 10)
theorem t178177_ok : checkTreeNode 11 72 12 [2,3,11,1,9,7,0,4,8,6] [] [] t178177 = true := by
  decide +kernel
def t178176 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t178176_ok : checkTreeNode 11 72 12 [2,3,0,1,9,7,0,4,8,6] [11] [] t178176 = true := by
  decide +kernel
def t178175 : CertTree := (.conflictDup 3 6 7 10)
theorem t178175_ok : checkTreeNode 11 72 12 [2,3,0,1,7,11,10,4,9,6] [] [] t178175 = true := by
  decide +kernel
def t178174 : CertTree := (.conflictDup 1 4 8 10)
theorem t178174_ok : checkTreeNode 11 72 12 [2,3,11,1,7,0,10,4,9,6] [] [] t178174 = true := by
  decide +kernel
def t178173 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178173_ok : checkTreeNode 11 72 12 [2,3,0,1,7,0,10,4,9,6] [11] [] t178173 = true := by
  decide +kernel
def t178172 : CertTree := (.conflictDup 6 8 8 10)
theorem t178172_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,11,4,9,6] [] [] t178172 = true := by
  decide +kernel
def t178171 : CertTree := (.conflictDup 1 4 8 10)
theorem t178171_ok : checkTreeNode 11 72 12 [2,3,11,1,7,10,0,4,9,6] [] [] t178171 = true := by
  decide +kernel
def t178170 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t178170_ok : checkTreeNode 11 72 12 [2,3,0,1,7,10,0,4,9,6] [11] [] t178170 = true := by
  decide +kernel
def t178169 : CertTree := (.branch false t203908 [(2,t203909),(5,t203910)])
theorem t178169_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,11,4,6,7] [] [] t178169 = true := by
  dsimp only [t178169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203908_ok,t203909_ok,t203910_ok]
  decide +kernel
def t178168 : CertTree := (.branch false t203905 [(2,t203906),(6,t203907)])
theorem t178168_ok : checkTreeNode 11 72 12 [2,3,0,1,8,11,0,4,6,7] [] [] t178168 = true := by
  dsimp only [t178168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203905_ok,t203906_ok,t203907_ok]
  decide +kernel
def t178167 : CertTree := (.conflictDup 0 4 7 10)
theorem t178167_ok : checkTreeNode 11 72 12 [2,3,11,1,8,0,0,4,6,7] [] [] t178167 = true := by
  decide +kernel
def t178166 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t178166_ok : checkTreeNode 11 72 12 [2,3,0,1,8,0,0,4,6,7] [11] [] t178166 = true := by
  decide +kernel
def t144287 : CertTree := (.advance 7 9 t178182)
theorem t144287_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,8,4,7,6] [] [] t144287 = true := by
  dsimp only [t144287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178182_ok]
  decide +kernel
def t144286 : CertTree := (.advance 7 9 t178181)
theorem t144286_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,10,4,7,6] [] [] t144286 = true := by
  dsimp only [t144286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178181_ok]
  decide +kernel
def t144285 : CertTree := (.advance 7 9 t178180)
theorem t144285_ok : checkTreeNode 11 72 11 [2,3,0,1,8,10,0,4,7,6] [] [] t144285 = true := by
  dsimp only [t144285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178180_ok]
  decide +kernel
def t144284 : CertTree := (.conflictDup 1 3 8 10)
theorem t144284_ok : checkTreeNode 11 72 11 [2,3,10,1,8,0,0,4,7,6] [] [] t144284 = true := by
  decide +kernel
def t144283 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144283_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,0,4,7,6] [10] [] t144283 = true := by
  decide +kernel
def t144282 : CertTree := (.conflictDup 4 6 6 9)
theorem t144282_ok : checkTreeNode 11 72 11 [2,3,0,1,10,9,7,4,8,6] [] [] t144282 = true := by
  decide +kernel
def t144281 : CertTree := (.conflictDup 1 4 8 10)
theorem t144281_ok : checkTreeNode 11 72 11 [2,3,10,1,0,9,7,4,8,6] [] [] t144281 = true := by
  decide +kernel
def t144280 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144280_ok : checkTreeNode 11 72 11 [2,3,0,1,0,9,7,4,8,6] [10] [] t144280 = true := by
  decide +kernel
def t144279 : CertTree := (.advance 6 8 t178179)
theorem t144279_ok : checkTreeNode 11 72 11 [2,3,0,1,9,0,7,4,8,6] [] [] t144279 = true := by
  dsimp only [t144279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178179_ok]
  decide +kernel
def t144278 : CertTree := (.conflictDup 3 6 7 10)
theorem t144278_ok : checkTreeNode 11 72 11 [2,3,0,1,10,7,9,4,8,6] [] [] t144278 = true := by
  decide +kernel
def t144277 : CertTree := (.conflictDup 1 4 8 10)
theorem t144277_ok : checkTreeNode 11 72 11 [2,3,10,1,0,7,9,4,8,6] [] [] t144277 = true := by
  decide +kernel
def t144276 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t144276_ok : checkTreeNode 11 72 11 [2,3,0,1,0,7,9,4,8,6] [10] [] t144276 = true := by
  decide +kernel
def t144275 : CertTree := (.branch false t178176 [(2,t178177),(6,t178178)])
theorem t144275_ok : checkTreeNode 11 72 11 [2,3,0,1,9,7,0,4,8,6] [] [] t144275 = true := by
  dsimp only [t144275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178176_ok,t178177_ok,t178178_ok]
  decide +kernel
def t144274 : CertTree := (.branch false t178173 [(2,t178174),(5,t178175)])
theorem t144274_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,10,4,9,6] [] [] t144274 = true := by
  dsimp only [t144274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178173_ok,t178174_ok,t178175_ok]
  decide +kernel
def t144273 : CertTree := (.branch false t178170 [(2,t178171),(6,t178172)])
theorem t144273_ok : checkTreeNode 11 72 11 [2,3,0,1,7,10,0,4,9,6] [] [] t144273 = true := by
  dsimp only [t144273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178170_ok,t178171_ok,t178172_ok]
  decide +kernel
def t144272 : CertTree := (.conflictDup 0 3 8 10)
theorem t144272_ok : checkTreeNode 11 72 11 [2,3,10,1,7,0,0,4,9,6] [] [] t144272 = true := by
  decide +kernel
def t144271 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144271_ok : checkTreeNode 11 72 11 [2,3,0,1,7,0,0,4,9,6] [10] [] t144271 = true := by
  decide +kernel
def t144270 : CertTree := (.branch false t178166 [(2,t178167),(5,t178168),(6,t178169)])
theorem t144270_ok : checkTreeNode 11 72 11 [2,3,0,1,8,0,0,4,6,7] [] [] t144270 = true := by
  dsimp only [t144270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178166_ok,t178167_ok,t178168_ok,t178169_ok]
  decide +kernel
def t104964 : CertTree := (.conflictDup 5 7 7 10)
theorem t104964_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,8,4,7,6] [] [] t104964 = true := by
  decide +kernel
def t104963 : CertTree := (.advance 3 5 t144287)
theorem t104963_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,8,4,7,6] [] [] t104963 = true := by
  dsimp only [t104963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144287_ok]
  decide +kernel
def t104962 : CertTree := (.conflictDup 1 4 8 10)
theorem t104962_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,8,4,7,6] [] [] t104962 = true := by
  decide +kernel
def t104961 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t104961_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,8,4,7,6] [9] [] t104961 = true := by
  decide +kernel
def t104960 : CertTree := (.conflictDup 6 8 8 10)
theorem t104960_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,9,4,7,6] [] [] t104960 = true := by
  decide +kernel
def t104959 : CertTree := (.conflictDup 4 6 7 10)
theorem t104959_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,0,4,7,6] [] [] t104959 = true := by
  decide +kernel
def t104958 : CertTree := (.conflictDup 1 4 8 10)
theorem t104958_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,0,4,7,6] [] [] t104958 = true := by
  decide +kernel
def t104957 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104957_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,0,4,7,6] [9] [] t104957 = true := by
  decide +kernel
def t104956 : CertTree := (.branch false t144283 [(2,t144284),(5,t144285),(6,t144286)])
theorem t104956_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,0,4,7,6] [] [] t104956 = true := by
  dsimp only [t104956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144283_ok,t144284_ok,t144285_ok,t144286_ok]
  decide +kernel
def t104955 : CertTree := (.branch false t144280 [(2,t144281),(4,t144282)])
theorem t104955_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,7,4,8,6] [] [] t104955 = true := by
  dsimp only [t104955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144280_ok,t144281_ok,t144282_ok]
  decide +kernel
def t104954 : CertTree := (.advance 3 5 t144279)
theorem t104954_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,7,4,8,6] [] [] t104954 = true := by
  dsimp only [t104954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144279_ok]
  decide +kernel
def t104953 : CertTree := (.conflictDup 0 3 8 10)
theorem t104953_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,7,4,8,6] [] [] t104953 = true := by
  decide +kernel
def t104952 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t104952_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,7,4,8,6] [9] [] t104952 = true := by
  decide +kernel
def t104951 : CertTree := (.conflictDup 5 7 8 10)
theorem t104951_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,7,4,9,6] [] [] t104951 = true := by
  decide +kernel
def t104950 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t104950_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,7,4,0,6] [] [] t104950 = true := by
  decide +kernel
def t104949 : CertTree := (.conflictDup 0 4 5 7)
theorem t104949_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,7,4,0,6] [] [] t104949 = true := by
  decide +kernel
def t104948 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t104948_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,7,4,0,6] [9] [] t104948 = true := by
  decide +kernel
def t104947 : CertTree := (.branch false t144276 [(2,t144277),(4,t144278)])
theorem t104947_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,9,4,8,6] [] [] t104947 = true := by
  dsimp only [t104947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144276_ok,t144277_ok,t144278_ok]
  decide +kernel
def t104946 : CertTree := (.advance 3 5 t144275)
theorem t104946_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,0,4,8,6] [] [] t104946 = true := by
  dsimp only [t104946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144275_ok]
  decide +kernel
def t104945 : CertTree := (.conflictDup 0 3 8 10)
theorem t104945_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,0,4,8,6] [] [] t104945 = true := by
  decide +kernel
def t104944 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104944_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,0,4,8,6] [9] [] t104944 = true := by
  decide +kernel
def t104943 : CertTree := (.conflictDup 5 7 8 10)
theorem t104943_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,8,4,9,6] [] [] t104943 = true := by
  decide +kernel
def t104942 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t104942_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,8,4,0,6] [] [] t104942 = true := by
  decide +kernel
def t104941 : CertTree := (.conflictDup 1 3 6 8)
theorem t104941_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,8,4,0,6] [] [] t104941 = true := by
  decide +kernel
def t104940 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t104940_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,8,4,0,6] [9] [] t104940 = true := by
  decide +kernel
def t104939 : CertTree := (.branch false t144271 [(2,t144272),(5,t144273),(6,t144274)])
theorem t104939_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,0,4,9,6] [] [] t104939 = true := by
  dsimp only [t104939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144271_ok,t144272_ok,t144273_ok,t144274_ok]
  decide +kernel
def t104938 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t104938_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,9,4,0,6] [] [] t104938 = true := by
  decide +kernel
def t104937 : CertTree := (.dual 10000 [(455,p 0x54a4a0a92730839441c834618830c2),(454,p 0x54a4a0a92730839441c834518828c2)] [])
theorem t104937_ok : checkTreeNode 11 72 10 [2,3,0,1,7,9,0,4,0,6] [] [] t104937 = true := by
  decide +kernel
def t104936 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t104936_ok : checkTreeNode 11 72 10 [2,3,9,1,7,0,0,4,0,6] [] [] t104936 = true := by
  decide +kernel
def t104935 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t104935_ok : checkTreeNode 11 72 10 [2,3,0,1,7,0,0,4,0,6] [9] [] t104935 = true := by
  decide +kernel
def t104934 : CertTree := (.conflictDup 5 7 7 10)
theorem t104934_ok : checkTreeNode 11 72 10 [2,3,0,1,0,9,8,4,6,7] [] [] t104934 = true := by
  decide +kernel
def t104933 : CertTree := (.conflictDup 3 5 7 9)
theorem t104933_ok : checkTreeNode 11 72 10 [2,3,0,1,9,0,8,4,6,7] [] [] t104933 = true := by
  decide +kernel
def t104932 : CertTree := (.conflictDup 1 4 8 10)
theorem t104932_ok : checkTreeNode 11 72 10 [2,3,9,1,0,0,8,4,6,7] [] [] t104932 = true := by
  decide +kernel
def t104931 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t104931_ok : checkTreeNode 11 72 10 [2,3,0,1,0,0,8,4,6,7] [9] [] t104931 = true := by
  decide +kernel
def t104930 : CertTree := (.conflictDup 6 8 8 10)
theorem t104930_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,9,4,6,7] [] [] t104930 = true := by
  decide +kernel
def t104929 : CertTree := (.conflictDup 4 6 7 10)
theorem t104929_ok : checkTreeNode 11 72 10 [2,3,0,1,9,8,0,4,6,7] [] [] t104929 = true := by
  decide +kernel
def t104928 : CertTree := (.conflictDup 1 4 8 10)
theorem t104928_ok : checkTreeNode 11 72 10 [2,3,9,1,0,8,0,4,6,7] [] [] t104928 = true := by
  decide +kernel
def t104927 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104927_ok : checkTreeNode 11 72 10 [2,3,0,1,0,8,0,4,6,7] [9] [] t104927 = true := by
  decide +kernel
def t104926 : CertTree := (.advance 7 9 t144270)
theorem t104926_ok : checkTreeNode 11 72 10 [2,3,0,1,8,0,0,4,6,7] [] [] t104926 = true := by
  dsimp only [t104926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144270_ok]
  decide +kernel
def t104925 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t104925_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,9,4,6,8] [] [] t104925 = true := by
  decide +kernel
def t104924 : CertTree := (.conflictDup 3 5 7 9)
theorem t104924_ok : checkTreeNode 11 72 10 [2,3,0,1,9,7,0,4,6,8] [] [] t104924 = true := by
  decide +kernel
def t104923 : CertTree := (.conflictDup 0 3 8 10)
theorem t104923_ok : checkTreeNode 11 72 10 [2,3,9,1,0,7,0,4,6,8] [] [] t104923 = true := by
  decide +kernel
def t104922 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104922_ok : checkTreeNode 11 72 10 [2,3,0,1,0,7,0,4,6,8] [9] [] t104922 = true := by
  decide +kernel
def t104921 : CertTree := (.conflictDup 5 7 8 10)
theorem t104921_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,9,4,8,7] [] [] t104921 = true := by
  decide +kernel
def t104920 : CertTree := (.conflictDup 4 6 8 10)
theorem t104920_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,0,4,8,7] [] [] t104920 = true := by
  decide +kernel
def t104919 : CertTree := (.conflictDup 0 4 8 10)
theorem t104919_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,0,4,8,7] [] [] t104919 = true := by
  decide +kernel
def t104918 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104918_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,0,4,8,7] [9] [] t104918 = true := by
  decide +kernel
def t104917 : CertTree := (.conflictDup 5 7 8 10)
theorem t104917_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,9,4,7,8] [] [] t104917 = true := by
  decide +kernel
def t104916 : CertTree := (.conflictDup 4 6 8 10)
theorem t104916_ok : checkTreeNode 11 72 10 [2,3,0,1,9,6,0,4,7,8] [] [] t104916 = true := by
  decide +kernel
def t104915 : CertTree := (.conflictDup 0 4 8 10)
theorem t104915_ok : checkTreeNode 11 72 10 [2,3,9,1,0,6,0,4,7,8] [] [] t104915 = true := by
  decide +kernel
def t104914 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104914_ok : checkTreeNode 11 72 10 [2,3,0,1,0,6,0,4,7,8] [9] [] t104914 = true := by
  decide +kernel
def t66001 : CertTree := (.branch false t104961 [(2,t104962),(4,t104963),(5,t104964)])
theorem t66001_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,8,4,7,6] [] [] t66001 = true := by
  dsimp only [t66001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104961_ok,t104962_ok,t104963_ok,t104964_ok]
  decide +kernel
def t66000 : CertTree := (.branch false t104957 [(2,t104958),(4,t104959),(6,t104960)])
theorem t66000_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,0,4,7,6] [] [] t66000 = true := by
  dsimp only [t66000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104957_ok,t104958_ok,t104959_ok,t104960_ok]
  decide +kernel
def t65999 : CertTree := (.advance 3 5 t104956)
theorem t65999_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,0,4,7,6] [] [] t65999 = true := by
  dsimp only [t65999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104956_ok]
  decide +kernel
def t65998 : CertTree := (.conflictDup 0 3 8 10)
theorem t65998_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,0,4,7,6] [] [] t65998 = true := by
  decide +kernel
def t65997 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t65997_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,0,4,7,6] [8] [] t65997 = true := by
  decide +kernel
def t65996 : CertTree := (.branch false t104952 [(2,t104953),(4,t104954),(5,t104955)])
theorem t65996_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,4,8,6] [] [] t65996 = true := by
  dsimp only [t65996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104952_ok,t104953_ok,t104954_ok,t104955_ok]
  decide +kernel
def t65995 : CertTree := (.branch false t104948 [(2,t104949),(4,t104950),(8,t104951)])
theorem t65995_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,7,4,0,6] [] [] t65995 = true := by
  dsimp only [t65995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104948_ok,t104949_ok,t104950_ok,t104951_ok]
  decide +kernel
def t65994 : CertTree := (.dual 10000 [(889,p 0x54a4a0524e4c831441882c518828c2),(222,p 0x54a4a0524e44631431882c518828c2),(2445,p 0x4a52)] [])
theorem t65994_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,7,4,0,6] [] [] t65994 = true := by
  decide +kernel
def t65993 : CertTree := (.conflictDup 1 3 6 8)
theorem t65993_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,7,4,0,6] [] [] t65993 = true := by
  decide +kernel
def t65992 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t65992_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,7,4,0,6] [8] [] t65992 = true := by
  decide +kernel
def t65991 : CertTree := (.branch false t104944 [(2,t104945),(4,t104946),(6,t104947)])
theorem t65991_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,4,8,6] [] [] t65991 = true := by
  dsimp only [t65991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104944_ok,t104945_ok,t104946_ok,t104947_ok]
  decide +kernel
def t65990 : CertTree := (.branch false t104940 [(2,t104941),(4,t104942),(8,t104943)])
theorem t65990_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,8,4,0,6] [] [] t65990 = true := by
  dsimp only [t65990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104940_ok,t104941_ok,t104942_ok,t104943_ok]
  decide +kernel
def t65989 : CertTree := (.dual 10000 [(455,p 0x54a4a0a92730839441c834618830c2),(454,p 0x54a4a0a92730839441c834518828c2),(3636,p 0x4a52)] [])
theorem t65989_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,0,4,0,6] [] [] t65989 = true := by
  decide +kernel
def t65988 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t65988_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,0,4,0,6] [] [] t65988 = true := by
  decide +kernel
def t65987 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t65987_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,4,0,6] [8] [] t65987 = true := by
  decide +kernel
def t65986 : CertTree := (.branch false t104935 [(2,t104936),(5,t104937),(6,t104938),(8,t104939)])
theorem t65986_ok : checkTreeNode 11 72 9 [2,3,0,1,7,0,0,4,0,6] [] [] t65986 = true := by
  dsimp only [t65986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104935_ok,t104936_ok,t104937_ok,t104938_ok,t104939_ok]
  decide +kernel
def t65985 : CertTree := (.branch false t104931 [(2,t104932),(4,t104933),(5,t104934)])
theorem t65985_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,8,4,6,7] [] [] t65985 = true := by
  dsimp only [t65985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104931_ok,t104932_ok,t104933_ok,t104934_ok]
  decide +kernel
def t65984 : CertTree := (.branch false t104927 [(2,t104928),(4,t104929),(6,t104930)])
theorem t65984_ok : checkTreeNode 11 72 9 [2,3,0,1,0,8,0,4,6,7] [] [] t65984 = true := by
  dsimp only [t65984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104927_ok,t104928_ok,t104929_ok,t104930_ok]
  decide +kernel
def t65983 : CertTree := (.advance 3 5 t104926)
theorem t65983_ok : checkTreeNode 11 72 9 [2,3,0,1,8,0,0,4,6,7] [] [] t65983 = true := by
  dsimp only [t65983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104926_ok]
  decide +kernel
def t65982 : CertTree := (.conflictDup 0 3 8 10)
theorem t65982_ok : checkTreeNode 11 72 9 [2,3,8,1,0,0,0,4,6,7] [] [] t65982 = true := by
  decide +kernel
def t65981 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t65981_ok : checkTreeNode 11 72 9 [2,3,0,1,0,0,0,4,6,7] [8] [] t65981 = true := by
  decide +kernel
def t65980 : CertTree := (.branch false t104922 [(2,t104923),(4,t104924),(6,t104925)])
theorem t65980_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,4,6,8] [] [] t65980 = true := by
  dsimp only [t65980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104922_ok,t104923_ok,t104924_ok,t104925_ok]
  decide +kernel
def t65979 : CertTree := (.dual 10002 [(417,p 0x54a5245290294722314824418820c2),(1250,p 0x2a529229481a314824418820c2),(2500,p 0xa528294a)] [])
theorem t65979_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,8,4,6,0] [] [] t65979 = true := by
  decide +kernel
def t65978 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a94730939439c834618830c2),(5834,p 0x5294)] [])
theorem t65978_ok : checkTreeNode 11 72 9 [2,3,0,1,8,7,0,4,6,0] [] [] t65978 = true := by
  decide +kernel
def t65977 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t65977_ok : checkTreeNode 11 72 9 [2,3,8,1,0,7,0,4,6,0] [] [] t65977 = true := by
  decide +kernel
def t65976 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t65976_ok : checkTreeNode 11 72 9 [2,3,0,1,0,7,0,4,6,0] [8] [] t65976 = true := by
  decide +kernel
def t65975 : CertTree := (.branch false t104918 [(2,t104919),(4,t104920),(6,t104921)])
theorem t65975_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,4,8,7] [] [] t65975 = true := by
  dsimp only [t65975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104918_ok,t104919_ok,t104920_ok,t104921_ok]
  decide +kernel
def t65974 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t65974_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,8,4,0,7] [] [] t65974 = true := by
  decide +kernel
def t65973 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(1667,p 0x264a50)] [])
theorem t65973_ok : checkTreeNode 11 72 9 [2,3,0,1,8,6,0,4,0,7] [] [] t65973 = true := by
  decide +kernel
def t65972 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t65972_ok : checkTreeNode 11 72 9 [2,3,8,1,0,6,0,4,0,7] [] [] t65972 = true := by
  decide +kernel
def t65971 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t65971_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,4,0,7] [8] [] t65971 = true := by
  decide +kernel
def t65970 : CertTree := (.branch false t104914 [(2,t104915),(4,t104916),(6,t104917)])
theorem t65970_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,4,7,8] [] [] t65970 = true := by
  dsimp only [t65970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104914_ok,t104915_ok,t104916_ok,t104917_ok]
  decide +kernel
def t65969 : CertTree := (.dual 10002 [(417,p 0x54a5245290294722314824418820c2),(1250,p 0x2a529229481a314824418820c2),(2500,p 0xa528294a)] [])
theorem t65969_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,8,4,7,0] [] [] t65969 = true := by
  decide +kernel
def t65968 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a94730939439c834618830c2),(5834,p 0x5294)] [])
theorem t65968_ok : checkTreeNode 11 72 9 [2,3,0,1,8,6,0,4,7,0] [] [] t65968 = true := by
  decide +kernel
def t65967 : CertTree := (.conflictDup 1 3 7 9)
theorem t65967_ok : checkTreeNode 11 72 9 [2,3,8,1,0,6,0,4,7,0] [] [] t65967 = true := by
  decide +kernel
def t65966 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t65966_ok : checkTreeNode 11 72 9 [2,3,0,1,0,6,0,4,7,0] [8] [] t65966 = true := by
  decide +kernel
def t34907 : CertTree := (.branch false t65997 [(2,t65998),(4,t65999),(5,t66000),(6,t66001)])
theorem t34907_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,4,7,6] [] [] t34907 = true := by
  dsimp only [t34907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65997_ok,t65998_ok,t65999_ok,t66000_ok,t66001_ok]
  decide +kernel
def t34906 : CertTree := (.branch false t65992 [(2,t65993),(4,t65994),(5,t65995),(8,t65996)])
theorem t34906_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,7,4,0,6] [] [] t34906 = true := by
  dsimp only [t34906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65992_ok,t65993_ok,t65994_ok,t65995_ok,t65996_ok]
  decide +kernel
def t34905 : CertTree := (.branch false t65987 [(2,t65988),(4,t65989),(6,t65990),(8,t65991)])
theorem t34905_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,0,4,0,6] [] [] t34905 = true := by
  dsimp only [t34905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65987_ok,t65988_ok,t65989_ok,t65990_ok,t65991_ok]
  decide +kernel
def t34904 : CertTree := (.advance 3 5 t65986)
theorem t34904_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,0,4,0,6] [] [] t34904 = true := by
  dsimp only [t34904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65986_ok]
  decide +kernel
def t34903 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t34903_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,0,4,0,6] [] [] t34903 = true := by
  decide +kernel
def t34902 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t34902_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,4,0,6] [7] [] t34902 = true := by
  decide +kernel
def t34901 : CertTree := (.branch false t65981 [(2,t65982),(4,t65983),(5,t65984),(6,t65985)])
theorem t34901_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,4,6,7] [] [] t34901 = true := by
  dsimp only [t34901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65981_ok,t65982_ok,t65983_ok,t65984_ok,t65985_ok]
  decide +kernel
def t34900 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c89a314824418820c2),(1666,p 0x54a5246962948)] [])
theorem t34900_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,7,4,6,0] [] [] t34900 = true := by
  decide +kernel
def t34899 : CertTree := (.branch false t65976 [(2,t65977),(4,t65978),(6,t65979),(9,t65980)])
theorem t34899_ok : checkTreeNode 11 72 8 [2,3,0,1,0,7,0,4,6,0] [] [] t34899 = true := by
  dsimp only [t34899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65976_ok,t65977_ok,t65978_ok,t65979_ok,t65980_ok]
  decide +kernel
def t34898 : CertTree := (.dual 10002 [(794,p 0x15294914a4154c831441882c518828c2),(317,p 0x15294914a4133c631431882c518828c2),(794,p 0xa528318c),(5079,p 0x5294)] [])
theorem t34898_ok : checkTreeNode 11 72 8 [2,3,0,1,7,0,0,4,6,0] [] [] t34898 = true := by
  decide +kernel
def t34897 : CertTree := (.conflictDup 1 3 7 9)
theorem t34897_ok : checkTreeNode 11 72 8 [2,3,7,1,0,0,0,4,6,0] [] [] t34897 = true := by
  decide +kernel
def t34896 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t34896_ok : checkTreeNode 11 72 8 [2,3,0,1,0,0,0,4,6,0] [7] [] t34896 = true := by
  decide +kernel
def t34895 : CertTree := (.branch false t65971 [(2,t65972),(4,t65973),(6,t65974),(8,t65975)])
theorem t34895_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,4,0,7] [] [] t34895 = true := by
  dsimp only [t34895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65971_ok,t65972_ok,t65973_ok,t65974_ok,t65975_ok]
  decide +kernel
def t34894 : CertTree := (.branch false t65966 [(2,t65967),(4,t65968),(6,t65969),(9,t65970)])
theorem t34894_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,4,7,0] [] [] t34894 = true := by
  dsimp only [t34894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65966_ok,t65967_ok,t65968_ok,t65969_ok,t65970_ok]
  decide +kernel
def t34893 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e25261e39482c518820c2),(666,p 0xaaa525029271e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t34893_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,7,4,0,0] [] [] t34893 = true := by
  decide +kernel
def t34892 : CertTree := (.dual 10002 [(370,p 0x1554a4a0a92730839441c834618830c2),(618,p 0x1554a4a0a90730739439c82c518828c2),(308,p 0x155494a039ce),(679,p 0x54a4a439ce),(62,p 0x2a5252),(1296,p 0x2a4a52)] [])
theorem t34892_ok : checkTreeNode 11 72 8 [2,3,0,1,7,6,0,4,0,0] [] [] t34892 = true := by
  decide +kernel
def t34891 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t34891_ok : checkTreeNode 11 72 8 [2,3,7,1,0,6,0,4,0,0] [] [] t34891 = true := by
  decide +kernel
def t34890 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t34890_ok : checkTreeNode 11 72 8 [2,3,0,1,0,6,0,4,0,0] [7] [] t34890 = true := by
  decide +kernel
def t15547 : CertTree := (.branch false t34902 [(2,t34903),(4,t34904),(5,t34905),(6,t34906),(8,t34907)])
theorem t15547_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,4,0,6] [] [] t15547 = true := by
  dsimp only [t15547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34902_ok,t34903_ok,t34904_ok,t34905_ok,t34906_ok,t34907_ok]
  decide +kernel
def t15546 : CertTree := (.branch false t34896 [(2,t34897),(4,t34898),(5,t34899),(6,t34900),(9,t34901)])
theorem t15546_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,4,6,0] [] [] t15546 = true := by
  dsimp only [t15546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34896_ok,t34897_ok,t34898_ok,t34899_ok,t34900_ok,t34901_ok]
  decide +kernel
def t15545 : CertTree := (.dual 10001 [(667,p 0x2aa94940a49c9a241482c518828c2),(666,p 0x2aa94940a49c89a314824418820c2),(1334,p 0x2a4a52)] [])
theorem t15545_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,6,4,0,0] [] [] t15545 = true := by
  decide +kernel
def t15544 : CertTree := (.branch false t34890 [(2,t34891),(4,t34892),(6,t34893),(8,t34894),(9,t34895)])
theorem t15544_ok : checkTreeNode 11 72 7 [2,3,0,1,0,6,0,4,0,0] [] [] t15544 = true := by
  dsimp only [t15544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34890_ok,t34891_ok,t34892_ok,t34893_ok,t34894_ok,t34895_ok]
  decide +kernel
def t15543 : CertTree := (.dual 10002 [(526,p 0x2aa9494154c8314418834618830c2),(527,p 0x2aa94941544731431882c418820c2),(3158,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t15543_ok : checkTreeNode 11 72 7 [2,3,0,1,6,0,0,4,0,0] [] [] t15543 = true := by
  decide +kernel
def t15542 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t15542_ok : checkTreeNode 11 72 7 [2,3,6,1,0,0,0,4,0,0] [] [] t15542 = true := by
  decide +kernel
def t15541 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t15541_ok : checkTreeNode 11 72 7 [2,3,0,1,0,0,0,4,0,0] [6] [] t15541 = true := by
  decide +kernel
def t5309 : CertTree := (.branch false t15541 [(2,t15542),(4,t15543),(5,t15544),(6,t15545),(8,t15546),(9,t15547)])
theorem t5309_ok : checkTreeNode 11 72 6 [2,3,0,1,0,0,0,4,0,0] [] [] t5309 = true := by
  dsimp only [t5309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15541_ok,t15542_ok,t15543_ok,t15544_ok,t15545_ok,t15546_ok,t15547_ok]
  decide +kernel
def t1418 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc4472906962882),(2,p 0xaaaaaa41cc3c62905922082),(2,p 0xaaaa9e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t1418_ok : checkTreeNode 11 72 5 [2,0,0,1,0,3,0,0,0,0] [4] [] t1418 = true := by
  decide +kernel
def t1414 : CertTree := (.advance 0 2 t5309)
theorem t1414_ok : checkTreeNode 11 72 5 [2,3,0,1,0,0,0,4,0,0] [] [] t1414 = true := by
  dsimp only [t1414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5309_ok]
  decide +kernel
end Pure11L72
