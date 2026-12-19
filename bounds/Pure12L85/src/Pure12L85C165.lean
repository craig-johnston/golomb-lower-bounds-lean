import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208367 : CertTree := (.conflictDup 5 7 7 10)
theorem t208367_ok : checkTreeNode 12 85 16 [1,5,0,2,9,7,15,8,4,10,3] [] [] t208367 = true := by
  decide +kernel
def t208366 : CertTree := (.conflictDup 2 4 8 11)
theorem t208366_ok : checkTreeNode 12 85 16 [1,5,15,2,9,7,0,8,4,10,3] [] [] t208366 = true := by
  decide +kernel
def t208365 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208365_ok : checkTreeNode 12 85 16 [1,5,0,2,9,7,0,8,4,10,3] [15] [] t208365 = true := by
  decide +kernel
def t202046 : CertTree := (.conflictDup 5 7 7 9)
theorem t202046_ok : checkTreeNode 12 85 15 [1,5,0,2,8,11,7,14,4,9,3] [] [] t202046 = true := by
  decide +kernel
def t202045 : CertTree := (.conflictDup 2 4 8 11)
theorem t202045_ok : checkTreeNode 12 85 15 [1,5,14,2,8,11,7,0,4,9,3] [] [] t202045 = true := by
  decide +kernel
def t202044 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202044_ok : checkTreeNode 12 85 15 [1,5,0,2,8,11,7,0,4,9,3] [14] [] t202044 = true := by
  decide +kernel
def t202043 : CertTree := (.branch false t208365 [(2,t208366),(6,t208367)])
theorem t202043_ok : checkTreeNode 12 85 15 [1,5,0,2,9,7,0,8,4,10,3] [] [] t202043 = true := by
  dsimp only [t202043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208365_ok,t208366_ok,t208367_ok]
  decide +kernel
def t202042 : CertTree := (.conflictDup 5 7 7 9)
theorem t202042_ok : checkTreeNode 12 85 15 [1,5,0,2,8,7,11,14,4,9,3] [] [] t202042 = true := by
  decide +kernel
def t202041 : CertTree := (.conflictDup 2 4 8 11)
theorem t202041_ok : checkTreeNode 12 85 15 [1,5,14,2,8,7,11,0,4,9,3] [] [] t202041 = true := by
  decide +kernel
def t202040 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202040_ok : checkTreeNode 12 85 15 [1,5,0,2,8,7,11,0,4,9,3] [14] [] t202040 = true := by
  decide +kernel
def t187709 : CertTree := (.conflictDup 3 6 7 10)
theorem t187709_ok : checkTreeNode 12 85 14 [1,5,0,2,13,8,9,12,4,7,3] [] [] t187709 = true := by
  decide +kernel
def t187708 : CertTree := (.conflictDup 0 4 6 8)
theorem t187708_ok : checkTreeNode 12 85 14 [1,5,13,2,0,8,9,12,4,7,3] [] [] t187708 = true := by
  decide +kernel
def t187707 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187707_ok : checkTreeNode 12 85 14 [1,5,0,2,0,8,9,12,4,7,3] [13] [] t187707 = true := by
  decide +kernel
def t187706 : CertTree := (.branch false t202044 [(2,t202045),(7,t202046)])
theorem t187706_ok : checkTreeNode 12 85 14 [1,5,0,2,8,11,7,0,4,9,3] [] [] t187706 = true := by
  dsimp only [t187706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202044_ok,t202045_ok,t202046_ok]
  decide +kernel
def t187705 : CertTree := (.advance 8 10 t202043)
theorem t187705_ok : checkTreeNode 12 85 14 [1,5,0,2,9,7,0,8,4,10,3] [] [] t187705 = true := by
  dsimp only [t187705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202043_ok]
  decide +kernel
def t187704 : CertTree := (.branch false t202040 [(2,t202041),(7,t202042)])
theorem t187704_ok : checkTreeNode 12 85 14 [1,5,0,2,8,7,11,0,4,9,3] [] [] t187704 = true := by
  dsimp only [t187704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202040_ok,t202041_ok,t202042_ok]
  decide +kernel
def t160306 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t160306_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,8,12,4,7,3] [] [] t160306 = true := by
  decide +kernel
def t160305 : CertTree := (.conflictDup 3 5 8 11)
theorem t160305_ok : checkTreeNode 12 85 13 [1,5,0,2,12,9,8,0,4,7,3] [] [] t160305 = true := by
  decide +kernel
def t160304 : CertTree := (.conflictDup 2 4 8 11)
theorem t160304_ok : checkTreeNode 12 85 13 [1,5,12,2,0,9,8,0,4,7,3] [] [] t160304 = true := by
  decide +kernel
def t160303 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160303_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,8,0,4,7,3] [12] [] t160303 = true := by
  decide +kernel
def t160302 : CertTree := (.branch false t187707 [(2,t187708),(4,t187709)])
theorem t160302_ok : checkTreeNode 12 85 13 [1,5,0,2,0,8,9,12,4,7,3] [] [] t160302 = true := by
  dsimp only [t160302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187707_ok,t187708_ok,t187709_ok]
  decide +kernel
def t160301 : CertTree := (.conflictDup 3 5 8 11)
theorem t160301_ok : checkTreeNode 12 85 13 [1,5,0,2,12,8,9,0,4,7,3] [] [] t160301 = true := by
  decide +kernel
def t160300 : CertTree := (.conflictDup 2 4 8 11)
theorem t160300_ok : checkTreeNode 12 85 13 [1,5,12,2,0,8,9,0,4,7,3] [] [] t160300 = true := by
  decide +kernel
def t160299 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160299_ok : checkTreeNode 12 85 13 [1,5,0,2,0,8,9,0,4,7,3] [12] [] t160299 = true := by
  decide +kernel
def t160298 : CertTree := (.advance 8 10 t187706)
theorem t160298_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,7,0,4,9,3] [] [] t160298 = true := by
  dsimp only [t160298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187706_ok]
  decide +kernel
def t160297 : CertTree := (.advance 9 11 t187705)
theorem t160297_ok : checkTreeNode 12 85 13 [1,5,0,2,9,7,0,8,4,10,3] [] [] t160297 = true := by
  dsimp only [t160297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187705_ok]
  decide +kernel
def t160296 : CertTree := (.conflictDup 3 7 7 10)
theorem t160296_ok : checkTreeNode 12 85 13 [1,5,0,2,9,7,8,12,4,10,3] [] [] t160296 = true := by
  decide +kernel
def t160295 : CertTree := (.conflictDup 1 3 8 11)
theorem t160295_ok : checkTreeNode 12 85 13 [1,5,12,2,9,7,8,0,4,10,3] [] [] t160295 = true := by
  decide +kernel
def t160294 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t160294_ok : checkTreeNode 12 85 13 [1,5,0,2,9,7,8,0,4,10,3] [12] [] t160294 = true := by
  decide +kernel
def t160293 : CertTree := (.advance 8 10 t187704)
theorem t160293_ok : checkTreeNode 12 85 13 [1,5,0,2,8,7,11,0,4,9,3] [] [] t160293 = true := by
  dsimp only [t160293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187704_ok]
  decide +kernel
def t160292 : CertTree := (.conflictDup 4 7 7 10)
theorem t160292_ok : checkTreeNode 12 85 13 [1,5,0,2,7,11,8,12,4,10,3] [] [] t160292 = true := by
  decide +kernel
def t160291 : CertTree := (.conflictDup 1 3 8 11)
theorem t160291_ok : checkTreeNode 12 85 13 [1,5,12,2,7,11,8,0,4,10,3] [] [] t160291 = true := by
  decide +kernel
def t160290 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t160290_ok : checkTreeNode 12 85 13 [1,5,0,2,7,11,8,0,4,10,3] [12] [] t160290 = true := by
  decide +kernel
def t121933 : CertTree := (.branch false t160303 [(2,t160304),(4,t160305),(7,t160306)])
theorem t121933_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,8,0,4,7,3] [] [] t121933 = true := by
  dsimp only [t121933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160303_ok,t160304_ok,t160305_ok,t160306_ok]
  decide +kernel
def t121932 : CertTree := (.branch false t160299 [(2,t160300),(4,t160301),(7,t160302)])
theorem t121932_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,9,0,4,7,3] [] [] t121932 = true := by
  dsimp only [t121932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160299_ok,t160300_ok,t160301_ok,t160302_ok]
  decide +kernel
def t121931 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t121931_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,7,11,4,9,3] [] [] t121931 = true := by
  decide +kernel
def t121930 : CertTree := (.advance 9 11 t160298)
theorem t121930_ok : checkTreeNode 12 85 12 [1,5,0,2,8,11,7,0,4,9,3] [] [] t121930 = true := by
  dsimp only [t121930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160298_ok]
  decide +kernel
def t121929 : CertTree := (.conflictDup 1 3 8 11)
theorem t121929_ok : checkTreeNode 12 85 12 [1,5,11,2,8,0,7,0,4,9,3] [] [] t121929 = true := by
  decide +kernel
def t121928 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121928_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,7,0,4,9,3] [11] [] t121928 = true := by
  decide +kernel
def t121927 : CertTree := (.advance 7 9 t160297)
theorem t121927_ok : checkTreeNode 12 85 12 [1,5,0,2,9,7,0,8,4,10,3] [] [] t121927 = true := by
  dsimp only [t121927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160297_ok]
  decide +kernel
def t121926 : CertTree := (.branch false t160294 [(2,t160295),(7,t160296)])
theorem t121926_ok : checkTreeNode 12 85 12 [1,5,0,2,9,7,8,0,4,10,3] [] [] t121926 = true := by
  dsimp only [t121926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160294_ok,t160295_ok,t160296_ok]
  decide +kernel
def t121925 : CertTree := (.conflictDup 4 6 7 9)
theorem t121925_ok : checkTreeNode 12 85 12 [1,5,0,2,8,7,0,11,4,9,3] [] [] t121925 = true := by
  decide +kernel
def t121924 : CertTree := (.advance 9 11 t160293)
theorem t121924_ok : checkTreeNode 12 85 12 [1,5,0,2,8,7,11,0,4,9,3] [] [] t121924 = true := by
  dsimp only [t121924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160293_ok]
  decide +kernel
def t121923 : CertTree := (.conflictDup 1 3 8 11)
theorem t121923_ok : checkTreeNode 12 85 12 [1,5,11,2,8,7,0,0,4,9,3] [] [] t121923 = true := by
  decide +kernel
def t121922 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t121922_ok : checkTreeNode 12 85 12 [1,5,0,2,8,7,0,0,4,9,3] [11] [] t121922 = true := by
  decide +kernel
def t121921 : CertTree := (.dual 10 [(1,p 0x4c8314398834518828c2)] [])
theorem t121921_ok : checkTreeNode 12 85 12 [1,5,0,2,7,0,8,11,4,10,3] [] [] t121921 = true := by
  decide +kernel
def t121920 : CertTree := (.branch false t160290 [(2,t160291),(7,t160292)])
theorem t121920_ok : checkTreeNode 12 85 12 [1,5,0,2,7,11,8,0,4,10,3] [] [] t121920 = true := by
  dsimp only [t121920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160290_ok,t160291_ok,t160292_ok]
  decide +kernel
def t121919 : CertTree := (.conflictDup 2 4 9 11)
theorem t121919_ok : checkTreeNode 12 85 12 [1,5,11,2,7,0,8,0,4,10,3] [] [] t121919 = true := by
  decide +kernel
def t121918 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121918_ok : checkTreeNode 12 85 12 [1,5,0,2,7,0,8,0,4,10,3] [11] [] t121918 = true := by
  decide +kernel
def t84975 : CertTree := (.advance 8 10 t121933)
theorem t84975_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,0,4,7,3] [] [] t84975 = true := by
  dsimp only [t84975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121933_ok]
  decide +kernel
def t84974 : CertTree := (.advance 8 10 t121932)
theorem t84974_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,0,4,7,3] [] [] t84974 = true := by
  dsimp only [t84974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121932_ok]
  decide +kernel
def t84973 : CertTree := (.dual 10003 [(476,p 0x2239482c418820c2),(953,p 0x1e31482c418820c2)] [])
theorem t84973_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,7,10,4,8,3] [] [] t84973 = true := by
  decide +kernel
def t84972 : CertTree := (.conflictDup 3 5 8 10)
theorem t84972_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,7,0,4,8,3] [] [] t84972 = true := by
  decide +kernel
def t84971 : CertTree := (.conflictDup 1 3 8 11)
theorem t84971_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,7,0,4,8,3] [] [] t84971 = true := by
  decide +kernel
def t84970 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84970_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,7,0,4,8,3] [10] [] t84970 = true := by
  decide +kernel
def t84969 : CertTree := (.dual 10003 [(476,p 0x2239482c418820c2),(953,p 0x1e31482c418820c2)] [])
theorem t84969_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,7,10,4,9,3] [] [] t84969 = true := by
  decide +kernel
def t84968 : CertTree := (.conflictDup 3 5 9 11)
theorem t84968_ok : checkTreeNode 12 85 11 [1,5,0,2,10,8,7,0,4,9,3] [] [] t84968 = true := by
  decide +kernel
def t84967 : CertTree := (.conflictDup 2 4 9 11)
theorem t84967_ok : checkTreeNode 12 85 11 [1,5,10,2,0,8,7,0,4,9,3] [] [] t84967 = true := by
  decide +kernel
def t84966 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84966_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,7,0,4,9,3] [10] [] t84966 = true := by
  decide +kernel
def t84965 : CertTree := (.conflictDup 4 6 8 11)
theorem t84965_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,7,0,4,10,3] [] [] t84965 = true := by
  decide +kernel
def t84964 : CertTree := (.conflictDup 4 6 6 8)
theorem t84964_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,7,10,4,0,3] [] [] t84964 = true := by
  decide +kernel
def t84963 : CertTree := (.conflictDup 1 3 5 7)
theorem t84963_ok : checkTreeNode 12 85 11 [1,5,10,2,9,8,7,0,4,0,3] [] [] t84963 = true := by
  decide +kernel
def t84962 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t84962_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,7,0,4,0,3] [10] [] t84962 = true := by
  decide +kernel
def t84961 : CertTree := (.branch false t121928 [(2,t121929),(5,t121930),(7,t121931)])
theorem t84961_ok : checkTreeNode 12 85 11 [1,5,0,2,8,0,7,0,4,9,3] [] [] t84961 = true := by
  dsimp only [t84961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121928_ok,t121929_ok,t121930_ok,t121931_ok]
  decide +kernel
def t84960 : CertTree := (.dual 10003 [(476,p 0x2239482c418820c2),(953,p 0x1e31482c418820c2)] [])
theorem t84960_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,9,10,4,8,3] [] [] t84960 = true := by
  decide +kernel
def t84959 : CertTree := (.conflictDup 3 5 8 10)
theorem t84959_ok : checkTreeNode 12 85 11 [1,5,0,2,10,7,9,0,4,8,3] [] [] t84959 = true := by
  decide +kernel
def t84958 : CertTree := (.conflictDup 1 3 8 11)
theorem t84958_ok : checkTreeNode 12 85 11 [1,5,10,2,0,7,9,0,4,8,3] [] [] t84958 = true := by
  decide +kernel
def t84957 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84957_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,9,0,4,8,3] [10] [] t84957 = true := by
  decide +kernel
def t84956 : CertTree := (.advance 3 5 t121927)
theorem t84956_ok : checkTreeNode 12 85 11 [1,5,0,2,9,7,0,8,4,10,3] [] [] t84956 = true := by
  dsimp only [t84956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121927_ok]
  decide +kernel
def t84955 : CertTree := (.conflictDup 3 6 6 8)
theorem t84955_ok : checkTreeNode 12 85 11 [1,5,0,2,9,7,10,8,4,0,3] [] [] t84955 = true := by
  decide +kernel
def t84954 : CertTree := (.conflictDup 2 4 7 9)
theorem t84954_ok : checkTreeNode 12 85 11 [1,5,10,2,9,7,0,8,4,0,3] [] [] t84954 = true := by
  decide +kernel
def t84953 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t84953_ok : checkTreeNode 12 85 11 [1,5,0,2,9,7,0,8,4,0,3] [10] [] t84953 = true := by
  decide +kernel
def t84952 : CertTree := (.dual 10003 [(476,p 0x2239482c418820c2),(953,p 0x1e31482c418820c2)] [])
theorem t84952_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,8,10,4,9,3] [] [] t84952 = true := by
  decide +kernel
def t84951 : CertTree := (.conflictDup 3 5 9 11)
theorem t84951_ok : checkTreeNode 12 85 11 [1,5,0,2,10,7,8,0,4,9,3] [] [] t84951 = true := by
  decide +kernel
def t84950 : CertTree := (.conflictDup 2 4 9 11)
theorem t84950_ok : checkTreeNode 12 85 11 [1,5,10,2,0,7,8,0,4,9,3] [] [] t84950 = true := by
  decide +kernel
def t84949 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84949_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,8,0,4,9,3] [10] [] t84949 = true := by
  decide +kernel
def t84948 : CertTree := (.advance 3 5 t121926)
theorem t84948_ok : checkTreeNode 12 85 11 [1,5,0,2,9,7,8,0,4,10,3] [] [] t84948 = true := by
  dsimp only [t84948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121926_ok]
  decide +kernel
def t84947 : CertTree := (.conflictDup 3 6 6 8)
theorem t84947_ok : checkTreeNode 12 85 11 [1,5,0,2,9,7,8,10,4,0,3] [] [] t84947 = true := by
  decide +kernel
def t84946 : CertTree := (.conflictDup 1 3 5 7)
theorem t84946_ok : checkTreeNode 12 85 11 [1,5,10,2,9,7,8,0,4,0,3] [] [] t84946 = true := by
  decide +kernel
def t84945 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t84945_ok : checkTreeNode 12 85 11 [1,5,0,2,9,7,8,0,4,0,3] [10] [] t84945 = true := by
  decide +kernel
def t84944 : CertTree := (.branch false t121922 [(2,t121923),(6,t121924),(7,t121925)])
theorem t84944_ok : checkTreeNode 12 85 11 [1,5,0,2,8,7,0,0,4,9,3] [] [] t84944 = true := by
  dsimp only [t84944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121922_ok,t121923_ok,t121924_ok,t121925_ok]
  decide +kernel
def t84943 : CertTree := (.branch false t121918 [(2,t121919),(5,t121920),(7,t121921)])
theorem t84943_ok : checkTreeNode 12 85 11 [1,5,0,2,7,0,8,0,4,10,3] [] [] t84943 = true := by
  dsimp only [t84943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121918_ok,t121919_ok,t121920_ok,t121921_ok]
  decide +kernel
def t84942 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t84942_ok : checkTreeNode 12 85 11 [1,5,0,2,7,0,8,10,4,0,3] [] [] t84942 = true := by
  decide +kernel
def t84941 : CertTree := (.dual 10003 [(526,p 0xb96a4972d07128308414420834518828c2),(527,p 0x2e5a925c941c420c2c518828c2)] [])
theorem t84941_ok : checkTreeNode 12 85 11 [1,5,0,2,7,10,8,0,4,0,3] [] [] t84941 = true := by
  decide +kernel
def t84940 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t84940_ok : checkTreeNode 12 85 11 [1,5,10,2,7,0,8,0,4,0,3] [] [] t84940 = true := by
  decide +kernel
def t84939 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t84939_ok : checkTreeNode 12 85 11 [1,5,0,2,7,0,8,0,4,0,3] [10] [] t84939 = true := by
  decide +kernel
def t84938 : CertTree := (.conflictDup 3 6 8 11)
theorem t84938_ok : checkTreeNode 12 85 11 [1,5,0,2,7,8,0,0,4,10,3] [] [] t84938 = true := by
  decide +kernel
def t84937 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t84937_ok : checkTreeNode 12 85 11 [1,5,0,2,7,8,0,10,4,0,3] [] [] t84937 = true := by
  decide +kernel
def t84936 : CertTree := (.dual 34 [(2,p 0xb96a4972d07128309414420834618830c2),(1,p 0x2e5a925c941c4a0c34518828c2)] [])
theorem t84936_ok : checkTreeNode 12 85 11 [1,5,0,2,7,8,10,0,4,0,3] [] [] t84936 = true := by
  decide +kernel
def t84935 : CertTree := (.conflictDup 1 3 4 6)
theorem t84935_ok : checkTreeNode 12 85 11 [1,5,10,2,7,8,0,0,4,0,3] [] [] t84935 = true := by
  decide +kernel
def t84934 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t84934_ok : checkTreeNode 12 85 11 [1,5,0,2,7,8,0,0,4,0,3] [10] [] t84934 = true := by
  decide +kernel
def t48992 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t48992_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,9,4,7,3] [] [] t48992 = true := by
  decide +kernel
def t48991 : CertTree := (.advance 9 11 t84975)
theorem t48991_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,8,0,4,7,3] [] [] t48991 = true := by
  dsimp only [t48991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84975_ok]
  decide +kernel
def t48990 : CertTree := (.conflictDup 3 5 8 10)
theorem t48990_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,8,0,4,7,3] [] [] t48990 = true := by
  decide +kernel
def t48989 : CertTree := (.conflictDup 1 3 8 11)
theorem t48989_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,8,0,4,7,3] [] [] t48989 = true := by
  decide +kernel
def t48988 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48988_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,0,4,7,3] [9] [] t48988 = true := by
  decide +kernel
def t48987 : CertTree := (.dual 25 [(1,p 0x1520e61a31482c418820c2),(1,p 0x151ce61a314824418820c2),(2,p 0x111ce61a314824418820c2),(8,p 0x739c294a)] [])
theorem t48987_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,9,4,7,3] [] [] t48987 = true := by
  decide +kernel
def t48986 : CertTree := (.advance 9 11 t84974)
theorem t48986_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,9,0,4,7,3] [] [] t48986 = true := by
  dsimp only [t48986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84974_ok]
  decide +kernel
def t48985 : CertTree := (.conflictDup 3 5 8 10)
theorem t48985_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,0,0,4,7,3] [] [] t48985 = true := by
  decide +kernel
def t48984 : CertTree := (.conflictDup 1 3 8 11)
theorem t48984_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,0,0,4,7,3] [] [] t48984 = true := by
  decide +kernel
def t48983 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48983_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,0,4,7,3] [9] [] t48983 = true := by
  decide +kernel
def t48982 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t48982_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,7,4,9,3] [] [] t48982 = true := by
  decide +kernel
def t48981 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48981_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,9,7,4,0,3] [] [] t48981 = true := by
  decide +kernel
def t48980 : CertTree := (.conflictDup 3 5 7 9)
theorem t48980_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,0,7,4,0,3] [] [] t48980 = true := by
  decide +kernel
def t48979 : CertTree := (.conflictDup 2 4 7 9)
theorem t48979_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,0,7,4,0,3] [] [] t48979 = true := by
  decide +kernel
def t48978 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48978_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,7,4,0,3] [9] [] t48978 = true := by
  decide +kernel
def t48977 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t48977_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,7,9,4,8,3] [] [] t48977 = true := by
  decide +kernel
def t48976 : CertTree := (.branch false t84970 [(2,t84971),(4,t84972),(7,t84973)])
theorem t48976_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,7,0,4,8,3] [] [] t48976 = true := by
  dsimp only [t48976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84970_ok,t84971_ok,t84972_ok,t84973_ok]
  decide +kernel
def t48975 : CertTree := (.conflictDup 3 5 9 11)
theorem t48975_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,7,0,4,8,3] [] [] t48975 = true := by
  decide +kernel
def t48974 : CertTree := (.conflictDup 2 4 9 11)
theorem t48974_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,7,0,4,8,3] [] [] t48974 = true := by
  decide +kernel
def t48973 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48973_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,7,0,4,8,3] [9] [] t48973 = true := by
  decide +kernel
def t48972 : CertTree := (.branch false t84966 [(2,t84967),(4,t84968),(7,t84969)])
theorem t48972_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,7,0,4,9,3] [] [] t48972 = true := by
  dsimp only [t48972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84966_ok,t84967_ok,t84968_ok,t84969_ok]
  decide +kernel
def t48971 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48971_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,7,9,4,0,3] [] [] t48971 = true := by
  decide +kernel
def t48970 : CertTree := (.branch false t84962 [(2,t84963),(7,t84964),(9,t84965)])
theorem t48970_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,7,0,4,0,3] [] [] t48970 = true := by
  dsimp only [t48970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84962_ok,t84963_ok,t84964_ok,t84965_ok]
  decide +kernel
def t48969 : CertTree := (.conflictDup 0 3 5 7)
theorem t48969_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,7,0,4,0,3] [] [] t48969 = true := by
  decide +kernel
def t48968 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48968_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,7,0,4,0,3] [9] [] t48968 = true := by
  decide +kernel
def t48967 : CertTree := (.advance 3 5 t84961)
theorem t48967_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,7,0,4,9,3] [] [] t48967 = true := by
  dsimp only [t48967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84961_ok]
  decide +kernel
def t48966 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t48966_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,7,9,4,0,3] [] [] t48966 = true := by
  decide +kernel
def t48965 : CertTree := (.dual 33 [(1,p 0xb96a4972d071483094144a083c618830c2),(2,p 0x2e5a925ca41c4a0c34518828c2),(10,p 0x5294)] [])
theorem t48965_ok : checkTreeNode 12 85 10 [1,5,0,2,8,9,7,0,4,0,3] [] [] t48965 = true := by
  decide +kernel
def t48964 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t48964_ok : checkTreeNode 12 85 10 [1,5,9,2,8,0,7,0,4,0,3] [] [] t48964 = true := by
  decide +kernel
def t48963 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t48963_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,7,0,4,0,3] [9] [] t48963 = true := by
  decide +kernel
def t48962 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t48962_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,9,4,8,3] [] [] t48962 = true := by
  decide +kernel
def t48961 : CertTree := (.branch false t84957 [(2,t84958),(4,t84959),(7,t84960)])
theorem t48961_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,9,0,4,8,3] [] [] t48961 = true := by
  dsimp only [t48961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84957_ok,t84958_ok,t84959_ok,t84960_ok]
  decide +kernel
def t48960 : CertTree := (.conflictDup 3 5 9 11)
theorem t48960_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,0,0,4,8,3] [] [] t48960 = true := by
  decide +kernel
def t48959 : CertTree := (.conflictDup 2 4 9 11)
theorem t48959_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,0,0,4,8,3] [] [] t48959 = true := by
  decide +kernel
def t48958 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48958_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,0,4,8,3] [9] [] t48958 = true := by
  decide +kernel
def t48957 : CertTree := (.conflictDup 7 9 9 11)
theorem t48957_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,8,4,9,3] [] [] t48957 = true := by
  decide +kernel
def t48956 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48956_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,9,8,4,0,3] [] [] t48956 = true := by
  decide +kernel
def t48955 : CertTree := (.branch false t84953 [(2,t84954),(6,t84955),(9,t84956)])
theorem t48955_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,0,8,4,0,3] [] [] t48955 = true := by
  dsimp only [t48955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84953_ok,t84954_ok,t84955_ok,t84956_ok]
  decide +kernel
def t48954 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t48954_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,0,8,4,0,3] [] [] t48954 = true := by
  decide +kernel
def t48953 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48953_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,8,4,0,3] [9] [] t48953 = true := by
  decide +kernel
def t48952 : CertTree := (.branch false t84949 [(2,t84950),(4,t84951),(7,t84952)])
theorem t48952_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,0,4,9,3] [] [] t48952 = true := by
  dsimp only [t48952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84949_ok,t84950_ok,t84951_ok,t84952_ok]
  decide +kernel
def t48951 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48951_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,9,4,0,3] [] [] t48951 = true := by
  decide +kernel
def t48950 : CertTree := (.branch false t84945 [(2,t84946),(7,t84947),(9,t84948)])
theorem t48950_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,8,0,4,0,3] [] [] t48950 = true := by
  dsimp only [t48950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84945_ok,t84946_ok,t84947_ok,t84948_ok]
  decide +kernel
def t48949 : CertTree := (.conflictDup 0 3 5 7)
theorem t48949_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,8,0,4,0,3] [] [] t48949 = true := by
  decide +kernel
def t48948 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48948_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,0,4,0,3] [9] [] t48948 = true := by
  decide +kernel
def t48947 : CertTree := (.advance 3 5 t84944)
theorem t48947_ok : checkTreeNode 12 85 10 [1,5,0,2,8,7,0,0,4,9,3] [] [] t48947 = true := by
  dsimp only [t48947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84944_ok]
  decide +kernel
def t48946 : CertTree := (.dual 10000 [(370,p 0xb96a48b520b94730939449c834618830c2),(556,p 0xb96a48b520992730739439c834518828c2),(3333,p 0x5294)] [])
theorem t48946_ok : checkTreeNode 12 85 10 [1,5,0,2,8,7,0,9,4,0,3] [] [] t48946 = true := by
  decide +kernel
def t48945 : CertTree := (.dual 4999 [(238,p 0xb96a4972d07128309414420834618830c2),(238,p 0x2e5a925c941c4a0c2c518828c2),(1667,p 0x5294)] [])
theorem t48945_ok : checkTreeNode 12 85 10 [1,5,0,2,8,7,9,0,4,0,3] [] [] t48945 = true := by
  decide +kernel
def t48944 : CertTree := (.conflictDup 0 3 4 6)
theorem t48944_ok : checkTreeNode 12 85 10 [1,5,9,2,8,7,0,0,4,0,3] [] [] t48944 = true := by
  decide +kernel
def t48943 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t48943_ok : checkTreeNode 12 85 10 [1,5,0,2,8,7,0,0,4,0,3] [9] [] t48943 = true := by
  decide +kernel
def t48942 : CertTree := (.branch false t84939 [(2,t84940),(5,t84941),(7,t84942),(9,t84943)])
theorem t48942_ok : checkTreeNode 12 85 10 [1,5,0,2,7,0,8,0,4,0,3] [] [] t48942 = true := by
  dsimp only [t48942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84939_ok,t84940_ok,t84941_ok,t84942_ok,t84943_ok]
  decide +kernel
def t48941 : CertTree := (.branch false t84934 [(2,t84935),(6,t84936),(7,t84937),(9,t84938)])
theorem t48941_ok : checkTreeNode 12 85 10 [1,5,0,2,7,8,0,0,4,0,3] [] [] t48941 = true := by
  dsimp only [t48941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84934_ok,t84935_ok,t84936_ok,t84937_ok,t84938_ok]
  decide +kernel
def t25194 : CertTree := (.dual 9999 [(769,p 0x2689e31482c418820c2),(769,p 0x2689e314824418820c2),(770,p 0x1e6962948)] [])
theorem t25194_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,8,4,7,3] [] [] t25194 = true := by
  decide +kernel
def t25193 : CertTree := (.branch false t48988 [(2,t48989),(4,t48990),(5,t48991),(7,t48992)])
theorem t25193_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,8,0,4,7,3] [] [] t25193 = true := by
  dsimp only [t25193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48988_ok,t48989_ok,t48990_ok,t48991_ok,t48992_ok]
  decide +kernel
def t25192 : CertTree := (.branch false t48983 [(2,t48984),(4,t48985),(6,t48986),(7,t48987)])
theorem t25192_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,0,0,4,7,3] [] [] t25192 = true := by
  dsimp only [t25192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48983_ok,t48984_ok,t48985_ok,t48986_ok,t48987_ok]
  decide +kernel
def t25191 : CertTree := (.conflictDup 3 5 9 11)
theorem t25191_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,0,0,4,7,3] [] [] t25191 = true := by
  decide +kernel
def t25190 : CertTree := (.conflictDup 2 4 9 11)
theorem t25190_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,0,0,4,7,3] [] [] t25190 = true := by
  decide +kernel
def t25189 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t25189_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,0,4,7,3] [8] [] t25189 = true := by
  decide +kernel
def t25188 : CertTree := (.conflictDup 7 9 9 11)
theorem t25188_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,7,4,8,3] [] [] t25188 = true := by
  decide +kernel
def t25187 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25187_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,8,7,4,0,3] [] [] t25187 = true := by
  decide +kernel
def t25186 : CertTree := (.branch false t48978 [(2,t48979),(4,t48980),(6,t48981),(9,t48982)])
theorem t25186_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,0,7,4,0,3] [] [] t25186 = true := by
  dsimp only [t25186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48978_ok,t48979_ok,t48980_ok,t48981_ok,t48982_ok]
  decide +kernel
def t25185 : CertTree := (.dual 10001 [(1013,p 0x172d4916a4154c731439882c518828c2),(126,p 0x172d4916a4133c631431882c418820c2),(380,p 0x1729491e318c),(1013,p 0xa528318c)] [])
theorem t25185_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,0,7,4,0,3] [] [] t25185 = true := by
  decide +kernel
def t25184 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t25184_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,0,7,4,0,3] [] [] t25184 = true := by
  decide +kernel
def t25183 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t25183_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,7,4,0,3] [8] [] t25183 = true := by
  decide +kernel
def t25182 : CertTree := (.branch false t48973 [(2,t48974),(4,t48975),(5,t48976),(7,t48977)])
theorem t25182_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,0,4,8,3] [] [] t25182 = true := by
  dsimp only [t25182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48973_ok,t48974_ok,t48975_ok,t48976_ok,t48977_ok]
  decide +kernel
def t25181 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25181_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,8,4,0,3] [] [] t25181 = true := by
  decide +kernel
def t25180 : CertTree := (.branch false t48968 [(2,t48969),(4,t48970),(7,t48971),(9,t48972)])
theorem t25180_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,7,0,4,0,3] [] [] t25180 = true := by
  dsimp only [t25180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48968_ok,t48969_ok,t48970_ok,t48971_ok,t48972_ok]
  decide +kernel
def t25179 : CertTree := (.branch false t48963 [(2,t48964),(5,t48965),(7,t48966),(9,t48967)])
theorem t25179_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,7,0,4,0,3] [] [] t25179 = true := by
  dsimp only [t25179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48963_ok,t48964_ok,t48965_ok,t48966_ok,t48967_ok]
  decide +kernel
def t25178 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t25178_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,7,0,4,0,3] [] [] t25178 = true := by
  decide +kernel
def t25177 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t25177_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,0,4,0,3] [8] [] t25177 = true := by
  decide +kernel
def t25176 : CertTree := (.branch false t48958 [(2,t48959),(4,t48960),(6,t48961),(7,t48962)])
theorem t25176_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,0,4,8,3] [] [] t25176 = true := by
  dsimp only [t25176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48958_ok,t48959_ok,t48960_ok,t48961_ok,t48962_ok]
  decide +kernel
def t25175 : CertTree := (.branch false t48953 [(2,t48954),(4,t48955),(6,t48956),(9,t48957)])
theorem t25175_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,8,4,0,3] [] [] t25175 = true := by
  dsimp only [t25175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48953_ok,t48954_ok,t48955_ok,t48956_ok,t48957_ok]
  decide +kernel
def t25174 : CertTree := (.branch false t48948 [(2,t48949),(4,t48950),(7,t48951),(9,t48952)])
theorem t25174_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,8,0,4,0,3] [] [] t25174 = true := by
  dsimp only [t25174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48948_ok,t48949_ok,t48950_ok,t48951_ok,t48952_ok]
  decide +kernel
def t25173 : CertTree := (.branch false t48943 [(2,t48944),(6,t48945),(7,t48946),(9,t48947)])
theorem t25173_ok : checkTreeNode 12 85 9 [1,5,0,2,8,7,0,0,4,0,3] [] [] t25173 = true := by
  dsimp only [t25173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48943_ok,t48944_ok,t48945_ok,t48946_ok,t48947_ok]
  decide +kernel
def t25172 : CertTree := (.dual 10001 [(263,p 0x172d492eb9273111ca40c51852882942),(790,p 0x5cb524ba641cc3c62902946),(789,p 0x2e5a924511ce61a2948)] [])
theorem t25172_ok : checkTreeNode 12 85 9 [1,5,8,2,0,7,0,0,4,0,3] [] [] t25172 = true := by
  decide +kernel
def t25171 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t25171_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,0,4,0,3] [8] [] t25171 = true := by
  decide +kernel
def t25170 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t25170_ok : checkTreeNode 12 85 9 [1,5,0,2,7,0,0,0,4,8,3] [] [] t25170 = true := by
  decide +kernel
def t25169 : CertTree := (.dual 10000 [(833,p 0x172d4916a4154c731439882c518828c2),(278,p 0x172d4916a41344731439882c518828c2),(556,p 0x1729491e318c),(833,p 0xa528318c)] [])
theorem t25169_ok : checkTreeNode 12 85 9 [1,5,0,2,7,0,0,8,4,0,3] [] [] t25169 = true := by
  decide +kernel
def t25168 : CertTree := (.advance 3 5 t48942)
theorem t25168_ok : checkTreeNode 12 85 9 [1,5,0,2,7,0,8,0,4,0,3] [] [] t25168 = true := by
  dsimp only [t25168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48942_ok]
  decide +kernel
def t25167 : CertTree := (.advance 3 5 t48941)
theorem t25167_ok : checkTreeNode 12 85 9 [1,5,0,2,7,8,0,0,4,0,3] [] [] t25167 = true := by
  dsimp only [t25167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48941_ok]
  decide +kernel
def t25166 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t25166_ok : checkTreeNode 12 85 9 [1,5,8,2,7,0,0,0,4,0,3] [] [] t25166 = true := by
  decide +kernel
def t25165 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t25165_ok : checkTreeNode 12 85 9 [1,5,0,2,7,0,0,0,4,0,3] [8] [] t25165 = true := by
  decide +kernel
def t12293 : CertTree := (.branch false t25189 [(2,t25190),(4,t25191),(5,t25192),(6,t25193),(7,t25194)])
theorem t12293_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,0,4,7,3] [] [] t12293 = true := by
  dsimp only [t12293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25189_ok,t25190_ok,t25191_ok,t25192_ok,t25193_ok,t25194_ok]
  decide +kernel
def t12292 : CertTree := (.branch false t25183 [(2,t25184),(4,t25185),(5,t25186),(6,t25187),(9,t25188)])
theorem t12292_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,7,4,0,3] [] [] t12292 = true := by
  dsimp only [t12292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25183_ok,t25184_ok,t25185_ok,t25186_ok,t25187_ok,t25188_ok]
  decide +kernel
def t12291 : CertTree := (.branch false t25177 [(2,t25178),(4,t25179),(5,t25180),(7,t25181),(9,t25182)])
theorem t12291_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,7,0,4,0,3] [] [] t12291 = true := by
  dsimp only [t12291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25177_ok,t25178_ok,t25179_ok,t25180_ok,t25181_ok,t25182_ok]
  decide +kernel
def t12290 : CertTree := (.branch false t25171 [(2,t25172),(4,t25173),(6,t25174),(7,t25175),(9,t25176)])
theorem t12290_ok : checkTreeNode 12 85 8 [1,5,0,2,0,7,0,0,4,0,3] [] [] t12290 = true := by
  dsimp only [t12290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25171_ok,t25172_ok,t25173_ok,t25174_ok,t25175_ok,t25176_ok]
  decide +kernel
def t12289 : CertTree := (.branch false t25165 [(2,t25166),(5,t25167),(6,t25168),(7,t25169),(9,t25170)])
theorem t12289_ok : checkTreeNode 12 85 8 [1,5,0,2,7,0,0,0,4,0,3] [] [] t12289 = true := by
  dsimp only [t12289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25165_ok,t25166_ok,t25167_ok,t25168_ok,t25169_ok,t25170_ok]
  decide +kernel
def t12288 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t12288_ok : checkTreeNode 12 85 8 [1,5,7,2,0,0,0,0,4,0,3] [] [] t12288 = true := by
  decide +kernel
def t12287 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t12287_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,0,4,0,3] [7] [] t12287 = true := by
  decide +kernel
def t5175 : CertTree := (.branch false t12287 [(2,t12288),(4,t12289),(5,t12290),(6,t12291),(7,t12292),(9,t12293)])
theorem t5175_ok : checkTreeNode 12 85 7 [1,5,0,2,0,0,0,0,4,0,3] [] [] t5175 = true := by
  dsimp only [t5175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12287_ok,t12288_ok,t12289_ok,t12290_ok,t12291_ok,t12292_ok,t12293_ok]
  decide +kernel
def t1836 : CertTree := (.dual 10004 [(455,p 0x5cb524bae99062873106962882),(606,p 0x5cb524ba688e62873105962882),(101,p 0xb96a4933cd18c50a1082),(353,p 0xb96a4913cd18c50a1082),(101,p 0x2e5a9244f18c60a1082),(101,p 0x2e529244f18c60a1082),(101,p 0x16a50f18c60a1082)] [])
theorem t1836_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,0,0,4,0,3] [] [] t1836 = true := by
  decide +kernel
def t1835 : CertTree := (.dual 10002 [(140,p 0x5cb524baa99e39481ca3162882),(1224,p 0x5cb524ba689e314814a3122082),(174,p 0x5cb52489e79a314814a3122082),(245,p 0x2e5a923cf14a50a1082)] [])
theorem t1835_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,0,0,4,0,3] [] [] t1835 = true := by
  decide +kernel
def t1834 : CertTree := (.advance 0 2 t5175)
theorem t1834_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,0,0,4,0,3] [] [] t1834 = true := by
  dsimp only [t1834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5175_ok]
  decide +kernel
end Pure12L85
