import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226105 : CertTree := (.conflictDup 0 4 6 10)
theorem t226105_ok : checkTreeNode 11 72 16 [1,4,15,10,2,7,13,3,8,6] [] [] t226105 = true := by
  decide +kernel
def t226104 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226104_ok : checkTreeNode 11 72 16 [1,4,0,10,2,7,13,3,8,6] [15] [] t226104 = true := by
  decide +kernel
def t226103 : CertTree := (.conflictDup 2 5 6 9)
theorem t226103_ok : checkTreeNode 11 72 16 [1,4,15,7,2,10,13,3,8,6] [] [] t226103 = true := by
  decide +kernel
def t226102 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226102_ok : checkTreeNode 11 72 16 [1,4,0,7,2,10,13,3,8,6] [15] [] t226102 = true := by
  decide +kernel
def t220915 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220915_ok : checkTreeNode 11 72 15 [1,4,8,0,2,9,7,3,14,6] [] [] t220915 = true := by
  decide +kernel
def t220914 : CertTree := (.conflictDup 3 5 5 7)
theorem t220914_ok : checkTreeNode 11 72 15 [1,4,8,14,2,9,7,3,0,6] [] [] t220914 = true := by
  decide +kernel
def t220913 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220913_ok : checkTreeNode 11 72 15 [1,4,8,0,2,9,7,3,0,6] [14] [] t220913 = true := by
  decide +kernel
def t220912 : CertTree := (.branch false t226104 [(2,t226105)])
theorem t220912_ok : checkTreeNode 11 72 15 [1,4,0,10,2,7,13,3,8,6] [] [] t220912 = true := by
  dsimp only [t220912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226104_ok,t226105_ok]
  decide +kernel
def t220911 : CertTree := (.branch false t226102 [(2,t226103)])
theorem t220911_ok : checkTreeNode 11 72 15 [1,4,0,7,2,10,13,3,8,6] [] [] t220911 = true := by
  dsimp only [t220911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226102_ok,t226103_ok]
  decide +kernel
def t220910 : CertTree := (.conflictDup 4 6 7 10)
theorem t220910_ok : checkTreeNode 11 72 15 [1,4,0,10,2,14,8,3,6,7] [] [] t220910 = true := by
  decide +kernel
def t220909 : CertTree := (.conflictDup 2 4 6 10)
theorem t220909_ok : checkTreeNode 11 72 15 [1,4,14,10,2,0,8,3,6,7] [] [] t220909 = true := by
  decide +kernel
def t220908 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220908_ok : checkTreeNode 11 72 15 [1,4,0,10,2,0,8,3,6,7] [14] [] t220908 = true := by
  decide +kernel
def t209019 : CertTree := (.branch false t220913 [(3,t220914),(8,t220915)])
theorem t209019_ok : checkTreeNode 11 72 14 [1,4,8,0,2,9,7,3,0,6] [] [] t209019 = true := by
  dsimp only [t209019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220913_ok,t220914_ok,t220915_ok]
  decide +kernel
def t209018 : CertTree := (.advance 8 10 t220912)
theorem t209018_ok : checkTreeNode 11 72 14 [1,4,0,10,2,7,13,3,8,6] [] [] t209018 = true := by
  dsimp only [t209018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220912_ok]
  decide +kernel
def t209017 : CertTree := (.conflictDup 1 3 7 10)
theorem t209017_ok : checkTreeNode 11 72 14 [1,4,13,10,2,7,0,3,8,6] [] [] t209017 = true := by
  decide +kernel
def t209016 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t209016_ok : checkTreeNode 11 72 14 [1,4,0,10,2,7,0,3,8,6] [13] [] t209016 = true := by
  decide +kernel
def t209015 : CertTree := (.advance 8 10 t220911)
theorem t209015_ok : checkTreeNode 11 72 14 [1,4,0,7,2,10,13,3,8,6] [] [] t209015 = true := by
  dsimp only [t209015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220911_ok]
  decide +kernel
def t209014 : CertTree := (.conflictDup 1 3 7 10)
theorem t209014_ok : checkTreeNode 11 72 14 [1,4,13,7,2,10,0,3,8,6] [] [] t209014 = true := by
  decide +kernel
def t209013 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t209013_ok : checkTreeNode 11 72 14 [1,4,0,7,2,10,0,3,8,6] [13] [] t209013 = true := by
  decide +kernel
def t209012 : CertTree := (.branch false t220908 [(2,t220909),(5,t220910)])
theorem t209012_ok : checkTreeNode 11 72 14 [1,4,0,10,2,0,8,3,6,7] [] [] t209012 = true := by
  dsimp only [t209012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220908_ok,t220909_ok,t220910_ok]
  decide +kernel
def t209011 : CertTree := (.conflictDup 4 6 8 10)
theorem t209011_ok : checkTreeNode 11 72 14 [1,4,0,10,2,13,6,3,8,7] [] [] t209011 = true := by
  decide +kernel
def t209010 : CertTree := (.conflictDup 0 3 7 10)
theorem t209010_ok : checkTreeNode 11 72 14 [1,4,13,10,2,0,6,3,8,7] [] [] t209010 = true := by
  decide +kernel
def t209009 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209009_ok : checkTreeNode 11 72 14 [1,4,0,10,2,0,6,3,8,7] [13] [] t209009 = true := by
  decide +kernel
def t186359 : CertTree := (.advance 0 3 t209019)
theorem t186359_ok : checkTreeNode 11 72 13 [1,4,8,0,2,9,7,3,0,6] [] [] t186359 = true := by
  dsimp only [t186359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209019_ok]
  decide +kernel
def t186358 : CertTree := (.branch false t209016 [(2,t209017),(6,t209018)])
theorem t186358_ok : checkTreeNode 11 72 13 [1,4,0,10,2,7,0,3,8,6] [] [] t186358 = true := by
  dsimp only [t186358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209016_ok,t209017_ok,t209018_ok]
  decide +kernel
def t186357 : CertTree := (.conflictDup 4 6 8 10)
theorem t186357_ok : checkTreeNode 11 72 13 [1,4,0,7,2,12,10,3,8,6] [] [] t186357 = true := by
  decide +kernel
def t186356 : CertTree := (.conflictDup 0 3 7 10)
theorem t186356_ok : checkTreeNode 11 72 13 [1,4,12,7,2,0,10,3,8,6] [] [] t186356 = true := by
  decide +kernel
def t186355 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186355_ok : checkTreeNode 11 72 13 [1,4,0,7,2,0,10,3,8,6] [12] [] t186355 = true := by
  decide +kernel
def t186354 : CertTree := (.branch false t209013 [(2,t209014),(6,t209015)])
theorem t186354_ok : checkTreeNode 11 72 13 [1,4,0,7,2,10,0,3,8,6] [] [] t186354 = true := by
  dsimp only [t186354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209013_ok,t209014_ok,t209015_ok]
  decide +kernel
def t186353 : CertTree := (.conflictDup 3 6 6 9)
theorem t186353_ok : checkTreeNode 11 72 13 [1,4,0,7,2,12,8,3,10,6] [] [] t186353 = true := by
  decide +kernel
def t186352 : CertTree := (.conflictDup 1 3 8 10)
theorem t186352_ok : checkTreeNode 11 72 13 [1,4,12,7,2,0,8,3,10,6] [] [] t186352 = true := by
  decide +kernel
def t186351 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186351_ok : checkTreeNode 11 72 13 [1,4,0,7,2,0,8,3,10,6] [12] [] t186351 = true := by
  decide +kernel
def t186350 : CertTree := (.advance 8 10 t209012)
theorem t186350_ok : checkTreeNode 11 72 13 [1,4,0,10,2,0,8,3,6,7] [] [] t186350 = true := by
  dsimp only [t186350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209012_ok]
  decide +kernel
def t186349 : CertTree := (.conflictDup 4 6 6 8)
theorem t186349_ok : checkTreeNode 11 72 13 [1,4,0,8,2,12,11,3,6,7] [] [] t186349 = true := by
  decide +kernel
def t186348 : CertTree := (.conflictDup 1 3 7 10)
theorem t186348_ok : checkTreeNode 11 72 13 [1,4,12,8,2,0,11,3,6,7] [] [] t186348 = true := by
  decide +kernel
def t186347 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186347_ok : checkTreeNode 11 72 13 [1,4,0,8,2,0,11,3,6,7] [12] [] t186347 = true := by
  decide +kernel
def t186346 : CertTree := (.conflictDup 4 6 8 10)
theorem t186346_ok : checkTreeNode 11 72 13 [1,4,0,11,2,12,7,3,6,8] [] [] t186346 = true := by
  decide +kernel
def t186345 : CertTree := (.conflictDup 0 3 7 10)
theorem t186345_ok : checkTreeNode 11 72 13 [1,4,12,11,2,0,7,3,6,8] [] [] t186345 = true := by
  decide +kernel
def t186344 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186344_ok : checkTreeNode 11 72 13 [1,4,0,11,2,0,7,3,6,8] [12] [] t186344 = true := by
  decide +kernel
def t186343 : CertTree := (.branch false t209009 [(2,t209010),(5,t209011)])
theorem t186343_ok : checkTreeNode 11 72 13 [1,4,0,10,2,0,6,3,8,7] [] [] t186343 = true := by
  dsimp only [t186343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209009_ok,t209010_ok,t209011_ok]
  decide +kernel
def t186342 : CertTree := (.conflictDup 5 7 7 10)
theorem t186342_ok : checkTreeNode 11 72 13 [1,4,0,11,2,12,6,3,7,8] [] [] t186342 = true := by
  decide +kernel
def t186341 : CertTree := (.conflictDup 1 3 6 9)
theorem t186341_ok : checkTreeNode 11 72 13 [1,4,12,11,2,0,6,3,7,8] [] [] t186341 = true := by
  decide +kernel
def t186340 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186340_ok : checkTreeNode 11 72 13 [1,4,0,11,2,0,6,3,7,8] [12] [] t186340 = true := by
  decide +kernel
def t155064 : CertTree := (.advance 1 3 t186359)
theorem t155064_ok : checkTreeNode 11 72 12 [1,4,8,0,2,9,7,3,0,6] [] [] t155064 = true := by
  dsimp only [t155064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186359_ok]
  decide +kernel
def t155063 : CertTree := (.advance 3 5 t186358)
theorem t155063_ok : checkTreeNode 11 72 12 [1,4,0,10,2,7,0,3,8,6] [] [] t155063 = true := by
  dsimp only [t155063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186358_ok]
  decide +kernel
def t155062 : CertTree := (.branch false t186355 [(2,t186356),(5,t186357)])
theorem t155062_ok : checkTreeNode 11 72 12 [1,4,0,7,2,0,10,3,8,6] [] [] t155062 = true := by
  dsimp only [t155062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186355_ok,t186356_ok,t186357_ok]
  decide +kernel
def t155061 : CertTree := (.advance 4 6 t186354)
theorem t155061_ok : checkTreeNode 11 72 12 [1,4,0,7,2,10,0,3,8,6] [] [] t155061 = true := by
  dsimp only [t155061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186354_ok]
  decide +kernel
def t155060 : CertTree := (.branch false t186351 [(2,t186352),(5,t186353)])
theorem t155060_ok : checkTreeNode 11 72 12 [1,4,0,7,2,0,8,3,10,6] [] [] t155060 = true := by
  dsimp only [t155060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186351_ok,t186352_ok,t186353_ok]
  decide +kernel
def t155059 : CertTree := (.advance 3 5 t186350)
theorem t155059_ok : checkTreeNode 11 72 12 [1,4,0,10,2,0,8,3,6,7] [] [] t155059 = true := by
  dsimp only [t155059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186350_ok]
  decide +kernel
def t155058 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t155058_ok : checkTreeNode 11 72 12 [1,4,0,0,2,8,11,3,6,7] [] [] t155058 = true := by
  decide +kernel
def t155057 : CertTree := (.conflictDup 3 5 8 10)
theorem t155057_ok : checkTreeNode 11 72 12 [1,4,0,11,2,8,0,3,6,7] [] [] t155057 = true := by
  decide +kernel
def t155056 : CertTree := (.conflictDup 0 3 7 10)
theorem t155056_ok : checkTreeNode 11 72 12 [1,4,11,0,2,8,0,3,6,7] [] [] t155056 = true := by
  decide +kernel
def t155055 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155055_ok : checkTreeNode 11 72 12 [1,4,0,0,2,8,0,3,6,7] [11] [] t155055 = true := by
  decide +kernel
def t155054 : CertTree := (.branch false t186347 [(2,t186348),(5,t186349)])
theorem t155054_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,11,3,6,7] [] [] t155054 = true := by
  dsimp only [t155054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186347_ok,t186348_ok,t186349_ok]
  decide +kernel
def t155053 : CertTree := (.conflictDup 4 6 8 10)
theorem t155053_ok : checkTreeNode 11 72 12 [1,4,0,8,2,11,0,3,6,7] [] [] t155053 = true := by
  decide +kernel
def t155052 : CertTree := (.conflictDup 0 3 7 10)
theorem t155052_ok : checkTreeNode 11 72 12 [1,4,11,8,2,0,0,3,6,7] [] [] t155052 = true := by
  decide +kernel
def t155051 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155051_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,0,3,6,7] [11] [] t155051 = true := by
  decide +kernel
def t155050 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155050_ok : checkTreeNode 11 72 12 [1,4,0,0,2,11,7,3,6,8] [] [] t155050 = true := by
  decide +kernel
def t155049 : CertTree := (.branch false t186344 [(2,t186345),(5,t186346)])
theorem t155049_ok : checkTreeNode 11 72 12 [1,4,0,11,2,0,7,3,6,8] [] [] t155049 = true := by
  dsimp only [t155049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186344_ok,t186345_ok,t186346_ok]
  decide +kernel
def t155048 : CertTree := (.conflictDup 0 3 6 9)
theorem t155048_ok : checkTreeNode 11 72 12 [1,4,11,0,2,0,7,3,6,8] [] [] t155048 = true := by
  decide +kernel
def t155047 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t155047_ok : checkTreeNode 11 72 12 [1,4,0,0,2,0,7,3,6,8] [11] [] t155047 = true := by
  decide +kernel
def t155046 : CertTree := (.advance 3 5 t186343)
theorem t155046_ok : checkTreeNode 11 72 12 [1,4,0,10,2,0,6,3,8,7] [] [] t155046 = true := by
  dsimp only [t155046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186343_ok]
  decide +kernel
def t155045 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155045_ok : checkTreeNode 11 72 12 [1,4,0,0,2,11,6,3,7,8] [] [] t155045 = true := by
  decide +kernel
def t155044 : CertTree := (.branch false t186340 [(2,t186341),(5,t186342)])
theorem t155044_ok : checkTreeNode 11 72 12 [1,4,0,11,2,0,6,3,7,8] [] [] t155044 = true := by
  dsimp only [t155044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186340_ok,t186341_ok,t186342_ok]
  decide +kernel
def t155043 : CertTree := (.conflictDup 1 3 8 10)
theorem t155043_ok : checkTreeNode 11 72 12 [1,4,11,0,2,0,6,3,7,8] [] [] t155043 = true := by
  decide +kernel
def t155042 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t155042_ok : checkTreeNode 11 72 12 [1,4,0,0,2,0,6,3,7,8] [11] [] t155042 = true := by
  decide +kernel
def t155041 : CertTree := (.conflictDup 4 7 7 10)
theorem t155041_ok : checkTreeNode 11 72 12 [1,4,10,0,2,6,11,3,9,7] [] [] t155041 = true := by
  decide +kernel
def t155040 : CertTree := (.conflictDup 3 6 7 10)
theorem t155040_ok : checkTreeNode 11 72 12 [1,4,10,11,2,6,0,3,9,7] [] [] t155040 = true := by
  decide +kernel
def t155039 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155039_ok : checkTreeNode 11 72 12 [1,4,10,0,2,6,0,3,9,7] [11] [] t155039 = true := by
  decide +kernel
def t155038 : CertTree := (.conflictDup 4 7 7 10)
theorem t155038_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,11,3,7,9] [] [] t155038 = true := by
  decide +kernel
def t155037 : CertTree := (.conflictDup 3 6 7 10)
theorem t155037_ok : checkTreeNode 11 72 12 [1,4,0,11,2,6,0,3,7,9] [] [] t155037 = true := by
  decide +kernel
def t155036 : CertTree := (.conflictDup 0 3 8 10)
theorem t155036_ok : checkTreeNode 11 72 12 [1,4,11,0,2,6,0,3,7,9] [] [] t155036 = true := by
  decide +kernel
def t155035 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155035_ok : checkTreeNode 11 72 12 [1,4,0,0,2,6,0,3,7,9] [11] [] t155035 = true := by
  decide +kernel
def t155034 : CertTree := (.conflictDup 3 6 7 10)
theorem t155034_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,10,3,9,7] [] [] t155034 = true := by
  decide +kernel
def t155033 : CertTree := (.conflictDup 0 3 8 10)
theorem t155033_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,10,3,9,7] [] [] t155033 = true := by
  decide +kernel
def t155032 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t155032_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,10,3,9,7] [11] [] t155032 = true := by
  decide +kernel
def t117492 : CertTree := (.advance 4 6 t155064)
theorem t117492_ok : checkTreeNode 11 72 11 [1,4,8,0,2,9,7,3,0,6] [] [] t117492 = true := by
  dsimp only [t117492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155064_ok]
  decide +kernel
def t117491 : CertTree := (.conflictDup 5 7 7 10)
theorem t117491_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,10,3,8,6] [] [] t117491 = true := by
  decide +kernel
def t117490 : CertTree := (.advance 7 9 t155063)
theorem t117490_ok : checkTreeNode 11 72 11 [1,4,0,10,2,7,0,3,8,6] [] [] t117490 = true := by
  dsimp only [t117490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155063_ok]
  decide +kernel
def t117489 : CertTree := (.conflictDup 1 3 8 10)
theorem t117489_ok : checkTreeNode 11 72 11 [1,4,10,0,2,7,0,3,8,6] [] [] t117489 = true := by
  decide +kernel
def t117488 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117488_ok : checkTreeNode 11 72 11 [1,4,0,0,2,7,0,3,8,6] [10] [] t117488 = true := by
  decide +kernel
def t117487 : CertTree := (.conflictDup 0 3 7 9)
theorem t117487_ok : checkTreeNode 11 72 11 [1,4,8,0,2,7,0,3,10,6] [] [] t117487 = true := by
  decide +kernel
def t117486 : CertTree := (.conflictDup 0 3 6 8)
theorem t117486_ok : checkTreeNode 11 72 11 [1,4,8,0,2,7,10,3,0,6] [] [] t117486 = true := by
  decide +kernel
def t117485 : CertTree := (.conflictDup 1 3 3 5)
theorem t117485_ok : checkTreeNode 11 72 11 [1,4,8,10,2,7,0,3,0,6] [] [] t117485 = true := by
  decide +kernel
def t117484 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117484_ok : checkTreeNode 11 72 11 [1,4,8,0,2,7,0,3,0,6] [10] [] t117484 = true := by
  decide +kernel
def t117483 : CertTree := (.advance 7 9 t155062)
theorem t117483_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,10,3,8,6] [] [] t117483 = true := by
  dsimp only [t117483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155062_ok]
  decide +kernel
def t117482 : CertTree := (.advance 7 9 t155061)
theorem t117482_ok : checkTreeNode 11 72 11 [1,4,0,7,2,10,0,3,8,6] [] [] t117482 = true := by
  dsimp only [t117482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155061_ok]
  decide +kernel
def t117481 : CertTree := (.conflictDup 1 3 8 10)
theorem t117481_ok : checkTreeNode 11 72 11 [1,4,10,7,2,0,0,3,8,6] [] [] t117481 = true := by
  decide +kernel
def t117480 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t117480_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,0,3,8,6] [10] [] t117480 = true := by
  decide +kernel
def t117479 : CertTree := (.advance 6 8 t155060)
theorem t117479_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,8,3,10,6] [] [] t117479 = true := by
  dsimp only [t117479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155060_ok]
  decide +kernel
def t117478 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t117478_ok : checkTreeNode 11 72 11 [1,4,0,7,2,10,8,3,0,6] [] [] t117478 = true := by
  decide +kernel
def t117477 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t117477_ok : checkTreeNode 11 72 11 [1,4,10,7,2,0,8,3,0,6] [] [] t117477 = true := by
  decide +kernel
def t117476 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t117476_ok : checkTreeNode 11 72 11 [1,4,0,7,2,0,8,3,0,6] [10] [] t117476 = true := by
  decide +kernel
def t117475 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t117475_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,8,3,6,7] [] [] t117475 = true := by
  decide +kernel
def t117474 : CertTree := (.advance 6 8 t155059)
theorem t117474_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,8,3,6,7] [] [] t117474 = true := by
  dsimp only [t117474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155059_ok]
  decide +kernel
def t117473 : CertTree := (.dual 4 [(1,p 0x3c63142908),(1,p 0x63182908)] [])
theorem t117473_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,8,3,6,7] [] [] t117473 = true := by
  decide +kernel
def t117472 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117472_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,8,3,6,7] [10] [] t117472 = true := by
  decide +kernel
def t117471 : CertTree := (.branch false t155055 [(2,t155056),(3,t155057),(6,t155058)])
theorem t117471_ok : checkTreeNode 11 72 11 [1,4,0,0,2,8,0,3,6,7] [] [] t117471 = true := by
  dsimp only [t117471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155055_ok,t155056_ok,t155057_ok,t155058_ok]
  decide +kernel
def t117470 : CertTree := (.branch false t155051 [(2,t155052),(5,t155053),(6,t155054)])
theorem t117470_ok : checkTreeNode 11 72 11 [1,4,0,8,2,0,0,3,6,7] [] [] t117470 = true := by
  dsimp only [t117470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155051_ok,t155052_ok,t155053_ok,t155054_ok]
  decide +kernel
def t117469 : CertTree := (.branch false t155047 [(2,t155048),(3,t155049),(5,t155050)])
theorem t117469_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,7,3,6,8] [] [] t117469 = true := by
  dsimp only [t117469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155047_ok,t155048_ok,t155049_ok,t155050_ok]
  decide +kernel
def t117468 : CertTree := (.conflictDup 4 7 7 10)
theorem t117468_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,6,3,8,7] [] [] t117468 = true := by
  decide +kernel
def t117467 : CertTree := (.advance 7 9 t155046)
theorem t117467_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,6,3,8,7] [] [] t117467 = true := by
  dsimp only [t117467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155046_ok]
  decide +kernel
def t117466 : CertTree := (.conflictDup 0 3 8 10)
theorem t117466_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,6,3,8,7] [] [] t117466 = true := by
  decide +kernel
def t117465 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117465_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,6,3,8,7] [10] [] t117465 = true := by
  decide +kernel
def t117464 : CertTree := (.conflictDup 0 3 7 9)
theorem t117464_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,6,3,10,7] [] [] t117464 = true := by
  decide +kernel
def t117463 : CertTree := (.conflictDup 1 3 4 6)
theorem t117463_ok : checkTreeNode 11 72 11 [1,4,8,0,2,10,6,3,0,7] [] [] t117463 = true := by
  decide +kernel
def t117462 : CertTree := (.conflictDup 1 3 3 5)
theorem t117462_ok : checkTreeNode 11 72 11 [1,4,8,10,2,0,6,3,0,7] [] [] t117462 = true := by
  decide +kernel
def t117461 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t117461_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,6,3,0,7] [10] [] t117461 = true := by
  decide +kernel
def t117460 : CertTree := (.branch false t155042 [(2,t155043),(3,t155044),(5,t155045)])
theorem t117460_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,6,3,7,8] [] [] t117460 = true := by
  dsimp only [t117460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155042_ok,t155043_ok,t155044_ok,t155045_ok]
  decide +kernel
def t117459 : CertTree := (.conflictDup 5 7 8 10)
theorem t117459_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,10,3,9,7] [] [] t117459 = true := by
  decide +kernel
def t117458 : CertTree := (.conflictDup 3 5 7 9)
theorem t117458_ok : checkTreeNode 11 72 11 [1,4,0,10,2,6,0,3,9,7] [] [] t117458 = true := by
  decide +kernel
def t117457 : CertTree := (.branch false t155039 [(3,t155040),(6,t155041)])
theorem t117457_ok : checkTreeNode 11 72 11 [1,4,10,0,2,6,0,3,9,7] [] [] t117457 = true := by
  dsimp only [t117457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155039_ok,t155040_ok,t155041_ok]
  decide +kernel
def t117456 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117456_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,0,3,9,7] [10] [] t117456 = true := by
  decide +kernel
def t117455 : CertTree := (.conflictDup 1 3 7 9)
theorem t117455_ok : checkTreeNode 11 72 11 [1,4,9,0,2,6,0,3,10,7] [] [] t117455 = true := by
  decide +kernel
def t117454 : CertTree := (.conflictDup 1 3 6 8)
theorem t117454_ok : checkTreeNode 11 72 11 [1,4,9,0,2,6,10,3,0,7] [] [] t117454 = true := by
  decide +kernel
def t117453 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8)] [])
theorem t117453_ok : checkTreeNode 11 72 11 [1,4,9,10,2,6,0,3,0,7] [] [] t117453 = true := by
  decide +kernel
def t117452 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117452_ok : checkTreeNode 11 72 11 [1,4,9,0,2,6,0,3,0,7] [10] [] t117452 = true := by
  decide +kernel
def t117451 : CertTree := (.branch false t155035 [(2,t155036),(3,t155037),(6,t155038)])
theorem t117451_ok : checkTreeNode 11 72 11 [1,4,0,0,2,6,0,3,7,9] [] [] t117451 = true := by
  dsimp only [t117451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155035_ok,t155036_ok,t155037_ok,t155038_ok]
  decide +kernel
def t117450 : CertTree := (.branch false t155032 [(2,t155033),(5,t155034)])
theorem t117450_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,10,3,9,7] [] [] t117450 = true := by
  dsimp only [t117450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155032_ok,t155033_ok,t155034_ok]
  decide +kernel
def t117449 : CertTree := (.conflictDup 4 6 7 9)
theorem t117449_ok : checkTreeNode 11 72 11 [1,4,0,6,2,10,0,3,9,7] [] [] t117449 = true := by
  decide +kernel
def t117448 : CertTree := (.conflictDup 2 4 8 10)
theorem t117448_ok : checkTreeNode 11 72 11 [1,4,10,6,2,0,0,3,9,7] [] [] t117448 = true := by
  decide +kernel
def t117447 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t117447_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,0,3,9,7] [10] [] t117447 = true := by
  decide +kernel
def t79023 : CertTree := (.conflictDup 4 6 6 8)
theorem t79023_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,8,3,7,6] [] [] t79023 = true := by
  decide +kernel
def t79022 : CertTree := (.conflictDup 3 5 6 8)
theorem t79022_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,8,3,7,6] [] [] t79022 = true := by
  decide +kernel
def t79021 : CertTree := (.conflictDup 1 3 8 10)
theorem t79021_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,8,3,7,6] [] [] t79021 = true := by
  decide +kernel
def t79020 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79020_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,8,3,7,6] [9] [] t79020 = true := by
  decide +kernel
def t79019 : CertTree := (.conflictDup 4 6 7 9)
theorem t79019_ok : checkTreeNode 11 72 10 [1,4,0,0,2,9,7,3,8,6] [] [] t79019 = true := by
  decide +kernel
def t79018 : CertTree := (.conflictDup 3 5 7 9)
theorem t79018_ok : checkTreeNode 11 72 10 [1,4,0,9,2,0,7,3,8,6] [] [] t79018 = true := by
  decide +kernel
def t79017 : CertTree := (.conflictDup 0 3 8 10)
theorem t79017_ok : checkTreeNode 11 72 10 [1,4,9,0,2,0,7,3,8,6] [] [] t79017 = true := by
  decide +kernel
def t79016 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79016_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,7,3,8,6] [9] [] t79016 = true := by
  decide +kernel
def t79015 : CertTree := (.conflictDup 1 3 7 9)
theorem t79015_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,7,3,9,6] [] [] t79015 = true := by
  decide +kernel
def t79014 : CertTree := (.advance 6 8 t117492)
theorem t79014_ok : checkTreeNode 11 72 10 [1,4,8,0,2,9,7,3,0,6] [] [] t79014 = true := by
  dsimp only [t79014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117492_ok]
  decide +kernel
def t79013 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t79013_ok : checkTreeNode 11 72 10 [1,4,8,9,2,0,7,3,0,6] [] [] t79013 = true := by
  decide +kernel
def t79012 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79012_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,7,3,0,6] [9] [] t79012 = true := by
  decide +kernel
def t79011 : CertTree := (.branch false t117488 [(2,t117489),(3,t117490),(6,t117491)])
theorem t79011_ok : checkTreeNode 11 72 10 [1,4,0,0,2,7,0,3,8,6] [] [] t79011 = true := by
  dsimp only [t79011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117488_ok,t117489_ok,t117490_ok,t117491_ok]
  decide +kernel
def t79010 : CertTree := (.branch false t117484 [(3,t117485),(6,t117486),(8,t117487)])
theorem t79010_ok : checkTreeNode 11 72 10 [1,4,8,0,2,7,0,3,0,6] [] [] t79010 = true := by
  dsimp only [t79010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117484_ok,t117485_ok,t117486_ok,t117487_ok]
  decide +kernel
def t79009 : CertTree := (.branch false t117480 [(2,t117481),(5,t117482),(6,t117483)])
theorem t79009_ok : checkTreeNode 11 72 10 [1,4,0,7,2,0,0,3,8,6] [] [] t79009 = true := by
  dsimp only [t79009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117480_ok,t117481_ok,t117482_ok,t117483_ok]
  decide +kernel
def t79008 : CertTree := (.branch false t117476 [(2,t117477),(5,t117478),(8,t117479)])
theorem t79008_ok : checkTreeNode 11 72 10 [1,4,0,7,2,0,8,3,0,6] [] [] t79008 = true := by
  dsimp only [t79008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117476_ok,t117477_ok,t117478_ok,t117479_ok]
  decide +kernel
def t79007 : CertTree := (.conflictDup 0 3 7 9)
theorem t79007_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,0,3,9,6] [] [] t79007 = true := by
  decide +kernel
def t79006 : CertTree := (.conflictDup 0 3 6 8)
theorem t79006_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,9,3,0,6] [] [] t79006 = true := by
  decide +kernel
def t79005 : CertTree := (.conflictDup 1 3 3 5)
theorem t79005_ok : checkTreeNode 11 72 10 [1,4,7,9,2,8,0,3,0,6] [] [] t79005 = true := by
  decide +kernel
def t79004 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t79004_ok : checkTreeNode 11 72 10 [1,4,7,0,2,8,0,3,0,6] [9] [] t79004 = true := by
  decide +kernel
def t79003 : CertTree := (.branch false t117472 [(2,t117473),(3,t117474),(5,t117475)])
theorem t79003_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,8,3,6,7] [] [] t79003 = true := by
  dsimp only [t79003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117472_ok,t117473_ok,t117474_ok,t117475_ok]
  decide +kernel
def t79002 : CertTree := (.advance 4 6 t117471)
theorem t79002_ok : checkTreeNode 11 72 10 [1,4,0,0,2,8,0,3,6,7] [] [] t79002 = true := by
  dsimp only [t79002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117471_ok]
  decide +kernel
def t79001 : CertTree := (.advance 3 5 t117470)
theorem t79001_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,0,3,6,7] [] [] t79001 = true := by
  dsimp only [t79001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117470_ok]
  decide +kernel
def t79000 : CertTree := (.advance 6 8 t117469)
theorem t79000_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,7,3,6,8] [] [] t79000 = true := by
  dsimp only [t79000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117469_ok]
  decide +kernel
def t78999 : CertTree := (.branch false t117465 [(2,t117466),(3,t117467),(5,t117468)])
theorem t78999_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,6,3,8,7] [] [] t78999 = true := by
  dsimp only [t78999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117465_ok,t117466_ok,t117467_ok,t117468_ok]
  decide +kernel
def t78998 : CertTree := (.branch false t117461 [(3,t117462),(5,t117463),(8,t117464)])
theorem t78998_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,6,3,0,7] [] [] t78998 = true := by
  dsimp only [t78998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117461_ok,t117462_ok,t117463_ok,t117464_ok]
  decide +kernel
def t78997 : CertTree := (.advance 7 9 t117460)
theorem t78997_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,6,3,7,8] [] [] t78997 = true := by
  dsimp only [t78997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117460_ok]
  decide +kernel
def t78996 : CertTree := (.branch false t117456 [(2,t117457),(3,t117458),(6,t117459)])
theorem t78996_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,3,9,7] [] [] t78996 = true := by
  dsimp only [t78996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117456_ok,t117457_ok,t117458_ok,t117459_ok]
  decide +kernel
def t78995 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t78995_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,9,3,0,7] [] [] t78995 = true := by
  decide +kernel
def t78994 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t78994_ok : checkTreeNode 11 72 10 [1,4,0,9,2,6,0,3,0,7] [] [] t78994 = true := by
  decide +kernel
def t78993 : CertTree := (.branch false t117452 [(3,t117453),(6,t117454),(8,t117455)])
theorem t78993_ok : checkTreeNode 11 72 10 [1,4,9,0,2,6,0,3,0,7] [] [] t78993 = true := by
  dsimp only [t78993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117452_ok,t117453_ok,t117454_ok,t117455_ok]
  decide +kernel
def t78992 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t78992_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,3,0,7] [9] [] t78992 = true := by
  decide +kernel
def t78991 : CertTree := (.advance 7 9 t117451)
theorem t78991_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,3,7,9] [] [] t78991 = true := by
  dsimp only [t78991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117451_ok]
  decide +kernel
def t78990 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t78990_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,9,3,7,0] [] [] t78990 = true := by
  decide +kernel
def t78989 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t78989_ok : checkTreeNode 11 72 10 [1,4,0,9,2,6,0,3,7,0] [] [] t78989 = true := by
  decide +kernel
def t78988 : CertTree := (.dual 10003 [(667,p 0xa94a48a520a92730939478c41862083102),(666,p 0x54a52488e73073942908)] [])
theorem t78988_ok : checkTreeNode 11 72 10 [1,4,9,0,2,6,0,3,7,0] [] [] t78988 = true := by
  decide +kernel
def t78987 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t78987_ok : checkTreeNode 11 72 10 [1,4,0,0,2,6,0,3,7,0] [9] [] t78987 = true := by
  decide +kernel
def t78986 : CertTree := (.branch false t117447 [(2,t117448),(5,t117449),(6,t117450)])
theorem t78986_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,3,9,7] [] [] t78986 = true := by
  dsimp only [t78986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117447_ok,t117448_ok,t117449_ok,t117450_ok]
  decide +kernel
def t78985 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t78985_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,9,3,0,7] [] [] t78985 = true := by
  decide +kernel
def t78984 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t78984_ok : checkTreeNode 11 72 10 [1,4,0,6,2,9,0,3,0,7] [] [] t78984 = true := by
  decide +kernel
def t78983 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t78983_ok : checkTreeNode 11 72 10 [1,4,9,6,2,0,0,3,0,7] [] [] t78983 = true := by
  decide +kernel
def t78982 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t78982_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,3,0,7] [9] [] t78982 = true := by
  decide +kernel
def t45610 : CertTree := (.branch false t79020 [(2,t79021),(3,t79022),(5,t79023)])
theorem t45610_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,8,3,7,6] [] [] t45610 = true := by
  dsimp only [t45610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79020_ok,t79021_ok,t79022_ok,t79023_ok]
  decide +kernel
def t45609 : CertTree := (.conflictDup 4 6 7 9)
theorem t45609_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,0,3,7,6] [] [] t45609 = true := by
  decide +kernel
def t45608 : CertTree := (.conflictDup 3 5 7 9)
theorem t45608_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,0,3,7,6] [] [] t45608 = true := by
  decide +kernel
def t45607 : CertTree := (.conflictDup 0 3 8 10)
theorem t45607_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,0,3,7,6] [] [] t45607 = true := by
  decide +kernel
def t45606 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t45606_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,0,3,7,6] [8] [] t45606 = true := by
  decide +kernel
def t45605 : CertTree := (.branch false t79016 [(2,t79017),(3,t79018),(5,t79019)])
theorem t45605_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,3,8,6] [] [] t45605 = true := by
  dsimp only [t45605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79016_ok,t79017_ok,t79018_ok,t79019_ok]
  decide +kernel
def t45604 : CertTree := (.conflictDup 4 6 6 8)
theorem t45604_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,7,3,0,6] [] [] t45604 = true := by
  decide +kernel
def t45603 : CertTree := (.conflictDup 3 5 6 8)
theorem t45603_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,7,3,0,6] [] [] t45603 = true := by
  decide +kernel
def t45602 : CertTree := (.branch false t79012 [(3,t79013),(5,t79014),(8,t79015)])
theorem t45602_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,7,3,0,6] [] [] t45602 = true := by
  dsimp only [t45602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79012_ok,t79013_ok,t79014_ok,t79015_ok]
  decide +kernel
def t45601 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t45601_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,3,0,6] [8] [] t45601 = true := by
  decide +kernel
def t45600 : CertTree := (.advance 4 6 t79011)
theorem t45600_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,0,3,8,6] [] [] t45600 = true := by
  dsimp only [t45600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79011_ok]
  decide +kernel
def t45599 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t45599_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,8,3,0,6] [] [] t45599 = true := by
  decide +kernel
def t45598 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t45598_ok : checkTreeNode 11 72 9 [1,4,0,8,2,7,0,3,0,6] [] [] t45598 = true := by
  decide +kernel
def t45597 : CertTree := (.advance 4 6 t79010)
theorem t45597_ok : checkTreeNode 11 72 9 [1,4,8,0,2,7,0,3,0,6] [] [] t45597 = true := by
  dsimp only [t45597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79010_ok]
  decide +kernel
def t45596 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t45596_ok : checkTreeNode 11 72 9 [1,4,0,0,2,7,0,3,0,6] [8] [] t45596 = true := by
  decide +kernel
def t45595 : CertTree := (.advance 3 5 t79009)
theorem t45595_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,0,3,8,6] [] [] t45595 = true := by
  dsimp only [t45595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79009_ok]
  decide +kernel
def t45594 : CertTree := (.advance 3 5 t79008)
theorem t45594_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,8,3,0,6] [] [] t45594 = true := by
  dsimp only [t45594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79008_ok]
  decide +kernel
def t45593 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t45593_ok : checkTreeNode 11 72 9 [1,4,0,7,2,8,0,3,0,6] [] [] t45593 = true := by
  decide +kernel
def t45592 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t45592_ok : checkTreeNode 11 72 9 [1,4,8,7,2,0,0,3,0,6] [] [] t45592 = true := by
  decide +kernel
def t45591 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t45591_ok : checkTreeNode 11 72 9 [1,4,0,7,2,0,0,3,0,6] [8] [] t45591 = true := by
  decide +kernel
def t45590 : CertTree := (.conflictDup 1 3 7 9)
theorem t45590_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,0,3,8,6] [] [] t45590 = true := by
  decide +kernel
def t45589 : CertTree := (.conflictDup 1 3 6 8)
theorem t45589_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,8,3,0,6] [] [] t45589 = true := by
  decide +kernel
def t45588 : CertTree := (.branch false t79004 [(3,t79005),(6,t79006),(8,t79007)])
theorem t45588_ok : checkTreeNode 11 72 9 [1,4,7,0,2,8,0,3,0,6] [] [] t45588 = true := by
  dsimp only [t45588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79004_ok,t79005_ok,t79006_ok,t79007_ok]
  decide +kernel
def t45587 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t45587_ok : checkTreeNode 11 72 9 [1,4,7,8,2,0,0,3,0,6] [] [] t45587 = true := by
  decide +kernel
def t45586 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45586_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,0,3,0,6] [8] [] t45586 = true := by
  decide +kernel
def t45585 : CertTree := (.advance 7 9 t79003)
theorem t45585_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,8,3,6,7] [] [] t45585 = true := by
  dsimp only [t45585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79003_ok]
  decide +kernel
def t45584 : CertTree := (.advance 7 9 t79002)
theorem t45584_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,0,3,6,7] [] [] t45584 = true := by
  dsimp only [t45584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79002_ok]
  decide +kernel
def t45583 : CertTree := (.advance 7 9 t79001)
theorem t45583_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,0,3,6,7] [] [] t45583 = true := by
  dsimp only [t45583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79001_ok]
  decide +kernel
def t45582 : CertTree := (.conflictDup 0 3 8 10)
theorem t45582_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,0,3,6,7] [] [] t45582 = true := by
  decide +kernel
def t45581 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t45581_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,0,3,6,7] [8] [] t45581 = true := by
  decide +kernel
def t45580 : CertTree := (.advance 7 9 t79000)
theorem t45580_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,3,6,8] [] [] t45580 = true := by
  dsimp only [t45580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79000_ok]
  decide +kernel
def t45579 : CertTree := (.conflictDup 4 6 6 8)
theorem t45579_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,7,3,6,0] [] [] t45579 = true := by
  decide +kernel
def t45578 : CertTree := (.conflictDup 3 5 6 8)
theorem t45578_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,7,3,6,0] [] [] t45578 = true := by
  decide +kernel
def t45577 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45577_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,7,3,6,0] [] [] t45577 = true := by
  decide +kernel
def t45576 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45576_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,3,6,0] [8] [] t45576 = true := by
  decide +kernel
def t45575 : CertTree := (.advance 6 8 t78999)
theorem t45575_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,3,8,7] [] [] t45575 = true := by
  dsimp only [t45575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78999_ok]
  decide +kernel
def t45574 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t45574_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,6,3,0,7] [] [] t45574 = true := by
  decide +kernel
def t45573 : CertTree := (.dual 9999 [(370,p 0x54a4a0524e4c931441882c518828c2),(741,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t45573_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,6,3,0,7] [] [] t45573 = true := by
  decide +kernel
def t45572 : CertTree := (.advance 6 8 t78998)
theorem t45572_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,6,3,0,7] [] [] t45572 = true := by
  dsimp only [t45572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78998_ok]
  decide +kernel
def t45571 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t45571_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,3,0,7] [8] [] t45571 = true := by
  decide +kernel
def t45570 : CertTree := (.advance 6 8 t78997)
theorem t45570_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,3,7,8] [] [] t45570 = true := by
  dsimp only [t45570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78997_ok]
  decide +kernel
def t45569 : CertTree := (.conflictDup 4 6 7 9)
theorem t45569_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,6,3,7,0] [] [] t45569 = true := by
  decide +kernel
def t45568 : CertTree := (.conflictDup 3 5 7 9)
theorem t45568_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,6,3,7,0] [] [] t45568 = true := by
  decide +kernel
def t45567 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45567_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,6,3,7,0] [] [] t45567 = true := by
  decide +kernel
def t45566 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45566_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,6,3,7,0] [8] [] t45566 = true := by
  decide +kernel
def t45565 : CertTree := (.branch false t78992 [(2,t78993),(3,t78994),(6,t78995),(8,t78996)])
theorem t45565_ok : checkTreeNode 11 72 9 [1,4,0,0,2,6,0,3,0,7] [] [] t45565 = true := by
  dsimp only [t45565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78992_ok,t78993_ok,t78994_ok,t78995_ok,t78996_ok]
  decide +kernel
def t45564 : CertTree := (.branch false t78987 [(2,t78988),(3,t78989),(6,t78990),(9,t78991)])
theorem t45564_ok : checkTreeNode 11 72 9 [1,4,0,0,2,6,0,3,7,0] [] [] t45564 = true := by
  dsimp only [t45564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78987_ok,t78988_ok,t78989_ok,t78990_ok,t78991_ok]
  decide +kernel
def t45563 : CertTree := (.branch false t78982 [(2,t78983),(5,t78984),(6,t78985),(8,t78986)])
theorem t45563_ok : checkTreeNode 11 72 9 [1,4,0,6,2,0,0,3,0,7] [] [] t45563 = true := by
  dsimp only [t45563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78982_ok,t78983_ok,t78984_ok,t78985_ok,t78986_ok]
  decide +kernel
def t45562 : CertTree := (.conflictDup 0 3 7 9)
theorem t45562_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,0,3,8,7] [] [] t45562 = true := by
  decide +kernel
def t45561 : CertTree := (.conflictDup 0 3 6 8)
theorem t45561_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,8,3,0,7] [] [] t45561 = true := by
  decide +kernel
def t45560 : CertTree := (.conflictDup 1 3 4 6)
theorem t45560_ok : checkTreeNode 11 72 9 [1,4,6,0,2,8,0,3,0,7] [] [] t45560 = true := by
  decide +kernel
def t45559 : CertTree := (.conflictDup 1 3 3 5)
theorem t45559_ok : checkTreeNode 11 72 9 [1,4,6,8,2,0,0,3,0,7] [] [] t45559 = true := by
  decide +kernel
def t45558 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45558_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,0,3,0,7] [8] [] t45558 = true := by
  decide +kernel
def t22529 : CertTree := (.branch false t45606 [(2,t45607),(3,t45608),(5,t45609),(6,t45610)])
theorem t22529_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,3,7,6] [] [] t22529 = true := by
  dsimp only [t22529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45606_ok,t45607_ok,t45608_ok,t45609_ok,t45610_ok]
  decide +kernel
def t22528 : CertTree := (.branch false t45601 [(2,t45602),(3,t45603),(5,t45604),(8,t45605)])
theorem t22528_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,7,3,0,6] [] [] t22528 = true := by
  dsimp only [t22528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45601_ok,t45602_ok,t45603_ok,t45604_ok,t45605_ok]
  decide +kernel
def t22527 : CertTree := (.branch false t45596 [(2,t45597),(3,t45598),(6,t45599),(8,t45600)])
theorem t22527_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,0,3,0,6] [] [] t22527 = true := by
  dsimp only [t22527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45596_ok,t45597_ok,t45598_ok,t45599_ok,t45600_ok]
  decide +kernel
def t22526 : CertTree := (.branch false t45591 [(2,t45592),(5,t45593),(6,t45594),(8,t45595)])
theorem t22526_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,0,3,0,6] [] [] t22526 = true := by
  dsimp only [t22526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45591_ok,t45592_ok,t45593_ok,t45594_ok,t45595_ok]
  decide +kernel
def t22525 : CertTree := (.branch false t45586 [(3,t45587),(5,t45588),(6,t45589),(8,t45590)])
theorem t22525_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,0,3,0,6] [] [] t22525 = true := by
  dsimp only [t22525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45586_ok,t45587_ok,t45588_ok,t45589_ok,t45590_ok]
  decide +kernel
def t22524 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t22524_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,3,0,6] [7] [] t22524 = true := by
  decide +kernel
def t22523 : CertTree := (.branch false t45581 [(2,t45582),(3,t45583),(5,t45584),(6,t45585)])
theorem t22523_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,3,6,7] [] [] t22523 = true := by
  dsimp only [t22523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45581_ok,t45582_ok,t45583_ok,t45584_ok,t45585_ok]
  decide +kernel
def t22522 : CertTree := (.branch false t45576 [(2,t45577),(3,t45578),(5,t45579),(9,t45580)])
theorem t22522_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,7,3,6,0] [] [] t22522 = true := by
  dsimp only [t22522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45576_ok,t45577_ok,t45578_ok,t45579_ok,t45580_ok]
  decide +kernel
def t22521 : CertTree := (.conflictDup 4 6 7 9)
theorem t22521_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,0,3,6,0] [] [] t22521 = true := by
  decide +kernel
def t22520 : CertTree := (.conflictDup 3 5 7 9)
theorem t22520_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,0,3,6,0] [] [] t22520 = true := by
  decide +kernel
def t22519 : CertTree := (.dual 2 [(1,p 0xa94a4913463142908)] [])
theorem t22519_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,0,3,6,0] [] [] t22519 = true := by
  decide +kernel
def t22518 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t22518_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,3,6,0] [7] [] t22518 = true := by
  decide +kernel
def t22517 : CertTree := (.branch false t45571 [(2,t45572),(3,t45573),(5,t45574),(8,t45575)])
theorem t22517_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,3,0,7] [] [] t22517 = true := by
  dsimp only [t22517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45571_ok,t45572_ok,t45573_ok,t45574_ok,t45575_ok]
  decide +kernel
def t22516 : CertTree := (.branch false t45566 [(2,t45567),(3,t45568),(5,t45569),(9,t45570)])
theorem t22516_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,3,7,0] [] [] t22516 = true := by
  dsimp only [t22516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45566_ok,t45567_ok,t45568_ok,t45569_ok,t45570_ok]
  decide +kernel
def t22515 : CertTree := (.conflictDup 4 6 6 8)
theorem t22515_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,6,3,0,0] [] [] t22515 = true := by
  decide +kernel
def t22514 : CertTree := (.conflictDup 3 5 6 8)
theorem t22514_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,6,3,0,0] [] [] t22514 = true := by
  decide +kernel
def t22513 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831468a41852082902),(1,p 0x5494a4318c)] [])
theorem t22513_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,6,3,0,0] [] [] t22513 = true := by
  decide +kernel
def t22512 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t22512_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,6,3,0,0] [7] [] t22512 = true := by
  decide +kernel
def t22511 : CertTree := (.advance 4 6 t45565)
theorem t22511_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,3,0,7] [] [] t22511 = true := by
  dsimp only [t22511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45565_ok]
  decide +kernel
def t22510 : CertTree := (.advance 4 6 t45564)
theorem t22510_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,3,7,0] [] [] t22510 = true := by
  dsimp only [t22510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45564_ok]
  decide +kernel
def t22509 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t22509_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,7,3,0,0] [] [] t22509 = true := by
  decide +kernel
def t22508 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t22508_ok : checkTreeNode 11 72 8 [1,4,0,7,2,6,0,3,0,0] [] [] t22508 = true := by
  decide +kernel
def t22507 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839468c41862083102),(2500,p 0x5494a439ce),(1667,p 0x2a4a52)] [])
theorem t22507_ok : checkTreeNode 11 72 8 [1,4,7,0,2,6,0,3,0,0] [] [] t22507 = true := by
  decide +kernel
def t22506 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t22506_ok : checkTreeNode 11 72 8 [1,4,0,0,2,6,0,3,0,0] [7] [] t22506 = true := by
  decide +kernel
def t22505 : CertTree := (.advance 3 5 t45563)
theorem t22505_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,3,0,7] [] [] t22505 = true := by
  dsimp only [t22505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45563_ok]
  decide +kernel
def t22504 : CertTree := (.dual 10000 [(282,p 0x15294914a4154c8314418834618830c2),(565,p 0x15294914a4154c831441882c518828c2),(170,p 0x15294914a4133c631431882c518828c2),(6102,p 0x5294)] [])
theorem t22504_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,3,7,0] [] [] t22504 = true := by
  decide +kernel
def t22503 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t22503_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,7,3,0,0] [] [] t22503 = true := by
  decide +kernel
def t22502 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t22502_ok : checkTreeNode 11 72 8 [1,4,0,6,2,7,0,3,0,0] [] [] t22502 = true := by
  decide +kernel
def t22501 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t22501_ok : checkTreeNode 11 72 8 [1,4,7,6,2,0,0,3,0,0] [] [] t22501 = true := by
  decide +kernel
def t22500 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t22500_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,3,0,0] [7] [] t22500 = true := by
  decide +kernel
def t22499 : CertTree := (.branch false t45558 [(3,t45559),(5,t45560),(6,t45561),(8,t45562)])
theorem t22499_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,3,0,7] [] [] t22499 = true := by
  dsimp only [t22499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45558_ok,t45559_ok,t45560_ok,t45561_ok,t45562_ok]
  decide +kernel
def t22498 : CertTree := (.conflictDup 1 3 7 9)
theorem t22498_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,3,7,0] [] [] t22498 = true := by
  decide +kernel
def t22497 : CertTree := (.conflictDup 1 3 6 8)
theorem t22497_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,7,3,0,0] [] [] t22497 = true := by
  decide +kernel
def t22496 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839468c41862083102),(2500,p 0x5494a439ce),(1667,p 0x2a4a52)] [])
theorem t22496_ok : checkTreeNode 11 72 8 [1,4,6,0,2,7,0,3,0,0] [] [] t22496 = true := by
  decide +kernel
def t22495 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t22495_ok : checkTreeNode 11 72 8 [1,4,6,7,2,0,0,3,0,0] [] [] t22495 = true := by
  decide +kernel
def t22494 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t22494_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,3,0,0] [7] [] t22494 = true := by
  decide +kernel
def t8608 : CertTree := (.branch false t22524 [(2,t22525),(3,t22526),(5,t22527),(6,t22528),(8,t22529)])
theorem t8608_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,3,0,6] [] [] t8608 = true := by
  dsimp only [t8608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22524_ok,t22525_ok,t22526_ok,t22527_ok,t22528_ok,t22529_ok]
  decide +kernel
def t8607 : CertTree := (.branch false t22518 [(2,t22519),(3,t22520),(5,t22521),(6,t22522),(9,t22523)])
theorem t8607_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,3,6,0] [] [] t8607 = true := by
  dsimp only [t8607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22518_ok,t22519_ok,t22520_ok,t22521_ok,t22522_ok,t22523_ok]
  decide +kernel
def t8606 : CertTree := (.branch false t22512 [(2,t22513),(3,t22514),(5,t22515),(8,t22516),(9,t22517)])
theorem t8606_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,6,3,0,0] [] [] t8606 = true := by
  dsimp only [t8606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22512_ok,t22513_ok,t22514_ok,t22515_ok,t22516_ok,t22517_ok]
  decide +kernel
def t8605 : CertTree := (.branch false t22506 [(2,t22507),(3,t22508),(6,t22509),(8,t22510),(9,t22511)])
theorem t8605_ok : checkTreeNode 11 72 7 [1,4,0,0,2,6,0,3,0,0] [] [] t8605 = true := by
  dsimp only [t8605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22506_ok,t22507_ok,t22508_ok,t22509_ok,t22510_ok,t22511_ok]
  decide +kernel
def t8604 : CertTree := (.branch false t22500 [(2,t22501),(5,t22502),(6,t22503),(8,t22504),(9,t22505)])
theorem t8604_ok : checkTreeNode 11 72 7 [1,4,0,6,2,0,0,3,0,0] [] [] t8604 = true := by
  dsimp only [t8604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22500_ok,t22501_ok,t22502_ok,t22503_ok,t22504_ok,t22505_ok]
  decide +kernel
def t8603 : CertTree := (.branch false t22494 [(3,t22495),(5,t22496),(6,t22497),(8,t22498),(9,t22499)])
theorem t8603_ok : checkTreeNode 11 72 7 [1,4,6,0,2,0,0,3,0,0] [] [] t8603 = true := by
  dsimp only [t8603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22494_ok,t22495_ok,t22496_ok,t22497_ok,t22498_ok,t22499_ok]
  decide +kernel
def t8602 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t8602_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,3,0,0] [6] [] t8602 = true := by
  decide +kernel
def t2555 : CertTree := (.branch false t8602 [(2,t8603),(3,t8604),(5,t8605),(6,t8606),(8,t8607),(9,t8608)])
theorem t2555_ok : checkTreeNode 11 72 6 [1,4,0,0,2,0,0,3,0,0] [] [] t2555 = true := by
  dsimp only [t2555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8602_ok,t8603_ok,t8604_ok,t8605_ok,t8606_ok,t8607_ok,t8608_ok]
  decide +kernel
def t539 : CertTree := (.advance 0 2 t2555)
theorem t539_ok : checkTreeNode 11 72 5 [1,4,0,0,2,0,0,3,0,0] [] [] t539 = true := by
  dsimp only [t539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2555_ok]
  decide +kernel
def t538 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e6962882),(2,p 0xaaa52505511cc51a5922082),(2,p 0xaaa52503cf18c51638e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t538_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,0,3,0,0] [4] [] t538 = true := by
  decide +kernel
end Pure11L72
