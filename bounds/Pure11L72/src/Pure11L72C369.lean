import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230315 : CertTree := (.conflictDup 4 6 6 10)
theorem t230315_ok : checkTreeNode 11 72 18 [4,5,14,11,1,17,3,7,6,2] [] [] t230315 = true := by
  decide +kernel
def t230314 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t230314_ok : checkTreeNode 11 72 18 [4,5,14,11,1,0,3,7,6,2] [17] [] t230314 = true := by
  decide +kernel
def t230313 : CertTree := (.conflictDup 2 4 6 9)
theorem t230313_ok : checkTreeNode 11 72 18 [4,5,7,17,1,10,3,15,6,2] [] [] t230313 = true := by
  decide +kernel
def t230312 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t230312_ok : checkTreeNode 11 72 18 [4,5,7,0,1,10,3,15,6,2] [17] [] t230312 = true := by
  decide +kernel
def t229818 : CertTree := (.branch false t230314 [(5,t230315)])
theorem t229818_ok : checkTreeNode 11 72 17 [4,5,14,11,1,0,3,7,6,2] [] [] t229818 = true := by
  dsimp only [t229818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230314_ok,t230315_ok]
  decide +kernel
def t229817 : CertTree := (.branch false t230312 [(3,t230313)])
theorem t229817_ok : checkTreeNode 11 72 17 [4,5,7,0,1,10,3,15,6,2] [] [] t229817 = true := by
  dsimp only [t229817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230312_ok,t230313_ok]
  decide +kernel
def t228438 : CertTree := (.advance 6 9 t229818)
theorem t228438_ok : checkTreeNode 11 72 16 [4,5,14,11,1,0,3,7,6,2] [] [] t228438 = true := by
  dsimp only [t228438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229818_ok]
  decide +kernel
def t228437 : CertTree := (.advance 0 3 t229817)
theorem t228437_ok : checkTreeNode 11 72 16 [4,5,7,0,1,10,3,15,6,2] [] [] t228437 = true := by
  dsimp only [t228437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229817_ok]
  decide +kernel
def t228436 : CertTree := (.conflictDup 0 3 3 5)
theorem t228436_ok : checkTreeNode 11 72 16 [4,5,7,15,1,10,3,0,6,2] [] [] t228436 = true := by
  decide +kernel
def t228435 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t228435_ok : checkTreeNode 11 72 16 [4,5,7,0,1,10,3,0,6,2] [15] [] t228435 = true := by
  decide +kernel
def t225745 : CertTree := (.conflictDup 1 3 7 9)
theorem t225745_ok : checkTreeNode 11 72 15 [4,6,13,0,1,8,3,14,5,2] [] [] t225745 = true := by
  decide +kernel
def t225744 : CertTree := (.conflictDup 0 3 3 6)
theorem t225744_ok : checkTreeNode 11 72 15 [4,6,13,14,1,8,3,0,5,2] [] [] t225744 = true := by
  decide +kernel
def t225743 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225743_ok : checkTreeNode 11 72 15 [4,6,13,0,1,8,3,0,5,2] [14] [] t225743 = true := by
  decide +kernel
def t225742 : CertTree := (.conflictDup 4 6 7 10)
theorem t225742_ok : checkTreeNode 11 72 15 [4,5,0,11,1,14,3,7,6,2] [] [] t225742 = true := by
  decide +kernel
def t225741 : CertTree := (.advance 7 10 t228438)
theorem t225741_ok : checkTreeNode 11 72 15 [4,5,14,11,1,0,3,7,6,2] [] [] t225741 = true := by
  dsimp only [t225741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228438_ok]
  decide +kernel
def t225740 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225740_ok : checkTreeNode 11 72 15 [4,5,0,11,1,0,3,7,6,2] [14] [] t225740 = true := by
  decide +kernel
def t225739 : CertTree := (.branch false t228435 [(3,t228436),(7,t228437)])
theorem t225739_ok : checkTreeNode 11 72 15 [4,5,7,0,1,10,3,0,6,2] [] [] t225739 = true := by
  dsimp only [t225739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228435_ok,t228436_ok,t228437_ok]
  decide +kernel
def t220182 : CertTree := (.conflictDup 0 3 7 10)
theorem t220182_ok : checkTreeNode 11 72 14 [4,10,6,0,1,8,3,13,5,2] [] [] t220182 = true := by
  decide +kernel
def t220181 : CertTree := (.conflictDup 0 2 3 5)
theorem t220181_ok : checkTreeNode 11 72 14 [4,10,6,13,1,8,3,0,5,2] [] [] t220181 = true := by
  decide +kernel
def t220180 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t220180_ok : checkTreeNode 11 72 14 [4,10,6,0,1,8,3,0,5,2] [13] [] t220180 = true := by
  decide +kernel
def t220179 : CertTree := (.dual 2 [(1,p 0x1618c6)] [])
theorem t220179_ok : checkTreeNode 11 72 14 [4,6,0,0,1,8,3,13,5,2] [] [] t220179 = true := by
  decide +kernel
def t220178 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t220178_ok : checkTreeNode 11 72 14 [4,6,0,13,1,8,3,0,5,2] [] [] t220178 = true := by
  decide +kernel
def t220177 : CertTree := (.branch false t225743 [(3,t225744),(7,t225745)])
theorem t220177_ok : checkTreeNode 11 72 14 [4,6,13,0,1,8,3,0,5,2] [] [] t220177 = true := by
  dsimp only [t220177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225743_ok,t225744_ok,t225745_ok]
  decide +kernel
def t220176 : CertTree := (.dual 2 [(1,p 0x1618c6)] [])
theorem t220176_ok : checkTreeNode 11 72 14 [4,6,0,0,1,8,3,0,5,2] [13] [] t220176 = true := by
  decide +kernel
def t220175 : CertTree := (.conflictDup 3 6 7 10)
theorem t220175_ok : checkTreeNode 11 72 14 [4,6,0,8,1,11,3,13,5,2] [] [] t220175 = true := by
  decide +kernel
def t220174 : CertTree := (.conflictDup 0 3 3 7)
theorem t220174_ok : checkTreeNode 11 72 14 [4,6,13,8,1,11,3,0,5,2] [] [] t220174 = true := by
  decide +kernel
def t220173 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220173_ok : checkTreeNode 11 72 14 [4,6,0,8,1,11,3,0,5,2] [13] [] t220173 = true := by
  decide +kernel
def t220172 : CertTree := (.conflictDup 3 6 7 10)
theorem t220172_ok : checkTreeNode 11 72 14 [4,7,0,5,1,13,3,9,8,2] [] [] t220172 = true := by
  decide +kernel
def t220171 : CertTree := (.conflictDup 2 5 7 10)
theorem t220171_ok : checkTreeNode 11 72 14 [4,7,13,5,1,0,3,9,8,2] [] [] t220171 = true := by
  decide +kernel
def t220170 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220170_ok : checkTreeNode 11 72 14 [4,7,0,5,1,0,3,9,8,2] [13] [] t220170 = true := by
  decide +kernel
def t220169 : CertTree := (.branch false t225740 [(2,t225741),(5,t225742)])
theorem t220169_ok : checkTreeNode 11 72 14 [4,5,0,11,1,0,3,7,6,2] [] [] t220169 = true := by
  dsimp only [t220169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225740_ok,t225741_ok,t225742_ok]
  decide +kernel
def t220168 : CertTree := (.advance 4 7 t225739)
theorem t220168_ok : checkTreeNode 11 72 14 [4,5,7,0,1,10,3,0,6,2] [] [] t220168 = true := by
  dsimp only [t220168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225739_ok]
  decide +kernel
def t220167 : CertTree := (.conflictDup 3 7 7 9)
theorem t220167_ok : checkTreeNode 11 72 14 [4,5,0,6,1,11,3,13,8,2] [] [] t220167 = true := by
  decide +kernel
def t220166 : CertTree := (.conflictDup 1 3 3 6)
theorem t220166_ok : checkTreeNode 11 72 14 [4,5,13,6,1,11,3,0,8,2] [] [] t220166 = true := by
  decide +kernel
def t220165 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220165_ok : checkTreeNode 11 72 14 [4,5,0,6,1,11,3,0,8,2] [13] [] t220165 = true := by
  decide +kernel
def t220164 : CertTree := (.conflictDup 3 6 7 10)
theorem t220164_ok : checkTreeNode 11 72 14 [4,5,0,6,1,13,3,8,10,2] [] [] t220164 = true := by
  decide +kernel
def t220163 : CertTree := (.conflictDup 2 5 7 10)
theorem t220163_ok : checkTreeNode 11 72 14 [4,5,13,6,1,0,3,8,10,2] [] [] t220163 = true := by
  decide +kernel
def t220162 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t220162_ok : checkTreeNode 11 72 14 [4,5,0,6,1,0,3,8,10,2] [13] [] t220162 = true := by
  decide +kernel
def t207373 : CertTree := (.branch false t220180 [(3,t220181),(7,t220182)])
theorem t207373_ok : checkTreeNode 11 72 13 [4,10,6,0,1,8,3,0,5,2] [] [] t207373 = true := by
  dsimp only [t207373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220180_ok,t220181_ok,t220182_ok]
  decide +kernel
def t207372 : CertTree := (.branch false t220176 [(2,t220177),(3,t220178),(7,t220179)])
theorem t207372_ok : checkTreeNode 11 72 13 [4,6,0,0,1,8,3,0,5,2] [] [] t207372 = true := by
  dsimp only [t207372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220176_ok,t220177_ok,t220178_ok,t220179_ok]
  decide +kernel
def t207371 : CertTree := (.conflictDup 4 7 7 9)
theorem t207371_ok : checkTreeNode 11 72 13 [4,6,0,8,1,12,3,11,5,2] [] [] t207371 = true := by
  decide +kernel
def t207370 : CertTree := (.conflictDup 1 3 7 10)
theorem t207370_ok : checkTreeNode 11 72 13 [4,6,12,8,1,0,3,11,5,2] [] [] t207370 = true := by
  decide +kernel
def t207369 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t207369_ok : checkTreeNode 11 72 13 [4,6,0,8,1,0,3,11,5,2] [12] [] t207369 = true := by
  decide +kernel
def t207368 : CertTree := (.branch false t220173 [(2,t220174),(7,t220175)])
theorem t207368_ok : checkTreeNode 11 72 13 [4,6,0,8,1,11,3,0,5,2] [] [] t207368 = true := by
  dsimp only [t207368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220173_ok,t220174_ok,t220175_ok]
  decide +kernel
def t207367 : CertTree := (.conflictDup 2 4 7 10)
theorem t207367_ok : checkTreeNode 11 72 13 [4,6,11,8,1,0,3,12,5,2] [] [] t207367 = true := by
  decide +kernel
def t207366 : CertTree := (.conflictDup 0 3 3 6)
theorem t207366_ok : checkTreeNode 11 72 13 [4,6,11,8,1,12,3,0,5,2] [] [] t207366 = true := by
  decide +kernel
def t207365 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t207365_ok : checkTreeNode 11 72 13 [4,6,11,8,1,0,3,0,5,2] [12] [] t207365 = true := by
  decide +kernel
def t207364 : CertTree := (.conflictDup 5 7 7 9)
theorem t207364_ok : checkTreeNode 11 72 13 [4,10,0,5,1,12,3,8,7,2] [] [] t207364 = true := by
  decide +kernel
def t207363 : CertTree := (.conflictDup 2 4 7 10)
theorem t207363_ok : checkTreeNode 11 72 13 [4,10,12,5,1,0,3,8,7,2] [] [] t207363 = true := by
  decide +kernel
def t207362 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207362_ok : checkTreeNode 11 72 13 [4,10,0,5,1,0,3,8,7,2] [12] [] t207362 = true := by
  decide +kernel
def t207361 : CertTree := (.branch false t220170 [(2,t220171),(5,t220172)])
theorem t207361_ok : checkTreeNode 11 72 13 [4,7,0,5,1,0,3,9,8,2] [] [] t207361 = true := by
  dsimp only [t207361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220170_ok,t220171_ok,t220172_ok]
  decide +kernel
def t207360 : CertTree := (.advance 7 9 t220169)
theorem t207360_ok : checkTreeNode 11 72 13 [4,5,0,11,1,0,3,7,6,2] [] [] t207360 = true := by
  dsimp only [t207360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220169_ok]
  decide +kernel
def t207359 : CertTree := (.advance 5 7 t220168)
theorem t207359_ok : checkTreeNode 11 72 13 [4,5,7,0,1,10,3,0,6,2] [] [] t207359 = true := by
  dsimp only [t207359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220168_ok]
  decide +kernel
def t207358 : CertTree := (.conflictDup 3 6 7 9)
theorem t207358_ok : checkTreeNode 11 72 13 [4,5,0,6,1,12,3,11,8,2] [] [] t207358 = true := by
  decide +kernel
def t207357 : CertTree := (.conflictDup 0 3 7 10)
theorem t207357_ok : checkTreeNode 11 72 13 [4,5,12,6,1,0,3,11,8,2] [] [] t207357 = true := by
  decide +kernel
def t207356 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t207356_ok : checkTreeNode 11 72 13 [4,5,0,6,1,0,3,11,8,2] [12] [] t207356 = true := by
  decide +kernel
def t207355 : CertTree := (.branch false t220165 [(2,t220166),(7,t220167)])
theorem t207355_ok : checkTreeNode 11 72 13 [4,5,0,6,1,11,3,0,8,2] [] [] t207355 = true := by
  dsimp only [t207355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220165_ok,t220166_ok,t220167_ok]
  decide +kernel
def t207354 : CertTree := (.branch false t220162 [(2,t220163),(5,t220164)])
theorem t207354_ok : checkTreeNode 11 72 13 [4,5,0,6,1,0,3,8,10,2] [] [] t207354 = true := by
  dsimp only [t207354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220162_ok,t220163_ok,t220164_ok]
  decide +kernel
def t182926 : CertTree := (.advance 4 7 t207373)
theorem t182926_ok : checkTreeNode 11 72 12 [4,10,6,0,1,8,3,0,5,2] [] [] t182926 = true := by
  dsimp only [t182926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207373_ok]
  decide +kernel
def t182925 : CertTree := (.advance 4 7 t207372)
theorem t182925_ok : checkTreeNode 11 72 12 [4,6,0,0,1,8,3,0,5,2] [] [] t182925 = true := by
  dsimp only [t182925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207372_ok]
  decide +kernel
def t182924 : CertTree := (.branch false t207369 [(2,t207370),(5,t207371)])
theorem t182924_ok : checkTreeNode 11 72 12 [4,6,0,8,1,0,3,11,5,2] [] [] t182924 = true := by
  dsimp only [t182924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207369_ok,t207370_ok,t207371_ok]
  decide +kernel
def t182923 : CertTree := (.advance 4 6 t207368)
theorem t182923_ok : checkTreeNode 11 72 12 [4,6,0,8,1,11,3,0,5,2] [] [] t182923 = true := by
  dsimp only [t182923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207368_ok]
  decide +kernel
def t182922 : CertTree := (.branch false t207365 [(5,t207366),(7,t207367)])
theorem t182922_ok : checkTreeNode 11 72 12 [4,6,11,8,1,0,3,0,5,2] [] [] t182922 = true := by
  dsimp only [t182922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207365_ok,t207366_ok,t207367_ok]
  decide +kernel
def t182921 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182921_ok : checkTreeNode 11 72 12 [4,6,0,8,1,0,3,0,5,2] [11] [] t182921 = true := by
  decide +kernel
def t182920 : CertTree := (.branch false t207362 [(2,t207363),(5,t207364)])
theorem t182920_ok : checkTreeNode 11 72 12 [4,10,0,5,1,0,3,8,7,2] [] [] t182920 = true := by
  dsimp only [t182920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207362_ok,t207363_ok,t207364_ok]
  decide +kernel
def t182919 : CertTree := (.conflictDup 3 6 7 9)
theorem t182919_ok : checkTreeNode 11 72 12 [4,8,0,5,1,11,3,10,7,2] [] [] t182919 = true := by
  decide +kernel
def t182918 : CertTree := (.conflictDup 1 3 7 10)
theorem t182918_ok : checkTreeNode 11 72 12 [4,8,11,5,1,0,3,10,7,2] [] [] t182918 = true := by
  decide +kernel
def t182917 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182917_ok : checkTreeNode 11 72 12 [4,8,0,5,1,0,3,10,7,2] [11] [] t182917 = true := by
  decide +kernel
def t182916 : CertTree := (.advance 6 8 t207361)
theorem t182916_ok : checkTreeNode 11 72 12 [4,7,0,5,1,0,3,9,8,2] [] [] t182916 = true := by
  dsimp only [t182916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207361_ok]
  decide +kernel
def t182915 : CertTree := (.conflictDup 4 7 7 10)
theorem t182915_ok : checkTreeNode 11 72 12 [4,5,0,0,1,11,3,7,6,2] [] [] t182915 = true := by
  decide +kernel
def t182914 : CertTree := (.advance 3 5 t207360)
theorem t182914_ok : checkTreeNode 11 72 12 [4,5,0,11,1,0,3,7,6,2] [] [] t182914 = true := by
  dsimp only [t182914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207360_ok]
  decide +kernel
def t182913 : CertTree := (.conflictDup 1 3 6 9)
theorem t182913_ok : checkTreeNode 11 72 12 [4,5,11,0,1,0,3,7,6,2] [] [] t182913 = true := by
  decide +kernel
def t182912 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t182912_ok : checkTreeNode 11 72 12 [4,5,0,0,1,0,3,7,6,2] [11] [] t182912 = true := by
  decide +kernel
def t182911 : CertTree := (.advance 1 3 t207359)
theorem t182911_ok : checkTreeNode 11 72 12 [4,5,7,0,1,10,3,0,6,2] [] [] t182911 = true := by
  dsimp only [t182911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207359_ok]
  decide +kernel
def t182910 : CertTree := (.branch false t207356 [(2,t207357),(5,t207358)])
theorem t182910_ok : checkTreeNode 11 72 12 [4,5,0,6,1,0,3,11,8,2] [] [] t182910 = true := by
  dsimp only [t182910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207356_ok,t207357_ok,t207358_ok]
  decide +kernel
def t182909 : CertTree := (.advance 4 6 t207355)
theorem t182909_ok : checkTreeNode 11 72 12 [4,5,0,6,1,11,3,0,8,2] [] [] t182909 = true := by
  dsimp only [t182909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207355_ok]
  decide +kernel
def t182908 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t182908_ok : checkTreeNode 11 72 12 [4,5,11,6,1,0,3,0,8,2] [] [] t182908 = true := by
  decide +kernel
def t182907 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182907_ok : checkTreeNode 11 72 12 [4,5,0,6,1,0,3,0,8,2] [11] [] t182907 = true := by
  decide +kernel
def t182906 : CertTree := (.advance 8 10 t207354)
theorem t182906_ok : checkTreeNode 11 72 12 [4,5,0,6,1,0,3,8,10,2] [] [] t182906 = true := by
  dsimp only [t182906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207354_ok]
  decide +kernel
def t150016 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t150016_ok : checkTreeNode 11 72 11 [4,0,6,0,1,8,3,10,5,2] [] [] t150016 = true := by
  decide +kernel
def t150015 : CertTree := (.conflictDup 3 5 5 7)
theorem t150015_ok : checkTreeNode 11 72 11 [4,0,6,10,1,8,3,0,5,2] [] [] t150015 = true := by
  decide +kernel
def t150014 : CertTree := (.advance 5 7 t182926)
theorem t150014_ok : checkTreeNode 11 72 11 [4,10,6,0,1,8,3,0,5,2] [] [] t150014 = true := by
  dsimp only [t150014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182926_ok]
  decide +kernel
def t150013 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150013_ok : checkTreeNode 11 72 11 [4,0,6,0,1,8,3,0,5,2] [10] [] t150013 = true := by
  decide +kernel
def t150012 : CertTree := (.conflictDup 2 5 7 9)
theorem t150012_ok : checkTreeNode 11 72 11 [4,0,6,8,1,0,3,10,5,2] [] [] t150012 = true := by
  decide +kernel
def t150011 : CertTree := (.conflictDup 2 4 4 7)
theorem t150011_ok : checkTreeNode 11 72 11 [4,0,6,8,1,10,3,0,5,2] [] [] t150011 = true := by
  decide +kernel
def t150010 : CertTree := (.conflictDup 0 2 2 4)
theorem t150010_ok : checkTreeNode 11 72 11 [4,10,6,8,1,0,3,0,5,2] [] [] t150010 = true := by
  decide +kernel
def t150009 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150009_ok : checkTreeNode 11 72 11 [4,0,6,8,1,0,3,0,5,2] [10] [] t150009 = true := by
  decide +kernel
def t150008 : CertTree := (.advance 5 7 t182925)
theorem t150008_ok : checkTreeNode 11 72 11 [4,6,0,0,1,8,3,0,5,2] [] [] t150008 = true := by
  dsimp only [t150008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182925_ok]
  decide +kernel
def t150007 : CertTree := (.branch false t182921 [(2,t182922),(5,t182923),(7,t182924)])
theorem t150007_ok : checkTreeNode 11 72 11 [4,6,0,8,1,0,3,0,5,2] [] [] t150007 = true := by
  dsimp only [t150007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182921_ok,t182922_ok,t182923_ok,t182924_ok]
  decide +kernel
def t150006 : CertTree := (.conflictDup 4 6 6 8)
theorem t150006_ok : checkTreeNode 11 72 11 [4,0,0,5,1,10,3,8,7,2] [] [] t150006 = true := by
  decide +kernel
def t150005 : CertTree := (.conflictDup 2 4 7 9)
theorem t150005_ok : checkTreeNode 11 72 11 [4,0,10,5,1,0,3,8,7,2] [] [] t150005 = true := by
  decide +kernel
def t150004 : CertTree := (.advance 6 8 t182920)
theorem t150004_ok : checkTreeNode 11 72 11 [4,10,0,5,1,0,3,8,7,2] [] [] t150004 = true := by
  dsimp only [t150004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182920_ok]
  decide +kernel
def t150003 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t150003_ok : checkTreeNode 11 72 11 [4,0,0,5,1,0,3,8,7,2] [10] [] t150003 = true := by
  decide +kernel
def t150002 : CertTree := (.branch false t182917 [(2,t182918),(5,t182919)])
theorem t150002_ok : checkTreeNode 11 72 11 [4,8,0,5,1,0,3,10,7,2] [] [] t150002 = true := by
  dsimp only [t150002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182917_ok,t182918_ok,t182919_ok]
  decide +kernel
def t150001 : CertTree := (.dual 33 [(1,p 0x15290714830a41452083c618830c2),(2,p 0x152907108308414420834518828c2)] [])
theorem t150001_ok : checkTreeNode 11 72 11 [4,8,0,5,1,10,3,0,7,2] [] [] t150001 = true := by
  decide +kernel
def t150000 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t150000_ok : checkTreeNode 11 72 11 [4,8,10,5,1,0,3,0,7,2] [] [] t150000 = true := by
  decide +kernel
def t149999 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t149999_ok : checkTreeNode 11 72 11 [4,8,0,5,1,0,3,0,7,2] [10] [] t149999 = true := by
  decide +kernel
def t149998 : CertTree := (.advance 0 2 t182916)
theorem t149998_ok : checkTreeNode 11 72 11 [4,7,0,5,1,0,3,9,8,2] [] [] t149998 = true := by
  dsimp only [t149998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182916_ok]
  decide +kernel
def t149997 : CertTree := (.branch false t182912 [(2,t182913),(3,t182914),(5,t182915)])
theorem t149997_ok : checkTreeNode 11 72 11 [4,5,0,0,1,0,3,7,6,2] [] [] t149997 = true := by
  dsimp only [t149997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182912_ok,t182913_ok,t182914_ok,t182915_ok]
  decide +kernel
def t149996 : CertTree := (.conflictDup 0 3 7 9)
theorem t149996_ok : checkTreeNode 11 72 11 [4,5,7,0,1,0,3,10,6,2] [] [] t149996 = true := by
  decide +kernel
def t149995 : CertTree := (.advance 4 6 t182911)
theorem t149995_ok : checkTreeNode 11 72 11 [4,5,7,0,1,10,3,0,6,2] [] [] t149995 = true := by
  dsimp only [t149995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182911_ok]
  decide +kernel
def t149994 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t149994_ok : checkTreeNode 11 72 11 [4,5,7,10,1,0,3,0,6,2] [] [] t149994 = true := by
  decide +kernel
def t149993 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t149993_ok : checkTreeNode 11 72 11 [4,5,7,0,1,0,3,0,6,2] [10] [] t149993 = true := by
  decide +kernel
def t149992 : CertTree := (.branch false t182907 [(2,t182908),(5,t182909),(7,t182910)])
theorem t149992_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,3,0,8,2] [] [] t149992 = true := by
  dsimp only [t149992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182907_ok,t182908_ok,t182909_ok,t182910_ok]
  decide +kernel
def t149991 : CertTree := (.advance 6 8 t182906)
theorem t149991_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,3,8,10,2] [] [] t149991 = true := by
  dsimp only [t149991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182906_ok]
  decide +kernel
def t149990 : CertTree := (.conflictDup 4 6 6 8)
theorem t149990_ok : checkTreeNode 11 72 11 [4,5,0,6,1,10,3,8,0,2] [] [] t149990 = true := by
  decide +kernel
def t149989 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t149989_ok : checkTreeNode 11 72 11 [4,5,10,6,1,0,3,8,0,2] [] [] t149989 = true := by
  decide +kernel
def t149988 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t149988_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,3,8,0,2] [10] [] t149988 = true := by
  decide +kernel
def t110797 : CertTree := (.branch false t150013 [(1,t150014),(3,t150015),(7,t150016)])
theorem t110797_ok : checkTreeNode 11 72 10 [4,0,6,0,1,8,3,0,5,2] [] [] t110797 = true := by
  dsimp only [t110797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150013_ok,t150014_ok,t150015_ok,t150016_ok]
  decide +kernel
def t110796 : CertTree := (.branch false t150009 [(1,t150010),(5,t150011),(7,t150012)])
theorem t110796_ok : checkTreeNode 11 72 10 [4,0,6,8,1,0,3,0,5,2] [] [] t110796 = true := by
  dsimp only [t110796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150009_ok,t150010_ok,t150011_ok,t150012_ok]
  decide +kernel
def t110795 : CertTree := (.conflictDup 1 3 7 9)
theorem t110795_ok : checkTreeNode 11 72 10 [4,8,6,0,1,0,3,9,5,2] [] [] t110795 = true := by
  decide +kernel
def t110794 : CertTree := (.conflictDup 0 2 5 7)
theorem t110794_ok : checkTreeNode 11 72 10 [4,8,6,0,1,9,3,0,5,2] [] [] t110794 = true := by
  decide +kernel
def t110793 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t110793_ok : checkTreeNode 11 72 10 [4,8,6,9,1,0,3,0,5,2] [] [] t110793 = true := by
  decide +kernel
def t110792 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110792_ok : checkTreeNode 11 72 10 [4,8,6,0,1,0,3,0,5,2] [9] [] t110792 = true := by
  decide +kernel
def t110791 : CertTree := (.conflictDup 4 7 7 9)
theorem t110791_ok : checkTreeNode 11 72 10 [4,6,0,0,1,9,3,8,5,2] [] [] t110791 = true := by
  decide +kernel
def t110790 : CertTree := (.conflictDup 0 2 3 5)
theorem t110790_ok : checkTreeNode 11 72 10 [4,6,0,9,1,0,3,8,5,2] [] [] t110790 = true := by
  decide +kernel
def t110789 : CertTree := (.conflictDup 1 3 7 10)
theorem t110789_ok : checkTreeNode 11 72 10 [4,6,9,0,1,0,3,8,5,2] [] [] t110789 = true := by
  decide +kernel
def t110788 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110788_ok : checkTreeNode 11 72 10 [4,6,0,0,1,0,3,8,5,2] [9] [] t110788 = true := by
  decide +kernel
def t110787 : CertTree := (.advance 0 2 t150008)
theorem t110787_ok : checkTreeNode 11 72 10 [4,6,0,0,1,8,3,0,5,2] [] [] t110787 = true := by
  dsimp only [t110787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150008_ok]
  decide +kernel
def t110786 : CertTree := (.advance 0 2 t150007)
theorem t110786_ok : checkTreeNode 11 72 10 [4,6,0,8,1,0,3,0,5,2] [] [] t110786 = true := by
  dsimp only [t110786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150007_ok]
  decide +kernel
def t110785 : CertTree := (.conflictDup 1 3 7 9)
theorem t110785_ok : checkTreeNode 11 72 10 [4,6,8,0,1,0,3,9,5,2] [] [] t110785 = true := by
  decide +kernel
def t110784 : CertTree := (.conflictDup 0 2 4 6)
theorem t110784_ok : checkTreeNode 11 72 10 [4,6,8,0,1,9,3,0,5,2] [] [] t110784 = true := by
  decide +kernel
def t110783 : CertTree := (.conflictDup 0 2 3 5)
theorem t110783_ok : checkTreeNode 11 72 10 [4,6,8,9,1,0,3,0,5,2] [] [] t110783 = true := by
  decide +kernel
def t110782 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110782_ok : checkTreeNode 11 72 10 [4,6,8,0,1,0,3,0,5,2] [9] [] t110782 = true := by
  decide +kernel
def t110781 : CertTree := (.branch false t150003 [(1,t150004),(2,t150005),(5,t150006)])
theorem t110781_ok : checkTreeNode 11 72 10 [4,0,0,5,1,0,3,8,7,2] [] [] t110781 = true := by
  dsimp only [t110781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150003_ok,t150004_ok,t150005_ok,t150006_ok]
  decide +kernel
def t110780 : CertTree := (.branch false t149999 [(2,t150000),(5,t150001),(7,t150002)])
theorem t110780_ok : checkTreeNode 11 72 10 [4,8,0,5,1,0,3,0,7,2] [] [] t110780 = true := by
  dsimp only [t110780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149999_ok,t150000_ok,t150001_ok,t150002_ok]
  decide +kernel
def t110779 : CertTree := (.advance 8 10 t149998)
theorem t110779_ok : checkTreeNode 11 72 10 [4,7,0,5,1,0,3,9,8,2] [] [] t110779 = true := by
  dsimp only [t110779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149998_ok]
  decide +kernel
def t110778 : CertTree := (.conflictDup 4 6 8 10)
theorem t110778_ok : checkTreeNode 11 72 10 [4,7,0,5,1,9,3,0,8,2] [] [] t110778 = true := by
  decide +kernel
def t110777 : CertTree := (.dual 9997 [(161,p 0xa94839528c512620630c3184),(1129,p 0x2a520e3c73143988),(323,p 0x29081a318a)] [])
theorem t110777_ok : checkTreeNode 11 72 10 [4,7,9,5,1,0,3,0,8,2] [] [] t110777 = true := by
  decide +kernel
def t110776 : CertTree := (.dual 9999 [(139,p 0x2a520e54a31451883c618828c2),(833,p 0x2a520e448314398834518828c2)] [])
theorem t110776_ok : checkTreeNode 11 72 10 [4,7,0,5,1,0,3,0,8,2] [9] [] t110776 = true := by
  decide +kernel
def t110775 : CertTree := (.conflictDup 1 3 6 8)
theorem t110775_ok : checkTreeNode 11 72 10 [4,7,5,0,1,0,3,9,6,2] [] [] t110775 = true := by
  decide +kernel
def t110774 : CertTree := (.conflictDup 1 3 5 7)
theorem t110774_ok : checkTreeNode 11 72 10 [4,7,5,0,1,9,3,0,6,2] [] [] t110774 = true := by
  decide +kernel
def t110773 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143188),(1428,p 0x21081a318a)] [])
theorem t110773_ok : checkTreeNode 11 72 10 [4,7,5,9,1,0,3,0,6,2] [] [] t110773 = true := by
  decide +kernel
def t110772 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110772_ok : checkTreeNode 11 72 10 [4,7,5,0,1,0,3,0,6,2] [9] [] t110772 = true := by
  decide +kernel
def t110771 : CertTree := (.advance 6 8 t149997)
theorem t110771_ok : checkTreeNode 11 72 10 [4,5,0,0,1,0,3,7,6,2] [] [] t110771 = true := by
  dsimp only [t110771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149997_ok]
  decide +kernel
def t110770 : CertTree := (.branch false t149993 [(3,t149994),(5,t149995),(7,t149996)])
theorem t110770_ok : checkTreeNode 11 72 10 [4,5,7,0,1,0,3,0,6,2] [] [] t110770 = true := by
  dsimp only [t110770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149993_ok,t149994_ok,t149995_ok,t149996_ok]
  decide +kernel
def t110769 : CertTree := (.advance 8 10 t149992)
theorem t110769_ok : checkTreeNode 11 72 10 [4,5,0,6,1,0,3,0,8,2] [] [] t110769 = true := by
  dsimp only [t110769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149992_ok]
  decide +kernel
def t110768 : CertTree := (.branch false t149988 [(2,t149989),(5,t149990),(8,t149991)])
theorem t110768_ok : checkTreeNode 11 72 10 [4,5,0,6,1,0,3,8,0,2] [] [] t110768 = true := by
  dsimp only [t110768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149988_ok,t149989_ok,t149990_ok,t149991_ok]
  decide +kernel
def t71098 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71098_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,3,8,5,2] [] [] t71098 = true := by
  decide +kernel
def t71097 : CertTree := (.advance 4 6 t110797)
theorem t71097_ok : checkTreeNode 11 72 9 [4,0,6,0,1,8,3,0,5,2] [] [] t71097 = true := by
  dsimp only [t71097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110797_ok]
  decide +kernel
def t71096 : CertTree := (.advance 3 5 t110796)
theorem t71096_ok : checkTreeNode 11 72 9 [4,0,6,8,1,0,3,0,5,2] [] [] t71096 = true := by
  dsimp only [t71096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110796_ok]
  decide +kernel
def t71095 : CertTree := (.branch false t110792 [(3,t110793),(5,t110794),(7,t110795)])
theorem t71095_ok : checkTreeNode 11 72 9 [4,8,6,0,1,0,3,0,5,2] [] [] t71095 = true := by
  dsimp only [t71095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110792_ok,t110793_ok,t110794_ok,t110795_ok]
  decide +kernel
def t71094 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71094_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,3,0,5,2] [8] [] t71094 = true := by
  decide +kernel
def t71093 : CertTree := (.branch false t110788 [(2,t110789),(3,t110790),(5,t110791)])
theorem t71093_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,3,8,5,2] [] [] t71093 = true := by
  dsimp only [t71093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110788_ok,t110789_ok,t110790_ok,t110791_ok]
  decide +kernel
def t71092 : CertTree := (.advance 4 6 t110787)
theorem t71092_ok : checkTreeNode 11 72 9 [4,6,0,0,1,8,3,0,5,2] [] [] t71092 = true := by
  dsimp only [t71092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110787_ok]
  decide +kernel
def t71091 : CertTree := (.advance 3 5 t110786)
theorem t71091_ok : checkTreeNode 11 72 9 [4,6,0,8,1,0,3,0,5,2] [] [] t71091 = true := by
  dsimp only [t71091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110786_ok]
  decide +kernel
def t71090 : CertTree := (.branch false t110782 [(3,t110783),(5,t110784),(7,t110785)])
theorem t71090_ok : checkTreeNode 11 72 9 [4,6,8,0,1,0,3,0,5,2] [] [] t71090 = true := by
  dsimp only [t71090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110782_ok,t110783_ok,t110784_ok,t110785_ok]
  decide +kernel
def t71089 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t71089_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,3,0,5,2] [8] [] t71089 = true := by
  decide +kernel
def t71088 : CertTree := (.advance 8 10 t110781)
theorem t71088_ok : checkTreeNode 11 72 9 [4,0,0,5,1,0,3,8,7,2] [] [] t71088 = true := by
  dsimp only [t71088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110781_ok]
  decide +kernel
def t71087 : CertTree := (.conflictDup 4 6 8 10)
theorem t71087_ok : checkTreeNode 11 72 9 [4,0,0,5,1,8,3,0,7,2] [] [] t71087 = true := by
  decide +kernel
def t71086 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t71086_ok : checkTreeNode 11 72 9 [4,0,8,5,1,0,3,0,7,2] [] [] t71086 = true := by
  decide +kernel
def t71085 : CertTree := (.advance 8 10 t110780)
theorem t71085_ok : checkTreeNode 11 72 9 [4,8,0,5,1,0,3,0,7,2] [] [] t71085 = true := by
  dsimp only [t71085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110780_ok]
  decide +kernel
def t71084 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t71084_ok : checkTreeNode 11 72 9 [4,0,0,5,1,0,3,0,7,2] [8] [] t71084 = true := by
  decide +kernel
def t71083 : CertTree := (.branch false t110776 [(2,t110777),(5,t110778),(7,t110779)])
theorem t71083_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,3,0,8,2] [] [] t71083 = true := by
  dsimp only [t71083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110776_ok,t110777_ok,t110778_ok,t110779_ok]
  decide +kernel
def t71082 : CertTree := (.conflictDup 0 2 6 8)
theorem t71082_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,3,8,0,2] [] [] t71082 = true := by
  decide +kernel
def t71081 : CertTree := (.conflictDup 0 2 5 7)
theorem t71081_ok : checkTreeNode 11 72 9 [4,7,0,5,1,8,3,0,0,2] [] [] t71081 = true := by
  decide +kernel
def t71080 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t71080_ok : checkTreeNode 11 72 9 [4,7,8,5,1,0,3,0,0,2] [] [] t71080 = true := by
  decide +kernel
def t71079 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t71079_ok : checkTreeNode 11 72 9 [4,7,0,5,1,0,3,0,0,2] [8] [] t71079 = true := by
  decide +kernel
def t71078 : CertTree := (.branch false t110772 [(3,t110773),(5,t110774),(7,t110775)])
theorem t71078_ok : checkTreeNode 11 72 9 [4,7,5,0,1,0,3,0,6,2] [] [] t71078 = true := by
  dsimp only [t71078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110772_ok,t110773_ok,t110774_ok,t110775_ok]
  decide +kernel
def t71077 : CertTree := (.conflictDup 0 3 7 9)
theorem t71077_ok : checkTreeNode 11 72 9 [4,6,5,0,1,0,3,8,7,2] [] [] t71077 = true := by
  decide +kernel
def t71076 : CertTree := (.conflictDup 4 6 8 10)
theorem t71076_ok : checkTreeNode 11 72 9 [4,6,5,0,1,8,3,0,7,2] [] [] t71076 = true := by
  decide +kernel
def t71075 : CertTree := (.conflictDup 3 5 8 10)
theorem t71075_ok : checkTreeNode 11 72 9 [4,6,5,8,1,0,3,0,7,2] [] [] t71075 = true := by
  decide +kernel
def t71074 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t71074_ok : checkTreeNode 11 72 9 [4,6,5,0,1,0,3,0,7,2] [8] [] t71074 = true := by
  decide +kernel
def t71073 : CertTree := (.advance 0 2 t110771)
theorem t71073_ok : checkTreeNode 11 72 9 [4,5,0,0,1,0,3,7,6,2] [] [] t71073 = true := by
  dsimp only [t71073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110771_ok]
  decide +kernel
def t71072 : CertTree := (.advance 0 2 t110770)
theorem t71072_ok : checkTreeNode 11 72 9 [4,5,7,0,1,0,3,0,6,2] [] [] t71072 = true := by
  dsimp only [t71072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110770_ok]
  decide +kernel
def t71071 : CertTree := (.advance 0 2 t110769)
theorem t71071_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,3,0,8,2] [] [] t71071 = true := by
  dsimp only [t71071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110769_ok]
  decide +kernel
def t71070 : CertTree := (.advance 0 2 t110768)
theorem t71070_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,3,8,0,2] [] [] t71070 = true := by
  dsimp only [t71070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110768_ok]
  decide +kernel
def t71069 : CertTree := (.conflictDup 0 2 4 6)
theorem t71069_ok : checkTreeNode 11 72 9 [4,5,0,6,1,8,3,0,0,2] [] [] t71069 = true := by
  decide +kernel
def t71068 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t71068_ok : checkTreeNode 11 72 9 [4,5,8,6,1,0,3,0,0,2] [] [] t71068 = true := by
  decide +kernel
def t71067 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t71067_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,3,0,0,2] [8] [] t71067 = true := by
  decide +kernel
def t71066 : CertTree := (.conflictDup 6 8 8 10)
theorem t71066_ok : checkTreeNode 11 72 9 [4,5,6,0,1,0,3,7,8,2] [] [] t71066 = true := by
  decide +kernel
def t71065 : CertTree := (.conflictDup 1 3 5 7)
theorem t71065_ok : checkTreeNode 11 72 9 [4,5,6,0,1,8,3,7,0,2] [] [] t71065 = true := by
  decide +kernel
def t71064 : CertTree := (.conflictDup 0 2 3 5)
theorem t71064_ok : checkTreeNode 11 72 9 [4,5,6,8,1,0,3,7,0,2] [] [] t71064 = true := by
  decide +kernel
def t71063 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t71063_ok : checkTreeNode 11 72 9 [4,5,6,0,1,0,3,7,0,2] [8] [] t71063 = true := by
  decide +kernel
def t39126 : CertTree := (.branch false t71094 [(1,t71095),(3,t71096),(5,t71097),(7,t71098)])
theorem t39126_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,3,0,5,2] [] [] t39126 = true := by
  dsimp only [t39126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71094_ok,t71095_ok,t71096_ok,t71097_ok,t71098_ok]
  decide +kernel
def t39125 : CertTree := (.branch false t71089 [(2,t71090),(3,t71091),(5,t71092),(7,t71093)])
theorem t39125_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,3,0,5,2] [] [] t39125 = true := by
  dsimp only [t39125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71089_ok,t71090_ok,t71091_ok,t71092_ok,t71093_ok]
  decide +kernel
def t39124 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t39124_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,3,5,7,2] [] [] t39124 = true := by
  decide +kernel
def t39123 : CertTree := (.conflictDup 4 6 6 8)
theorem t39123_ok : checkTreeNode 11 72 8 [4,6,0,0,1,7,3,5,0,2] [] [] t39123 = true := by
  decide +kernel
def t39122 : CertTree := (.conflictDup 3 5 6 8)
theorem t39122_ok : checkTreeNode 11 72 8 [4,6,0,7,1,0,3,5,0,2] [] [] t39122 = true := by
  decide +kernel
def t39121 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t39121_ok : checkTreeNode 11 72 8 [4,6,7,0,1,0,3,5,0,2] [] [] t39121 = true := by
  decide +kernel
def t39120 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t39120_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,3,5,0,2] [7] [] t39120 = true := by
  decide +kernel
def t39119 : CertTree := (.branch false t71084 [(1,t71085),(2,t71086),(5,t71087),(7,t71088)])
theorem t39119_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,3,0,7,2] [] [] t39119 = true := by
  dsimp only [t39119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71084_ok,t71085_ok,t71086_ok,t71087_ok,t71088_ok]
  decide +kernel
def t39118 : CertTree := (.dual 9 [(1,p 0xa94940a49c89062883105962882),(1,p 0xa4a41084)] [])
theorem t39118_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,3,7,0,2] [] [] t39118 = true := by
  decide +kernel
def t39117 : CertTree := (.dual 10 [(1,p 0x55529071483084146962882),(1,p 0x29290a1082)] [])
theorem t39117_ok : checkTreeNode 11 72 8 [4,0,0,5,1,7,3,0,0,2] [] [] t39117 = true := by
  decide +kernel
def t39116 : CertTree := (.dual 10002 [(313,p 0xaaa520e44831441881cc3162882),(937,p 0xaaa520e3c7314398818c3162882),(1562,p 0x264210)] [])
theorem t39116_ok : checkTreeNode 11 72 8 [4,0,7,5,1,0,3,0,0,2] [] [] t39116 = true := by
  decide +kernel
def t39115 : CertTree := (.branch false t71079 [(2,t71080),(5,t71081),(7,t71082),(8,t71083)])
theorem t39115_ok : checkTreeNode 11 72 8 [4,7,0,5,1,0,3,0,0,2] [] [] t39115 = true := by
  dsimp only [t39115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71079_ok,t71080_ok,t71081_ok,t71082_ok,t71083_ok]
  decide +kernel
def t39114 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t39114_ok : checkTreeNode 11 72 8 [4,0,0,5,1,0,3,0,0,2] [7] [] t39114 = true := by
  decide +kernel
def t39113 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t39113_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,3,7,6,2] [] [] t39113 = true := by
  decide +kernel
def t39112 : CertTree := (.conflictDup 4 6 8 10)
theorem t39112_ok : checkTreeNode 11 72 8 [4,0,5,0,1,7,3,0,6,2] [] [] t39112 = true := by
  decide +kernel
def t39111 : CertTree := (.conflictDup 3 5 8 10)
theorem t39111_ok : checkTreeNode 11 72 8 [4,0,5,7,1,0,3,0,6,2] [] [] t39111 = true := by
  decide +kernel
def t39110 : CertTree := (.advance 8 10 t71078)
theorem t39110_ok : checkTreeNode 11 72 8 [4,7,5,0,1,0,3,0,6,2] [] [] t39110 = true := by
  dsimp only [t39110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71078_ok]
  decide +kernel
def t39109 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t39109_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,3,0,6,2] [7] [] t39109 = true := by
  decide +kernel
def t39108 : CertTree := (.branch false t71074 [(3,t71075),(5,t71076),(7,t71077)])
theorem t39108_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,3,0,7,2] [] [] t39108 = true := by
  dsimp only [t39108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71074_ok,t71075_ok,t71076_ok,t71077_ok]
  decide +kernel
def t39107 : CertTree := (.conflictDup 0 2 6 8)
theorem t39107_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,3,7,0,2] [] [] t39107 = true := by
  decide +kernel
def t39106 : CertTree := (.conflictDup 0 2 5 7)
theorem t39106_ok : checkTreeNode 11 72 8 [4,6,5,0,1,7,3,0,0,2] [] [] t39106 = true := by
  decide +kernel
def t39105 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t39105_ok : checkTreeNode 11 72 8 [4,6,5,7,1,0,3,0,0,2] [] [] t39105 = true := by
  decide +kernel
def t39104 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t39104_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,3,0,0,2] [7] [] t39104 = true := by
  decide +kernel
def t39103 : CertTree := (.advance 8 10 t71073)
theorem t39103_ok : checkTreeNode 11 72 8 [4,5,0,0,1,0,3,7,6,2] [] [] t39103 = true := by
  dsimp only [t39103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71073_ok]
  decide +kernel
def t39102 : CertTree := (.conflictDup 4 6 8 10)
theorem t39102_ok : checkTreeNode 11 72 8 [4,5,0,0,1,7,3,0,6,2] [] [] t39102 = true := by
  decide +kernel
def t39101 : CertTree := (.conflictDup 3 5 8 10)
theorem t39101_ok : checkTreeNode 11 72 8 [4,5,0,7,1,0,3,0,6,2] [] [] t39101 = true := by
  decide +kernel
def t39100 : CertTree := (.advance 8 10 t71072)
theorem t39100_ok : checkTreeNode 11 72 8 [4,5,7,0,1,0,3,0,6,2] [] [] t39100 = true := by
  dsimp only [t39100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71072_ok]
  decide +kernel
def t39099 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t39099_ok : checkTreeNode 11 72 8 [4,5,0,0,1,0,3,0,6,2] [7] [] t39099 = true := by
  decide +kernel
def t39098 : CertTree := (.branch false t71067 [(2,t71068),(5,t71069),(7,t71070),(8,t71071)])
theorem t39098_ok : checkTreeNode 11 72 8 [4,5,0,6,1,0,3,0,0,2] [] [] t39098 = true := by
  dsimp only [t39098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71067_ok,t71068_ok,t71069_ok,t71070_ok,t71071_ok]
  decide +kernel
def t39097 : CertTree := (.conflictDup 0 2 8 10)
theorem t39097_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,3,0,7,2] [] [] t39097 = true := by
  decide +kernel
def t39096 : CertTree := (.branch false t71063 [(3,t71064),(5,t71065),(8,t71066)])
theorem t39096_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,3,7,0,2] [] [] t39096 = true := by
  dsimp only [t39096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71063_ok,t71064_ok,t71065_ok,t71066_ok]
  decide +kernel
def t39095 : CertTree := (.conflictDup 1 3 4 7)
theorem t39095_ok : checkTreeNode 11 72 8 [4,5,6,0,1,7,3,0,0,2] [] [] t39095 = true := by
  decide +kernel
def t39094 : CertTree := (.dual 10000 [(1111,p 0xaaa520e4483143988),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t39094_ok : checkTreeNode 11 72 8 [4,5,6,7,1,0,3,0,0,2] [] [] t39094 = true := by
  decide +kernel
def t39093 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t39093_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,3,0,0,2] [7] [] t39093 = true := by
  decide +kernel
def t18864 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18864_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,3,6,5,2] [] [] t18864 = true := by
  decide +kernel
def t18863 : CertTree := (.conflictDup 4 6 8 10)
theorem t18863_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,3,0,5,2] [] [] t18863 = true := by
  decide +kernel
def t18862 : CertTree := (.conflictDup 3 5 8 10)
theorem t18862_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,3,0,5,2] [] [] t18862 = true := by
  decide +kernel
def t18861 : CertTree := (.advance 8 10 t39126)
theorem t18861_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,3,0,5,2] [] [] t18861 = true := by
  dsimp only [t18861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39126_ok]
  decide +kernel
def t18860 : CertTree := (.advance 8 10 t39125)
theorem t18860_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,3,0,5,2] [] [] t18860 = true := by
  dsimp only [t18860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39125_ok]
  decide +kernel
def t18859 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18859_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,3,0,5,2] [6] [] t18859 = true := by
  decide +kernel
def t18858 : CertTree := (.conflictDup 6 8 8 10)
theorem t18858_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,3,5,6,2] [] [] t18858 = true := by
  decide +kernel
def t18857 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t18857_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,3,5,0,2] [] [] t18857 = true := by
  decide +kernel
def t18856 : CertTree := (.dual 16 [(1,p 0xa94940a49c89062873105962882),(1,p 0xa94940a49c89062873105961882),(2,p 0xa4a41084)] [])
theorem t18856_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,3,5,0,2] [] [] t18856 = true := by
  decide +kernel
def t18855 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18855_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,3,5,0,2] [] [] t18855 = true := by
  decide +kernel
def t18854 : CertTree := (.branch false t39120 [(2,t39121),(3,t39122),(5,t39123),(8,t39124)])
theorem t18854_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,3,5,0,2] [] [] t18854 = true := by
  dsimp only [t18854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39120_ok,t39121_ok,t39122_ok,t39123_ok,t39124_ok]
  decide +kernel
def t18853 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18853_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,3,5,0,2] [6] [] t18853 = true := by
  decide +kernel
def t18852 : CertTree := (.branch false t39114 [(1,t39115),(2,t39116),(5,t39117),(7,t39118),(8,t39119)])
theorem t18852_ok : checkTreeNode 11 72 7 [4,0,0,5,1,0,3,0,0,2] [] [] t18852 = true := by
  dsimp only [t18852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39114_ok,t39115_ok,t39116_ok,t39117_ok,t39118_ok,t39119_ok]
  decide +kernel
def t18851 : CertTree := (.branch false t39109 [(1,t39110),(3,t39111),(5,t39112),(7,t39113)])
theorem t18851_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,3,0,6,2] [] [] t18851 = true := by
  dsimp only [t18851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39109_ok,t39110_ok,t39111_ok,t39112_ok,t39113_ok]
  decide +kernel
def t18850 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18850_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,3,6,0,2] [] [] t18850 = true := by
  decide +kernel
def t18849 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18849_ok : checkTreeNode 11 72 7 [4,0,5,0,1,6,3,0,0,2] [] [] t18849 = true := by
  decide +kernel
def t18848 : CertTree := (.dual 16 [(1,p 0xaaa520e448314398818c3162882),(1,p 0xaaa520e3c7314398818c3162882),(1,p 0xaa2420e)] [])
theorem t18848_ok : checkTreeNode 11 72 7 [4,0,5,6,1,0,3,0,0,2] [] [] t18848 = true := by
  decide +kernel
def t18847 : CertTree := (.branch false t39104 [(3,t39105),(5,t39106),(7,t39107),(8,t39108)])
theorem t18847_ok : checkTreeNode 11 72 7 [4,6,5,0,1,0,3,0,0,2] [] [] t18847 = true := by
  dsimp only [t18847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39104_ok,t39105_ok,t39106_ok,t39107_ok,t39108_ok]
  decide +kernel
def t18846 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18846_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,3,0,0,2] [6] [] t18846 = true := by
  decide +kernel
def t18845 : CertTree := (.branch false t39099 [(2,t39100),(3,t39101),(5,t39102),(7,t39103)])
theorem t18845_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,3,0,6,2] [] [] t18845 = true := by
  dsimp only [t18845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39099_ok,t39100_ok,t39101_ok,t39102_ok,t39103_ok]
  decide +kernel
def t18844 : CertTree := (.conflictDup 0 2 6 8)
theorem t18844_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,3,6,0,2] [] [] t18844 = true := by
  decide +kernel
def t18843 : CertTree := (.conflictDup 0 2 5 7)
theorem t18843_ok : checkTreeNode 11 72 7 [4,5,0,0,1,6,3,0,0,2] [] [] t18843 = true := by
  decide +kernel
def t18842 : CertTree := (.advance 3 5 t39098)
theorem t18842_ok : checkTreeNode 11 72 7 [4,5,0,6,1,0,3,0,0,2] [] [] t18842 = true := by
  dsimp only [t18842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39098_ok]
  decide +kernel
def t18841 : CertTree := (.branch false t39093 [(3,t39094),(5,t39095),(7,t39096),(8,t39097)])
theorem t18841_ok : checkTreeNode 11 72 7 [4,5,6,0,1,0,3,0,0,2] [] [] t18841 = true := by
  dsimp only [t18841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39093_ok,t39094_ok,t39095_ok,t39096_ok,t39097_ok]
  decide +kernel
def t18840 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18840_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,3,0,0,2] [6] [] t18840 = true := by
  decide +kernel
def t6872 : CertTree := (.branch false t18859 [(1,t18860),(2,t18861),(3,t18862),(5,t18863),(7,t18864)])
theorem t6872_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,3,0,5,2] [] [] t6872 = true := by
  dsimp only [t6872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18859_ok,t18860_ok,t18861_ok,t18862_ok,t18863_ok,t18864_ok]
  decide +kernel
def t6871 : CertTree := (.branch false t18853 [(1,t18854),(2,t18855),(3,t18856),(5,t18857),(8,t18858)])
theorem t6871_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,3,5,0,2] [] [] t6871 = true := by
  dsimp only [t6871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18853_ok,t18854_ok,t18855_ok,t18856_ok,t18857_ok,t18858_ok]
  decide +kernel
def t6870 : CertTree := (.dual 10004 [(702,p 0x1554a41c520c29052279a2882),(44,p 0x1554a41c520c29051e38e1882),(87,p 0x551210710830841438e1882),(1185,p 0xa4a438a1082)] [])
theorem t6870_ok : checkTreeNode 11 72 6 [4,0,0,0,1,5,3,0,0,2] [] [] t6870 = true := by
  decide +kernel
def t6869 : CertTree := (.advance 3 5 t18852)
theorem t6869_ok : checkTreeNode 11 72 6 [4,0,0,5,1,0,3,0,0,2] [] [] t6869 = true := by
  dsimp only [t6869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18852_ok]
  decide +kernel
def t6868 : CertTree := (.branch false t18846 [(1,t18847),(3,t18848),(5,t18849),(7,t18850),(8,t18851)])
theorem t6868_ok : checkTreeNode 11 72 6 [4,0,5,0,1,0,3,0,0,2] [] [] t6868 = true := by
  dsimp only [t6868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18846_ok,t18847_ok,t18848_ok,t18849_ok,t18850_ok,t18851_ok]
  decide +kernel
def t6867 : CertTree := (.branch false t18840 [(2,t18841),(3,t18842),(5,t18843),(7,t18844),(8,t18845)])
theorem t6867_ok : checkTreeNode 11 72 6 [4,5,0,0,1,0,3,0,0,2] [] [] t6867 = true := by
  dsimp only [t6867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18840_ok,t18841_ok,t18842_ok,t18843_ok,t18844_ok,t18845_ok]
  decide +kernel
def t6866 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e6962882),(2,p 0x2aa9483911cc51a5922082),(2,p 0xa94840f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t6866_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,3,0,0,2] [5] [] t6866 = true := by
  decide +kernel
def t1952 : CertTree := (.branch false t6866 [(1,t6867),(2,t6868),(3,t6869),(5,t6870),(7,t6871),(8,t6872)])
theorem t1952_ok : checkTreeNode 11 72 5 [4,0,0,0,1,0,3,0,0,2] [] [] t1952 = true := by
  dsimp only [t1952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6866_ok,t6867_ok,t6868_ok,t6869_ok,t6870_ok,t6871_ok,t6872_ok]
  decide +kernel
end Pure11L72
