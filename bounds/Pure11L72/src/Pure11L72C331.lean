import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228299 : CertTree := (.conflictDup 1 3 7 10)
theorem t228299_ok : checkTreeNode 11 72 16 [2,4,15,12,1,9,7,11,3,5] [] [] t228299 = true := by
  decide +kernel
def t228298 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228298_ok : checkTreeNode 11 72 16 [2,4,0,12,1,9,7,11,3,5] [15] [] t228298 = true := by
  decide +kernel
def t228297 : CertTree := (.conflictDup 1 4 7 10)
theorem t228297_ok : checkTreeNode 11 72 16 [2,4,5,15,1,12,8,14,3,7] [] [] t228297 = true := by
  decide +kernel
def t228296 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228296_ok : checkTreeNode 11 72 16 [2,4,5,0,1,12,8,14,3,7] [15] [] t228296 = true := by
  decide +kernel
def t225393 : CertTree := (.branch false t228298 [(2,t228299)])
theorem t225393_ok : checkTreeNode 11 72 15 [2,4,0,12,1,9,7,11,3,5] [] [] t225393 = true := by
  dsimp only [t225393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228298_ok,t228299_ok]
  decide +kernel
def t225392 : CertTree := (.branch false t228296 [(3,t228297)])
theorem t225392_ok : checkTreeNode 11 72 15 [2,4,5,0,1,12,8,14,3,7] [] [] t225392 = true := by
  dsimp only [t225392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228296_ok,t228297_ok]
  decide +kernel
def t225391 : CertTree := (.conflictDup 2 5 5 7)
theorem t225391_ok : checkTreeNode 11 72 15 [2,4,5,14,1,12,8,0,3,7] [] [] t225391 = true := by
  decide +kernel
def t225390 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t225390_ok : checkTreeNode 11 72 15 [2,4,5,0,1,12,8,0,3,7] [14] [] t225390 = true := by
  decide +kernel
def t219374 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t219374_ok : checkTreeNode 11 72 14 [2,4,0,13,1,11,9,7,3,5] [] [] t219374 = true := by
  decide +kernel
def t219373 : CertTree := (.conflictDup 0 3 6 9)
theorem t219373_ok : checkTreeNode 11 72 14 [2,4,13,0,1,11,9,7,3,5] [] [] t219373 = true := by
  decide +kernel
def t219372 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219372_ok : checkTreeNode 11 72 14 [2,4,0,0,1,11,9,7,3,5] [13] [] t219372 = true := by
  decide +kernel
def t219371 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t219371_ok : checkTreeNode 11 72 14 [2,4,0,11,1,13,9,7,3,5] [] [] t219371 = true := by
  decide +kernel
def t219370 : CertTree := (.conflictDup 2 4 6 10)
theorem t219370_ok : checkTreeNode 11 72 14 [2,4,13,11,1,0,9,7,3,5] [] [] t219370 = true := by
  decide +kernel
def t219369 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t219369_ok : checkTreeNode 11 72 14 [2,4,0,11,1,0,9,7,3,5] [13] [] t219369 = true := by
  decide +kernel
def t219368 : CertTree := (.conflictDup 3 6 6 10)
theorem t219368_ok : checkTreeNode 11 72 14 [2,4,0,10,1,13,7,9,3,5] [] [] t219368 = true := by
  decide +kernel
def t219367 : CertTree := (.conflictDup 1 3 7 10)
theorem t219367_ok : checkTreeNode 11 72 14 [2,4,13,10,1,0,7,9,3,5] [] [] t219367 = true := by
  decide +kernel
def t219366 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219366_ok : checkTreeNode 11 72 14 [2,4,0,10,1,0,7,9,3,5] [13] [] t219366 = true := by
  decide +kernel
def t219365 : CertTree := (.advance 7 9 t225393)
theorem t219365_ok : checkTreeNode 11 72 14 [2,4,0,12,1,9,7,11,3,5] [] [] t219365 = true := by
  dsimp only [t219365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225393_ok]
  decide +kernel
def t219364 : CertTree := (.conflictDup 3 6 7 10)
theorem t219364_ok : checkTreeNode 11 72 14 [2,4,0,11,1,9,7,13,3,5] [] [] t219364 = true := by
  decide +kernel
def t219363 : CertTree := (.conflictDup 1 3 4 7)
theorem t219363_ok : checkTreeNode 11 72 14 [2,4,13,11,1,9,7,0,3,5] [] [] t219363 = true := by
  decide +kernel
def t219362 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t219362_ok : checkTreeNode 11 72 14 [2,4,0,11,1,9,7,0,3,5] [13] [] t219362 = true := by
  decide +kernel
def t219361 : CertTree := (.conflictDup 3 6 7 10)
theorem t219361_ok : checkTreeNode 11 72 14 [2,4,0,9,1,11,7,13,3,5] [] [] t219361 = true := by
  decide +kernel
def t219360 : CertTree := (.conflictDup 0 3 4 7)
theorem t219360_ok : checkTreeNode 11 72 14 [2,4,13,9,1,11,7,0,3,5] [] [] t219360 = true := by
  decide +kernel
def t219359 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t219359_ok : checkTreeNode 11 72 14 [2,4,0,9,1,11,7,0,3,5] [13] [] t219359 = true := by
  decide +kernel
def t219358 : CertTree := (.conflictDup 5 7 7 9)
theorem t219358_ok : checkTreeNode 11 72 14 [2,4,0,8,1,11,5,13,3,7] [] [] t219358 = true := by
  decide +kernel
def t219357 : CertTree := (.conflictDup 1 3 4 7)
theorem t219357_ok : checkTreeNode 11 72 14 [2,4,13,8,1,11,5,0,3,7] [] [] t219357 = true := by
  decide +kernel
def t219356 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219356_ok : checkTreeNode 11 72 14 [2,4,0,8,1,11,5,0,3,7] [13] [] t219356 = true := by
  decide +kernel
def t219355 : CertTree := (.conflictDup 4 7 7 10)
theorem t219355_ok : checkTreeNode 11 72 14 [2,4,5,0,1,13,8,12,3,7] [] [] t219355 = true := by
  decide +kernel
def t219354 : CertTree := (.conflictDup 1 4 7 10)
theorem t219354_ok : checkTreeNode 11 72 14 [2,4,5,13,1,0,8,12,3,7] [] [] t219354 = true := by
  decide +kernel
def t219353 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219353_ok : checkTreeNode 11 72 14 [2,4,5,0,1,0,8,12,3,7] [13] [] t219353 = true := by
  decide +kernel
def t219352 : CertTree := (.branch false t225390 [(3,t225391),(7,t225392)])
theorem t219352_ok : checkTreeNode 11 72 14 [2,4,5,0,1,12,8,0,3,7] [] [] t219352 = true := by
  dsimp only [t219352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225390_ok,t225391_ok,t225392_ok]
  decide +kernel
def t206029 : CertTree := (.branch false t219372 [(2,t219373),(3,t219374)])
theorem t206029_ok : checkTreeNode 11 72 13 [2,4,0,0,1,11,9,7,3,5] [] [] t206029 = true := by
  dsimp only [t206029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219372_ok,t219373_ok,t219374_ok]
  decide +kernel
def t206028 : CertTree := (.branch false t219369 [(2,t219370),(5,t219371)])
theorem t206028_ok : checkTreeNode 11 72 13 [2,4,0,11,1,0,9,7,3,5] [] [] t206028 = true := by
  dsimp only [t206028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219369_ok,t219370_ok,t219371_ok]
  decide +kernel
def t206027 : CertTree := (.branch false t219366 [(2,t219367),(5,t219368)])
theorem t206027_ok : checkTreeNode 11 72 13 [2,4,0,10,1,0,7,9,3,5] [] [] t206027 = true := by
  dsimp only [t206027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219366_ok,t219367_ok,t219368_ok]
  decide +kernel
def t206026 : CertTree := (.advance 3 5 t219365)
theorem t206026_ok : checkTreeNode 11 72 13 [2,4,0,12,1,9,7,11,3,5] [] [] t206026 = true := by
  dsimp only [t206026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219365_ok]
  decide +kernel
def t206025 : CertTree := (.conflictDup 0 3 6 8)
theorem t206025_ok : checkTreeNode 11 72 13 [2,4,12,0,1,9,7,11,3,5] [] [] t206025 = true := by
  decide +kernel
def t206024 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206024_ok : checkTreeNode 11 72 13 [2,4,0,0,1,9,7,11,3,5] [12] [] t206024 = true := by
  decide +kernel
def t206023 : CertTree := (.branch false t219362 [(2,t219363),(7,t219364)])
theorem t206023_ok : checkTreeNode 11 72 13 [2,4,0,11,1,9,7,0,3,5] [] [] t206023 = true := by
  dsimp only [t206023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219362_ok,t219363_ok,t219364_ok]
  decide +kernel
def t206022 : CertTree := (.conflictDup 5 7 7 10)
theorem t206022_ok : checkTreeNode 11 72 13 [2,4,0,9,1,12,7,11,3,5] [] [] t206022 = true := by
  decide +kernel
def t206021 : CertTree := (.conflictDup 1 5 6 10)
theorem t206021_ok : checkTreeNode 11 72 13 [2,4,12,9,1,0,7,11,3,5] [] [] t206021 = true := by
  decide +kernel
def t206020 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t206020_ok : checkTreeNode 11 72 13 [2,4,0,9,1,0,7,11,3,5] [12] [] t206020 = true := by
  decide +kernel
def t206019 : CertTree := (.branch false t219359 [(2,t219360),(7,t219361)])
theorem t206019_ok : checkTreeNode 11 72 13 [2,4,0,9,1,11,7,0,3,5] [] [] t206019 = true := by
  dsimp only [t206019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219359_ok,t219360_ok,t219361_ok]
  decide +kernel
def t206018 : CertTree := (.conflictDup 2 4 7 10)
theorem t206018_ok : checkTreeNode 11 72 13 [2,4,11,9,1,0,7,12,3,5] [] [] t206018 = true := by
  decide +kernel
def t206017 : CertTree := (.conflictDup 2 4 4 7)
theorem t206017_ok : checkTreeNode 11 72 13 [2,4,11,9,1,12,7,0,3,5] [] [] t206017 = true := by
  decide +kernel
def t206016 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206016_ok : checkTreeNode 11 72 13 [2,4,11,9,1,0,7,0,3,5] [12] [] t206016 = true := by
  decide +kernel
def t206015 : CertTree := (.conflictDup 0 3 7 9)
theorem t206015_ok : checkTreeNode 11 72 13 [2,4,9,0,1,10,7,12,3,5] [] [] t206015 = true := by
  decide +kernel
def t206014 : CertTree := (.conflictDup 1 3 3 5)
theorem t206014_ok : checkTreeNode 11 72 13 [2,4,9,12,1,10,7,0,3,5] [] [] t206014 = true := by
  decide +kernel
def t206013 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t206013_ok : checkTreeNode 11 72 13 [2,4,9,0,1,10,7,0,3,5] [12] [] t206013 = true := by
  decide +kernel
def t206012 : CertTree := (.conflictDup 2 5 7 10)
theorem t206012_ok : checkTreeNode 11 72 13 [2,4,9,10,1,0,7,12,3,5] [] [] t206012 = true := by
  decide +kernel
def t206011 : CertTree := (.conflictDup 2 4 5 7)
theorem t206011_ok : checkTreeNode 11 72 13 [2,4,9,10,1,12,7,0,3,5] [] [] t206011 = true := by
  decide +kernel
def t206010 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206010_ok : checkTreeNode 11 72 13 [2,4,9,10,1,0,7,0,3,5] [12] [] t206010 = true := by
  decide +kernel
def t206009 : CertTree := (.conflictDup 3 6 7 10)
theorem t206009_ok : checkTreeNode 11 72 13 [2,4,0,8,1,12,5,11,3,7] [] [] t206009 = true := by
  decide +kernel
def t206008 : CertTree := (.conflictDup 2 5 7 10)
theorem t206008_ok : checkTreeNode 11 72 13 [2,4,12,8,1,0,5,11,3,7] [] [] t206008 = true := by
  decide +kernel
def t206007 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206007_ok : checkTreeNode 11 72 13 [2,4,0,8,1,0,5,11,3,7] [12] [] t206007 = true := by
  decide +kernel
def t206006 : CertTree := (.branch false t219356 [(2,t219357),(7,t219358)])
theorem t206006_ok : checkTreeNode 11 72 13 [2,4,0,8,1,11,5,0,3,7] [] [] t206006 = true := by
  dsimp only [t206006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219356_ok,t219357_ok,t219358_ok]
  decide +kernel
def t206005 : CertTree := (.branch false t219353 [(3,t219354),(5,t219355)])
theorem t206005_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,8,12,3,7] [] [] t206005 = true := by
  dsimp only [t206005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219353_ok,t219354_ok,t219355_ok]
  decide +kernel
def t206004 : CertTree := (.advance 4 6 t219352)
theorem t206004_ok : checkTreeNode 11 72 13 [2,4,5,0,1,12,8,0,3,7] [] [] t206004 = true := by
  dsimp only [t206004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219352_ok]
  decide +kernel
def t206003 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t206003_ok : checkTreeNode 11 72 13 [2,4,5,12,1,0,8,0,3,7] [] [] t206003 = true := by
  decide +kernel
def t206002 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t206002_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,8,0,3,7] [12] [] t206002 = true := by
  decide +kernel
def t181230 : CertTree := (.advance 4 6 t206029)
theorem t181230_ok : checkTreeNode 11 72 12 [2,4,0,0,1,11,9,7,3,5] [] [] t181230 = true := by
  dsimp only [t181230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206029_ok]
  decide +kernel
def t181229 : CertTree := (.advance 3 5 t206028)
theorem t181229_ok : checkTreeNode 11 72 12 [2,4,0,11,1,0,9,7,3,5] [] [] t181229 = true := by
  dsimp only [t181229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206028_ok]
  decide +kernel
def t181228 : CertTree := (.conflictDup 1 3 7 10)
theorem t181228_ok : checkTreeNode 11 72 12 [2,4,11,0,1,0,9,7,3,5] [] [] t181228 = true := by
  decide +kernel
def t181227 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t181227_ok : checkTreeNode 11 72 12 [2,4,0,0,1,0,9,7,3,5] [11] [] t181227 = true := by
  decide +kernel
def t181226 : CertTree := (.advance 7 9 t206027)
theorem t181226_ok : checkTreeNode 11 72 12 [2,4,0,10,1,0,7,9,3,5] [] [] t181226 = true := by
  dsimp only [t181226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206027_ok]
  decide +kernel
def t181225 : CertTree := (.branch false t206024 [(2,t206025),(3,t206026)])
theorem t181225_ok : checkTreeNode 11 72 12 [2,4,0,0,1,9,7,11,3,5] [] [] t181225 = true := by
  dsimp only [t181225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206024_ok,t206025_ok,t206026_ok]
  decide +kernel
def t181224 : CertTree := (.advance 3 5 t206023)
theorem t181224_ok : checkTreeNode 11 72 12 [2,4,0,11,1,9,7,0,3,5] [] [] t181224 = true := by
  dsimp only [t181224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206023_ok]
  decide +kernel
def t181223 : CertTree := (.conflictDup 0 3 4 7)
theorem t181223_ok : checkTreeNode 11 72 12 [2,4,11,0,1,9,7,0,3,5] [] [] t181223 = true := by
  decide +kernel
def t181222 : CertTree := (.dual 10000 [(3333,p 0x14840b1c318818c2),(3334,p 0x2108)] [])
theorem t181222_ok : checkTreeNode 11 72 12 [2,4,0,0,1,9,7,0,3,5] [11] [] t181222 = true := by
  decide +kernel
def t181221 : CertTree := (.branch false t206020 [(2,t206021),(5,t206022)])
theorem t181221_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,7,11,3,5] [] [] t181221 = true := by
  dsimp only [t181221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206020_ok,t206021_ok,t206022_ok]
  decide +kernel
def t181220 : CertTree := (.advance 4 6 t206019)
theorem t181220_ok : checkTreeNode 11 72 12 [2,4,0,9,1,11,7,0,3,5] [] [] t181220 = true := by
  dsimp only [t181220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206019_ok]
  decide +kernel
def t181219 : CertTree := (.branch false t206016 [(5,t206017),(7,t206018)])
theorem t181219_ok : checkTreeNode 11 72 12 [2,4,11,9,1,0,7,0,3,5] [] [] t181219 = true := by
  dsimp only [t181219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206016_ok,t206017_ok,t206018_ok]
  decide +kernel
def t181218 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t181218_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,7,0,3,5] [11] [] t181218 = true := by
  decide +kernel
def t181217 : CertTree := (.branch false t206013 [(3,t206014),(7,t206015)])
theorem t181217_ok : checkTreeNode 11 72 12 [2,4,9,0,1,10,7,0,3,5] [] [] t181217 = true := by
  dsimp only [t181217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206013_ok,t206014_ok,t206015_ok]
  decide +kernel
def t181216 : CertTree := (.branch false t206010 [(5,t206011),(7,t206012)])
theorem t181216_ok : checkTreeNode 11 72 12 [2,4,9,10,1,0,7,0,3,5] [] [] t181216 = true := by
  dsimp only [t181216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206010_ok,t206011_ok,t206012_ok]
  decide +kernel
def t181215 : CertTree := (.conflictDup 4 7 7 9)
theorem t181215_ok : checkTreeNode 11 72 12 [2,4,0,0,1,8,5,11,3,7] [] [] t181215 = true := by
  decide +kernel
def t181214 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t181214_ok : checkTreeNode 11 72 12 [2,4,0,11,1,8,5,0,3,7] [] [] t181214 = true := by
  decide +kernel
def t181213 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t181213_ok : checkTreeNode 11 72 12 [2,4,11,0,1,8,5,0,3,7] [] [] t181213 = true := by
  decide +kernel
def t181212 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t181212_ok : checkTreeNode 11 72 12 [2,4,0,0,1,8,5,0,3,7] [11] [] t181212 = true := by
  decide +kernel
def t181211 : CertTree := (.branch false t206007 [(2,t206008),(5,t206009)])
theorem t181211_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,5,11,3,7] [] [] t181211 = true := by
  dsimp only [t181211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206007_ok,t206008_ok,t206009_ok]
  decide +kernel
def t181210 : CertTree := (.advance 4 6 t206006)
theorem t181210_ok : checkTreeNode 11 72 12 [2,4,0,8,1,11,5,0,3,7] [] [] t181210 = true := by
  dsimp only [t181210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206006_ok]
  decide +kernel
def t181209 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181209_ok : checkTreeNode 11 72 12 [2,4,11,8,1,0,5,0,3,7] [] [] t181209 = true := by
  decide +kernel
def t181208 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181208_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,5,0,3,7] [11] [] t181208 = true := by
  decide +kernel
def t181207 : CertTree := (.branch false t206002 [(3,t206003),(5,t206004),(7,t206005)])
theorem t181207_ok : checkTreeNode 11 72 12 [2,4,5,0,1,0,8,0,3,7] [] [] t181207 = true := by
  dsimp only [t181207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206002_ok,t206003_ok,t206004_ok,t206005_ok]
  decide +kernel
def t147678 : CertTree := (.branch false t181227 [(2,t181228),(3,t181229),(5,t181230)])
theorem t147678_ok : checkTreeNode 11 72 11 [2,4,0,0,1,0,9,7,3,5] [] [] t147678 = true := by
  dsimp only [t147678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181227_ok,t181228_ok,t181229_ok,t181230_ok]
  decide +kernel
def t147677 : CertTree := (.conflictDup 5 7 7 10)
theorem t147677_ok : checkTreeNode 11 72 11 [2,4,0,0,1,10,7,9,3,5] [] [] t147677 = true := by
  decide +kernel
def t147676 : CertTree := (.advance 3 5 t181226)
theorem t147676_ok : checkTreeNode 11 72 11 [2,4,0,10,1,0,7,9,3,5] [] [] t147676 = true := by
  dsimp only [t147676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181226_ok]
  decide +kernel
def t147675 : CertTree := (.conflictDup 0 3 6 8)
theorem t147675_ok : checkTreeNode 11 72 11 [2,4,10,0,1,0,7,9,3,5] [] [] t147675 = true := by
  decide +kernel
def t147674 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147674_ok : checkTreeNode 11 72 11 [2,4,0,0,1,0,7,9,3,5] [10] [] t147674 = true := by
  decide +kernel
def t147673 : CertTree := (.branch false t181222 [(2,t181223),(3,t181224),(7,t181225)])
theorem t147673_ok : checkTreeNode 11 72 11 [2,4,0,0,1,9,7,0,3,5] [] [] t147673 = true := by
  dsimp only [t147673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181222_ok,t181223_ok,t181224_ok,t181225_ok]
  decide +kernel
def t147672 : CertTree := (.branch false t181218 [(2,t181219),(5,t181220),(7,t181221)])
theorem t147672_ok : checkTreeNode 11 72 11 [2,4,0,9,1,0,7,0,3,5] [] [] t147672 = true := by
  dsimp only [t147672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181218_ok,t181219_ok,t181220_ok,t181221_ok]
  decide +kernel
def t147671 : CertTree := (.conflictDup 1 3 7 9)
theorem t147671_ok : checkTreeNode 11 72 11 [2,4,9,0,1,0,7,10,3,5] [] [] t147671 = true := by
  decide +kernel
def t147670 : CertTree := (.advance 4 6 t181217)
theorem t147670_ok : checkTreeNode 11 72 11 [2,4,9,0,1,10,7,0,3,5] [] [] t147670 = true := by
  dsimp only [t147670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181217_ok]
  decide +kernel
def t147669 : CertTree := (.advance 3 5 t181216)
theorem t147669_ok : checkTreeNode 11 72 11 [2,4,9,10,1,0,7,0,3,5] [] [] t147669 = true := by
  dsimp only [t147669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181216_ok]
  decide +kernel
def t147668 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t147668_ok : checkTreeNode 11 72 11 [2,4,9,0,1,0,7,0,3,5] [10] [] t147668 = true := by
  decide +kernel
def t147667 : CertTree := (.conflictDup 0 3 7 9)
theorem t147667_ok : checkTreeNode 11 72 11 [2,4,7,0,1,0,9,10,3,5] [] [] t147667 = true := by
  decide +kernel
def t147666 : CertTree := (.conflictDup 1 3 4 6)
theorem t147666_ok : checkTreeNode 11 72 11 [2,4,7,0,1,10,9,0,3,5] [] [] t147666 = true := by
  decide +kernel
def t147665 : CertTree := (.conflictDup 1 3 3 5)
theorem t147665_ok : checkTreeNode 11 72 11 [2,4,7,10,1,0,9,0,3,5] [] [] t147665 = true := by
  decide +kernel
def t147664 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t147664_ok : checkTreeNode 11 72 11 [2,4,7,0,1,0,9,0,3,5] [10] [] t147664 = true := by
  decide +kernel
def t147663 : CertTree := (.branch false t181212 [(2,t181213),(3,t181214),(7,t181215)])
theorem t147663_ok : checkTreeNode 11 72 11 [2,4,0,0,1,8,5,0,3,7] [] [] t147663 = true := by
  dsimp only [t147663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181212_ok,t181213_ok,t181214_ok,t181215_ok]
  decide +kernel
def t147662 : CertTree := (.branch false t181208 [(2,t181209),(5,t181210),(7,t181211)])
theorem t147662_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,5,0,3,7] [] [] t147662 = true := by
  dsimp only [t147662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181208_ok,t181209_ok,t181210_ok,t181211_ok]
  decide +kernel
def t147661 : CertTree := (.advance 0 3 t181207)
theorem t147661_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,8,0,3,7] [] [] t147661 = true := by
  dsimp only [t147661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181207_ok]
  decide +kernel
def t108445 : CertTree := (.advance 7 9 t147678)
theorem t108445_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,9,7,3,5] [] [] t108445 = true := by
  dsimp only [t108445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147678_ok]
  decide +kernel
def t108444 : CertTree := (.conflictDup 4 6 7 9)
theorem t108444_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,0,7,3,5] [] [] t108444 = true := by
  decide +kernel
def t108443 : CertTree := (.conflictDup 3 5 7 9)
theorem t108443_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,0,7,3,5] [] [] t108443 = true := by
  decide +kernel
def t108442 : CertTree := (.conflictDup 0 3 7 10)
theorem t108442_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,0,7,3,5] [] [] t108442 = true := by
  decide +kernel
def t108441 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t108441_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,0,7,3,5] [9] [] t108441 = true := by
  decide +kernel
def t108440 : CertTree := (.branch false t147674 [(2,t147675),(3,t147676),(5,t147677)])
theorem t108440_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,7,9,3,5] [] [] t108440 = true := by
  dsimp only [t108440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147674_ok,t147675_ok,t147676_ok,t147677_ok]
  decide +kernel
def t108439 : CertTree := (.advance 4 6 t147673)
theorem t108439_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,7,0,3,5] [] [] t108439 = true := by
  dsimp only [t108439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147673_ok]
  decide +kernel
def t108438 : CertTree := (.advance 3 5 t147672)
theorem t108438_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,7,0,3,5] [] [] t108438 = true := by
  dsimp only [t108438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147672_ok]
  decide +kernel
def t108437 : CertTree := (.branch false t147668 [(3,t147669),(5,t147670),(7,t147671)])
theorem t108437_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,7,0,3,5] [] [] t108437 = true := by
  dsimp only [t108437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147668_ok,t147669_ok,t147670_ok,t147671_ok]
  decide +kernel
def t108436 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f34518828c2),(1,p 0x54a41c88e628d2c418820c2),(1,p 0xa42078c628b1c318818c2)] [])
theorem t108436_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,7,0,3,5] [9] [] t108436 = true := by
  decide +kernel
def t108435 : CertTree := (.dual 2 [(1,p 0xf3463142908)] [])
theorem t108435_ok : checkTreeNode 11 72 10 [2,4,7,0,1,0,0,9,3,5] [] [] t108435 = true := by
  decide +kernel
def t108434 : CertTree := (.branch false t147664 [(3,t147665),(5,t147666),(7,t147667)])
theorem t108434_ok : checkTreeNode 11 72 10 [2,4,7,0,1,0,9,0,3,5] [] [] t108434 = true := by
  dsimp only [t108434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147664_ok,t147665_ok,t147666_ok,t147667_ok]
  decide +kernel
def t108433 : CertTree := (.dual 2 [(1,p 0x4c739c2908),(1,p 0x39ce)] [])
theorem t108433_ok : checkTreeNode 11 72 10 [2,4,7,0,1,9,0,0,3,5] [] [] t108433 = true := by
  decide +kernel
def t108432 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108432_ok : checkTreeNode 11 72 10 [2,4,7,9,1,0,0,0,3,5] [] [] t108432 = true := by
  decide +kernel
def t108431 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t108431_ok : checkTreeNode 11 72 10 [2,4,7,0,1,0,0,0,3,5] [9] [] t108431 = true := by
  decide +kernel
def t108430 : CertTree := (.conflictDup 4 6 8 10)
theorem t108430_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,5,8,3,7] [] [] t108430 = true := by
  decide +kernel
def t108429 : CertTree := (.conflictDup 3 5 8 10)
theorem t108429_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,5,8,3,7] [] [] t108429 = true := by
  decide +kernel
def t108428 : CertTree := (.conflictDup 1 3 6 8)
theorem t108428_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,5,8,3,7] [] [] t108428 = true := by
  decide +kernel
def t108427 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108427_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,5,8,3,7] [9] [] t108427 = true := by
  decide +kernel
def t108426 : CertTree := (.advance 8 10 t147663)
theorem t108426_ok : checkTreeNode 11 72 10 [2,4,0,0,1,8,5,0,3,7] [] [] t108426 = true := by
  dsimp only [t108426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147663_ok]
  decide +kernel
def t108425 : CertTree := (.advance 8 10 t147662)
theorem t108425_ok : checkTreeNode 11 72 10 [2,4,0,8,1,0,5,0,3,7] [] [] t108425 = true := by
  dsimp only [t108425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147662_ok]
  decide +kernel
def t108424 : CertTree := (.conflictDup 1 3 7 9)
theorem t108424_ok : checkTreeNode 11 72 10 [2,4,8,0,1,0,5,9,3,7] [] [] t108424 = true := by
  decide +kernel
def t108423 : CertTree := (.conflictDup 4 6 8 10)
theorem t108423_ok : checkTreeNode 11 72 10 [2,4,8,0,1,9,5,0,3,7] [] [] t108423 = true := by
  decide +kernel
def t108422 : CertTree := (.conflictDup 3 5 8 10)
theorem t108422_ok : checkTreeNode 11 72 10 [2,4,8,9,1,0,5,0,3,7] [] [] t108422 = true := by
  decide +kernel
def t108421 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t108421_ok : checkTreeNode 11 72 10 [2,4,8,0,1,0,5,0,3,7] [9] [] t108421 = true := by
  decide +kernel
def t108420 : CertTree := (.conflictDup 4 6 7 9)
theorem t108420_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,5,7,3,8] [] [] t108420 = true := by
  decide +kernel
def t108419 : CertTree := (.conflictDup 3 5 7 9)
theorem t108419_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,5,7,3,8] [] [] t108419 = true := by
  decide +kernel
def t108418 : CertTree := (.conflictDup 0 3 6 9)
theorem t108418_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,5,7,3,8] [] [] t108418 = true := by
  decide +kernel
def t108417 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108417_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,5,7,3,8] [9] [] t108417 = true := by
  decide +kernel
def t108416 : CertTree := (.advance 8 10 t147661)
theorem t108416_ok : checkTreeNode 11 72 10 [2,4,5,0,1,0,8,0,3,7] [] [] t108416 = true := by
  dsimp only [t108416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147661_ok]
  decide +kernel
def t68974 : CertTree := (.branch false t108441 [(2,t108442),(3,t108443),(5,t108444),(6,t108445)])
theorem t68974_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,0,7,3,5] [] [] t68974 = true := by
  dsimp only [t68974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108441_ok,t108442_ok,t108443_ok,t108444_ok,t108445_ok]
  decide +kernel
def t68973 : CertTree := (.branch false t108436 [(2,t108437),(3,t108438),(5,t108439),(7,t108440)])
theorem t68973_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,7,0,3,5] [] [] t68973 = true := by
  dsimp only [t68973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108436_ok,t108437_ok,t108438_ok,t108439_ok,t108440_ok]
  decide +kernel
def t68972 : CertTree := (.branch false t108431 [(3,t108432),(5,t108433),(6,t108434),(7,t108435)])
theorem t68972_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,0,0,3,5] [] [] t68972 = true := by
  dsimp only [t68972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108431_ok,t108432_ok,t108433_ok,t108434_ok,t108435_ok]
  decide +kernel
def t68971 : CertTree := (.branch false t108427 [(2,t108428),(3,t108429),(5,t108430)])
theorem t68971_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,5,8,3,7] [] [] t68971 = true := by
  dsimp only [t68971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108427_ok,t108428_ok,t108429_ok,t108430_ok]
  decide +kernel
def t68970 : CertTree := (.advance 4 6 t108426)
theorem t68970_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,5,0,3,7] [] [] t68970 = true := by
  dsimp only [t68970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108426_ok]
  decide +kernel
def t68969 : CertTree := (.advance 3 5 t108425)
theorem t68969_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,5,0,3,7] [] [] t68969 = true := by
  dsimp only [t68969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108425_ok]
  decide +kernel
def t68968 : CertTree := (.branch false t108421 [(3,t108422),(5,t108423),(7,t108424)])
theorem t68968_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,5,0,3,7] [] [] t68968 = true := by
  dsimp only [t68968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108421_ok,t108422_ok,t108423_ok,t108424_ok]
  decide +kernel
def t68967 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t68967_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,5,0,3,7] [8] [] t68967 = true := by
  decide +kernel
def t68966 : CertTree := (.branch false t108417 [(2,t108418),(3,t108419),(5,t108420)])
theorem t68966_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,5,7,3,8] [] [] t68966 = true := by
  dsimp only [t68966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108417_ok,t108418_ok,t108419_ok,t108420_ok]
  decide +kernel
def t68965 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t68965_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,5,7,3,0] [] [] t68965 = true := by
  decide +kernel
def t68964 : CertTree := (.dual 10 [(1,p 0xa94a48a520528e4c931439882c518828c2),(6,p 0x5294)] [])
theorem t68964_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,5,7,3,0] [] [] t68964 = true := by
  decide +kernel
def t68963 : CertTree := (.conflictDup 1 3 6 8)
theorem t68963_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,5,7,3,0] [] [] t68963 = true := by
  decide +kernel
def t68962 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68962_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,5,7,3,0] [8] [] t68962 = true := by
  decide +kernel
def t68961 : CertTree := (.conflictDup 1 3 8 10)
theorem t68961_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,5,0,3,8] [] [] t68961 = true := by
  decide +kernel
def t68960 : CertTree := (.conflictDup 1 3 7 9)
theorem t68960_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,5,8,3,0] [] [] t68960 = true := by
  decide +kernel
def t68959 : CertTree := (.conflictDup 0 3 5 7)
theorem t68959_ok : checkTreeNode 11 72 9 [2,4,7,0,1,8,5,0,3,0] [] [] t68959 = true := by
  decide +kernel
def t68958 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t68958_ok : checkTreeNode 11 72 9 [2,4,7,8,1,0,5,0,3,0] [] [] t68958 = true := by
  decide +kernel
def t68957 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68957_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,5,0,3,0] [8] [] t68957 = true := by
  decide +kernel
def t68956 : CertTree := (.conflictDup 0 3 7 9)
theorem t68956_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,0,8,3,7] [] [] t68956 = true := by
  decide +kernel
def t68955 : CertTree := (.advance 1 3 t108416)
theorem t68955_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,8,0,3,7] [] [] t68955 = true := by
  dsimp only [t68955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108416_ok]
  decide +kernel
def t68954 : CertTree := (.conflictDup 1 3 4 6)
theorem t68954_ok : checkTreeNode 11 72 9 [2,4,5,0,1,8,0,0,3,7] [] [] t68954 = true := by
  decide +kernel
def t68953 : CertTree := (.conflictDup 1 3 3 5)
theorem t68953_ok : checkTreeNode 11 72 9 [2,4,5,8,1,0,0,0,3,7] [] [] t68953 = true := by
  decide +kernel
def t68952 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t68952_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,0,0,3,7] [8] [] t68952 = true := by
  decide +kernel
def t68951 : CertTree := (.conflictDup 0 3 8 10)
theorem t68951_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,7,0,3,8] [] [] t68951 = true := by
  decide +kernel
def t68950 : CertTree := (.conflictDup 0 3 7 9)
theorem t68950_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,7,8,3,0] [] [] t68950 = true := by
  decide +kernel
def t68949 : CertTree := (.conflictDup 1 3 4 6)
theorem t68949_ok : checkTreeNode 11 72 9 [2,4,5,0,1,8,7,0,3,0] [] [] t68949 = true := by
  decide +kernel
def t68948 : CertTree := (.conflictDup 1 3 3 5)
theorem t68948_ok : checkTreeNode 11 72 9 [2,4,5,8,1,0,7,0,3,0] [] [] t68948 = true := by
  decide +kernel
def t68947 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68947_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,7,0,3,0] [8] [] t68947 = true := by
  decide +kernel
def t37284 : CertTree := (.advance 8 10 t68974)
theorem t37284_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,7,3,5] [] [] t37284 = true := by
  dsimp only [t37284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68974_ok]
  decide +kernel
def t37283 : CertTree := (.advance 8 10 t68973)
theorem t37283_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,7,0,3,5] [] [] t37283 = true := by
  dsimp only [t37283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68973_ok]
  decide +kernel
def t37282 : CertTree := (.conflictDup 4 6 8 10)
theorem t37282_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,0,0,3,5] [] [] t37282 = true := by
  decide +kernel
def t37281 : CertTree := (.conflictDup 3 5 8 10)
theorem t37281_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,0,0,3,5] [] [] t37281 = true := by
  decide +kernel
def t37280 : CertTree := (.advance 8 10 t68972)
theorem t37280_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,0,0,3,5] [] [] t37280 = true := by
  dsimp only [t37280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68972_ok]
  decide +kernel
def t37279 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37279_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,0,3,5] [7] [] t37279 = true := by
  decide +kernel
def t37278 : CertTree := (.dual 4 [(1,p 0x2668c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t37278_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,5,3,7] [] [] t37278 = true := by
  decide +kernel
def t37277 : CertTree := (.dual 16 [(1,p 0x15294914a40a51c992628d34518828c2),(2,p 0x54a524529034631458e18c4),(1,p 0x15294914a40d18c51618c6),(1,p 0xa52818c6),(2,p 0x5294)] [])
theorem t37277_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,7,5,3,0] [] [] t37277 = true := by
  decide +kernel
def t37276 : CertTree := (.conflictDup 4 6 7 9)
theorem t37276_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,0,5,3,0] [] [] t37276 = true := by
  decide +kernel
def t37275 : CertTree := (.conflictDup 3 5 7 9)
theorem t37275_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,0,5,3,0] [] [] t37275 = true := by
  decide +kernel
def t37274 : CertTree := (.dual 16 [(1,p 0x15294914a4154c931468c41852082902),(2,p 0x15294914a4133463142908),(1,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t37274_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,0,5,3,0] [] [] t37274 = true := by
  decide +kernel
def t37273 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t37273_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,5,3,0] [7] [] t37273 = true := by
  decide +kernel
def t37272 : CertTree := (.branch false t68967 [(2,t68968),(3,t68969),(5,t68970),(7,t68971)])
theorem t37272_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,5,0,3,7] [] [] t37272 = true := by
  dsimp only [t37272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68967_ok,t68968_ok,t68969_ok,t68970_ok,t68971_ok]
  decide +kernel
def t37271 : CertTree := (.branch false t68962 [(2,t68963),(3,t68964),(5,t68965),(9,t68966)])
theorem t37271_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,5,7,3,0] [] [] t37271 = true := by
  dsimp only [t37271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68962_ok,t68963_ok,t68964_ok,t68965_ok,t68966_ok]
  decide +kernel
def t37270 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t37270_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,5,0,3,0] [] [] t37270 = true := by
  decide +kernel
def t37269 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2),(5778,p 0x5294)] [])
theorem t37269_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,5,0,3,0] [] [] t37269 = true := by
  decide +kernel
def t37268 : CertTree := (.branch false t68957 [(3,t68958),(5,t68959),(7,t68960),(9,t68961)])
theorem t37268_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,5,0,3,0] [] [] t37268 = true := by
  dsimp only [t37268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68957_ok,t68958_ok,t68959_ok,t68960_ok,t68961_ok]
  decide +kernel
def t37267 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37267_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,5,0,3,0] [7] [] t37267 = true := by
  decide +kernel
def t37266 : CertTree := (.branch false t68952 [(3,t68953),(5,t68954),(6,t68955),(7,t68956)])
theorem t37266_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,0,0,3,7] [] [] t37266 = true := by
  dsimp only [t37266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68952_ok,t68953_ok,t68954_ok,t68955_ok,t68956_ok]
  decide +kernel
def t37265 : CertTree := (.dual 10001 [(667,p 0x15294914a41544831468a41852082902),(666,p 0xa94a48a52099e398a2c520c2904),(1334,p 0x54a52479a318a),(666,p 0x5294)] [])
theorem t37265_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,0,7,3,0] [] [] t37265 = true := by
  decide +kernel
def t37264 : CertTree := (.branch false t68947 [(3,t68948),(5,t68949),(7,t68950),(9,t68951)])
theorem t37264_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,7,0,3,0] [] [] t37264 = true := by
  dsimp only [t37264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68947_ok,t68948_ok,t68949_ok,t68950_ok,t68951_ok]
  decide +kernel
def t37263 : CertTree := (.dual 9999 [(769,p 0x1529492aa92730939478c41862083102),(2308,p 0xa5284210),(4615,p 0x5294)] [])
theorem t37263_ok : checkTreeNode 11 72 8 [2,4,5,0,1,7,0,0,3,0] [] [] t37263 = true := by
  decide +kernel
def t37262 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t37262_ok : checkTreeNode 11 72 8 [2,4,5,7,1,0,0,0,3,0] [] [] t37262 = true := by
  decide +kernel
def t37261 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t37261_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,0,0,3,0] [7] [] t37261 = true := by
  decide +kernel
def t17437 : CertTree := (.branch false t37279 [(2,t37280),(3,t37281),(5,t37282),(6,t37283),(7,t37284)])
theorem t17437_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,0,0,3,5] [] [] t17437 = true := by
  dsimp only [t17437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37279_ok,t37280_ok,t37281_ok,t37282_ok,t37283_ok,t37284_ok]
  decide +kernel
def t17436 : CertTree := (.branch false t37273 [(2,t37274),(3,t37275),(5,t37276),(6,t37277),(9,t37278)])
theorem t17436_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,0,5,3,0] [] [] t17436 = true := by
  dsimp only [t17436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37273_ok,t37274_ok,t37275_ok,t37276_ok,t37277_ok,t37278_ok]
  decide +kernel
def t17435 : CertTree := (.branch false t37267 [(2,t37268),(3,t37269),(5,t37270),(7,t37271),(9,t37272)])
theorem t17435_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,5,0,3,0] [] [] t17435 = true := by
  dsimp only [t17435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37267_ok,t37268_ok,t37269_ok,t37270_ok,t37271_ok,t37272_ok]
  decide +kernel
def t17434 : CertTree := (.branch false t37261 [(3,t37262),(5,t37263),(6,t37264),(7,t37265),(9,t37266)])
theorem t17434_ok : checkTreeNode 11 72 7 [2,4,5,0,1,0,0,0,3,0] [] [] t17434 = true := by
  dsimp only [t17434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37261_ok,t37262_ok,t37263_ok,t37264_ok,t37265_ok,t37266_ok]
  decide +kernel
def t6186 : CertTree := (.advance 0 2 t17437)
theorem t6186_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,0,3,5] [] [] t6186 = true := by
  dsimp only [t6186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17437_ok]
  decide +kernel
def t6185 : CertTree := (.advance 0 2 t17436)
theorem t6185_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,5,3,0] [] [] t6185 = true := by
  dsimp only [t6185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17436_ok]
  decide +kernel
def t6184 : CertTree := (.advance 0 2 t17435)
theorem t6184_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,5,0,3,0] [] [] t6184 = true := by
  dsimp only [t6184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17435_ok]
  decide +kernel
def t6183 : CertTree := (.conflictDup 0 2 4 6)
theorem t6183_ok : checkTreeNode 11 72 6 [2,4,0,0,1,5,0,0,3,0] [] [] t6183 = true := by
  decide +kernel
def t6182 : CertTree := (.conflictDup 0 2 3 5)
theorem t6182_ok : checkTreeNode 11 72 6 [2,4,0,5,1,0,0,0,3,0] [] [] t6182 = true := by
  decide +kernel
def t6181 : CertTree := (.advance 0 2 t17434)
theorem t6181_ok : checkTreeNode 11 72 6 [2,4,5,0,1,0,0,0,3,0] [] [] t6181 = true := by
  dsimp only [t6181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17434_ok]
  decide +kernel
def t6180 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t6180_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,0,3,0] [5] [] t6180 = true := by
  decide +kernel
def t1718 : CertTree := (.branch false t6180 [(2,t6181),(3,t6182),(5,t6183),(6,t6184),(7,t6185),(9,t6186)])
theorem t1718_ok : checkTreeNode 11 72 5 [2,4,0,0,1,0,0,0,3,0] [] [] t1718 = true := by
  dsimp only [t1718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6180_ok,t6181_ok,t6182_ok,t6183_ok,t6184_ok,t6185_ok,t6186_ok]
  decide +kernel
end Pure11L72
